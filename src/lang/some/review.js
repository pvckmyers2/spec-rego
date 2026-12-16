// The landed type checker reads a declared `input`/`data` as the root document, so
// `some input; input = 1` is a match error to it. That refusal is none of OPA's when
// the respelled program (declared roots renamed apart, scope.js) type-checks clean;
// a refusal the respelled program earns too stands as written.

import { checkFunctions, checkTypes } from '../../compiler/type-check/program.js';
import { walk } from '../../core/ast-walk.js';
import { catalogueEntry } from '../../core/catalogue.js';
import { afterStages, onStageError } from '../../core/compile.js';
import { RegoError } from '../../core/errors.js';
import { copyOf } from '../../core/respell.js';
import { nodeAt } from '../../core/rule-tree.js';
import { isString } from '../../core/value.js';
import { declaresRoot, visitProgram } from './scope.js';

onStageError((stage, error, program) => {
  if ((stage !== 'types' && stage !== 'functions') || program.tree === null) return false;
  const declares = declaresRoot(program.query)
    || program.modules.some((module) => module.rules.some((rule) => declaresRoot(rule.body)));
  if (!declares) return false;
  const copy = { modules: copyOf(program.modules), query: copyOf(program.query), tree: program.tree };
  visitProgram(copy, true);
  try {
    if (stage === 'types') checkTypes(copy);
    else checkFunctions(copy);
  } catch {
    return false;
  }
  return true;
});

// A member term that is a call (`some count(xs) in [3]`, handed over by some.js)
// is a pattern to the landed some-in evaluator, but the modules stage never
// resolves calls inside a SomeIn key/value: the call's target stays null, it can
// never match, and a function member is even refused as undefined. Resolve those
// targets here: a catalogue builtin by its dotted name, a function by its data
// path or its package path; an undefined-function refusal naming only such
// resolvable member calls is none of OPA's.
function memberCalls(program) {
  const found = [];
  const collect = (roots, pkg) => walk(roots, (node) => {
    if (node.kind !== 'SomeIn') return;
    for (const term of [node.key, node.value]) {
      if (term === null || term === undefined) continue;
      walk([term], (inner) => {
        if (inner.kind === 'Call' && inner.target === null) found.push({ call: inner, pkg });
      });
    }
  });
  for (const module of program.modules) {
    collect(module.rules, module.package.path.map((seg) => seg.value));
  }
  collect(program.query, null);
  return found;
}

function targetOf(call, pkg, tree) {
  if (call.fn.kind !== 'Ref' || call.fn.head.kind !== 'Var') return null;
  const segs = call.fn.path.map((seg) => (seg.kind === 'Scalar' ? seg.value : undefined));
  if (segs.includes(undefined)) return null;
  const dotted = [call.fn.head.name, ...segs].join('.');
  if (segs.every(isString) && catalogueEntry(dotted) !== undefined) {
    return { kind: 'builtin', name: dotted };
  }
  const paths = [];
  if (call.fn.head.name === 'data') paths.push(segs);
  else if (pkg !== null) paths.push([...pkg, call.fn.head.name, ...segs]);
  for (const path of paths) {
    if (nodeAt(tree, path)?.rules?.kind === 'function') return { kind: 'function', path };
  }
  return null;
}

const dottedOf = (call) => [call.fn.head.name,
  ...call.fn.path.map((seg) => (seg.kind === 'Scalar' ? seg.value : '?'))].join('.');

onStageError((stage, error, program) => {
  if ((stage !== 'functions' && stage !== 'types') || program.tree === null) return false;
  const resolvable = new Set(memberCalls(program)
    .filter(({ call, pkg }) => targetOf(call, pkg, program.tree) !== null)
    .map(({ call }) => dottedOf(call)));
  if (resolvable.size === 0) return false;
  const remaining = (error?.errors ?? []).filter((entry) => {
    const name = /^undefined function (.+)$/.exec(entry.message)?.[1];
    return name === undefined || !resolvable.has(name);
  });
  if (remaining.length === (error?.errors ?? []).length) return false;
  if (remaining.length > 0) throw new RegoError(remaining);
  return true;
});

afterStages((program) => {
  if (program.tree === null) return;
  for (const { call, pkg } of memberCalls(program)) {
    call.target = targetOf(call, pkg, program.tree);
  }
});
