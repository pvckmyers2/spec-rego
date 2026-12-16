// L022-some: `some x, y`: declared locals and their scope. Expected outcomes are OPA v1.23.0's; the
// declaration errors themselves are the `locals` stage's (L012-assign) and are pinned here where `some` meets
// them, and `some … in` is L024-some-in's, guarded here only so this leaf's parser keeps handing it over.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const input = '{"a":[2,1,0],"o":{"a":"a","b":"c"}}';
const run = (query, extra = {}) => rego({ query, input, ...extra });
const bindings = (query, extra = {}) => JSON.parse(run(query, extra)).map((row) => row.bindings ?? {});

function throws(query, code, message, extra = {}) {
  assert.throws(() => run(query, extra), (err) => {
    assert.deepEqual([err.name, err.code, err.message], ['RegoError', code, message]);
    return true;
  }, query);
}

test('a declaration binds nothing itself; the body binds the declared names', () => {
  assert.equal(
    run('some x, y; x = input.a[y]'),
    '[{"bindings":{"x":0,"y":2},"expressions":[{"text":"some x, y","value":true},'
      + '{"text":"x = input.a[y]","value":true}]},'
      + '{"bindings":{"x":1,"y":1},"expressions":[{"text":"some x, y","value":true},'
      + '{"text":"x = input.a[y]","value":true}]},'
      + '{"bindings":{"x":2,"y":0},"expressions":[{"text":"some x, y","value":true},'
      + '{"text":"x = input.a[y]","value":true}]}]',
  );
  assert.deepEqual(bindings('some x, y, z; x = 1; y = 2; z = 3'), [{ x: 1, y: 2, z: 3 }]);
  assert.deepEqual(bindings('some _, _; true'), [{}]);
});

test('a declared variable a ref generates is compared at each key it binds', () => {
  // The fixpoint form: the comparison reads the variable its own ref segment binds.
  assert.deepEqual(bindings('some x; x == input.a[x]'), [{ x: 1 }]);
  assert.deepEqual(bindings('some x; input.a[x] == x'), [{ x: 1 }]);
  assert.deepEqual(bindings('some x; x == input.o[x]'), [{ x: 'a' }]);
  assert.deepEqual(bindings('some x; x < input.a[x]'), [{ x: 0 }]);
  assert.deepEqual(bindings('some x; x != input.a[x]'), [{ x: 0 }, { x: 2 }]);
  assert.deepEqual(bindings('some x, y; x == input.a[x]; y == input.a[y]'), [{ x: 1, y: 1 }]);
  assert.deepEqual(bindings('some x; [x] == input.a[x]'), []);
  assert.deepEqual(bindings('some x, y; equal(x, input.a[x], y)'), [
    { x: 0, y: false }, { x: 1, y: true }, { x: 2, y: false },
  ]);
  const modules = ['package test\np := foo if { some foo; foo == input.foos[foo] }'];
  assert.deepEqual(bindings('data.test.p = x', { modules, input: '{"foos":[2,1,0]}' }), [{ x: 1 }]);
  assert.deepEqual(bindings('data.test.p = x', { modules, input: '{"foos":["foo"]}' }), []);
});

test('a declared name is the body\'s local, and the head sees it', () => {
  const modules = [
    'package t\nx := "rule"\np := x if { some x; x = 1 }\nq := x if { true }\n'
      + 'r[k] := 1 if { some k; k = "a" }\ns contains x if { some x; x == input.a[x] }',
  ];
  const value = (query) => JSON.parse(rego({ modules, query, input }))[0].expressions[0].value;
  assert.equal(value('data.t.p'), 1);
  assert.equal(value('data.t.q'), 'rule');
  assert.deepEqual(value('data.t.r'), { a: 1 });
  assert.deepEqual(value('data.t.s'), [1]);
});

test('a declared root document is the local, in a query and in a rule', () => {
  assert.deepEqual(bindings('some input; input = 1; input'), [{ input: 1 }]);
  assert.deepEqual(bindings('some data; data = {"x": 2}; data.x'), [{ data: { x: 2 } }]);
  const modules = ['package t\np := data if { some data; data = 1 }\nq := input.x if { some input; input = {"x": 2} }'];
  const value = (query) => JSON.parse(rego({ modules, query, input }))[0].expressions[0].value;
  assert.equal(value('data.t.p'), 1);
  assert.equal(value('data.t.q'), 2);
  throws('some data; data.x', 'rego_unsafe_var_error', 'var data is unsafe');
  throws('some input; input', 'rego_unsafe_var_error', 'var input is unsafe');
});

test('what a declaration refuses', () => {
  throws('some x; true', 'rego_compile_error', 'declared var x unused');
  throws('some x, y; x = 1', 'rego_compile_error', 'declared var y unused');
  throws('some x; some x; x = 1', 'rego_compile_error', 'var x declared above');
  throws('some x, x; x = 1', 'rego_compile_error', 'var x declared above');
  throws('some x; x := 1', 'rego_compile_error', 'var x declared above');
  throws('x := 1; some x; x = 1', 'rego_compile_error', 'var x assigned above');
  throws('some x; x', 'rego_unsafe_var_error', 'var x is unsafe');
  throws('some x; x == 1', 'rego_unsafe_var_error', 'var x is unsafe');
  const modules = ['package t\nf(x) := x if { some x; x = 1 }'];
  throws('data.t.f(7)', 'rego_compile_error', 'arg x redeclared', { modules });
});

test('a declaration reads variables, and nothing else', () => {
  for (const query of ['some', 'some 1; true', 'some x,; x = 1', 'some if; true', 'some x.y; true']) {
    assert.throws(() => run(query), (err) => err.code === 'rego_parse_error', query);
  }
  // `some` directly before a `.` is a ref's head, not a declaration.
  const modules = ['package t\np if { some.foo == 1 }\nsome.foo := 1'];
  assert.deepEqual(bindings('data.t.p = x', { modules }), [{ x: true }]);
});

test('some … in still iterates', () => {
  assert.deepEqual(bindings('some x in input.a; x > 1'), [{ x: 2 }]);
  assert.deepEqual(bindings('some k, v in input.a; v > 1'), [{ k: 0, v: 2 }]);
  // The landed some-in entry reads the pattern and member-term forms whole.
  assert.deepEqual(bindings('some {"a": x} in [{"a": 1}, {"a": 2}]; x > 1'), [{ x: 2 }]);
  assert.deepEqual(bindings('some y, {"a": x} in [{"a": 1}]; x == 1'), [{ x: 1, y: 0 }]);
  assert.deepEqual(bindings('some input.a[0] in [2]; true'), [{}]);
  assert.deepEqual(bindings('some 2 in input.a; true'), [{}]);
  // A member term that is a call is evaluated and matched, builtin or function.
  assert.deepEqual(bindings('some count([1]) in [1]; true'), [{}]);
  assert.deepEqual(bindings('some count([1]) in [2]; true'), []);
  assert.deepEqual(bindings('some 1 + 1 in [2]; true'), [{}]);
  assert.deepEqual(bindings('some count([1]), v in [9, 8]; v == 8'), [{ v: 8 }]);
  const fn = ['package t\nf(x) := x + 1\np if { some f(1) in [2] }'];
  assert.deepEqual(bindings('data.t.p = x', { modules: fn }), [{ x: true }]);
});
