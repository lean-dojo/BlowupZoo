# The web of constants

We keep asking the same question of every proof in BlowupZoo: how do its numerical constants depend on one another? A proof that a flow blows up carries many numbers: an exponent, a number of cycles, a start time, the constants of a bootstrap and the smallness conditions that close it. A better value of one gives better values of others, or more room in a condition. So when one constant improves, which others improve with it, and how much room do the conditions gain? A table kept by hand goes stale, and a program in another language that answers the question proves nothing.

This library lets the Lean sources say what the constants are and which theorems link them. A command then computes the best value of every constant and proves each new value as a Lean theorem, checked by the kernel.

The library knows nothing about any paper. A formalization registers its own constants and tags its own theorems where they stand, as [`PowerODE/Constants.lean`](../PowerODE/Constants.lean) and [`DeGregorio/Constants.lean`](../DeGregorio/Constants.lean) do for their levels. [`Tests.lean`](Tests.lean) runs everything on an invented example: a chain of three quantities, with nine registered constants and three conditions.

## A small example

The chain of the tests is $\mathrm{toyA}=1/5$, $\mathrm{toyB}=2\thinspace\mathrm{toyA}+1/10$ and $\mathrm{toyC}=1-\mathrm{toyB}/4$. The constant `toy.a` has the proved value $1/4$. The derivation `toyB_le` gives `toy.b` from `toy.a`, and `toyC_ge` gives the lower bound `toy.c` from `toy.b`, with a free parameter $p\gt0$ whose best choice is $p=1$. The condition `toy.order` asks for the bound of `toy.b` to stay below the bound of `toy.c`.

Among the theorems that `propagate_constants Constants.Tests.ok` adds are `Constants.Tests.ok.toy.b : toyB ≤ 3 / 5`, `Constants.Tests.ok.toy.c : 17 / 20 ≤ toyC` and `Constants.Tests.ok.toy.order : toyB < toyC`, the last with margin $0.25$. They rest on `propext`, `Classical.choice` and `Quot.sound` only. And what if `toy.a` were $1/8$? `#constants_whatif toy.a := 1 / 8` answers without certifying anything: `toy.b` drops from $0.6$ to $0.35$, `toy.c` rises from $0.85$ to $0.9125$, and the margin of `toy.order` grows from $0.25$ to $0.5625$.

## Constants

```lean
register_constant toy.a "an invented quantity" upper := toyA
register_constant toy.n "a lower bound for every number of steps that toyNeeds" lower
  assuming "an invented hypothesis" := fun v ↦ ∀ J : ℕ, toyNeeds J → v < J
register_constant toy.d "a quantity that only a paper bounds" upper
```

A constant has a name, a sentence and a direction, and, when it has a meaning in Lean, a predicate that says which values are valid bounds.

- The direction is `upper` (the values are upper bounds, and a smaller one is better) or `lower` (lower bounds, and a larger one is better).
- After `:=` comes the meaning in Lean. A real term `t` means `fun v ↦ t ≤ v` for an upper bound and `fun v ↦ v ≤ t` for a lower bound. A predicate `ℝ → Prop` is taken as it is. It must be closed upward for an upper bound and downward for a lower bound.
- The command defines `‹id›.holds`, the predicate, and proves `‹id›.mono`, the monotonicity. For a predicate that the built-in search cannot handle, give the proof: `mono (by …)`, written before `:=`.
- Without `:=` the constant has no meaning in Lean. It can then have printed and estimated values and printed relations only, and nothing about it is ever certified.
- `unit "s"` gives a unit.
- `assuming "h"` gives the hypothesis under which the values mean something. A bound for every object of a kind that Lean knows no instance of is proved, and holds vacuously as long as no instance is known. `#constants` and the record say so next to every value of the constant.

The meaning of a constant is checked only through the statements that use it, so two constants with the same predicate cannot be told apart. The sentence of a constant, its direction when it has no meaning in Lean, and the hypothesis of `assuming` are not checked.

## Sources

```lean
constant_source toy.a "invented for the tests, (1.1)"
constant_source toy.d "invented for the tests, (2.1)" printed := 3
constant_source toy.d "an invented estimate" estimated := 2.9
constant_source toy.e "an invented check" chosen := 9
@[bounds toy.a] theorem toyA_le : toyA ≤ 1 / 4 := …
attribute [bounds toy.a] toyA_le
```

A printed value is a source, not a proof, and so is an estimate. A value chosen for a check (`chosen`), for instance a point at which a consistency check proves that some inequalities can hold together, is no value of the quantity. It is recorded with its note, and no best value or margin uses it. The citations are not checked.

A proved value is a theorem tagged `@[bounds c]`. Its statement is `c.holds v` up to reducible definitions (`t ≤ v` for an upper bound `t`), with a closed real `v`. The tag can also be given later, from any module, with `attribute [bounds c] T`.

Every tag (`bounds`, `derives`, `closes`) is refused when its theorem rests on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, `sorryAx` included. The one exception is a certificate that SymLean checks with compiled code, which happens only when the option `cega.nativeCertificates` is on (BlowupZoo's lakefile never turns it on). A tag of a theorem that rests on such a certificate is left out with a message, so the web of that build is smaller. The web is certified in the kernel only.

## Derivations

```lean
@[derives toy.b] theorem toyB_le (x : ℝ) (hx : toyA ≤ x) : toyB ≤ 2 * x + 1 / 10 := …
@[derives toy.c] theorem toyC_ge (y p : ℝ) (hy : toyB ≤ y) (hp : 0 < p) :
    1 - (p - 1) ^ 2 / p - y / 4 ≤ toyC := …
```

A derivation is a theorem `∀ xs, hyps → c.holds e`, tagged `@[derives c]`, at the theorem or later with `attribute [derives c] T`. Its binders are read as follows.

- Every real binder is a variable.
- A hypothesis `d.holds x`, for a registered constant `d` and a variable `x`, makes `x` the value of the input `d`.
- A hypothesis `d.holds t`, for a closed term `t`, asks for a value of `d` at least as good as `t`.
- Every other hypothesis must be a relation `≤`, `<`, `≥`, `>`, `=` or `≠` between real expressions of the variables. This is a side condition.
- A variable that is no input is a free parameter, which the proof may choose. The side conditions that bound it give its admissible range, and the search for the best value stays inside it.
- The conclusion must be `c.holds e`, with an expression `e` of the variables.

In `toyC_ge`, for instance, `y` is the value of the input `toy.b`, `p` is a free parameter with the side condition `0 < p`, and the output is `1 - (p - 1) ^ 2 / p - y / 4`. A hypothesis that is a bound of two constants with the same predicate is refused.

The variables are real numbers. A natural-number parameter, such as the order of a derivative, is fixed by a lemma or read as a real constant.

Expressions are SymLean's `CAS.Verified.Expr`, read by its reifier `CAS.Elaboration.RealExpression.reify`. They may use numerals and decimal literals, `π`, `+`, `-`, `*`, `/`, `⁻¹`, natural and real powers, `sqrt`, `exp`, `log`, `sin`, `cos`, `atan`, `asin` and `acos`. The fragment shared with the scalar real expressions of Jaume de Dios's numerical-certificate language (`NumericalCertificates.Expr` at the kind `real`) is the constructors `nat`, `int`, `rat`, `pi`, `e` (written `exp 1` there), `var`, `add`, `sub`, `mul`, `div`, `neg`, `pow`, `sin`, `cos`, `exp`, `log` and `sqrt`. `atan`, `asin`, `acos` and `rpow` are outside it. `Constants.shared` tests a tree, and the record says for each relation whether it stays in the fragment (`shared`).

## Conditions

```lean
register_condition toy.order "the bound of toy.b stays below the bound of toy.c" := toyB < toyC
@[closes toy.order] theorem toy_order (y z : ℝ) (hy : toyB ≤ y) (hz : z ≤ toyC) (h : y < z) :
    toyB < toyC := …
```

A condition has a meaning in Lean, the proposition `Q` after `:=`, which the command defines as `‹id›.holds`. `assuming "h"` works as for a constant. A theorem `∀ xs, hyps → Q`, tagged `@[closes k]`, makes the condition hold. It is read like a derivation, up to `Q`: the binders of `Q` itself are not read, and a theorem whose conclusion is not `Q` (up to reducible definitions) is refused. Its last side condition is the inequality that closes the argument, and its margin is the right side minus the left side. A condition without `:=` has printed relations only.

In `toy_order` the closing inequality is `y < z`. At the proved values $y=3/5$ and $z=17/20$, its margin is $1/4$.

## Printed relations

```lean
printed_derivation toy.e "invented for the tests, (2.2)" (u : toy.d) := u ^ 2
printed_condition toy.printed "invented for the tests, (2.3)" (u : toy.d) (y : toy.b) : u * y < 2
```

These record relations that a paper prints. They take part in the computation of the best values and the margins, which are then marked `derived`, and they are never certified.

## Propagation

- `propagate_constants [ns]` computes the fixpoint of the proved values and of the derivations that are theorems, until no value improves by more than one part in $10^7$. It then proves every value that improves, as a new theorem `ns.‹constant›`, and every condition whose margin is positive at the proved values, as `ns.‹condition›`. The namespace `ns` is `‹current namespace›.certified` unless it is given.
  - An input takes the best proved value of its constant.
  - The parameters are chosen by a numerical search in floating point (`Constants.minimize`) and then rounded to short rationals.
  - The side conditions are proved by `cert_close` of `CAS.Cert`, whose interval test the kernel evaluates, in every certificate profile.
  - The bound is the exact value of the expression when that is a short rational. Otherwise it is the value rounded outward to nine digits.
  - The monotonicity of the target gives `holds w`.
  - The new theorem is added with `addDecl` and recorded as a proved source.
  - The command fails on a theorem that rests on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, and then adds nothing.
  - A condition is proved when its closing inequality holds at the proved values: a positive margin, or a margin `0` for `≤`.
- `#constants` lists every constant with its best value, the status and the origin of that value, and its best proved value. It also lists every condition with its best margin and its best theorem.
- `#constants_whatif c := v` computes the fixpoint of all sources and relations with `v` in place of the values of `c`, and lists what changes. The values of the constants that the derivations reach from `c` may rest on the old value of `c`, so their sources are set aside and they are computed again from the derivations. Nothing of it is certified.
- `#constants_axioms` checks that every theorem of the web (the proved sources, the derivations, the conditions, the closings and the monotonicity theorems) rests on the three standard axioms only.
- `#constants_json "file"` writes the record, a JSON file for a site.

The floating-point numbers only guide the search. No theorem rests on them, and nothing is trusted beyond Lean's kernel and the three standard axioms.

The search has its limits. It is a local search, so it finds a good point, not always the best one. An input takes the best value of its constant, so a derivation that is not monotone in an input is not searched over the worse values that monotonicity also allows. Since the search works in floating point, a constant of double-exponential size, such as a time $1-2^{-N}$ with $N$ near $10^{70}$, must be registered through its logarithm. And a what-if sets aside every source of a constant that the changed one reaches, also a source that does not rest on it.

## The record

`#constants_json "constants.json"` writes one JSON object, with the fields `constants`, `conditions`, `relations`, `stamp` and `script`. The order of the keys of an object is not fixed. Every number of an expression tree is an integer written as a string. Every `value` is a JSON number rounded to twelve significant digits, or `null` when it is not finite. `file` is the module with `/` for `.` and `.lean` appended. `line` is the line of the declaration, or of the command for a registration without declaration.

* `constants`: one object per constant, in the order of registration.
  * `id`, `text`, `direction` (`"upper"` or `"lower"`), `unit`, `assuming` (or `null`).
  * `holds` and `mono`: the Lean names, or `null`.
  * `statement`: the predicate as Lean prints it.
  * `module`, `file`, `line`.
  * `sources`: one object per source.
    * `kind`: `"paper"`, `"printed"`, `"estimated"`, `"chosen"` or `"proved"`.
    * `citation`, `written` and `name`: the citation or the note, the value as the command writes it (or `null`), and the theorem.
    * `via`: for a value that `propagate_constants` proved, `relation`, `inputs` (theorem names) and `params` (`name` and the fields of a value); `null` otherwise.
    * The fields of a value: `expr` (the tree), `text`, `value` and `exact` (`"num/den"` or `null`).
    * `module`, `file`, `line`.
  * `proved`: the best proved value, with `name` and the fields of a value, or `null`.
  * `best`: the best value of the fixpoint of all sources and relations, or `null`.
    * `value`.
    * `status`: `"proved"`, `"printed"`, `"estimated"`, `"derived"` or `"what-if"`.
    * `from`: either `{"kind": "source", "name", "index"}`, where `index` is the position in `sources`, or `{"kind": "relation", "relation", "inputs", "params"}`, where `relation` is the position in `relations`, `inputs` are constant ids and `params` are `name` and `value`.
* `conditions`: one object per condition.
  * `id`, `text`, `assuming` (or `null`), `holds` and `statement` (the meaning, or `null`), `module`, `file`, `line`.
  * `proved`: the best theorem that the condition holds, with `name`, `margin` and `via`; or `null`.
  * `best`: the largest margin of the fixpoint, with `relation` and `margin`; or `null`.
* `relations`: one object per derivation or condition.
  * `index`, and `kind` (`"derivation"` or `"condition"`).
  * `target`: the constant or condition id.
  * `name`: the theorem, or `null` for a printed relation.
  * `status`: `"theorem"` or `"printed"`.
  * `citation`, `statement` (the theorem as Lean prints it), `module`, `file`, `line`.
  * `variables`: `name`, `role` (`"input"` or `"parameter"`) and `constant`.
  * `inputs`: `constant`, `variable` (the index of a variable, or `null`), and `fixed` (a closed value with the fields of a value, or `null`).
  * `sides`: `lhs` and `rhs` (trees), `rel` (`"≤"`, `"<"`, `"="` or `"≠"`), and `text`.
  * `output` and `outputText`: the tree of a derivation and its text.
  * `closing`: the index of the closing side of a condition.
  * `shared`: whether every tree stays in the fragment shared with Jaume de Dios's expressions.
  * `at`: the point of the fixpoint, with `value` (the output, or the margin), `inputs` and `params`; or `null` when an input has no value.
* `stamp`: the modules that registered something, each with `module`, `file` and `digest`, the digest of its source text when it was elaborated.
* `script`: the `file` and the `digest` of the script that ran `#constants_json`.

The digest is FNV-1a over the UTF-8 bytes, in sixteen hexadecimal digits (`Constants.digest`). A reader computes the digests of the files again: a file that changed since the record was written, or since its module was built, has another one.

A tree is an object whose `op` names a constructor of `CAS.Verified.Expr`.

* `"nat"` and `"int"` have `value`. `"rat"` has `num` and `den`, and denotes `num / den`.
* `"pi"` and `"e"` have no other field.
* `"var"` has `index`, the position in `variables`.
* `"add"`, `"sub"`, `"mul"`, `"div"`, `"neg"`, `"sin"`, `"cos"`, `"atan"`, `"asin"`, `"acos"`, `"exp"`, `"log"`, `"sqrt"` and `"rpow"` have `args`.
* `"pow"` has `args` and the natural `exponent`.

A browser evaluates a tree with Mathlib's conventions: $x/0=0$, $\log x=\log\lvert x\rvert$ and $\log 0=0$, $\sqrt{x}=0$ for $x\le0$, and `asin` and `acos` clamp their argument to $[-1,1]$. A what-if view sets the value of one constant and evaluates the relations at the best values of their inputs, in the order of a fixpoint, with the sources of the constants that the changed one reaches set aside, as `#constants_whatif` does. It keeps the parameters at the values of `at` or searches them again inside the box that the sides give.

For example, the derivation `toyB_le` of the tests, `toyB ≤ 2 * x + 1/10`, has the output

```json
{"op":"add","args":[{"op":"mul","args":[{"op":"nat","value":"2"},{"op":"var","index":0}]},
{"op":"div","args":[{"op":"nat","value":"1"},{"op":"nat","value":"10"}]}]}
```

## Comparison with the Analytic Number Theory Exponent Database

The database of Tao and collaborators ([github.com/teorth/expdb](https://github.com/teorth/expdb)) keeps its results as Python objects. A Python engine propagates a new bound through them, and it does not claim that the derived results are formally verified. In our web:

* every value that `propagate_constants` proves is a Lean theorem, checked by the kernel, that rests on the standard axioms only, and so is every tagged theorem;
* the derivations are the formalization's own theorems, tagged where they stand;
* the record carries the expressions as trees, so a page can show the web and recompute it in a what-if mode. The page marks every what-if value as not certified.

## Navigating the formalization

| File | Contents |
|---|---|
| [`Web.lean`](Web.lean) | The commands that register constants, conditions, sources and printed relations, the tags `bounds`, `derives` and `closes`, and the reading of a statement into inputs, parameters and side conditions |
| [`Propagate.lean`](Propagate.lean) | The fixpoint, the search for parameters, the proof of every new value, and the commands `propagate_constants`, `#constants`, `#constants_whatif`, `#constants_json` and `#constants_axioms` |
| [`Tests.lean`](Tests.lean) | The invented example: what the commands accept and refuse, the values they compute and the theorems they prove |

To build this part of the library:

`lake build Constants`

## Further reading

- [The constants on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/constants/index.html)
- [The constants on the map](https://lean-dojo.github.io/BlowupZoo/map/index.html#constants)
- [SymLean](https://github.com/lean-dojo/SymLean), whose expressions and certificate checks the web uses
