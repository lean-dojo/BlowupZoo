# The declaration graph of the ladder

This folder holds a tool that reads the built tree and answers questions about the size and shape
of the proofs: what each main theorem really uses, what the main theorems would stop reaching if a
lemma were proved another way, which structure fields no reached proof reads, which declarations
look alike, and in what order a reader can take a proof in pieces. It covers every library of this
package together with LeanPDE, SymLean and FloatLib, in one graph.

It has two halves. `Export.lean` imports the built modules and writes, for every constant in
scope, what its statement uses and what its proof or body uses. `proofgraph.py` (Python with numpy)
does the analyses and writes a report. Nothing is built or modified.

Every result is about kernel terms and about the theorems named in a roots file. The tables are
leads for a reader. None of them shows that code can be deleted, that two declarations say the
same thing, or that a build gets shorter. [What it computes](#what-it-computes) says for each
analysis what it covers, what is exact and what it leaves open.

## Running it

After a build, from the repository root:

```sh
tooling/graph/run.sh OUT [ROOTS.tsv] [--build-log LOG ...]
```

- `OUT` receives the module list, the export (`OUT/export`) and the report (`OUT/report`).
- `ROOTS.tsv` names the theorems to start from. The default is [`roots.tsv`](roots.tsv), the
  theorems of the ladder. [`roots-leanpde.tsv`](roots-leanpde.tsv) has the three theorems of
  LeanPDE's README. Skeletons are exported for every `roots*.tsv` of this folder and for the file
  you pass.
- A roots file has three columns: the name, the level, and the role, `main` or `library`. A name
  that is not a constant in scope is an error: `Export.lean` names the missing roots, writes
  nothing and exits with code 1, `run.sh` stops with it, and `proofgraph.py` stops as well. A name
  listed twice, another role and a file with no `main` row also stop `proofgraph.py`.
- `--build-log` gives Lake build logs. Their `Built X (Ns)` lines supply the build time of each
  module (the first occurrence wins). `--build-log-fallback` gives older logs, used only for
  modules that the first logs do not time.
- `GRAPH_LEAN` replaces `lake env lean` (for a wrapper that limits memory or cores), and
  `GRAPH_PYTHON` replaces `python3`.

`<Level>/Original/` holds the original proofs of the steps that the default libraries replaced; it
restates the same declarations by design, so it is outside the duplicate analyses. Its modules
cannot be imported together with the default ones either. So `run.sh` does not list a module whose
path has `Original` as its second component, `Export.lean` never puts such a module in scope, and
`proofgraph.py` refuses an export that has one in scope.

[`groups.tsv`](groups.tsv) assigns module prefixes to libraries and ladder levels.
`python3 tooling/graph/test_proofgraph.py` runs the analysis on small exports with known answers:
nodes, reach, dominators, unread fields with fields that mention each other, twins, units, the
checks of the roots file and of the reach of each root, and the refusal of an export from another
version or with an `Original` module in scope. It also runs `run.sh` in an empty tree, with
scripts that record their arguments in the place of Lean and Python, to check the module list and
the roots that the exporter gets. It needs numpy and bash, and neither Lean nor a build.
To check one finding by hand, list the constants that use a constant:

```sh
python3 tooling/graph/proofgraph.py --export OUT/export --roots tooling/graph/roots.tsv \
  --groups tooling/graph/groups.tsv --src . --out /tmp/unused --users NAME [NAME ...]
```

### Time and memory

Give the export a memory limit of 48 GiB (`MemoryMax=48G`), the limit of the recorded run. In that
run, of 12 November 2026 (19,617 modules in scope, 573,822 constants, 205,035 source
declarations), `/usr/bin/time -v` reported a maximum resident set size of 26,242,436 kB (25.0 GiB)
and 3 min 32 s of wall time on 8 cores. That peak is above 16 GiB. It includes the mapped `.olean`
files of the 30,883 modules that were loaded; how much of it they are was not measured. No smaller
limit was tried, so 48 GiB is the only limit known to work. The six full exports of that night
took between 3.4 and 6.5 minutes by the exporter's own timers, on a shared machine.

The analysis of that export took between 1 min 44 s and 1 min 49 s on one core in three runs, with
a maximum resident set size of at most 1,662,032 kB (1.6 GiB), so it fits a limit of 16 GiB.

## What the graph is

A *constant* is a declaration of the kernel environment. A *node* with lines is a source
declaration: the constant with a maximal source range in its module, together with the generated
constants that only it uses (`_proof_1`, `match_1`, ...). Every other constant is a node of its
own without lines: a matcher or an auxiliary lemma that a later declaration reuses, a projection,
a recursor, an equation lemma. A node is therefore entered only through its main constant, and a
declaration is reached exactly when its constant is reached in the kernel graph. The tool checks
this on every run, for every row of the roots file on its own, and stops if a row fails. Checking
the union of the rows would not be enough, because what only one row reaches is a difference of
these sets. A row fails when its theorem shares its node with another declaration, for instance
one that contains it and uses it.

An edge `a → b` means that `a` uses `b`: `b` occurs in the type or in the value of a constant of
`a`. In addition an inductive type points to its constructors and a recursor to its types, so that
a type and its constructors stay together. A *statement edge* comes from the type of a constant
with a source range; the other edges come from proofs and bodies. Nodes that use each other are
merged, so the graph has no cycles; a merged node counts in the module of its first part. The
*lines* of a node are the lines of its range, docstrings included.

A *main theorem* is a row of the roots file with role `main`. The rows with role `library` are
further theorems that the report compares with them. The 30 rows of [`roots.tsv`](roots.tsv) are
the 25 theorems of `scripts/PrintAxioms.lean` and the five theorems of levels 0 to 3 of
`scripts/PrintAxiomsModels.lean`. The theorems of levels 2.5, 3.5 and 4.5 are not among them.

## What it computes

The table says what each analysis covers and how far its answer goes. "In scope" means declared in
a module that was built, that has one of the prefixes of [`groups.tsv`](groups.tsv) (the libraries
of this package, LeanPDE, SymLean and FloatLib), and that is not under `<Level>/Original/`.

| Analysis | Covers | Its answer is | It does not show |
| --- | --- | --- | --- |
| Reach | all constants in scope, from each row of the roots file | exact for kernel terms, and compared with the kernel graph for each row | what Lean needs to elaborate a file |
| `Only this one`, `Adds`, `Only this row` | a family chosen by hand: the rows of the roots file, compared with each other | exact differences of reach sets | that no other theorem uses the declarations, or a build-time saving |
| Dominators | all declarations that a main theorem reaches | exact in the graph; 40 sampled declarations are deleted and the search repeated | that the tree compiles without the declaration |
| Unreached declarations, heads | all declarations in scope | exact for kernel terms | that a declaration can be deleted |
| Unread fields | all structures in scope that a main theorem reaches, except those in a main statement and those read through a recursor | exact for the three rules below | that a field can be deleted, or all unread fields |
| Parallel families | all reached declarations with a source range | candidates, by statement shape | how many members the later proofs need |
| Import slack, thin imports | the import closure of each main theorem | exact module counts; times are recorded durations | that an import can be dropped |
| Twins, clones, families | all source declarations in scope: for twins the theorems, definitions and types without instances, projections and enumerations, for clones and families the theorems | candidates, by hashes | that two members say the same thing, or that one proof serves all |
| Similar modules, parallel folders, shared citations | all modules in scope | candidates, by counts of labels and citations | that two modules are instances of one template |
| Statements compared | the rows of the roots file, in pairs | a heuristic | that one theorem implies another |
| Units | all declarations in the cone of each main theorem | the two facts below, checked on every edge | the mathematical weight of a statement |

**Reach.** For each row of the roots file, the nodes on a chain of uses from it. For each main
theorem also the nodes that no other main theorem reaches (`Only this one`), and the declaration
lines of each library that each ladder level reaches. For each library row, what it reaches and no
main theorem does (`Adds`), the modules that hold such a node and no node that a main theorem
reaches, and the build durations that the logs record for those modules. A last table takes every
row of the roots file as a root and gives, for each row, what it reaches and no other row does
(`Only this row`), with modules and durations counted in the same way.

These columns compare the rows of the roots file with each other. They say nothing about the other
theorems of the libraries, which are not roots. A sum of recorded durations is what the logs say
those modules took. It is not a measured saving, because nothing is rebuilt without them.

One example, from the run of 12 November 2026. The report assigns 23.85 hours of recorded module
build durations to modules reached by the enclosure theorem
`NavierStokes.Nonuniqueness.Eigenvalue.exists_unstable_eigen_mem_Ioo` but by none of the 16
selected main roots. With all 30 rows as roots the answer is the same 1,964 modules and 23.85
hours: no other row reaches them. This is not an exclusivity claim against every public theorem,
and it is not a measured build-time saving. The enclosure is a result of its own: the main README
states its interval, and the axiom check prints its axioms.

**Dominators.** A declaration `d` dominates `x` when every chain of uses from every main theorem
to `x` passes through `d`. The lines *behind* `d` are the lines of what it dominates: exactly what
the main theorems stop reaching if `d` is deleted from the graph. The lines *behind its proof*
leave out `d` and what the statement of `d` uses: what the main theorems stop reaching if `d`
keeps its statement and is obtained another way, for instance as a corollary of a theorem of
another level. The report ranks declarations by the lines behind them and counts the modules, with
their build time, that lie wholly behind each. As a check of the tree against its definition, the
tool deletes each of 40 sampled declarations from the graph, searches again, and stops if the set
that became unreachable is not the set that the tree puts behind the declaration.

**Unreached declarations and heads.** The nodes that no main theorem reaches, per library, and the
modules in which nothing is reached. A *head* is a declaration that nothing uses. A dominator tree
rooted at all heads gives, for each head, the lines that only it reaches.

**Clauses that no proof reads.** The structures covered are those in scope that a main theorem
reaches and that the statement of no main theorem talks about (the fields of a structure in a main
statement are what the theorem promises). A field `f` of such a structure `S` is *read* when one
of these holds.

1. A reached constant uses the recursor of `S`, `casesOn` or another constant that Lean generates
   for `S`, or a reached term that was too large to traverse mentions `S`. Then every field counts
   as read, and `S` is left out of the list.
2. A reached constant other than `S`, its projection functions and its generated constants uses
   the projection function `S.f`, or contains the kernel projection `Expr.proj S f _`, in its
   statement or in its proof or body.
3. The type of a read field of `S` mentions `f`, by the projection function `S.f` or by a kernel
   projection `Expr.proj S f _`. This rule is applied until nothing changes.

Every other field is *unread*, and an unread `Prop` field is an unread clause: every construction
of the structure proves it, and no reached constant uses it in its kernel term. To price the unread
fields, the tool removes, at every place where such a structure is built, the uses that occur only
in the arguments of those fields, searches again, and reports the declarations that the main
theorems no longer reach.

Rule 3 reads the kernel projections of types from their own column of the export, because Lean
lists the structure `S`, and not `S.f`, among the constants of a term with a kernel projection.
The `structure` command writes an earlier field of the same structure as an application of its
projection function, Lean 4.35.0 rejected the three field types with a kernel projection of the
structure being declared that we tried, and in the export of 12 November 2026 none of the 12,842
projection functions has a kernel projection of a structure in scope other than its own. So the
second form of rule 3 has changed no list so far. It is there so that the list does not rest on
that.

An unread field is a lead. The list does not show

- that the field can be deleted. Only kernel terms count. A tactic, an attribute, a `deriving`
  handler or an anonymous constructor can need the field when a file is elaborated, and deleting
  it changes every place that builds the structure;
- who else reads it. `Read` is relative to the main theorems: a field that only a library row or
  an unreached declaration reads is listed;
- all unread fields. A structure that is read through its recursor or `casesOn`, as pattern
  matching does, is left out as a whole. A field also counts as read when the statement of a field
  of another reached structure mentions it, whether or not that other field is read;
- what its removal saves. The price counts whole declarations that are used only for the field,
  not the proof text inside the declaration that builds the structure.

**Parallel families.** A declaration that uses four or more declarations of one statement shape
and of similar cost is a candidate for a place where a table of certificate cells is assembled.
The report lists these with the lines and the build time behind each member.

**Import slack.** For each main theorem, the modules that its file imports, directly or not, and
that contain nothing it reaches. A *thin import* is a module with much build time behind it in the
import graph of which the theorem uses a few declarations.

**Repeated structure.** The exporter gives every type and value a *shape hash*: the hash of the
term after its project constants are replaced by placeholders in order of first occurrence.
Everything below is a candidate for reuse, found by comparing these hashes. Equal hashes and a
renaming do not prove that two declarations say the same thing or that one proof serves both, even
when no two hashes collide: a renamed constant can be a different notion of the same shape, and
the hypotheses can differ in what they need. To merge a class someone has to read its members,
check the hypotheses and write the shared statement and proof.

- *Twins* have the same statement shape and use twins at the same places, all the way down; for
  definitions the bodies must agree too. They are found by hashing the graph from the leaves up.
  A class of twin definitions is a candidate for one notion that is defined twice, and a class
  with a theorem in it is a candidate for one statement that is proved twice.
- *Clones* are theorems with the same statement shape up to numerals and the same proof shape.
- *Families* are theorems with the same statement shape up to numerals, whatever their proofs. A
  family whose members all have one proof shape is a candidate for one general theorem. It does
  not show that one proof serves all its members.
- *Similar modules*: the weighted Jaccard index of the multisets of statement shapes of two
  modules. Modules whose names differ in one component are compared with each other, which finds
  folders and files that may be copies of one template.
- *Shared citations*: the Jaccard index, weighted by rarity, of the sets of Mathlib results that
  the proofs of two modules cite. It finds modules of different libraries that prove things with
  the same tools even when they are written differently.

**Statements compared.** The vocabulary of a theorem is what its statement talks about: the
definitions reached from the statement through statements and bodies, never through proofs, with
twins identified. The report lists the pairs of root theorems in which one vocabulary contains
most of the other. Containment is a heuristic for "one theorem may follow from the other by a
short argument": it is neither necessary nor sufficient, and a person decides. To help, the
exporter writes a logical skeleton of each root statement (`skeletons.md`), and for the closest
pairs that do not already use each other the report prints the binders in front of each statement
and the atoms that only one of the two has.

**Units for a reader.** For one main theorem, the *piece* of a declaration is what it dominates
in the cone of that theorem. Two facts hold, and the tool checks both on every edge.

1. Nothing outside the piece of `d` uses a declaration of the piece other than `d`. (If `a` is
   outside and used `x ≠ d` inside, a chain that reaches `a` without `d` would reach `x` without
   `d`.) So a reader of the rest needs one statement per piece.
2. Take the declarations that `d` dominates directly, with no dominator in between. Their pieces
   do not use each other in a cycle. (By 1 a use between two such pieces lands on a head, so a
   cycle of pieces would be a cycle of uses.) So there is a reading order in which every piece is
   contiguous and every declaration comes after what it uses.

The report cuts each cone into units along this order: a piece below a chosen size is a unit, and
runs of small pieces between large ones are collected into units of about that size. It lists the
*statements at scale M*: the heads of the pieces with at least `M` lines, the outline of the proof.

## Files of an export

`Export.lean` writes six tab-separated files, each with a header line. A list of numbers is
separated by blanks, and an empty list is `-`.

| File | Columns |
| --- | --- |
| `modules.tsv` | `idx`; `module`; `inScope`, 1 or 0; `imports`, the indices of the direct imports. All loaded modules, Mathlib and core included |
| `decls.tsv` | one row per constant in scope, see below |
| `ext.tsv` | row `i` belongs to constant `i`: `typeExt` and `valueExt`, the indices in `extnames.tsv` of the constants out of scope in its type and in its value |
| `extnames.tsv` | `idx`; `name` of a constant out of scope |
| `ctor.tsv` | `idx` of a constant whose value applies the constructor of a structure in scope to all its arguments; `rest`, the constants in scope of the value without the field arguments; `fieldArgs`, entries `structure.field=constants` separated by `;` |
| `skeletons.tsv` | `name`; `idx`; `skeleton` of the statement of a root |

The columns of `decls.tsv`, in order. `proofgraph.py` finds them by the names in the header line.

| Column | Content |
| --- | --- |
| `idx`, `name` | the index of the constant (row `i` has index `i`) and its name |
| `kind` | `T` theorem, `D` definition, `O` opaque, `A` axiom, `I` inductive type, `C` constructor, `R` recursor, `Q` quotient primitive |
| `flags` | letters, or `-`: `i` instance, `s` structure, `c` class, `p` projection function, `m` matcher, `a` auxiliary recursor, `n` no-confusion, `x` internal name, `u` not checked for safety or termination, `M` uses Lean's elaboration layers, `H` has a term too large to traverse |
| `module`, `line`, `endLine` | the index of the module, and the first and last line of the declaration (0 and 0 when Lean recorded no range) |
| `typeSize`, `valueSize` | the numbers of expression objects of the type and of the value |
| `typeExt`, `valueExt` | the numbers of distinct constants out of scope |
| `typeShape`, `typeShapeB`, `typeShapeN`, `valueShape` | the shape hashes: of the type, of the type with other placeholders, of the type with numerals set to zero, and of the value |
| `nLit`, `litBits` | the number of numerals of type and value together, and the sum of their bit lengths |
| `typeUses`, `valueUses` | the indices of the constants in scope that occur in the type and in the value, in order of first occurrence. For an inductive type `valueUses` lists its constructors, for a recursor its types |
| `typeProjs`, `valueProjs` | the kernel projections `Expr.proj` of structures in scope in the type and in the value, each written `structure.field` with the index of the structure and the index of the field |
| `extra` | `ind:parameters:indices:recursive`, `ctor:type:position:fields`, `rec`, `proj:structure:field` for a projection function, or `-` |
| `typeLitHash`, `valueLitHash` | hashes of the numerals and strings of the type and of the value |

An export written before `typeProjs` and `valueProjs` were separated has one column `projs` in
their place, with the projections of type and value together. `proofgraph.py` still reads it and
says so in the report. The answers are the same: the only place where the two are told apart is
rule 3 above, and the value of a projection function contains no projection but that of its own
field. An export without these columns is refused with a message that says to export again.

## Files of a report

| File | Content |
| --- | --- |
| `report.md` | all tables, with the definitions repeated where they are used |
| `nodes.tsv` | every node: file, lines, kind, which main theorems reach it, its dominator, lines behind it |
| `dominators.tsv` | the nodes with at least 200 lines behind them |
| `unreached.tsv`, `unreached-modules.tsv` | unreached nodes and modules |
| `unread-fields.tsv`, `freed-by-unread-fields.tsv` | the unread fields, and the declarations used only to fill them |
| `twins.tsv`, `clones.tsv`, `families.tsv` | the candidate classes of repeated declarations |
| `similar-modules.tsv`, `parallel-folders.tsv`, `shared-citations.tsv` | the module comparisons |
| `skeletons.md` | the logical skeletons of the root theorems |
| `units-*.md` | units and outline of each main theorem |

## Earlier tools

We read the tools below at the commits given, in November 2026. The columns say what each takes
as nodes and edges and which analyses it has.

| Tool | Nodes and edges | Analyses |
| --- | --- | --- |
| `PierreSenellart/result-graph` (2ee55ff) | project declarations; uses in types and values, kept apart | neighbourhood figures, transitive reduction, ranks from docstrings |
| `cameronfreer/LeanDepViz` (7859d91) | declarations; type and value uses | export and drawing |
| `leanprover-community/import-graph` (a41f0e9), Lake `shake` | modules; imports | unused imports, modules a target does not use (computed from declarations, reported per module) |
| Mathlib's `lake exe pole` (no longer in Mathlib at the pinned revision; read at the commit before its removal) | modules; imports | longest chain of build cost |
| `PatrickMassot/leanblueprint` (56e066d), `leanprover/verso-blueprint` (4943d33), `hanwenzhu/LeanArchitect` (c948bae) | hand-labelled items; `\uses` written by hand or inferred between labelled declarations | progress colouring, drawing |
| `lean-metrics` (de2ba45), `SrGaabriel/leaner` (4bbe793), `fiducia-lang/lean-dpg` (d8bad69) | declarations; type and value uses together | counts of reached and unused declarations, removal of unused ones, lines and term size per declaration |
| `keithadler/lean-linter` (b26e717), `co-dh/lean-refactor` (44c5672) | declarations | the same statement up to bound names and universes; the same proof skeleton |
| `vince-gonzalez/gonzalgo` (e753a94) | all constants; statement and proof uses | dominator tree of the reversed graph from one axiom, counting the theorems that rest on a constant alone |
| `rocq-community/coq-dpdgraph` (0fe9717) | Rocq objects; uses with multiplicity | drawing, objects that nothing uses |
| `AlexEne/twiggy` (a624909), for WebAssembly | code items; references | dominators, retained size, unreachable items |
| `scottnarmstrong/yang-mills-informalization` (1a47ac9) | declarations from compiled files; type and proof references | reach from 17 roots; helpers folded with the dominator tree, results kept by lines; 32 units and 989 key statements. Its programs are not published, and its units may refer to each other in both directions |
| `hairer/humanise-yang-mills` (fa70509) | proof units declared by hand | a check that the declared dependencies have no cycle; it vendors a reach script over 17 roots |
| `lean-dojo/LeanDojo` (7a9f600), `kim-em/lean-training-data` (d5d682a), `leanprover/lean4export` (5a9a355) | per theorem or per declaration | extraction for other uses |

The algorithms are standard: dominators [1, 2] (on an acyclic graph one pass in topological order
suffices), retained size as in heap and code-size profilers, hashing of a graph from its leaves,
labels in the manner of Weisfeiler and Leman [3], the Jaccard index. Fine-grained dependencies of
formal libraries, and their use for refactoring, go back at least to [4]. What we did not find in
the tools above:

- dominators rooted at the main theorems of a project, with lines and build time as weights, so
  that each lemma comes with what the main theorems would stop reaching without it, and several
  theorems are compared by what only each of them reaches;
- dominators in the import graph combined with what a theorem reaches, which prices a thin import;
- structure fields that no reached proof reads, and families of cells under one consumer with
  their cost;
- candidate twins up to a renaming of the project's own constants, found all the way down, and the
  comparisons of modules and folders by statement shapes and by rare citations;
- a reading order with the two facts above checked on every edge.

This list is about the tools that we read. It is not a claim of priority.

References. [1] to [3] are cited from memory and were not opened for this note; for [4] the arXiv
record and the text were opened.

1. T. Lengauer and R. E. Tarjan, *A fast algorithm for finding dominators in a flowgraph*, ACM
   Trans. Program. Lang. Syst. 1 (1979), no. 1, 121–141.
2. K. D. Cooper, T. J. Harvey and K. Kennedy, *A simple, fast dominance algorithm*, Software
   Practice and Experience 4 (2001), 1–10.
3. B. Weisfeiler and A. Leman, *The reduction of a graph to canonical form and the algebra which
   appears therein*, Nauchno-Technicheskaya Informatsia, Ser. 2, no. 9 (1968), 12–16.
4. J. Alama, L. Mamane and J. Urban, *Dependencies in formal mathematics: applications and
   extraction for Coq and Mizar*, arXiv:1109.3687 (2011); in Intelligent Computer Mathematics,
   Lecture Notes in Computer Science, Springer, 2012.

## Limits

- The graph has kernel dependencies only. Notation, tactics, attributes and `simp` sets act when
  Lean elaborates a file and leave no edge. An unreached declaration may still be needed to
  elaborate a file, and so may an import that contributes no term.
- The roots are chosen by hand. Everything after "reach" depends on them, and every "only" in a
  report means "only among the rows of the roots file".
- Lines are the ranges that Lean records, with docstrings. Build time is per module, from logs
  that may not cover every module; a module without a time counts as zero. A sum of recorded
  durations is not a measured saving: nothing was rebuilt without those modules.
- A shape hash has 32 bits and is combined with sizes, counts and a hash of all numerals. Two
  classes can collide by accident, and without a collision equal shapes still do not prove equal
  meaning, so a twin, a clone or a family is a candidate until someone reads its members.
  Statements that differ by the order of hypotheses or by unfolding a definition are not twins,
  and two copies of a mutual block are twins only if their members come in the same order. A
  term of more than three million objects is not traversed: its constant is never a twin, and it
  counts as reading every structure it mentions.
- A use of a recursor or of `casesOn` counts as reading every field, so some unread clauses are
  missed. The price of an unread clause counts whole declarations that are used only for it, not
  the proof text inside the declaration that builds the structure, it does not follow the fields
  that become unread once those declarations are gone, and a structure that is built inside a
  field argument of another structure is not priced on its own.
- For a parallel family the graph cannot say how many members the later proofs need.
- Containment of vocabularies does not show that one theorem implies another.
- The units depend on two size parameters, and the outline ranks statements by lines, not by
  mathematical weight.
- SymLean and FloatLib are analysed as far as they are built for this package.
- The statement files in `ComparatorChallenges/` are left out, because they reuse the names of the
  theorems they state. The `Original` libraries are left out for the reason given under
  [Running it](#running-it).
