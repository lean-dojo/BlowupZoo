# What this text covers, measured

A proof in words leaves things out. This section says how much, in the units of the Lean proof.
The *closure* of the two main theorems is the set of declarations of this repository and of
LeanPDE, SymLean and FloatLib that one of them uses, directly or through other declarations, in
its statement or its proof. The tool `tooling/graph` computes it from the compiled library, with
the source lines of each declaration, docstrings included.

Two measures are reported for each section.

- *The closure in its folders.* The Lean folders follow the steps of the proof, and each section
  names, in its Code paragraph, the folders it describes. The first three columns count the
  declarations and lines of the closure in those folders. This says how the Lean proof is
  distributed over the steps. It does not say that the section explains every lemma there.
- *The closure behind the declarations it names.* Each section names, in its Lean paragraph, the
  declarations that prove its claims. A declaration is *behind* a named one when the main
  theorems use it only through the named one: every chain of uses from a main theorem passes
  through it. These lines are accounted for by name, since the section states what they are used
  for. The last three columns count them. Five declarations are counted without what is behind
  them, which is almost everything: the two main theorems, Theorem 1.1 in its two forms, and the
  theorem that gives the flow at viscosity one.

The second measure is strict, and it is small for a reason that is itself worth knowing: the
closure is flat. Most lemmas are used by several others, so few lines lie behind any single
statement. In the first table a declaration is counted once, in the first of the two columns by
its folder and in the second by the nearest named declaration above it.

<!-- coverage -->

What is left out, then, is this. By folders, nothing in the proof itself: the folders of the
sections contain every declaration of the closure, and the background section accounts for the
shared analysis and the libraries only by subject. By names, the larger part: the lines that are
not behind a named declaration are definitions, routine lemmas of the analysis, and intermediate
steps that several named declarations share. This text does not describe them one by one. The
largest single share is the leading profile of Section 3, whose proof fills the three appendices
of the paper and more than a quarter of the Lean lines.
