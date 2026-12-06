# Contributing to BlowupZoo

BlowupZoo is a Polymath-style project, inspired by Terence Tao's [Math 2.0](https://terrytao.wordpress.com/2026/10/10/math-2-0/).
We formalize proofs of blowup and nonuniqueness in Lean and write them out in words, to understand them more deeply
and to find what follows from them: sharper constants, extensions, connections between proofs and new questions. With proofs becoming abundant, we think the interesting work is in that
understanding, and anyone can take part, by hand or with an AI agent.

## Ways to contribute

- **Tell us what is wrong.** Open an issue when a statement, an assumption, a number or a sentence of a proof in words
  looks wrong or unclear. Name the page or the Lean declaration, say what you expected, and give your source: a paper
  with page and equation, or a Lean file and line. Corrections of our reading of a paper are as welcome as corrections
  of the Lean code.
- **Suggest a result or an open question for the zoo.** Open an issue with the equation, the statement, its hypotheses,
  the papers behind it, how it relates to results already in the zoo, and whether anything of it exists in Lean.
- **Write a proof in words.** A mathematical exposition of a formalized proof, where each step names the Lean
  declarations that prove it, so a reader can follow the mathematics and check it against the code.
- **Formalize a result.** A new level, a theorem of the zoo, or a missing step of an existing proof.
- **Do research with it.** Sharpen a constant, weaken an assumption, prove a variant or a consequence, or test what an
  argument really needs. The folders of the further Navier–Stokes theorems (`NavierStokes/Robustness/`,
  `NavierStokes/Precision/`, `NavierStokes/AnalyticForce/` and the others) are examples.

## The quality passes

Every contribution goes through the passes below, whether you wrote it by hand or with an agent. A pull request lists
each pass with what was checked and its result. Contributions made with an agent must run every pass, and a person must
read the statements and the text before the pull request is opened.

1. **Statement.** The Lean statement says what the source says. Cite the theorem with its page and equation numbers and
   list every difference between the paper's statement and ours, as the comparison sections of the READMEs do. A
   headline result also gets an independent statement file in [`ComparatorChallenges/`](ComparatorChallenges/).
2. **Soundness.** The library builds with `lake build <Library>`, which checks every proof in Lean's kernel. No `sorry`,
   `admit` or `native_decide`, and no new axioms: `#print axioms` on the main theorems shows only `propext`,
   `Classical.choice` and `Quot.sound`. Numerical certificates are checked by the kernel in the default build. The one
   exception is `Constants/Tests.lean`, whose `sorryBound` and `toyF_le_compiled` are there on purpose, to check, inside
   `#guard_msgs`, that the web of constants refuses a theorem that rests on `sorryAx` or on a compiled certificate.
3. **Generality and reuse.** Use Mathlib, [PDEAtlas](https://github.com/lean-dojo/PDEAtlas),
   [SymLean](https://github.com/lean-dojo/SymLean) and [FloatLib](https://github.com/lean-dojo/FloatLib) before writing
   new general mathematics. No second copy of an existing definition or theorem. The one exception is level 8
   (`NavierStokes/Nonuniqueness/`), whose modules keep the copies that their module texts name, so that the released
   proof stays as published. State a result in the generality that its proof gives, and keep special cases as short
   corollaries.
4. **Documentation.** Every module has a docstring, and every public declaration says exactly what it proves and under
   which hypotheses. A new folder has a README in the form of the others, for example
   [the De Gregorio README](DeGregorio/README.md): what we prove, the comparison with the original result, the idea of
   the proof, how the proof is organized, how to build it and where to read more.
5. **Mathematics in words.** A proof in words ties each step to the Lean declarations that prove it, and it is checked
   against the paper. Formulas are LaTeX that GitHub renders: inline `$...$`, display `$$...$$` on lines of their own,
   no `\operatorname` (use `\mathrm`), `\phantom`, `\colorbox` or `\unicode`, and none of `\,` `\{` `\}` `\|` inside
   `$...$` (use `\thinspace`, `\lbrace`, `\rbrace`, `\Vert`).
6. **Independent review.** Someone other than the author reads the statements, the differences from the paper and the
   text. For work made with an agent, also have a second, independent model look for errors. Say in the pull request
   what was reviewed and what was not.
7. **Credits and licence.** Cite every source. Include code written by others only with their permission, keep their
   licence and credit them in [`NOTICE`](NOTICE).

## Pull requests

Keep a pull request to one result or one fix, with a description that a mathematician can read: what is proved, from
which source, and the outcome of each pass. If an AI agent helped, say so and say how.

BlowupZoo is released under the Apache License 2.0 ([`LICENSE`](LICENSE)), apart from the parts that are included with
the permission of their authors ([`NOTICE`](NOTICE)). Contributions are accepted under the Apache License 2.0.
