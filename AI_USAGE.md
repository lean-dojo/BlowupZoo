# How we used AI

I'd like to be open about how this repository was made, and to credit the models that did a lot of the work.

**Open models.** We used SAIR's [Open Math Harness](https://openmathmodel.org)
([source](https://github.com/openmathmodel/open-math-harness)) with open models, in particular Kimi, Inkling and
DeepSeek, to find and prove some of the equations of the ladder, and to informalize proofs: the proofs in words that
sit next to the Lean proofs on [the website](https://lean-dojo.github.io/BlowupZoo/). I find it really encouraging
that open models can do this kind of work, and I'd like to thank SAIR and the teams behind these models.

**Heavy formalization.** For the large formalizations, above all the proof of level 8 along the original arguments of
Hou, Wang and Yang (about 13,000 modules), we used Claude Code, Codex and ChatGPT.

**Contributed libraries.** The whole-plane Boussinesq library ([`BoussinesqWholePlane/`](BoussinesqWholePlane/README.md))
was contributed by aravindkarthigeyan. Its Lean proof and its proof companion were written by OpenAI Codex under the
contributor's direction, as was the port to Lean v4.37.0. Claude then wrote the docstrings and the README, edited the code for
style, replaced proofs and definitions that repeated Mathlib, PDEAtlas or another module by calls to them, removed
a duplicate lemma, generated the second statement file from the library's definitions, and prepared a second-model review. The README says what was reviewed and by whom.
The half-plane library ([`BoussinesqHalfPlane/`](BoussinesqHalfPlane/README.md)) has the same contributor. Codex wrote its Lean proof under the
contributor's direction; Claude ported it, removed what repeated the whole-plane library, and wrote the docstrings, the README and the statement file.
The comparison by hand that the next paragraph describes has not been recorded for these two libraries.

**What this means for the results.** Lean's kernel checks every proof here, whoever or whatever wrote it, and `#print axioms` on the main theorems shows only `propext`,
`Classical.choice` and `Quot.sound`. Where a model could still mislead is the statement itself, a correct proof of the wrong theorem. So we compared the
statements with the papers ourselves, and Comparator checks the statements, the definitions and the axioms against
the statement files of [`ComparatorChallenges/`](ComparatorChallenges/); Lean's kernel checks the proofs in the build.
