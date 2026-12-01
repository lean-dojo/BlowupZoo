# The statement files of level 9

Are the theorems Lean proves at level 9 the theorems that the authors stated? A statement file states its theorems with `sorry` in place of the proofs, as the format of [comparator](https://github.com/leanprover/comparator) requires, and comparator checks that a solution module proves exactly those statements, from the same definitions and with no axioms beyond `propext`, `Quot.sound` and `Classical.choice`.

This folder has the ten statement files of the Lean package of Alpöge and Buckmaster for *Finite-time blow-up for the Navier–Stokes equations* ([github.com/tristanbuckmaster/navier-stokes](https://github.com/tristanbuckmaster/navier-stokes), folder `lean/`, commit ad53419), with the six configurations of comparator that pair them with the solution module [`NavierStokes/Unforced/Solution.lean`](../../NavierStokes/Unforced/Solution.lean), and one file that was written here. They are included with the permission of the authors. The library that proves them is [`NavierStokes/Unforced/`](../../NavierStokes/Unforced/README.md).

The headline theorems of these files are implications: from a profile, a certificate or data of a stated form to the breakdown of smooth solutions, or to a profile or a weak profile. No file contains a certificate or data. The certificate of the paper is not released, so the blowup that the authors claim is not checked.

## What the files state

| Statement file | What it states | Configuration | Theorems compared |
|---|---|---|---|
| [`Challenge.lean`](Challenge.lean) | The equations, the two conclusions `BreakdownOnSpace` and `BreakdownOnTorus`, a profile and a weak profile; a profile gives both conclusions, a weak profile the first | [`comparator.json`](comparator.json) | `Breakdown.breakdown_on_space`, `Breakdown.breakdown_on_torus`, `Breakdown.breakdown_on_space_of_weak` |
| [`CertificateChallenge.lean`](CertificateChallenge.lean) | A certificate in its earlier form (`CertificateData`, `IsCertificate`); a certificate gives a weak profile | [`comparator-certificate.json`](comparator-certificate.json), through the last file of this chain | `Breakdown.certificate_orbit` |
| [`CoerciveChallenge.lean`](CoerciveChallenge.lean) | Sufficient conditions for the coercive estimate of a certificate in its earlier form, by weights attached to modes | the same | `Breakdown.ModeWeights.multiplier_density`, `mode_azimuthal_gain`, `stretch_mean_bound`, `multiplierInequality_of_density`, `Breakdown.PieceWeights.piece_multiplier_density`, `multiplierInequality_of_pieceDensity` |
| [`ExtendedCertificateChallenge.lean`](ExtendedCertificateChallenge.lean) | The second form of a certificate (`IsExtendedCertificate`); it gives a weak profile | the same | `Breakdown.extended_certificate_orbit` |
| [`ExtendedCoerciveChallenge.lean`](ExtendedCoerciveChallenge.lean) | Sufficient conditions for the coercive estimate of an extended certificate | the same | `Breakdown.CoerciveWeak.extendedCoerciveClause_of_pieceData` |
| [`CellLayerChallenge.lean`](CellLayerChallenge.lean) | The cell layer: data of seven kinds and the condition `CellSystemCondition`, in one file for reading, with the three theorems below | none | |
| [`CellLayerTheorems.lean`](CellLayerTheorems.lean) | The same three theorems, stated on the definitions of the library module `NavierStokes/Unforced/CertCell/StatementDefs.lean`: a cell system gives breakdown on $\mathbb{R}^3$, on the torus, and both | [`comparator-cell-layer.json`](comparator-cell-layer.json) | `Breakdown.CellLayerSystem.breakdownOnSpace_of_cell_system_condition`, `breakdownOnTorus_of_cell_system_condition`, `breakdownOnSpaceAndTorus_of_cell_system_condition` |
| [`FractionalChallenge.lean`](FractionalChallenge.lean) | The equations with the dissipation $\nu(-\Delta)^\alpha$, $1\lt\alpha\lt 5/4$: a rotating profile gives breakdown on $\mathbb{R}^3$ and on the torus | [`comparator-fractional.json`](comparator-fractional.json) | `Breakdown.fractional_breakdown_on_space`, `Breakdown.fractional_breakdown_on_torus` |
| [`FractionalCertificateChallenge.lean`](FractionalCertificateChallenge.lean) | A certificate for the fractional equations gives a rotating profile | [`comparator-fractional-certificate.json`](comparator-fractional-certificate.json) | `Breakdown.SteadyCert.fracCertificate_profile` |
| [`FractionalCellSystemChallenge.lean`](FractionalCellSystemChallenge.lean) | A cell system for the fractional equations gives breakdown for $\alpha=501/500$, in one file for reading, with the theorem below | none | |
| [`FractionalCellSystemTheorems.lean`](FractionalCellSystemTheorems.lean) | Written here, not a file of the package: the same theorem, stated on the definitions of the library module `NavierStokes/Unforced/FracCell/StatementDefs.lean` | [`comparator-fractional-cell-system.json`](comparator-fractional-cell-system.json) | `Breakdown.CellCert.CellSystem.fractional_breakdown_of_cell_system` |

[`NavierStokes/Unforced/NOTICE`](../../NavierStokes/Unforced/NOTICE) is the notice of the package. It describes every file of the package in words, under the file names of the package, which are the names above.

## The theorems and the paper

The six configurations name 19 theorems, and the statement files state more. Since the certificate of the paper is not released, none of the 19 checks the blowup. Set against the paper, they are of five kinds. Conditional means an implication from a hypothesis that Lean has not checked, and an additional formal result has no printed counterpart.

| Kind | Theorems |
|---|---|
| Conditional on a stated hypothesis, and weaker than the paper | `breakdown_on_space`, `breakdown_on_torus`, the three cell-system theorems and `extended_certificate_orbit` |
| Conditional, and additional formal results | `breakdown_on_space_of_weak` and `certificate_orbit` |
| Conditional on stated hypotheses | `multiplierInequality_of_density`, `multiplierInequality_of_pieceDensity` and `extendedCoerciveClause_of_pieceData` |
| A variant of Proposition B.1 | `piece_multiplier_density` |
| Additional formal results with no printed counterpart | `multiplier_density`, `mode_azimuthal_gain`, `stretch_mean_bound` and the four fractional theorems |

**The breakdown theorems.** The theorems of `comparator.json` and `comparator-cell-layer.json` conclude `BreakdownOnSpace`, `BreakdownOnTorus` or both. The first says that for every viscosity some smooth, compactly supported, divergence-free datum has no global smooth solution of bounded energy. The second says the same for a smooth, periodic, divergence-free datum and solutions with periodic velocity. Theorem 1.1 of the paper gives more from a profile: a smooth solution, its blowup time, and the rates and the convergence to the profile of (1.6) and (1.7). After the theorem the paper states that the blowup on $\mathbb{R}^3$ is stable in finite codimension (p. 3). For data of the form of Appendix B that satisfy its conditions, Proposition B.14 and Theorem 7.1 also give a profile near an approximate one, with prescribed symmetries (pp. 35, 69 and 70). These configurations verify none of these conclusions. On the side of the hypotheses, the profile of `Challenge.lean` asks for bounds of $\nabla^2W$ and $\nabla q$, which (1.3) does not ask; Remark 1.2 of the paper derives the first. By the paper, the conditions of Appendix B are the hypothesis of the formal statement (pp. 49 and 50). Lean does not check that `CellSystemCondition` states them.

**The certificate theorems.** The README of the package, `lean/README.md`, names two of the nine theorems of `comparator-certificate.json`, both under its heading for Theorem 7.1 and Corollary 7.2. `extended_certificate_orbit` is its counterpart of Theorem 7.1, and it says less. By that README its certificate asks at least as much as the certificate of the paper. The authors compared the two definitions by reading them, and no theorem of Lean states the comparison. The conclusion of `extended_certificate_orbit` is a weak profile. By the same README, Theorem 7.1 gives a smooth profile, with the identity as its isometry, explicit bounds on its distance to the approximate profile, and the symmetries that the certificate prescribes. The Lean statement records none of these. The library proves that if a weak profile exists, a profile exists (`Breakdown.FarField.periodicLerayProfileExists_of_weak`), without saying that the two are the same, and no configuration names that theorem. `certificate_orbit` states the same as `extended_certificate_orbit` for what that README calls an earlier definition of a certificate. The comparison of definitions in that README is for the second form.

**The coercive estimate.** `extendedCoerciveClause_of_pieceData` gives the coercive estimate of an extended certificate from weights defined piece by piece. The statement file proves it from `pieceMultiplierDensityWeak`, whose statement `PieceMultiplierDensityWeakHolds` the README of the package names as Proposition B.1. The theorem keeps as a hypothesis the lower bound `RowRestClause`, which is a statement for every perturbation. The library proves the same statement and uses it on the way from a cell system to an extended certificate, where the conditions of the cell system give `RowRestClause`. For the six theorems of `CoerciveChallenge.lean` the README of the package names no statement of the paper. Four of them are general statements, for all weights, profiles and perturbations of their classes, and `piece_multiplier_density` among them is the inequality of `PieceMultiplierDensityWeakHolds` for a profile with two continuous derivatives. The other two, `multiplierInequality_of_density` and `multiplierInequality_of_pieceDensity`, derive the multiplier inequality of a certificate in its earlier form from `multiplier_density` or `piece_multiplier_density` and a lower bound of the density, which is again a statement for every perturbation. The three main theorems of the level (`NavierStokes.Unforced.breakdown_of_extendedCertificate`, `breakdown_of_cellSystem` and `clay_of_cellSystem`) use neither `certificate_orbit` nor any of the six.

**Fractional dissipation.** The README of the package says that the files whose names begin with `Fractional` concern equations with fractional dissipation and are not used by the paper, so the four theorems of the three fractional configurations are further results of the package. The paper states no theorem about these equations. One sentence of it, on p. 10, says that a simpler mechanism first gave a blowup for the dissipation $\nu(-\Delta)^{501/500}$. The main theorems of the level use lemmas of the fractional folders, but not these four theorems.

## How the files differ from the authors' files

The package has its statement files at the top of its folder, with module names such as `Challenge`. Here they are modules `ComparatorChallenges.NavierStokesUnforced.<Name>`, and the library modules are `NavierStokes.Unforced.<Folder>.<File>` in place of `Breakdown.<Folder>.<File>`. The files differ from the files of commit ad53419 in these lines only. The line numbers are those of the authors' files; here the lines stand four lines lower in the nine files of the first row.

| File | Line | Change |
|---|---:|---|
| The nine files with definitions: all files of the package but `CellLayerTheorems.lean` | 1 | The line `import X` is replaced by five lines: `module`, an empty line, `public import X'`, an empty line, and `@[expose] public section`. `X'` is `Mathlib`, or the name that the imported statement file has here. This makes the file a file of Lean's module system, for the reasons of the next section. |
| `CellLayerTheorems.lean` | 1 | `import NavierStokes.Unforced.CertCell.StatementDefs` in place of `import Breakdown.CertCell.StatementDefs` |
| `CellLayerChallenge.lean` | 2921, 2927 | The binder `(given : FieldKey → KeyAmp)` is written `(«given» : FieldKey → KeyAmp)`: `given` is a reserved word in the signatures of definitions in Lean v4.36.0. The name of the binder and the term are the same. |
| `FractionalCellSystemChallenge.lean` | 2572 | `(S.piece i j).coeff μ` in place of `MvPolynomial.coeff μ (S.piece i j)`: in Mathlib v4.36.0 the coefficient of a polynomial in several variables is a field of its structure. It is the same coefficient. |
| `comparator-fractional-cell-system.json` | | The statement module is `FractionalCellSystemTheorems` in place of `FractionalCellSystemChallenge`. |

From its second line on, each of the nine files is the authors' file but for the three lines of the table. To check it for one file, with `<package>` the folder `lean/` of the authors' repository at that commit:

```sh
diff <(tail -n +2 <package>/Challenge.lean) <(tail -n +6 ComparatorChallenges/NavierStokesUnforced/Challenge.lean)
```

The other five configurations are those of the package with the two module names changed.

## Why the statement files are modules

Lean v4.36.0 has a module system, and the library is written in it: without it the proofs see the bodies of definitions that Mathlib v4.36.0 does not expose, and unification runs out of time in many of them. Lean stores a definition that it elaborates in a module with other data than the same text elaborated in a file that is not a module, although type and value agree:

- **The reducibility hint.** The kernel keeps with each definition a number, its height, and unfolds the higher of two definitions first. Lean computes the height as one more than the largest height among the definitions that the body uses and that are visible where the definition is elaborated. A module does not see the bodies of the definitions that Mathlib does not expose, among them `MeasureTheory.integral`, `MeasureTheory.lintegral`, `fderiv`, `tsum` and the arithmetic of the real numbers; a file that is not a module sees them. So a definition that uses an integral can have one height in the library and another in a statement file with the authors' header. It has the same height where another visible definition of its body is higher.
- **The auxiliary lemmas of a definition.** Lean moves the proofs inside a definition, such as a bound on an index, into auxiliary lemmas. Which lemmas it makes, and under which names, depends on what is visible and on what was made before. With the authors' header this came out differently for 22 constants of one chain.

Comparator compares the constants of the two sides field by field, so with the authors' header it reports a mismatch between definitions that agree in type and value. With the module header the statement files are elaborated as the library is. Apart from the theorems that the statement files state with `sorry` or prove in their own way, the constants that a chain shares with the solution module are then equal in every field, in all chains but two. These two are the chains whose configuration does not use them:

- **`FractionalCellSystemChallenge.lean`.** Auxiliary lemmas differ, in six definitions (`pairVec`, `splitStrain`, `splitVelocity`, `CellScalars.lowStrainCoef`, `layoutIndex`, `CellLayout.relationRow`) and one equation lemma (`orthoFamily.eq_def`). Each of them is a proof that names a lemma private to its module, and the name of a private lemma contains the name of its module, so they cannot be equal in two modules, whatever the header. This is why [`FractionalCellSystemTheorems.lean`](FractionalCellSystemTheorems.lean) states the theorem on the definitions of the library, as the authors' `CellLayerTheorems.lean` does for the cell layer.
- **`CellLayerChallenge.lean`.** Lean keeps one auxiliary lemma for a small proof that several definitions need, under the name of the first definition that needed it. The statement file and the library declare the definitions in another order, so many definitions name such a lemma under two names. The package compares the cell layer through `CellLayerTheorems.lean` for this reason.

In the chains of `ExtendedCoerciveChallenge.lean` and `CellLayerChallenge.lean`, four lemmas of the statement files have no declaration of the same name in the library (`Breakdown.CoerciveWeak.isAdmissibleWeak_of_isAdmissible`, `pieceBlockWith_secondDerivField`, `pieceEpsBlockWith_secondDerivField`, `vortGradSupWith_secondDerivField`). The statement files give their proofs, with no `sorry` in them. These proofs use `vortGradMap_secondDerivField`, which the statement file leaves open, so the statement files alone do not prove the four lemmas, as the notice of the package says. `Solution.lean` proves that theorem. The other constants of the statement files that the library does not have are equation lemmas and auxiliary lemmas that Lean generates.

## Running a challenge

From the repository root, as for the other challenges ([the instructions](../README.md#running-a-challenge)):

```sh
lake comparator --config ComparatorChallenges/NavierStokesUnforced/comparator.json
```

A pass means that `NavierStokes/Unforced/Solution.lean` proves the theorems that the configuration names, as the statement file states them, that the definitions which these statements reach are the same constants on both sides, and that the proofs use no axioms beyond `propext`, `Quot.sound` and `Classical.choice`. A pass says nothing about the certificate. For the two configurations whose statement file imports the definitions of the library (`comparator-cell-layer.json`, `comparator-fractional-cell-system.json`), a pass compares the statements of the theorems, not the definitions: the definitions are the library's.

A run compares the statements, checks the axioms, and replays in Lean's kernel every declaration that the named theorems depend on. `lake comparator` accepts each of the six configurations.

To build this part of the library:

`lake build NavierStokesUnforcedChallenges`

## Further reading

- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-9.pdf)
- [Level 9 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-9.html)
- [Level 9: the library that proves these statements](../../NavierStokes/Unforced/README.md)
- [All the comparator challenges](../README.md)
