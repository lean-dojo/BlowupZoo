# What the port changed

The Lean package of Alpöge and Buckmaster (folder `lean/` of
[github.com/tristanbuckmaster/navier-stokes](https://github.com/tristanbuckmaster/navier-stokes), commit ad53419) was
written for Lean v4.33.1. This file lists what was changed to bring it to Lean v4.36.0 and into this repository. The
[README](README.md) says what the library proves.

## 1. The port to Lean v4.36.0

| Change | Why |
| --- | --- |
| Module names | `Breakdown.<Folder>.<File>` became `NavierStokes.Unforced.<Folder>.<File>`. The declarations keep their names, in the namespace `Breakdown`. |
| Module system | Each file begins with `module`, imports with `public import`, and puts its declarations in `@[expose] public section`. A file that is not a module sees the bodies of definitions that Mathlib v4.36.0 does not expose, and unification runs out of time in many proofs. |
| Renamed or changed Mathlib names, by rule | Deprecated names, with the replacement that Lean prints or names; aliases that Mathlib deleted; `push_neg`; projections of `MemLp`, which is no longer a conjunction; the binder name `given`, which is a reserved word now; `eLpNorm_add_le` and `eLpNorm_sub_le`, which lost two hypotheses; `MeasurableSet` where `NullMeasurableSet` is asked. |
| Proofs repaired by hand | Changed lemma statements and instance paths of Mathlib, slower or faster automation. No statement of the statement files changed. |
| `private` removed | A module cannot reach a private declaration of another module, and an exposed definition cannot use one: `hbase` (FracCell/StrainFaceHeightNormal), `strip_turn` (FracCell/StrainFaceHeightTurn), `six_bound_of_compact` (FracCell/ModeRectIntegrable), `norm_mk_le` (Spectral/ComplexifyMap), `norm_le_of_pointwise` and four lemmas `kernelV_*` (Torus/Lattice), `circInt` (Cert/FreeEnergyLocal). `norm_mk_le` went later with its module, and `six_bound_of_compact` is declared in FracCell/ModeHeightAxis now. |

The port added no `set_option maxHeartbeats`: those that the files have are the authors'.

### Statements that changed

In Mathlib v4.36.0, `eLpNorm f p μ` is infinite when `f` is not almost everywhere strongly measurable. A helper
lemma that states an identity or a bound between `eLpNorm` and an integral for an arbitrary function is false there.
Each of these lemmas got one hypothesis of measurability, which its callers supply. All are private or in a
namespace `Internal`. None is a theorem of a statement file or of `Solution.lean`.

| File | Lemma | New hypothesis |
| --- | --- | --- |
| FracCell/RowTurnPair | `Breakdown.FracInternal.RowTurnPair.eLpNorm_two_sq` | `AEStronglyMeasurable f volume` |
| CellReduction/SliceSupNormSmooth | `Breakdown.CertReduction.Internal.SliceSupNormSmooth.annulus_bound` | `AEStronglyMeasurable a volume` |
| CellReduction/PeriodGlue | `Breakdown.CertReduction.Internal.lintegral_ofReal_sq_eq` | `AEStronglyMeasurable φ μ` |
| FracCert/DriftEnergyLocal | `eLpNorm_two_sq_space`, `eLpNorm_tendsto_of_sq_space` (private) | of `f`; of every `F n` |
| Uniqueness/RegAprioriAuxCont | `hsNormSq_eq_eLpNorm_sq` (private) | of `f` |
| Uniqueness/RegBounds | `lintegral_sq_eq` (private) | of `g` |
| Uniqueness/RegCurveAuxPointwise | `Internal.eLpNorm_two_le_of_pointwise`, `Internal.eLpNorm_component_le`, `Internal.eLpNorm_weighted_le` | of `g` or `f` |
| Uniqueness/RegLocalAuxLimit | `eLpNorm_hsMeasure`, `hsNormSq_eq_eLpNorm`, `eLpNorm_le_sqrt` (private) | of `f` |
| CertTorus/DilateSymbol | `Breakdown.FarField.Internal.SymbolDilation.homNormSq_eq_eLpNorm_sq` | `AEStronglyMeasurable f volume` |
| Cert/TimeModulusSliceBound | `Breakdown.Cert.Internal.TimeModulus.SliceBound.lintegral_enorm_sq_eq` | `AEStronglyMeasurable f μ` |
| Cert/CoercivePerturbationFactsProof | `Breakdown.Coercive.Internal.PerturbationFacts.lintegral_sq_eq_eLpNorm` | `AEStronglyMeasurable f μ` |
| Cert/JointRepresentative | `JointRepresentativeInternal.sq_eLpNorm_two` | of the function |
| Cert/HeldLimitProducts | two lemmas | of the function |
| Frac/RegPowerBilinPhys | `eLpNorm_two_eq_hs` (private) | `AEStronglyMeasurable g volume` |
| Uniqueness/RegPersistAuxMeas | `eLpNorm_two_eq` (private) | `AEStronglyMeasurable g volume` |
| Uniqueness/RegLocalAuxCurvePart5 | `eLpNorm_two_eq` (private) | `AEStronglyMeasurable f volume` |
| Uniqueness/RegIdentifyAuxVecIntegral | `eLpNorm_two_eq_hs` (private) | `AEStronglyMeasurable g volume` |
| Uniqueness/RegIdentifyAuxCont | `Internal.RegIdentifyCont.eLpNorm_gradWeight_le` | `AEStronglyMeasurable d volume` |
| FracCell/ReductionLossSupNorm | `annulus_le` (private) | of `fun y => \|a y\| * ‖f y‖` |
| Cert/CoerciveSmoothApproxLimitsWhole | `Breakdown.Coercive.Internal.SmoothApprox.eLpNorm_two_sq_eq_lintegral`, `eLpNorm_tendsto_of_sq` | of `f`; of every `F n` |

The table has the files and the names as the port left them. Some of these lemmas are not declared in the file named
any more (`lintegral_ofReal_sq_eq`, `sq_eLpNorm_two`, both lemmas `eLpNorm_two_eq_hs` and both lemmas
`eLpNorm_two_eq`): the cleanup of section 2 merged them with a copy in another module or moved them to PDEAtlas.

Text that changed without a change of meaning:

- `(S.piece i j).coeff μ` and `Q.coeff d` in place of `MvPolynomial.coeff`: the coefficient is a field of the
  structure in Mathlib v4.36.0 (FracCell/StatementDefs, FracCell/GivenProfileFarModeSplit, and the statement file
  `FractionalCellSystemChallenge.lean`).
- `(-innerSL ℝ (E := Space) : …)` in place of `(-innerSL ℝ : …)` in the statements of lemmas of
  Uniqueness/RegPhysAuxDeriv, FracCert/WeakFieldSmooth and FracCert/ProfileSymbolSix: the old text does not elaborate
  in time. The type is the same; one instance argument is another term that is equal by definition.
- `attribute [local instance] Set.involutiveNeg` in Cert/CoerciveSmoothPieceEpsCompressionProduct and
  Cert/ExtendedCoercivePieceEpsStretch: Mathlib made that instance scoped, and the local attribute keeps the term that
  the statement files have.
- The binder `given` is written `«given»` (CertCell/ShapeDefs, CertCell/StatementDefs and the statement file
  `CellLayerChallenge.lean`).

## 2. The cleanup

The roots are the theorems of `Solution.lean`, every constant of the statement files, `Outline.lean`, `Clay.lean`,
and the names that the authors' README and NOTICE cite.

- **Unused declarations.** A declaration that no root reaches in the proof terms that the kernel checked, and whose
  name occurs nowhere else in the sources, is deleted. A module that lost every declaration, or that only imported,
  is deleted too, and its importers got its public imports, so they see what they saw.
- **Duplicate theorems.** Two theorems with the same statement as a kernel term, up to bound names and binder kinds,
  are one theorem now. The copy that every user can import stays, and some kept copies lost the word `private`.
  Where no copy was visible to all users, one copy is written into the lowest module that all users import: at the
  end of an existing module, in a module of `Space/` (lemmas on $\mathbb{R}^3$ and the operators of `Defs.lean`), or in a
  module `…Lemmas` beside a module of definitions that a statement file fixes. The uses of a copy that went are
  rewritten to the binders of the copy that stays. A duplicate that cannot be deleted, because its uses pass the
  arguments in another way than the copy that it can see (a binder is implicit in one and explicit in the other, or
  an argument is given by a name), keeps its name and its statement, and its proof applies that copy in one or two
  lines.
- **Duplicate definitions.** Definitions with one value are merged in the same way, with the theorems that became
  duplicates with them. The complex polynomial `Internal.triPoly` of `CertCell/RowLowPartBasis.lean` is
  `Internal.triPolyC` now, with the lemma `triPolyC_eq_ofReal` that it is the real `PDE.Analysis.triPoly`.
- **One name, one declaration.** Inside the proofs of the main theorems, a name that several private declarations of
  different modules had is the name of one declaration now. Where the statements were the same, one copy is used.
  Otherwise the private lemma got a name that says what differs, for example `memLp_two_of_hsNormSq` and
  `continuousOn_nonlinSymbol_one`, or a prime where it has the statement of a public lemma that its module cannot
  import.
- **General theorems that PDEAtlas has.** The spectral dichotomy for a compact perturbation of a bounded operator on
  a real Hilbert space (`Breakdown.dichotomyHolds`) was proved in `Spectral/`, with a complexification of its own,
  and Brouwer's fixed point theorem in `Cert/FixedPoint*.lean` (for a box, by a combinatorial lemma) and in
  `Held/ConvexCompactFixedPoint.lean` (for a compact convex set). PDEAtlas has both in more generality.
  `Spectral/RealDichotomy.lean` now proves the dichotomy from `PDE.Analysis.Spectral`, and
  `Held/ConvexCompactFixedPoint.lean` takes Brouwer's theorem from `PDE.FixedPoint`; `Breakdown.exists_fixedPoint_box`
  is its case of a box. The three statements are unchanged.
- **Lemmas that Mathlib, PDEAtlas or `Core` state.** Such a lemma is deleted and its uses name the general theorem,
  or it keeps its statement and is proved from the general theorem in one line. The integral inequality of Gronwall
  that `Uniqueness/RegApriori.lean` needs is now PDEAtlas's `PDE.Analysis.exists_bound_of_le_add_lintegral_rpow`.
  One statement changed in this step: `lintegral_sq_eq` (private, in `Uniqueness/RegBounds.lean`) no longer asks for
  an inner product. A module that cites PDEAtlas or `Core` has a plain `import` for it, which is for its proofs
  only, so no module above it sees the import.
- **General lemmas.** A theorem is general when its statement, as the term that Lean checks, names no constant of the
  library. The general statements were searched in Mathlib, PDEAtlas, SymLean, FloatLib and `Core`. Those that a
  lemma of Mathlib, PDEAtlas or `Core` proves are deleted, and their uses name that lemma. The abbreviation
  `TimeCircle` is Mathlib's `UnitAddCircle`. Most of the others moved to PDEAtlas, with the definitions `triPoly`,
  `IsPolyFun`, `weightPolyDeriv`, `clampUnit`, `unitStep`, `belowCount`, `Coef`, `angularWave` and
  `geomSumOneSub`, which name nothing of the construction. They are in modules of `PDE/Analysis/` there, in the
  namespace `PDE.Analysis`, and the modules of this library that use them open that namespace and import the
  modules of the lemmas that they use.
- **What the move to PDEAtlas changed.** PDEAtlas builds the lemmas with its own options: Mathlib's linters with
  warnings as errors and lines of 100 columns. Many lemmas got names there that say what they state (`bound_one` is
  `mul_le_abs_of_le_one`, `iter_r` is `setIntegral_prod_eq_integral_integral`), some lost hypotheses that no proof
  needs or ask for less in their instance arguments, and lemmas that another lemma states, or states more
  generally, went. The call sites here follow. The NOTICE of PDEAtlas lists the modules and names the authors.
- **Four proofs rewritten.** Each closed a goal by `rfl` between two applications of one function whose arguments
  differ in a part that a reduction removes. The proofs now rewrite the arguments, or unfold the function, before the
  two sides are compared. The four theorems are `Breakdown.CellCert.GivenFields.polarVecQ_smul` and `azimVecQ_smul`,
  `Breakdown.CertCell.Assembly.Internal.RowIdentity.resolved_model_pairing` and
  `Breakdown.CertCell.CreditEval.Internal.OwnerEvalLinks.sideVelocity_pressure_free`. No statement changed.
- **Linter warnings.** We also removed the linter warnings of Lean v4.36.0 (unused variables, unused simp arguments
  and tactics that do nothing) in 291 files; no statement changed.

No step of the cleanup changed the type of a declaration of a statement file or of `Solution.lean`.

What stays, on purpose:

- Unreached declarations whose name is also the name of another declaration, structures, instances and declarations
  with attributes. A lemma that `simp` uses by `rfl` leaves no trace in a proof term, so a name that still occurs in
  the sources is kept.
- Classes of duplicate theorems and definitions that cannot be merged. For some no copy can be written below all
  their users: the proof uses a declaration that only some members see, no module below the users sees what the
  statement needs, an import would show a module declarations that it did not see before, or no name is free. In
  others a member is a name that a statement file fixes, or the class is one generated declaration, which is no
  duplicate in the source.
- Theorems whose statement names no constant of the library, or only the abbreviation `Space` of `Defs.lean` or one
  like it. Some are proved from the construction or from a lemma that stays in the library, and a statement file
  fixes the names of some. A lemma on $\mathbb{R}^3$ that is stated with `Space` can move only when it is stated for
  `EuclideanSpace ℝ (Fin 3)`.
- The two large modules `CertCell/StatementDefs.lean` and `FracCell/StatementDefs.lean`. With the modules that they
  import, they hold the definitions of the statement files `CellLayerChallenge.lean` and
  `FractionalCellSystemChallenge.lean`, each module in the order of those files, and `CellLayerTheorems.lean` imports
  the first by its name.

## 3. What was added

- `Outline.lean`, `Clay.lean`, `Relations.lean`: the chain of the hypotheses in one place, the Clay form of the
  conclusions with zero force, and four statements proved again from the chain.
- `Constants.lean`: the numbers of a cell system in the web of constants. It proves the bounds that the paper states
  on p. 70 for every cell system; like every theorem here, they say nothing until a cell system is known.
- A module docstring for every module, and docstrings for the declarations of `Defs.lean` and `Solution.lean` and for
  the fields of the three hypotheses.
- `ComparatorChallenges/NavierStokesUnforced/FractionalCellSystemTheorems.lean`: see the README of that folder.
