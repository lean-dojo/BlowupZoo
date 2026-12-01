/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.FiniteRank
public import NavierStokes.Nonuniqueness.Exact.FiniteRank.FunctionForm
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.WeakEquation
public import Upstream.PDEAtlas.Analysis.Calculus.FDeriv.SumSmul

/-!
# The November fields as elements of `H¹(ℝ³)³`, and the finite-rank maps on `H¹`

## Motivation

Propositions 1 and 2 of arXiv:2509.25116v3 are proved for fields in `H¹(ℝ³)³`: the data of
Section 4.3 ask for the fields `φ_j^U` as elements of `H¹`, divergence free and in the even
class, with the equation (4.13); Proposition 2 asks for `v̄` and the fields `φ_j^v`. The
November fields are functions. Are they elements of `H¹(ℝ³)³`, with the right weak
derivatives?

## The idea

Each of them is a decaying field in the sense of level 8: continuous, in `L²`, smooth away from
the origin, with a derivative bounded by `C (1 + |x|)⁻³`. Such a field is Lipschitz on `ℝ³`, so
its classical partial derivatives are its weak derivatives on the whole space, and they are in
`L²`. If its divergence vanishes away from the origin, its weak divergence vanishes. So every
decaying field that is divergence free away from the origin is a solenoidal element of
`H¹(ℝ³)³`, and this applies to `v̄`, to the 18 fields `φ_j^U` and to the 25 fields `φ_j^v`.

For the even fields the weak form of `𝓛^U φ_j^U` is the classical one, by level 8's integration
by parts for its finite-rank layout: `φ_j^U` is minus a field of that layout. This is the
equation (4.13), `L φ̄_j = P Q ψ̄_j + r_j`, with `𝓛^U φ_j^U - ∇π_j` in the place of its right
side.

With the fields `q_j` as elements of `L²(ℝ³)³` the maps `G^U`, `G^v` of (4.26) and (4.46) are
operators on `H¹(ℝ³)³`. The representative of `G W` is the function `G` of the representative
of `W`, so the statements (4.79) and (4.81) about functions are the bounds that Propositions 1
and 2 ask of the operators.

## Main results

All of them are about one example, the November data.

* `November.divergence_vbar`, `November.divergence_phiOdd` (one example): `v̄` and the fields
  `φ_j^v` are divergence free away from the origin.
* `November.vbarH1`, `November.phiEvenH1`, `November.phiOddH1` with their representatives and
  divergences (one example): `v̄`, `φ_j^U`, `φ_j^v` in `H¹(ℝ³)³`.
* `November.phiEvenH1_mem_evenSectorH1` (one example): the fields `φ_j^U` are in the even
  axisymmetric class.
* `November.isOddAxisymmetric_vbar`, `isOddAxisymmetric_phiOdd`, `vbarH1_mem_oddSectorH1`,
  `phiOddH1_mem_oddSectorH1` (one example): `v̄` and the fields `φ_j^v` are in the odd
  axisymmetric class.
* `November.integral_inner_profileAdjoint_phiEvenH1` (one example): for every divergence-free
  test field `φ`, `⟨φ_j^U, (𝓛^U)* φ⟩ = ⟨𝓛^U φ_j^U - ∇π_j, φ⟩`. This is the field `inverseField_eq`
  of `Profile.BallProblems` with `f_j := 𝓛^U φ_j^U - ∇π_j`.
* `November.inner_massCLM_phiOddH1_vbarH1` (one example): `⟨φ_j^v, v̄⟩_{L²} = 0` for the elements
  of `H¹`, the orthogonality that Proposition 2 asks of the fields `φ̄_j`.
* `November.qEvenL2`, `qOddL2`, `GEvenH1`, `GOddH1` (one example): the fields `q_j` in
  `L²(ℝ³)³` and the maps `G^U`, `G^v` on `H¹(ℝ³)³`.
* `November.norm_massCLM_GEvenH1_le`, `norm_massCLM_GOddH1_le` (one example, conditional): the
  statement `EvenAmplificationLe` gives `‖G^U W‖_{L²} ≤ 4.29 ‖W‖_{L²}`, the hypothesis `h479` of
  `Profile.exists_profilePerturbation`; `OddAmplificationLe` gives `‖G^v W‖_{L²} ≤ 52.1 ‖W‖_{L²}`,
  the hypothesis `h481` of `Eigenpair.exists_eigenpairPerturbation`.
* `November.gradientRepresentative_phiEvenH1_ae`, `gradientRepresentative_phiOddH1_ae`,
  `fderiv_GEven`, `fderiv_GOdd` (one example): the weak gradients of the fields `φ_j` are their
  classical derivatives, and the derivative of `G f` away from the origin is the combination
  of the derivatives of the `φ_j`.
* `November.norm_gradientCLM_GEvenH1_le`, `norm_gradientCLM_GOddH1_le` (one example,
  conditional): `EvenGradAmplificationLe` gives `‖∇(G^U W)‖_{L²} ≤ 4.8 ‖W‖_{L²}` and
  `OddGradAmplificationLe` gives `‖∇(G^v W)‖_{L²} ≤ 45.6 ‖W‖_{L²}`, the second bounds of (4.21).
* `November.abs_inner_massCLM_add_GOddH1_le` (one example, conditional): `ThetaSBound` gives
  `|⟨W + G^v W, W⟩_{L²}| ≤ 33.6 ‖W‖²_{L²}`.

## Relations

The element of `H¹` of a decaying field is `DecayingFieldBounds.velocityH1`
(`Candidates/EigenpairRegularity.lean`). The decaying fields of the November data are
`November.decayingFieldBounds_vbar`, `decayingFieldBounds_phiEven` and
`decayingFieldBounds_phiOdd`. The odd class is
`Eigenpair.CandidateCoefficients.isOddAxisymmetric_cartesianVelocity`
(`Candidates/EigenpairRegularity.lean`) for the stored eigenfunction and the stored odd fields.
The weak equation is `FiniteRank.DecayingCoefficients.integral_inner_profileAdjoint` at
`November.profile`. The
orthogonality is `November.integral_inner_phiOdd` (`Candidates/Inverse.lean`) through
`Stationary.inner_massCLM_eq_integral` (staged in `Upstream/`). These are the fields `Φ` of
`Profile.BallProblems` and the fields `vbar`, `Φ` of `Eigenpair.exists_eigenpairPerturbation`. The
maps are PDEAtlas's `finiteRankCorrection`. The passage from a bound on functions to a bound on
`H¹(ℝ³)³` is general: `norm_massCLM_finiteRankCorrection_le`,
`norm_gradientCLM_finiteRankCorrection_le`, `abs_inner_massCLM_add_finiteRankCorrection_le`
(`Exact/FiniteRank/FunctionForm.lean`). The derivative of a combination is the staged
`PDE.Analysis.fderiv_fun_sum_smul`. The link from `f_j` to `Q ψ̄_j + r_j` is
`residualEven j = 𝓛^U φ_j^U - Q ψ̄_j`
(`Candidates/FiniteRank.lean`): `f_j = Q ψ̄_j + (residualEven j - ∇π_j)`.

## What stays open

The statements `EvenAmplificationLe` to `OddGradAmplificationLe` and `ThetaSBound` are hypotheses
here. `Candidates/CertifiedBounds.lean` records which of them have a certificate. The restrictions
of the fields to the balls are built in `Candidates/ProfilePerturbation.lean` (`profileFields`) and
`Candidates/EigenpairPerturbation.lean` (`eigenFields`), with `Profile.Fields.ballProblems`.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-- **"`div v̄ = 0`"**, Assumption 1, p. 6, at every point away from the origin. -/
theorem divergence_vbar {x : ℝ^3} (hx : x ≠ 0) : PDE.divergence vbar x = 0 := by
  have h := rawEigenfunction.divergence_cartesianVelocity hx
  have e : vbar = fun y ↦ rawNorm⁻¹ • rawEigenfunction.cartesianVelocity y := rfl
  rw [e, PDE.divergence_const_smul, h, mul_zero]

/-- The odd inverse fields `φ_j^v = -(Φ_j - ⟨Φ_j, v̄⟩ v̄)` are divergence free away from the
origin: the raw field `Φ_j` and `v̄` are. -/
theorem divergence_phiOdd (j : Fin 25) {x : ℝ^3} (hx : x ≠ 0) :
    PDE.divergence (phiOdd j) x = 0 := by
  have hΦ := (rawInverseOdd j).decayingFieldBounds (by rw [rawInverseOdd_scale]; norm_num)
  have hdΦ := (rawInverseOdd j).divergence_cartesianVelocity hx
  unfold phiOdd
  generalize (rawInverseOdd j).cartesianVelocity = Φ at hΦ hdΦ ⊢
  generalize ∫ y, ⟪Φ y, vbar y⟫ = c
  have e : (fun y ↦ -(Φ y - c • vbar y)) = fun y ↦ (-1 : ℝ) • Φ y + c • vbar y :=
    funext fun y ↦ by rw [neg_one_smul, neg_sub, sub_eq_neg_add]
  have h1 : DifferentiableAt ℝ (fun y ↦ (-1 : ℝ) • Φ y) x :=
    ((hΦ.contDiffAt hx).differentiableAt (by norm_num)).const_smul (-1 : ℝ)
  have h2 : DifferentiableAt ℝ (fun y ↦ c • vbar y) x :=
    ((decayingFieldBounds_vbar.contDiffAt hx).differentiableAt (by norm_num)).const_smul c
  rw [e, PDE.divergence_add_of_differentiableAt h1 h2, PDE.divergence_const_smul,
    PDE.divergence_const_smul, hdΦ, divergence_vbar hx, mul_zero, mul_zero, add_zero]

/-- **`v̄ ∈ H¹(ℝ³)³`**: the normalized eigenfunction as a solenoidal element of `H¹`, the form
in which Proposition 2 takes it. Assumption 1 (p. 6) prints `H²_loc` and the normalization. -/
def vbarH1 : H := decayingFieldBounds_vbar.velocityH1 divergence_vbar

/-- The representative of `vbarH1` is `v̄`. -/
theorem representative_vbarH1_ae : Stationary.representative vbarH1 =ᵐ[volume] vbar :=
  decayingFieldBounds_vbar.representative_velocityH1_ae divergence_vbar

/-- `vbarH1` has zero weak divergence. -/
theorem divergenceCLM_vbarH1 : Stationary.divergenceCLM vbarH1 = 0 :=
  decayingFieldBounds_vbar.divergenceCLM_velocityH1 divergence_vbar

/-- **`φ_j^U ∈ H¹(ℝ³)³`**: the even inverse fields as solenoidal elements of `H¹`, the fields
`φ̄_j` of (4.13) for the profile. -/
def phiEvenH1 (j : Fin 18) : H :=
  (decayingFieldBounds_phiEven j).velocityH1 (divergence_phiEven j)

/-- The representative of `phiEvenH1 j` is `φ_j^U`. -/
theorem representative_phiEvenH1_ae (j : Fin 18) :
    Stationary.representative (phiEvenH1 j) =ᵐ[volume] phiEven j :=
  (decayingFieldBounds_phiEven j).representative_velocityH1_ae (divergence_phiEven j)

/-- **"By construction, `φ̄_j` and thus `U₂` are divergence-free"** (p. 34), for the even
November fields. -/
theorem divergenceCLM_phiEvenH1 (j : Fin 18) : Stationary.divergenceCLM (phiEvenH1 j) = 0 :=
  (decayingFieldBounds_phiEven j).divergenceCLM_velocityH1 (divergence_phiEven j)

/-- **`φ_j^v ∈ H¹(ℝ³)³`**: the odd inverse fields as solenoidal elements of `H¹`, the fields
`φ̄_j` of (4.46) for the eigenpair. -/
def phiOddH1 (j : Fin 25) : H :=
  (decayingFieldBounds_phiOdd j).velocityH1 (divergence_phiOdd j)

/-- The representative of `phiOddH1 j` is `φ_j^v`. -/
theorem representative_phiOddH1_ae (j : Fin 25) :
    Stationary.representative (phiOddH1 j) =ᵐ[volume] phiOdd j :=
  (decayingFieldBounds_phiOdd j).representative_velocityH1_ae (divergence_phiOdd j)

/-- The odd November fields have zero weak divergence. -/
theorem divergenceCLM_phiOddH1 (j : Fin 25) : Stationary.divergenceCLM (phiOddH1 j) = 0 :=
  (decayingFieldBounds_phiOdd j).divergenceCLM_velocityH1 (divergence_phiOdd j)

/-- The even November fields are in the symmetry class of `U`: axisymmetric and even under the
equatorial reflection. -/
theorem phiEvenH1_mem_evenSectorH1 (j : Fin 18) : phiEvenH1 j ∈ evenSectorH1 := by
  have e : phiEven j = (-1 : ℝ) • (rawInverseEven j).cartesianVelocity :=
    funext fun y ↦ by rw [phiEven, Pi.smul_apply, neg_one_smul]
  have h : Nonuniqueness.IsEvenAxisymmetric (phiEven j) := by
    rw [e]
    exact (isEvenAxisymmetric_rawInverseEven j).smul (-1)
  exact mem_evenSectorH1_iff.mpr (h.congr_ae (representative_phiEvenH1_ae j).symm)

/-- **The weak form of `𝓛^U φ_j^U` for the even November fields**: for every smooth compactly
supported divergence-free `φ`,

`⟨φ_j^U, (𝓛^U)* φ⟩ = ⟨𝓛^U φ_j^U - ∇π_j, φ⟩`,

with `π_j` the stored pressure. This is the equation (4.13) of p. 31, `L φ̄_j = P Q ψ̄_j + r_j`,
tested with divergence-free fields, with `𝓛^U φ_j^U - ∇π_j` in the place of `Q ψ̄_j + r_j`: the
field `inverseField_eq` of `Profile.BallProblems` for `f_j := 𝓛^U φ_j^U - ∇π_j`. It is level 8's
integration by parts for the stored field `Φ_j`, with `φ_j^U = -Φ_j`. -/
theorem integral_inner_profileAdjoint_phiEvenH1 (j : Fin 18) {φ : ℝ^3 → ℝ^3}
    (hφ : IsSolenoidalTestField φ) :
    ∫ x, ⟪Stationary.representative (phiEvenH1 j) x, profileAdjoint Ubar φ x⟫ =
      ∫ x, ⟪stationaryVelocityLinearization Ubar (phiEven j) x - gradient (pressureEven j) x,
        φ x⟫ := by
  have hs := rawInverseEven_scale_pos j
  have h := (rawInverseEven j).integral_inner_profileAdjoint profile profile_scale_pos hs
    ((rawInverseEven j).representative_velocityH1_ae hs) hφ
  have hrep : ∀ᵐ x ∂volume, Stationary.representative (phiEvenH1 j) x =
      -Stationary.representative ((rawInverseEven j).velocityH1 hs) x := by
    filter_upwards [representative_phiEvenH1_ae j,
      (rawInverseEven j).representative_velocityH1_ae hs] with x h1 h2
    rw [h1, h2, phiEven]
  have hlin (x : ℝ^3) : stationaryVelocityLinearization Ubar (phiEven j) x =
      -stationaryVelocityLinearization Ubar (rawInverseEven j).cartesianVelocity x := by
    have e : phiEven j = (-1 : ℝ) • (rawInverseEven j).cartesianVelocity :=
      funext fun y ↦ by rw [phiEven, Pi.smul_apply, neg_one_smul]
    rw [e, stationaryVelocityLinearization_const_smul, neg_one_smul]
  unfold pressureEven
  calc ∫ x, ⟪Stationary.representative (phiEvenH1 j) x, profileAdjoint Ubar φ x⟫
      = ∫ x, -⟪Stationary.representative ((rawInverseEven j).velocityH1 hs) x,
          profileAdjoint Ubar φ x⟫ := by
        refine integral_congr_ae ?_
        filter_upwards [hrep] with x hx
        rw [hx, inner_neg_left]
    _ = _ := by
        rw [integral_neg, h, ← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        change -⟪_, φ x⟫ = ⟪_, φ x⟫
        rw [hlin x, ← inner_neg_left, neg_add, sub_eq_add_neg]

/-- **The fields `φ_j^v` are orthogonal to `v̄` in `L²`**, as elements of `H¹(ℝ³)³`: "we have to
modify `φ_n^v` by a projection to ensure orthogonality to `v̄`" (p. 64). This is the hypothesis
on the fields `φ̄_j` in Proposition 2. -/
theorem inner_massCLM_phiOddH1_vbarH1 (j : Fin 25) :
    ⟪Stationary.massCLM (phiOddH1 j), Stationary.massCLM vbarH1⟫ = 0 := by
  rw [Stationary.inner_massCLM_eq_integral (memLp_two_phiOdd j) memLp_vbar
    (representative_phiOddH1_ae j) representative_vbarH1_ae]
  exact integral_inner_phiOdd j

/-- `v̄` is in the symmetry class of `v` (Section 4.1, p. 28): axisymmetric and odd under the
equatorial reflection. -/
theorem isOddAxisymmetric_vbar : Nonuniqueness.IsOddAxisymmetric vbar := by
  have e : vbar = rawNorm⁻¹ • rawEigenfunction.cartesianVelocity := rfl
  rw [e]
  exact rawEigenfunction.isOddAxisymmetric_cartesianVelocity.smul _

/-- The odd inverse fields `φ_j^v` are in the symmetry class of `v`: the raw field and `v̄`
are. -/
theorem isOddAxisymmetric_phiOdd (j : Fin 25) : Nonuniqueness.IsOddAxisymmetric (phiOdd j) := by
  have e : phiOdd j = (-1 : ℝ) • (rawInverseOdd j).cartesianVelocity +
      (∫ y, ⟪(rawInverseOdd j).cartesianVelocity y, vbar y⟫) • vbar :=
    funext fun y ↦ by
      rw [phiOdd, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, neg_one_smul, neg_sub,
        sub_eq_neg_add]
  rw [e]
  exact ((rawInverseOdd j).isOddAxisymmetric_cartesianVelocity.smul (-1)).add
    (isOddAxisymmetric_vbar.smul _)

/-- `v̄`, as an element of `H¹(ℝ³)³`, is in the odd class. -/
theorem vbarH1_mem_oddSectorH1 : vbarH1 ∈ oddSectorH1 :=
  mem_oddSectorH1_iff.mpr (isOddAxisymmetric_vbar.congr_ae representative_vbarH1_ae.symm)

/-- The fields `φ_j^v`, as elements of `H¹(ℝ³)³`, are in the odd class. -/
theorem phiOddH1_mem_oddSectorH1 (j : Fin 25) : phiOddH1 j ∈ oddSectorH1 :=
  mem_oddSectorH1_iff.mpr ((isOddAxisymmetric_phiOdd j).congr_ae
    (representative_phiOddH1_ae j).symm)

/-! ### The finite-rank maps on `H¹(ℝ³)³` -/

/-- The fields `q_j^U = (λ̄_j^U)⁻¹ Q ψ̄_j^U 1_Ω` as elements of `L²(ℝ³)³`. -/
def qEvenL2 (j : Fin 18) : M := Selfsimilar.massField (qEven j) (memLp_two_qEven j)

/-- The fields `q_j^v = (λ̄_j^v)⁻¹ Q ψ̄_j^v 1_Ω` as elements of `L²(ℝ³)³`. -/
def qOddL2 (j : Fin 25) : M := Selfsimilar.massField (qOdd j) (memLp_two_qOdd j)

/-- **The map `G^U` of (4.26) on `H¹(ℝ³)³`** for the November data:
`G^U W = ∑_j ⟨q_j^U, W⟩ φ_j^U`. -/
def GEvenH1 : H →L[ℝ] H := finiteRankCorrection qEvenL2 phiEvenH1

/-- **The map `G^v` of (4.46) on `H¹(ℝ³)³`** for the November data:
`G^v W = ∑_j ⟨q_j^v, W⟩ φ_j^v`. -/
def GOddH1 : H →L[ℝ] H := finiteRankCorrection qOddL2 phiOddH1

/-- **(4.79) in the form that Proposition 1 uses**: the statement `EvenAmplificationLe` about
functions gives `‖G^U W‖_{L²} ≤ 4.29 ‖W‖_{L²}` for every `W ∈ H¹(ℝ³)³`, the hypothesis `h479` of
`Profile.exists_profilePerturbation` for data with these `q_j` and `φ_j`. -/
theorem norm_massCLM_GEvenH1_le (h : EvenAmplificationLe) (W : H) :
    ‖Stationary.massCLM (GEvenH1 W)‖ ≤ 429 / 100 * ‖Stationary.massCLM W‖ :=
  norm_massCLM_finiteRankCorrection_le memLp_two_qEven representative_phiEvenH1_ae
    (by norm_num) h W

/-- The weak gradient of `φ_j^U` in `H¹(ℝ³)³` is its classical derivative, almost everywhere and
for all entries at once. -/
theorem gradientRepresentative_phiEvenH1_ae (j : Fin 18) :
    ∀ᵐ x ∂(volume : Measure (ℝ^3)), ∀ k i,
      Stationary.gradientRepresentative (phiEvenH1 j) x k i =
        fderiv ℝ (phiEven j) x (EuclideanSpace.single i 1) k :=
  (decayingFieldBounds_phiEven j).gradientRepresentative_velocityH1_eq_fderiv_ae
    (divergence_phiEven j)

/-- The weak gradient of `φ_j^v` in `H¹(ℝ³)³` is its classical derivative, almost everywhere and
for all entries at once. -/
theorem gradientRepresentative_phiOddH1_ae (j : Fin 25) :
    ∀ᵐ x ∂(volume : Measure (ℝ^3)), ∀ k i,
      Stationary.gradientRepresentative (phiOddH1 j) x k i =
        fderiv ℝ (phiOdd j) x (EuclideanSpace.single i 1) k :=
  (decayingFieldBounds_phiOdd j).gradientRepresentative_velocityH1_eq_fderiv_ae
    (divergence_phiOdd j)

/-- The derivative of `G^U f` away from the origin is the combination of the derivatives of the
fields `φ_j^U`. -/
theorem fderiv_GEven (f : ℝ^3 → ℝ^3) {x : ℝ^3} (hx : x ≠ 0) :
    fderiv ℝ (GEven f) x = ∑ j, coordEven f j • fderiv ℝ (phiEven j) x :=
  PDE.Analysis.fderiv_fun_sum_smul Finset.univ (coordEven f) fun j _ ↦
    ((decayingFieldBounds_phiEven j).contDiffAt hx).differentiableAt (by norm_num)

/-- The derivative of `G^v f` away from the origin is the combination of the derivatives of the
fields `φ_j^v`. -/
theorem fderiv_GOdd (f : ℝ^3 → ℝ^3) {x : ℝ^3} (hx : x ≠ 0) :
    fderiv ℝ (GOdd f) x = ∑ j, coordOdd f j • fderiv ℝ (phiOdd j) x :=
  PDE.Analysis.fderiv_fun_sum_smul Finset.univ (coordOdd f) fun j _ ↦
    ((decayingFieldBounds_phiOdd j).contDiffAt hx).differentiableAt (by norm_num)

/-- **(4.80) in the form that the refined estimates use**: the statement `EvenGradAmplificationLe`
about functions gives `‖∇(G^U W)‖_{L²} ≤ 4.8 ‖W‖_{L²}` for every `W ∈ H¹(ℝ³)³`, the second bound of
(4.21). -/
theorem norm_gradientCLM_GEvenH1_le (h : EvenGradAmplificationLe) (W : H) :
    ‖Stationary.gradientCLM (GEvenH1 W)‖ ≤ 48 / 10 * ‖Stationary.massCLM W‖ := by
  refine norm_gradientCLM_finiteRankCorrection_le memLp_two_qEven
    gradientRepresentative_phiEvenH1_ae (by norm_num) (fun f hf ↦ ?_) W
  refine le_of_eq_of_le (integral_congr_ae ?_) (h f hf)
  filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_GEven f hx, sum_apply]
  rfl

/-- **(4.81) in the form that Proposition 2 uses**: the statement `OddAmplificationLe` about
functions gives `‖G^v W‖_{L²} ≤ 52.1 ‖W‖_{L²}` for every `W ∈ H¹(ℝ³)³`, the hypothesis `h481` of
`Eigenpair.exists_eigenpairPerturbation`. -/
theorem norm_massCLM_GOddH1_le (h : OddAmplificationLe) (W : H) :
    ‖Stationary.massCLM (GOddH1 W)‖ ≤ 521 / 10 * ‖Stationary.massCLM W‖ :=
  norm_massCLM_finiteRankCorrection_le memLp_two_qOdd representative_phiOddH1_ae
    (by norm_num) h W

/-- **(4.82) in the form that Proposition 2 uses**: the statement `OddGradAmplificationLe` about
functions gives `‖∇(G^v W)‖_{L²} ≤ 45.6 ‖W‖_{L²}` for every `W ∈ H¹(ℝ³)³`. -/
theorem norm_gradientCLM_GOddH1_le (h : OddGradAmplificationLe) (W : H) :
    ‖Stationary.gradientCLM (GOddH1 W)‖ ≤ 456 / 10 * ‖Stationary.massCLM W‖ := by
  refine norm_gradientCLM_finiteRankCorrection_le memLp_two_qOdd
    gradientRepresentative_phiOddH1_ae (by norm_num) (fun f hf ↦ ?_) W
  refine le_of_eq_of_le (integral_congr_ae ?_) (h f hf)
  filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_GOdd f hx, sum_apply]
  rfl

/-- **`Θ_s^v ≤ 33.6` in the form that Proposition 2 uses**: the statement `ThetaSBound` about
functions gives `|⟨W + G^v W, W⟩_{L²}| ≤ 33.6 ‖W‖²_{L²}` for every `W ∈ H¹(ℝ³)³`. -/
theorem abs_inner_massCLM_add_GOddH1_le (h : ThetaSBound) (W : H) :
    |⟪Stationary.massCLM (W + GOddH1 W), Stationary.massCLM W⟫| ≤
      336 / 10 * ‖Stationary.massCLM W‖ ^ 2 :=
  abs_inner_massCLM_add_finiteRankCorrection_le memLp_two_qOdd representative_phiOddH1_ae
    (fun _ hf ↦ h.abs_integral_inner_add_le hf) W

end NavierStokes.Nonuniqueness.Exact.November
