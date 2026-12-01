/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.AuxSolve.SolveTables
public import NavierStokes.Nonuniqueness.Exact.Candidates.AuxiliaryBound
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGram
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.CombinationDistance
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.YoungCorrection
public import Upstream.PDEAtlas.FDeriv.LaplacianSMul
public import Upstream.PDEAtlas.Fluid.NavierStokes.Stationary.LinearizationAdjoint

/-!
# The residual of the solve of the trial of (4.87), reduced to numbers of four kinds

## Motivation

The bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 39 and 43) needs
`‖Z - η w̄‖² ≤ 4.6·10⁻³` for the residual `Z` of Step 7 of the authors' computation and the
stored trial `w̄` (`OddMatrix.AuxiliaryEnclosures.solveResidual`). The field `Z - η w̄` contains
the eigenfunction `v̄`, which is the stored field divided by its norm, the projection
coefficient `γ = ⟨w̄, v̄⟩`, and the 25 fields `q_j`, which live on a ball. Which integrals of
fields known through tables bound it?

## The idea

Write `v` for the stored eigenfunction, `ρ = ‖v‖⁻¹`, so `v̄ = ρ v`. The field `h₀` of (4.49) is
`L_Ū^* v̄ - v̄`, the adjoint expression of the linearized operator, and it is linear in `v̄`. So,
away from the origin,

`Z - η w̄ = (T⁰ - ∑_j c⁰_j q_j) + ((ρ - 1) A⁰ - γ ρ Δv)`,

with `A⁰ = L_Ū^* v - (λ_w + 1/2) v`, the Stokes residual `B = Δw̄ - ∇p - η w̄` of the trial and
`T⁰ = A⁰ + B`. The three fields `A⁰`, `B`, `Δv` are known through tables
(`Exact/AuxSolve/SolveTables.lean`), and `ρ - 1` and `γ ρ` are small. Young's inequality with
a parameter `t` separates the first bracket from the second. The two terms of the second
bracket are separated by `‖a - b‖² ≤ 2 ‖a‖² + 2 ‖b‖²`. The square of the first bracket is
expanded into `‖T⁰‖²`, the pairing sum `∑_j c⁰_j ⟨T⁰, q_j⟩`, which enters with a minus sign, and
the form `c⁰ᵀ GQ c⁰` of the Gram matrix of the `q_j`. So the bound takes numbers of four kinds:

* the two numbers of the normalization, `|ρ - 1| ≤ r` and `|γ ρ| ≤ q`,
* three norms, `‖T⁰‖² ≤ n`, `‖A⁰‖² ≤ a` and `‖Δv‖² ≤ d`,
* a lower bound of the pairing sum, `P ≤ ∑_j c⁰_j ⟨T⁰, q_j⟩`, in which the 25 pairings enter,
* an upper bound of the form, `c⁰ᵀ GQ c⁰ ≤ g`.

## Main results

All for one example, the November data; `c⁰` and `η` are arbitrary.

* `auxiliaryAdjointPart`, `auxiliaryStokesPart`, `auxiliaryTablePart`: the fields `A⁰`, `B`,
  `T⁰`; `auxiliaryTablePartTrig`: the tables of `T⁰`.
* `isTableField_auxiliaryAdjointPart`, `isTableField_auxiliaryStokesPart`,
  `isTableField_auxiliaryTablePart`, `isTableField_laplacian_rawEigenfunction`: `A⁰`, `B`, `T⁰`
  and `Δv` are known through tables of the degrees `(2007, 1001)` at the scale `22`.
* `h0_eq_smul_sub`: `h₀ = ρ (L_Ū^* v - v)` at every point.
* `auxiliaryResidual_sub_smul_eq`: the identity above, at every point other than the origin.
* `integral_norm_sq_auxiliaryResidual_sub_smul_le`: for every `t > 0`, from the seven numbers
  of the four kinds,
  `‖Z - η w̄‖² ≤ (1 + t) (n - 2 P + g) + (1 + 1/t) (2 r² a + 2 q² d)`.

## Relations

`November.auxiliaryResidual`, `auxiliarySource`, `auxiliaryPerp`, `auxiliaryPressure`,
`auxiliaryMultiplier`, `rawAuxiliary` (`Exact/Candidates/AuxiliaryBound.lean`), `h0`, `qOdd`
(`Candidates/FiniteRank.lean`), `gramQOdd` (`Candidates/OddGram.lean`), `vbar`, `rawNorm`,
`rawEigenfunction` (`Candidates/Eigenpair.lean`);
`Eigenpair.CandidateCoefficients.adjointResidual`, `stokesResidual` (`SolveTables.lean`);
`NavierStokes.stationaryVelocityAdjoint`, `stationaryVelocityAdjoint_three_sub`,
`PDE.laplacian_const_smul_field`, `PDE.Analysis.integral_norm_sq_sub_sum_smul_le_of_le_sum`,
`PDE.Analysis.integral_sum_norm_sq_le_young_of_norm_le_sub_smul` (staged). The numbers:
`|ρ - 1| ≤ 2.001·10⁻⁶` is `OddFields.abs_inv_rawNorm_sub_one_le`, `|γ| ≤ 7.4·10⁻⁵` is
`OddFields.abs_integral_inner_rawAuxiliary_vbar_le`, and `c⁰ᵀ GQ c⁰ ≤ 148.3543` at the stored
centres is `AuxSolve.dotProduct_gramQOdd_mulVec_centerC_le` (`ExactCert/AuxSolve/GramCheck.lean`).

## What stays open

No norm and no pairing is proved here: `‖T⁰‖²`, `‖A⁰‖²`, `‖Δv‖²` and the 25 pairings need the
rows of the tables at nodes, which are certificates. The expansion of the square loses digits:
its three parts are about `148.38`, `-296.73` and `148.35` in floating point, and the residual
itself is `1.28·10⁻⁴`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory SpectralProfile PDE PDE.Analysis PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.FiniteRank (velocityParityθ₀ velocityParityθπ)
open scoped RealInnerProductSpace Matrix

/-- **The adjoint part `A⁰ = L_Ū^* v - (λ_w + 1/2) v`** of the residual of the solve, for the
stored eigenfunction `v` (not normalized), the November profile `Ū` and the multiplier `λ_w` of
the trial. With `h₀ = L_Ū^* v̄ - v̄` it is `(h₀ + v̄/2 - λ_w v̄) / ρ`. -/
def auxiliaryAdjointPart : ℝ^3 → ℝ^3 :=
  rawEigenfunction.adjointResidual profile (auxiliaryMultiplier + 1 / 2)

/-- **The Stokes part `B = Δw̄ - ∇p - η w̄`** of the residual of the solve, for the stored trial
`w̄` with its stored pressure `p` and a mass weight `η`. -/
def auxiliaryStokesPart (η : ℝ) : ℝ^3 → ℝ^3 := rawAuxiliary.stokesResidual η

/-- **The part `T⁰ = A⁰ + B` of the residual of the solve that is known through tables.** -/
def auxiliaryTablePart (η : ℝ) (x : ℝ^3) : ℝ^3 := auxiliaryAdjointPart x + auxiliaryStokesPart η x

/-- The tables of `T⁰`, of the degrees `(2007, 1001)`: the tables of the adjoint residual of
the stored eigenfunction at `λ_w + 1/2` plus the tables of the Stokes residual of the trial at
`η`, both at the November profile. -/
def auxiliaryTablePartTrig (η : ℝ) : Fin 3 → TrigPoly2 2007 1001 ℝ :=
  (fun k ↦ rawEigenfunction.adjointResidualTrig profile (auxiliaryMultiplier + 1 / 2) k) +
    fun k ↦ rawAuxiliary.stokesResidualTrig profile η k

/-- **The adjoint part `A⁰` is known through tables** of the degrees `(2007, 1001)`, at the
scale `22`, with the parities of a velocity. -/
theorem isTableField_auxiliaryAdjointPart :
    IsTableField 22 velocityParityθ₀ velocityParityθπ auxiliaryAdjointPart
      (fun k ↦ (rawEigenfunction.adjointResidualTrig profile (auxiliaryMultiplier + 1 / 2) k :
        TrigPoly2 2007 1001 ℝ)) := by
  have h := rawEigenfunction.isTableField_adjointResidual profile rawEigenfunction_scale_pos
    (by rw [profile_scale, rawEigenfunction_scale]) (auxiliaryMultiplier + 1 / 2)
    (Nβ := 2007) (Nθ := 1001) (by norm_num) (by norm_num)
  rw [rawEigenfunction_scale] at h
  exact h

/-- **The Stokes part `B` is known through tables** of the degrees `(2007, 1001)`, at the
scale `22`, with the parities of a velocity, for every mass weight `η`. -/
theorem isTableField_auxiliaryStokesPart (η : ℝ) :
    IsTableField 22 velocityParityθ₀ velocityParityθπ (auxiliaryStokesPart η)
      (fun k ↦ (rawAuxiliary.stokesResidualTrig profile η k : TrigPoly2 2007 1001 ℝ)) := by
  have h := rawAuxiliary.isTableField_stokesResidual profile rawAuxiliary_scale_pos
    (by rw [profile_scale, rawAuxiliary_scale]) η (Nβ := 2007) (Nθ := 1001) (by norm_num)
    (by norm_num)
  rw [rawAuxiliary_scale] at h
  exact h

/-- **The part `T⁰` is known through its tables**, at the scale `22`, with the parities of a
velocity, for every mass weight `η`. -/
theorem isTableField_auxiliaryTablePart (η : ℝ) :
    IsTableField 22 velocityParityθ₀ velocityParityθπ (auxiliaryTablePart η)
      (auxiliaryTablePartTrig η) :=
  isTableField_auxiliaryAdjointPart.add (isTableField_auxiliaryStokesPart η)

/-- **The Laplacian of the stored eigenfunction is known through tables** of the degrees
`(2007, 1001)`, at the scale `22`, with the parities of a velocity. -/
theorem isTableField_laplacian_rawEigenfunction :
    IsTableField 22 velocityParityθ₀ velocityParityθπ
      (PDE.laplacian rawEigenfunction.cartesianVelocity)
      (fun k ↦ (rawEigenfunction.laplacianTrig profile k : TrigPoly2 2007 1001 ℝ)) := by
  have h := rawEigenfunction.isTableField_laplacian profile rawEigenfunction_scale_pos
    (by rw [profile_scale, rawEigenfunction_scale]) (Nβ := 2007) (Nθ := 1001) (by norm_num)
    (by norm_num)
  rw [rawEigenfunction_scale] at h
  exact h

/-- **The field `h₀` of (4.49) is `ρ (L_Ū^* v - v)`**, at every point: `h₀` is the adjoint
expression of the linearized operator at `v̄`, less `v̄`, in dimension three
(`stationaryVelocityAdjoint_three_sub`), and the adjoint expression is linear in the field
with no regularity hypothesis. -/
theorem h0_eq_smul_sub (x : ℝ^3) :
    h0 x = rawNorm⁻¹ • (stationaryVelocityAdjoint Ubar rawEigenfunction.cartesianVelocity x -
      rawEigenfunction.cartesianVelocity x) := by
  have hv : vbar = rawNorm⁻¹ • rawEigenfunction.cartesianVelocity := rfl
  have h : h0 x = stationaryVelocityAdjoint Ubar vbar x - vbar x :=
    (stationaryVelocityAdjoint_three_sub Ubar vbar x).symm
  rw [h, hv, stationaryVelocityAdjoint_const_smul, Pi.smul_apply, smul_sub]

/-- **The residual of the solve, split.** At every point other than the origin, for all centres
`c⁰` and every `η`,

`Z - η w̄ = (T⁰ - ∑_j c⁰_j q_j) + ((ρ - 1) A⁰ - γ ρ Δv)`,

with `ρ = ‖v‖⁻¹` and `γ = ⟨w̄, v̄⟩`. The Laplacian of the projected trial `w̄ - γ v̄` is the
difference of the Laplacians because both fields are `C²` off the origin; everything else is
linear algebra at the point. -/
theorem auxiliaryResidual_sub_smul_eq (c0 : Fin 25 → ℝ) (η : ℝ) {x : ℝ^3} (hx : x ≠ 0) :
    auxiliaryResidual c0 x - η • rawAuxiliary.cartesianVelocity x =
      auxiliaryTablePart η x - ∑ j, c0 j • qOdd j x +
        ((rawNorm⁻¹ - 1) • auxiliaryAdjointPart x -
          ((∫ y, ⟪rawAuxiliary.cartesianVelocity y, vbar y⟫) * rawNorm⁻¹) •
            PDE.laplacian rawEigenfunction.cartesianVelocity x) := by
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = ∫ y, ⟪rawAuxiliary.cartesianVelocity y, vbar y⟫ := ⟨_, rfl⟩
  have hw : ContDiffAt ℝ 2 rawAuxiliary.cartesianVelocity x :=
    (rawAuxiliary.decayingFieldBounds rawAuxiliary_scale_pos).contDiffAt hx
  have hγv : ContDiffAt ℝ 2 (fun y ↦ γ • vbar y) x :=
    (decayingFieldBounds_vbar.contDiffAt hx).const_smul γ
  -- the Laplacian of the projected trial
  have hsub : PDE.laplacian (fun y ↦ rawAuxiliary.cartesianVelocity y - γ • vbar y) x =
      PDE.laplacian rawAuxiliary.cartesianVelocity x - PDE.laplacian (fun y ↦ γ • vbar y) x := by
    rw [(hw.sub hγv).coordinate_laplacian_eq_laplacian, hw.coordinate_laplacian_eq_laplacian,
      hγv.coordinate_laplacian_eq_laplacian]
    simpa only [Pi.sub_def] using hw.laplacian_sub hγv
  have hsm : (fun y ↦ γ • vbar y) = (γ * rawNorm⁻¹) • rawEigenfunction.cartesianVelocity :=
    funext fun y ↦ by rw [vbar, smul_smul, Pi.smul_apply]
  have hL : PDE.laplacian auxiliaryPerp x = PDE.laplacian rawAuxiliary.cartesianVelocity x -
      (γ * rawNorm⁻¹) • PDE.laplacian rawEigenfunction.cartesianVelocity x := by
    have e : auxiliaryPerp = fun y ↦ rawAuxiliary.cartesianVelocity y - γ • vbar y :=
      funext fun y ↦ by rw [auxiliaryPerp, hγ]
    rw [e, hsub, hsm, PDE.laplacian_const_smul_field]
  have hp : auxiliaryPressure = rawAuxiliary.firstColumn.cartesianPressure := rfl
  rw [← hγ, auxiliaryResidual, auxiliarySource, h0_eq_smul_sub, hL, hp, auxiliaryTablePart,
    auxiliaryAdjointPart, auxiliaryStokesPart, Eigenpair.CandidateCoefficients.adjointResidual,
    Eigenpair.CandidateCoefficients.stokesResidual, vbar]
  module

/-- **The residual of the solve from numbers of four kinds.** For all centres `c⁰`, every
mass weight `η` and every `t > 0`: let `|ρ - 1| ≤ r`, `|γ ρ| ≤ q`, `‖T⁰‖² ≤ n`, `‖A⁰‖² ≤ a`,
`‖Δv‖² ≤ d`, `P ≤ ∑_j c⁰_j ⟨T⁰, q_j⟩` and `c⁰ᵀ GQ c⁰ ≤ g`. Then

`‖Z - η w̄‖² ≤ (1 + t) (n - 2 P + g) + (1 + 1/t) (2 r² a + 2 q² d)`.

The field is `(T⁰ - ∑ c⁰_j q_j) + ((ρ - 1) A⁰ - γ ρ Δv)` almost everywhere
(`auxiliaryResidual_sub_smul_eq`). Young's inequality with the parameter `t` separates the two
brackets, the first square is expanded
(`PDE.Analysis.integral_norm_sq_sub_sum_smul_le_of_le_sum`), and the second is at most
`2 r² ‖A⁰‖² + 2 q² ‖Δv‖²`. -/
theorem integral_norm_sq_auxiliaryResidual_sub_smul_le (c0 : Fin 25 → ℝ) (η : ℝ)
    {t r q n a d g P : ℝ} (ht : 0 < t) (hr : |rawNorm⁻¹ - 1| ≤ r)
    (hq : |(∫ y, ⟪rawAuxiliary.cartesianVelocity y, vbar y⟫) * rawNorm⁻¹| ≤ q)
    (hn : ∫ y, ‖auxiliaryTablePart η y‖ ^ 2 ≤ n) (ha : ∫ y, ‖auxiliaryAdjointPart y‖ ^ 2 ≤ a)
    (hd : ∫ y, ‖PDE.laplacian rawEigenfunction.cartesianVelocity y‖ ^ 2 ≤ d)
    (hP : P ≤ ∑ j, c0 j * ∫ y, ⟪auxiliaryTablePart η y, qOdd j y⟫)
    (hg : c0 ⬝ᵥ gramQOdd *ᵥ c0 ≤ g) :
    ∫ y, ‖auxiliaryResidual c0 y - η • rawAuxiliary.cartesianVelocity y‖ ^ 2 ≤
      (1 + t) * (n - 2 * P + g) + (1 + 1 / t) * (2 * r ^ 2 * a + 2 * q ^ 2 * d) := by
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (∫ y, ⟪rawAuxiliary.cartesianVelocity y, vbar y⟫) * rawNorm⁻¹ :=
    ⟨_, rfl⟩
  rw [← hγ] at hq
  have hT : MemLp (auxiliaryTablePart η) 2 volume := (isTableField_auxiliaryTablePart η).memLp
  have hA : MemLp auxiliaryAdjointPart 2 volume := isTableField_auxiliaryAdjointPart.memLp
  have hΔ : MemLp (PDE.laplacian rawEigenfunction.cartesianVelocity) 2 volume :=
    (rawEigenfunction.decayingFieldBounds rawEigenfunction_scale_pos).memLp_two_laplacian
  -- the two brackets
  obtain ⟨G, hG⟩ : ∃ G : ℝ^3 → ℝ^3, G = fun y ↦ auxiliaryTablePart η y - ∑ j, c0 j • qOdd j y :=
    ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ^3 → ℝ^3, H = fun y ↦ (rawNorm⁻¹ - 1) • auxiliaryAdjointPart y -
      γ • PDE.laplacian rawEigenfunction.cartesianVelocity y := ⟨_, rfl⟩
  have hGm : MemLp G 2 volume := by
    rw [hG]
    exact hT.sub (memLp_finsetSum Finset.univ fun j _ ↦ (memLp_two_qOdd j).const_smul (c0 j))
  have hHm : MemLp H 2 volume := by
    rw [hH]
    exact (hA.const_smul (rawNorm⁻¹ - 1)).sub (hΔ.const_smul γ)
  have hae : ∀ᵐ y ∂(volume : Measure (ℝ^3)), ∀ _ : Unit,
      ‖auxiliaryResidual c0 y - η • rawAuxiliary.cartesianVelocity y‖ ≤
        ‖G y - (-1 : ℝ) • H y‖ := by
    filter_upwards [volume.ae_ne (0 : ℝ^3)] with y hy _
    rw [auxiliaryResidual_sub_smul_eq c0 η hy, hG, hH, ← hγ]
    refine le_of_eq (congrArg norm ?_)
    module
  -- Young's inequality with the parameter `t`
  have hY := PDE.Analysis.integral_sum_norm_sq_le_young_of_norm_le_sub_smul (μ := volume)
    (G := fun (_ : Unit) y ↦ auxiliaryResidual c0 y - η • rawAuxiliary.cartesianVelocity y)
    (A := fun (_ : Unit) ↦ G) (B := fun (_ : Unit) ↦ H) (t := -1) ht
    (fun _ ↦ hGm.norm.integrable_sq) (fun _ ↦ hHm.norm.integrable_sq) hae
  simp only [Finset.univ_unique, Finset.sum_singleton] at hY
  rw [neg_sq, one_pow, one_mul] at hY
  -- the first bracket, expanded
  have hG2 : ∫ y, ‖G y‖ ^ 2 ≤ n - 2 * P + g := by
    rw [hG]
    exact PDE.Analysis.integral_norm_sq_sub_sum_smul_le_of_le_sum hT memLp_two_qOdd
      (D := gramQOdd) (fun i j ↦ rfl) c0 hn hP hg
  -- `hP` is not needed below, and `nlinarith` multiplies the inequalities of the context in pairs
  clear hP
  -- the second bracket
  have hH2 : ∫ y, ‖H y‖ ^ 2 ≤ 2 * r ^ 2 * a + 2 * q ^ 2 * d := by
    have hpt : ∀ y, ‖H y‖ ^ 2 ≤ 2 * (rawNorm⁻¹ - 1) ^ 2 * ‖auxiliaryAdjointPart y‖ ^ 2 +
        2 * γ ^ 2 * ‖PDE.laplacian rawEigenfunction.cartesianVelocity y‖ ^ 2 := fun y ↦ by
      rw [hH]
      have h1 := norm_sub_le ((rawNorm⁻¹ - 1) • auxiliaryAdjointPart y)
        (γ • PDE.laplacian rawEigenfunction.cartesianVelocity y)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
      have h2 := sq_nonneg (|rawNorm⁻¹ - 1| * ‖auxiliaryAdjointPart y‖ -
        |γ| * ‖PDE.laplacian rawEigenfunction.cartesianVelocity y‖)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have e1 : (rawNorm⁻¹ - 1) ^ 2 = |rawNorm⁻¹ - 1| ^ 2 := (sq_abs _).symm
      have e2 : γ ^ 2 = |γ| ^ 2 := (sq_abs _).symm
      rw [e1, e2]
      nlinarith [h2, h3]
    have hI : Integrable (fun y ↦ 2 * (rawNorm⁻¹ - 1) ^ 2 * ‖auxiliaryAdjointPart y‖ ^ 2 +
        2 * γ ^ 2 * ‖PDE.laplacian rawEigenfunction.cartesianVelocity y‖ ^ 2) volume :=
      (hA.norm.integrable_sq.const_mul _).add (hΔ.norm.integrable_sq.const_mul _)
    have hmono := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun y ↦ sq_nonneg ‖H y‖) hI (Filter.Eventually.of_forall hpt)
    rw [integral_add (hA.norm.integrable_sq.const_mul _) (hΔ.norm.integrable_sq.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    have hr2 : (rawNorm⁻¹ - 1) ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs (rawNorm⁻¹ - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hr 2
    have hq2 : γ ^ 2 ≤ q ^ 2 := by
      rw [← sq_abs γ]
      exact pow_le_pow_left₀ (abs_nonneg _) hq 2
    have ha0 : 0 ≤ ∫ y, ‖auxiliaryAdjointPart y‖ ^ 2 := integral_nonneg fun y ↦ sq_nonneg _
    have hd0 : 0 ≤ ∫ y, ‖PDE.laplacian rawEigenfunction.cartesianVelocity y‖ ^ 2 :=
      integral_nonneg fun y ↦ sq_nonneg _
    have hr0 : 0 ≤ r ^ 2 := sq_nonneg r
    have hq0 : 0 ≤ q ^ 2 := sq_nonneg q
    nlinarith [mul_le_mul hr2 ha ha0 hr0, mul_le_mul hq2 hd hd0 hq0]
  have h1t : (0 : ℝ) ≤ 1 + t := by linarith
  have h1t' : (0 : ℝ) ≤ 1 + 1 / t := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hG2 h1t, mul_le_mul_of_nonneg_left hH2 h1t']

end NavierStokes.Nonuniqueness.Exact.November
