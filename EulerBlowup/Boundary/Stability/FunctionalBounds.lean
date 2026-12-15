/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankVorticity
public import EulerBlowup.Boundary.Velocity.MainTermsNorm
public import EulerBlowup.Boundary.Velocity.StrainComparison
public import BoussinesqBlowup.Boundary.Blowup.InitialData
public import BoussinesqBlowup.Boundary.Stability.VelocityFunctionals
public import PDE.Analysis.Calculus.HalfPlaneSmoothing

/-!
# The strain and the velocity functionals bounded by the jets of the source

## Motivation

The coefficients of the modes of the Euler split are functionals of the vorticity: the strain of
its rescaled stream and the velocity functionals of its main source. Are these functionals
small when finitely many derivatives of the vorticity are small? The construction of the split
needs this to show that the coefficients depend continuously on time (step 4 of the Euler
outline, the existence of the split; questions `bb-steps` and `bb-euler`).

## The idea

The estimates (6.42) and (6.107) of Part I bound the main source `Ω` of (6.40) in the norm `X₁`
and the strain `u_x(0)` of the rescaled stream of a source `ω` by `‖ω‖_{X₁}`, `‖w₂ ω‖_{X₁}`
(`w₂ = |x|²/(1 + |x|²)`) and `sup |ω(y)|/|y|`, with constants that do not depend on the scale or
the support size once `C_l(1 + S) < ν`. This module turns them into bounds by finitely many
derivatives of the source, through the class of small jets (`IsSmallJet`), whose `X₁` norm is
bounded by the size of the jet:

* the velocity functionals only see the closed upper half-plane;
* an odd `C³` source with `∂ₓω(0) = ∂ₓ∂ᵧω(0) = 0`, compactly supported in the closed upper
  half-plane, whose derivatives up to order three are at most `η` is a small jet of size `≲ η`;
  with (6.42) and the bound (4.65) of the velocity functionals, the velocity functionals of its
  main source are `≲ η`;
* for an odd `C¹` source vanishing at the origin, `w₂ ω` is a small jet of size `≲ sup ‖Dω‖`;
  with (6.107), the strain of its rescaled stream is `≲ sup ‖Dω‖`. No jet of `ω` needs to
  vanish.

## Main results

* `VelocityCertificates.functional_eq_of_eqOn`: two functions that agree on the closed upper
  half-plane have the same velocity functionals (all approximations with the velocity
  certificates).
* `IsSmallJet.sourceNorm_le`: a small jet of bound `δ` for the exponent `1/4` has
  `‖f‖_{X₁} ≤ C δ` with `C = sourceJetConstant` (all such functions).
* `isSmallJet_of_norm_iteratedFDeriv_le`: the small jet from `C³` bounds, with the bound
  `(32 + 2 ρ^{1/4} (1 + ρ)) η` (all such functions, all radii `ρ ≥ 1`).
* `exists_abs_functional_mainSource_le`: there are `ν > 0` and `K ≥ 0` such that the velocity
  functionals of the main source of such a source are at most
  `max(cᵢ, 0) K (32 + 2 ρ^{1/4} (1 + ρ)) η` (all supported rescaled streams with
  `C_l(1 + S) < ν`, all approximations with the velocity certificates).
* `isSmallJet_weight_mul`: `|ω(y)| ≤ η |y|` and `w₂ ω` is a small jet with bound
  `4 (1 + ρ^{13/4}) η` (all odd `C¹` sources with `‖Dω‖ ≤ η` on the closed half-disc of radius
  `ρ`).
* `exists_abs_rescaledStrain_le_of_fderiv`: `|u_x(Ψ)(0)| ≤ K (1 + ρ^{13/4}) η` for the rescaled
  stream of such a source (all supported rescaled streams with `C_l(1 + S) < ν`).

## Relations

The two estimates are `exists_sourceNorm_mainSource_sub_le` (`Velocity/MainTermsNorm.lean`) and
`exists_abs_rescaledStrain_le` (`Velocity/StrainComparison.lean`); the bound of the functionals
by the `X₁` norm is `VelocityCertificates.abs_functional_le_of_sourceNorm`
(`FiniteRankVorticity.lean`); small jets are those of
`BoussinesqBlowup/Boundary/Blowup/InitialData.lean`.

`ScaleContinuity.lean` uses the two bounds and `VelocityCertificates.functional_eq_of_eqOn` for
the continuity in time of the scale functionals of an admissible history, and
`SplitConstruction.lean` uses `VelocityCertificates.functional_eq_of_eqOn` in the construction
of the split (`exists_closingEstimates`).

## What stays open

Nothing in this module. The constants `ν` and `K` exist and are not computed; the velocity
certificates are a hypothesis of the two statements about the velocity functionals.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (4.65), (6.33), (6.42), (6.107).
-/

@[expose] public noncomputable section

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE.Common
open scoped ENNReal Topology

open PDE (norm_iteratedPartialDeriv_le_norm_iteratedFDeriv partialDeriv_partialDeriv_comm)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-! ### The velocity functionals on the closed upper half-plane -/

/-- **The velocity functionals only see the closed upper half-plane**: two functions that agree
there have the same functionals, since their difference is odd with zero `X₁` norm. -/
theorem _root_.Boussinesq.BoundaryBlowup.VelocityCertificates.functional_eq_of_eqOn
    {A : VelocityApproximation} {b : VelocityBudget A} (h : VelocityCertificates A b)
    {f g : ℝ^2 → ℝ} (hfg : ∀ x : ℝ^2, 0 ≤ x 1 → f x = g x) (i : Fin A.rank) :
    A.functional i f = A.functional i g := by
  have hz : ∀ x : ℝ^2, 0 ≤ x 1 → (f - g) x = 0 := fun x hx ↦ by
    simp [hfg x hx]
  have hc : ContinuousOn (f - g) H̄ :=
    (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ hz x hx
  have hodd : IsTangentiallyOdd (f - g) := fun x hx ↦ by
    rw [hz x hx, hz _ (PDE.Analysis.coordinateReflection_zero_mem hx), neg_zero]
  have hs : sourceNorm (f - g) ≤ ENNReal.ofReal 0 := by
    rw [sourceNorm_congr (g := 0) fun y hy ↦ hz y hy.2.le]
    simp [sourceNorm, weightedNorm_zero, weightedHolder_zero]
  have h0 := h.abs_functional_le_of_sourceNorm hc hodd le_rfl hs i
  rw [mul_zero, abs_nonpos_iff, map_sub, sub_eq_zero] at h0
  exact h0

/-! ### Small jets -/

/-- The constant of the `X₁` norm of a small jet. -/
def sourceJetConstant : ℝ :=
  decayConstant 0 + growConstant 0 + holderConstant 0

/-- The constant of the `X₁` norm of a small jet is nonnegative. -/
theorem sourceJetConstant_nonneg : 0 ≤ sourceJetConstant := by
  have := decayConstant_nonneg 0
  have := growConstant_nonneg 0
  have := holderConstant_nonneg 0
  unfold sourceJetConstant
  positivity

/-- **The `X₁` norm of a small jet**: a small jet of bound `δ` for the exponent `1/4` has
`‖f‖_{X₁} ≤ C δ`. -/
theorem _root_.Boussinesq.BoundaryBlowup.IsSmallJet.sourceNorm_le {δ : ℝ} {f : ℝ^2 → ℝ}
    (h : IsSmallJet (1 / 4) δ f) : sourceNorm f ≤ ENNReal.ofReal (sourceJetConstant * δ) := by
  have hj : IsSmallJet (jetExponent 0) δ f := by simpa [jetExponent] using h
  obtain ⟨hin, hout, hgrow, he⟩ := exponents_mem 0
  obtain ⟨hb0, hb1⟩ := jetExponent_mem 0
  have hδ := h.nonneg
  have hd := decayConstant_nonneg 0
  have hg := growConstant_nonneg 0
  have hh := holderConstant_nonneg 0
  have h1 : weightedNorm f (decayWeight 0) ≤ ENNReal.ofReal (decayConstant 0 * δ) :=
    supNormOn_le_ofReal fun x hx ↦ hj.abs_mul_decayWeight_le hb0.le hb1 0 hin hout hx
  have h2 : weightedNorm f (growWeight 0) ≤ ENNReal.ofReal (growConstant 0 * δ) := by
    refine supNormOn_le_ofReal fun x hx ↦ ?_
    have := hj.abs_mul_growWeight_le hb0.le hb1 0 hin hout hgrow hx
    rw [growConstant, decayConstant]
    linarith
  have h3 : weightedHolder 0 f ≤ ENNReal.ofReal (holderConstant 0 * δ) := by
    refine (hj.weightedHolder_le 0 he).trans (le_of_eq ?_)
    rw [holderConstant]
    ring_nf
  unfold sourceNorm sourceJetConstant
  refine max_le (max_le (h1.trans ?_) (h2.trans ?_)) (h3.trans ?_) <;>
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- A small jet of bound `δ` is at most `δ |y|` on the upper half-plane. -/
theorem _root_.Boussinesq.BoundaryBlowup.IsSmallJet.abs_le_mul_norm {b δ : ℝ} (hb : -1 ≤ b)
    {f : ℝ^2 → ℝ} (h : IsSmallJet b δ f) {y : ℝ^2} (hy : y ∈ upperHalfPlane) :
    |f y| ≤ δ * ‖y‖ := by
  have hn := norm_pos_of_mem_upperHalfPlane hy
  have hw := rpow_le_jetWeight (b := b) (p := -1) hn (by norm_num) hb
  have h1 := h.abs_le hy
  rw [Real.rpow_neg_one] at hw
  have : |f y| * ‖y‖⁻¹ ≤ δ := (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans h1
  rwa [← div_eq_mul_inv, div_le_iff₀ hn] at this

/-- **Small jets from `C³` bounds**: a `C³` function odd in `x₀` on the closed upper half-plane,
with `∂ₓf(0) = 0` and `∂ₓ∂ᵧf(0) = 0`, vanishing there outside the disc of radius `ρ ≥ 1`, whose
derivatives of orders at most three are at most `η` on the closed disc of radius `ρ`, is a small
jet with bound `(32 + 2 ρ^{1/4} (1 + ρ)) η`. -/
theorem isSmallJet_of_norm_iteratedFDeriv_le {f : ℝ^2 → ℝ} {ρ η : ℝ} (hρ : 1 ≤ ρ) (hη : 0 ≤ η)
    (hf : ContDiff ℝ 3 f) (hodd : IsTangentiallyOdd f) (h0 : (∂[0] f) 0 = 0)
    (h01 : (∂[0] (fun y ↦ (∂[1] f) y)) 0 = 0)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → f x = 0)
    (hbd : ∀ j ≤ 3, ∀ y ∈ closedBall (0 : ℝ^2) ρ, ‖iteratedFDeriv ℝ j f y‖ ≤ η) :
    IsSmallJet (1 / 4) ((32 + 2 * ρ ^ (1 / 4 : ℝ) * (1 + ρ)) * η) f := by
  have hd1 : ∀ y, DifferentiableAt ℝ f y := fun y ↦ (hf.differentiable (by norm_num)) y
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have h00 : f 0 = 0 := hodd.apply_eq_zero (x := 0) (by simp) (by simp)
  have h1 : ∀ i : Fin 2, (∂[i] f) 0 = 0 := by
    intro i
    fin_cases i
    · exact h0
    · exact hodd.partialDeriv_one_eq_zero (by simp) le_rfl (hd1 0)
  have h2 : ∀ i k : Fin 2, (∂[i] (fun y ↦ (∂[k] f) y)) 0 = 0 := by
    intro i k
    fin_cases i <;> fin_cases k
    · exact hodd.partialDeriv_zero_zero_eq_zero hf2
    · exact h01
    · change (∂[1] (fun y ↦ (∂[0] f) y)) 0 = 0
      rw [partialDeriv_partialDeriv_comm 1 0 hf2 0]
      exact h01
    · exact hodd.partialDeriv_one_one_eq_zero hf2
  have h3 : ∀ i k d : Fin 2, ∀ y : ℝ^2, 0 ≤ y 1 → ‖y‖ ≤ 1 →
      |(∂[i] (fun y ↦ (∂[k] (fun z ↦ (∂[d] f) z)) y)) y| ≤ η := by
    intro i k d y _ hy
    have hyρ : y ∈ closedBall (0 : ℝ^2) ρ := by
      rw [mem_closedBall, dist_zero_right]
      linarith
    have h := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [i, k, d] (f := f) (x := y)
      hf.contDiffAt
    change ‖(∂[i] (fun y ↦ (∂[k] (fun z ↦ (∂[d] f) z)) y)) y‖ ≤ ‖iteratedFDeriv ℝ 3 f y‖ at h
    rw [Real.norm_eq_abs] at h
    exact h.trans (hbd 3 le_rfl y hyρ)
  set e' := 2 * ρ ^ (1 / 4 : ℝ) * (1 + ρ) * η with he'
  have he'0 : 0 ≤ e' := by positivity
  have hfar : ∀ x ∈ upperHalfPlane, 1 ≤ ‖x‖ →
      jetWeight (1 / 4) x * (|f x| + ‖x‖ * ‖fderiv ℝ f x‖) ≤ e' := by
    intro x hx hx1
    rcases le_or_gt ‖x‖ ρ with hxρ | hxρ
    · have hxB : x ∈ closedBall (0 : ℝ^2) ρ := by
        rw [mem_closedBall, dist_zero_right]
        exact hxρ
      have hw : jetWeight (1 / 4) x ≤ 2 * ρ ^ (1 / 4 : ℝ) :=
        (jetWeight_le_of_one_le (by norm_num) hx1).trans (by gcongr)
      have hfx : |f x| ≤ η := by
        have := hbd 0 (by norm_num) x hxB
        rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      have hdf : ‖fderiv ℝ f x‖ ≤ η := by
        rw [← norm_iteratedFDeriv_one]
        exact hbd 1 (by norm_num) x hxB
      have hw0 : 0 ≤ jetWeight (1 / 4) x := (jetWeight_pos _ (by linarith)).le
      calc jetWeight (1 / 4) x * (|f x| + ‖x‖ * ‖fderiv ℝ f x‖)
          ≤ (2 * ρ ^ (1 / 4 : ℝ)) * (η + ρ * η) := by gcongr
        _ = e' := by rw [he']; ring
    · have hU : ∀ᶠ y in 𝓝 x, f y = 0 := by
        filter_upwards [isOpen_upperHalfPlane.mem_nhds hx,
          (isOpen_lt continuous_const continuous_norm).mem_nhds hxρ] with y hy hyρ
        exact hsupp y (le_of_lt (show 0 < y 1 from hy)) hyρ
      have hfx : f x = 0 := hU.self_of_nhds
      have hdx : fderiv ℝ f x = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq (hU : f =ᶠ[𝓝 x] fun _ ↦ 0)]
        exact fderiv_const_apply 0
      rw [hfx, hdx, abs_zero, norm_zero, mul_zero, add_zero, mul_zero]
      exact he'0
  have haxis : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → f x = 0 := fun x hx0 hx1 ↦
    hodd.apply_eq_zero hx0 hx1.le
  have h := isSmallJet_of_jets (by norm_num) hη he'0 hf haxis h00 h1 h2 h3 hfar
  have he : 32 * η + e' = (32 + 2 * ρ ^ (1 / 4 : ℝ) * (1 + ρ)) * η := by rw [he']; ring
  rwa [he] at h

/-- **The velocity functionals of the main source by the jets of the source**: there are
`ν > 0` and `K ≥ 0` such that, for every rescaled stream `Ψ` of `q` with support size `S` and
`C_l(1 + S) < ν`, if `q` is `C³` with `∂ₓq(0) = ∂ₓ∂ᵧq(0) = 0`, vanishes on the closed upper
half-plane outside the disc of radius `ρ ≥ 1` and has derivatives up to order three at most `η`
on the closed disc of radius `ρ`, then every velocity functional of the main source of `(q, Ψ)`
is at most `max(cᵢ, 0) K (32 + 2 ρ^{1/4} (1 + ρ)) η`, by (6.42) and (4.65). The continuity of the
scale functionals in `ScaleContinuity.lean` uses it for differences of sources. Proof: the
source is a small jet, so its `X₁` norm is `≲ η`; (6.42) bounds the `X₁` norm of the main source
and (4.65) the functionals. -/
theorem exists_abs_functional_mainSource_le :
    ∃ ν K : ℝ, 0 < ν ∧ 0 ≤ K ∧ ∀ {A : VelocityApproximation} {b : VelocityBudget A},
      VelocityCertificates A b → ∀ ⦃c S ρ η : ℝ⦄ ⦃q Ψ : ℝ^2 → ℝ⦄,
      IsSupportedRescaledStream c S q Ψ → c * (1 + S) < ν → 1 ≤ ρ → 0 ≤ η →
      ContDiff ℝ 3 q → (∂[0] q) 0 = 0 → (∂[0] (fun y ↦ (∂[1] q) y)) 0 = 0 →
      (∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → q x = 0) →
      (∀ j ≤ 3, ∀ y ∈ closedBall (0 : ℝ^2) ρ, ‖iteratedFDeriv ℝ j q y‖ ≤ η) →
      ∀ i, |A.functional i (mainSource c q Ψ)| ≤
        max (b.functional i) 0 * K * ((32 + 2 * ρ ^ (1 / 4 : ℝ) * (1 + ρ)) * η) := by
  obtain ⟨ν, C, hν, -, hC, h⟩ := exists_sourceNorm_mainSource_sub_le
  have hK := sourceJetConstant_nonneg
  refine ⟨ν, C * (1 + sourceJetConstant), hν, by positivity,
    fun {A b} hV c S ρ η q Ψ hS hcS hρ hη hq h0 h01 hsupp hbd i ↦ ?_⟩
  set δ := (32 + 2 * ρ ^ (1 / 4 : ℝ) * (1 + ρ)) * η with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hsj := isSmallJet_of_norm_iteratedFDeriv_le hρ hη hq hS.odd h0 h01 hsupp hbd
  set M := (1 + sourceJetConstant) * δ with hM
  have hsn : sourceNorm q ≤ ENNReal.ofReal M :=
    hsj.sourceNorm_le.trans (ENNReal.ofReal_le_ofReal (by rw [hM]; nlinarith))
  have hlin : ∀ y : ℝ^2, 0 < y 1 → |q y| ≤ M * ‖y‖ := fun y hy ↦
    (hsj.abs_le_mul_norm (by norm_num) hy).trans
      (mul_le_mul_of_nonneg_right (by rw [hM]; nlinarith) (norm_nonneg y))
  obtain ⟨-, hΩ⟩ := h hS hcS hsn hlin
  have hCM : 0 ≤ C * M := by positivity
  have hf := hV.abs_functional_le_of_sourceNorm (continuous_mainSource hS).continuousOn
    (fun y hy ↦ mainSource_coordinateReflection hS hy) hCM hΩ i
  refine hf.trans (le_of_eq ?_)
  rw [hM]
  ring

/-- The weight `w₂ = |x|²/(1 + |x|²)` has the derivative `(1 + |x|²)⁻² 2 ⟨x, ·⟩`. -/
private theorem hasFDerivAt_weight (x : ℝ^2) :
    HasFDerivAt (fun y : ℝ^2 ↦ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))
      ((1 / (1 + ‖x‖ ^ 2) ^ 2) • (2 • innerSL ℝ x)) x := by
  have hs : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hg : HasDerivAt (fun s : ℝ ↦ s / (1 + s)) (1 / (1 + ‖x‖ ^ 2) ^ 2) (‖x‖ ^ 2) := by
    have := (hasDerivAt_id' (‖x‖ ^ 2)).fun_div ((hasDerivAt_id' (‖x‖ ^ 2)).const_add 1) hs
    convert this using 1
    field_simp
    ring
  exact hg.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt

/-- The derivative of `w₂` is at most `2 |x|`. -/
private theorem norm_fderiv_weight_le (x : ℝ^2) :
    ‖fderiv ℝ (fun y : ℝ^2 ↦ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) x‖ ≤ 2 * ‖x‖ := by
  have h1 : 1 / (1 + ‖x‖ ^ 2) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg ‖x‖, sq_nonneg (‖x‖ ^ 2)]
  have h2 : ‖(2 : ℕ) • innerSL ℝ x‖ ≤ 2 * ‖x‖ :=
    norm_nsmul_le.trans (by rw [innerSL_apply_norm]; norm_num)
  rw [(hasFDerivAt_weight x).fderiv, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc 1 / (1 + ‖x‖ ^ 2) ^ 2 * ‖(2 : ℕ) • innerSL ℝ x‖ ≤ 1 * (2 * ‖x‖) := by
        gcongr
    _ = 2 * ‖x‖ := one_mul _

/-- `w₂ ≤ |x|²`. -/
private theorem weight_le (x : ℝ^2) : ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤ ‖x‖ ^ 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖x‖]

/-- **`w₂ ω` is a small jet for an odd `C¹` source**: if `ω` is `C¹`, odd in `x₀` on the closed
upper half-plane, vanishes there outside the disc of radius `ρ ≥ 1` and has `‖Dω‖ ≤ η` on the
closed half-disc of radius `ρ`, then `|ω(y)| ≤ η |y|` on the closed upper half-plane and `w₂ ω`
is a small jet with bound `4 (1 + ρ^{13/4}) η`. -/
theorem isSmallJet_weight_mul {d : ℝ^2 → ℝ} {ρ η : ℝ} (hρ : 1 ≤ ρ) (hη : 0 ≤ η)
    (hd : ContDiff ℝ 1 d) (hodd : IsTangentiallyOdd d)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → d x = 0)
    (hbd : ∀ y ∈ closedBall (0 : ℝ^2) ρ, 0 ≤ y 1 → ‖fderiv ℝ d y‖ ≤ η) :
    (∀ y : ℝ^2, 0 ≤ y 1 → |d y| ≤ η * ‖y‖) ∧
      IsSmallJet (1 / 4) (4 * (1 + ρ ^ (13 / 4 : ℝ)) * η)
        (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * d x) := by
  have hdd : ∀ y, DifferentiableAt ℝ d y := fun y ↦ (hd.differentiable (by norm_num)) y
  have h00 : d 0 = 0 := hodd.apply_eq_zero (x := 0) (by simp) (by simp)
  have hconv : Convex ℝ (closedBall (0 : ℝ^2) ρ ∩ {y | 0 ≤ y 1}) :=
    (convex_closedBall _ _).inter
      (convex_halfSpace_ge (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).isLinear 0)
  have hlin : ∀ y : ℝ^2, 0 ≤ y 1 → |d y| ≤ η * ‖y‖ := by
    intro y hy
    rcases le_or_gt ‖y‖ ρ with hyρ | hyρ
    · have h := hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hdd z)
        (fun z (hz : z ∈ closedBall (0 : ℝ^2) ρ ∩ {y : ℝ^2 | 0 ≤ y 1}) ↦ hbd z hz.1 hz.2)
        ⟨mem_closedBall_self (by linarith), by simp⟩
        ⟨by rw [mem_closedBall, dist_zero_right]; exact hyρ, hy⟩
      rwa [h00, sub_zero, sub_zero, Real.norm_eq_abs] at h
    · rw [hsupp y hy hyρ, abs_zero]
      positivity
  refine ⟨hlin, ?_, ?_, ?_⟩
  · intro x _
    exact ((hasFDerivAt_weight x).differentiableAt.mul (hdd x)).differentiableWithinAt
  · intro x hx0 hx1
    simp [hodd.apply_eq_zero hx0 hx1.le]
  · intro x hx
    have hx1 : 0 < x 1 := hx
    have hn := norm_pos_of_mem_upperHalfPlane hx
    rcases le_or_gt ‖x‖ ρ with hxρ | hxρ
    · have hxB : x ∈ closedBall (0 : ℝ^2) ρ := by
        rw [mem_closedBall, dist_zero_right]
        exact hxρ
      have hdx := hlin x hx1.le
      have hDd := hbd x hxB hx1.le
      have hfd : fderiv ℝ (fun y ↦ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) * d y) x =
          (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)) • fderiv ℝ d x +
            d x • fderiv ℝ (fun y : ℝ^2 ↦ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) x :=
        fderiv_mul (hasFDerivAt_weight x).differentiableAt (hdd x)
      have hw0 : 0 ≤ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) := by positivity
      have hDw := norm_fderiv_weight_le x
      have hwle := weight_le x
      have hval : |‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * d x| ≤ η * ‖x‖ ^ 3 := by
        rw [abs_mul, abs_of_nonneg hw0]
        calc ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * |d x| ≤ ‖x‖ ^ 2 * (η * ‖x‖) := by gcongr
          _ = η * ‖x‖ ^ 3 := by ring
      have hder : ‖fderiv ℝ (fun y ↦ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) * d y) x‖ ≤ 3 * η * ‖x‖ ^ 2 := by
        rw [hfd]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw0]
        calc ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ‖fderiv ℝ d x‖ +
              |d x| * ‖fderiv ℝ (fun y : ℝ^2 ↦ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) x‖
            ≤ ‖x‖ ^ 2 * η + η * ‖x‖ * (2 * ‖x‖) := by gcongr
          _ = 3 * η * ‖x‖ ^ 2 := by ring
      have hsum : |‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * d x| +
          ‖x‖ * ‖fderiv ℝ (fun y ↦ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) * d y) x‖ ≤ 4 * η * ‖x‖ ^ 3 := by
        nlinarith [norm_nonneg x]
      have h3 : ‖x‖ ^ 3 = ‖x‖ ^ (3 : ℝ) := by norm_cast
      have hw1 : ‖x‖ ^ (-3 : ℝ) * ‖x‖ ^ 3 = 1 := by
        rw [h3, Real.rpow_neg hn.le, inv_mul_cancel₀ (by positivity)]
      have hw2 : ‖x‖ ^ (1 / 4 : ℝ) * ‖x‖ ^ 3 ≤ ρ ^ (13 / 4 : ℝ) := by
        rw [h3, ← Real.rpow_add hn]
        norm_num
        exact Real.rpow_le_rpow hn.le hxρ (by norm_num)
      calc jetWeight (1 / 4) x * (|‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * d x| +
            ‖x‖ * ‖fderiv ℝ (fun y ↦ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) * d y) x‖)
          ≤ jetWeight (1 / 4) x * (4 * η * ‖x‖ ^ 3) :=
            mul_le_mul_of_nonneg_left hsum (jetWeight_pos _ hn).le
        _ = 4 * η * (‖x‖ ^ (-3 : ℝ) * ‖x‖ ^ 3 + ‖x‖ ^ (1 / 4 : ℝ) * ‖x‖ ^ 3) := by
            unfold jetWeight
            ring
        _ ≤ 4 * (1 + ρ ^ (13 / 4 : ℝ)) * η := by
            rw [hw1]
            nlinarith
    · have hU : ∀ᶠ y in 𝓝 x, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) * d y = 0 := by
        filter_upwards [isOpen_upperHalfPlane.mem_nhds hx,
          (isOpen_lt continuous_const continuous_norm).mem_nhds hxρ] with y hy hyρ
        rw [hsupp y (le_of_lt (show 0 < y 1 from hy)) hyρ, mul_zero]
      have hfx : ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * d x = 0 := hU.self_of_nhds
      have hdx : fderiv ℝ (fun y ↦ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) * d y) x = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq
          (hU : (fun y ↦ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) * d y) =ᶠ[𝓝 x] fun _ ↦ 0)]
        exact fderiv_const_apply 0
      rw [hfx, hdx, abs_zero, norm_zero, mul_zero, add_zero, mul_zero]
      positivity

/-- **The strain by the first derivatives of the source**: there are `ν > 0` and `K ≥ 0` such
that, for every rescaled stream `Ψ` of `d` with support size `S` and `C_l(1 + S) < ν`, if `d` is
`C¹`, vanishes on the closed upper half-plane outside the disc of radius `ρ ≥ 1` and has
`‖Dd‖ ≤ η` on the closed disc of radius `ρ`, then `|u_x(Ψ)(0)| ≤ K (1 + ρ^{13/4}) η`, by
(6.107). It is used with the bound of the velocity functionals in `ScaleContinuity.lean`. Proof:
`w₂ d` is a small jet of size `≲ η` and `|d(y)| ≤ η |y|`, the two inputs of (6.107). -/
theorem exists_abs_rescaledStrain_le_of_fderiv :
    ∃ ν K : ℝ, 0 < ν ∧ 0 ≤ K ∧ ∀ ⦃c S ρ η : ℝ⦄ ⦃d Ψ : ℝ^2 → ℝ⦄,
      IsSupportedRescaledStream c S d Ψ → c * (1 + S) < ν → 1 ≤ ρ → 0 ≤ η →
      ContDiff ℝ 1 d → (∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → d x = 0) →
      (∀ y ∈ closedBall (0 : ℝ^2) ρ, ‖fderiv ℝ d y‖ ≤ η) →
      |rescaledStrain c Ψ| ≤ K * ((1 + ρ ^ (13 / 4 : ℝ)) * η) := by
  obtain ⟨ν, C, hν, -, hC, h⟩ := exists_abs_rescaledStrain_le
  have hK := sourceJetConstant_nonneg
  refine ⟨ν, C * (4 * sourceJetConstant + 1), hν, by positivity,
    fun c S ρ η d Ψ hS hcS hρ hη hd hsupp hbd ↦ ?_⟩
  obtain ⟨hlin, hsj⟩ := isSmallJet_weight_mul hρ hη hd hS.odd hsupp fun y hy _ ↦ hbd y hy
  have hρ0 : 0 ≤ ρ ^ (13 / 4 : ℝ) := by positivity
  set M := sourceJetConstant * (4 * (1 + ρ ^ (13 / 4 : ℝ)) * η) + η with hM
  have hsn : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * d x) ≤ ENNReal.ofReal M :=
    hsj.sourceNorm_le.trans (ENNReal.ofReal_le_ofReal (by rw [hM]; linarith))
  have hKδ : 0 ≤ sourceJetConstant * (4 * (1 + ρ ^ (13 / 4 : ℝ)) * η) := by positivity
  have hlin' : ∀ y : ℝ^2, 0 < y 1 → |d y| ≤ M * ‖y‖ := fun y hy ↦
    (hlin y hy.le).trans (mul_le_mul_of_nonneg_right (by rw [hM]; linarith) (norm_nonneg y))
  have hle : M ≤ (4 * sourceJetConstant + 1) * ((1 + ρ ^ (13 / 4 : ℝ)) * η) := by
    rw [hM]
    nlinarith [mul_nonneg hρ0 hη]
  calc |rescaledStrain c Ψ| ≤ C * M := (h hS hcS hsn hlin').1
    _ ≤ C * ((4 * sourceJetConstant + 1) * ((1 + ρ ^ (13 / 4 : ℝ)) * η)) :=
        mul_le_mul_of_nonneg_left hle hC
    _ = C * (4 * sourceJetConstant + 1) * ((1 + ρ ^ (13 / 4 : ℝ)) * η) := by ring

end Euler.BoundaryBlowup
