/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientFactorRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.AngularRows
public import Mathlib.Analysis.InnerProductSpace.Trace
import PDE.Fluid.NavierStokes.Nonuniqueness.ProfileScaling

/-!
# The gradient tables of a decaying field from ten factor values

The ten gradient factors `v < 10` of a decaying field are separable sums
`∑_l (∑_m c_{ml} β_m) τ_l` over one coefficient array (radial, overwritten polar, swirl), one of
the two `β` parts of `GradientFactorRows` and one of the seven angular parts
(`gradientFactorValue`); `gradientFactorRow` is the two-stage row of factor `v`. At every
`(β, θ)` the scaled gradient tables `8 s G_{ik}` are sums of the factor values, the entry `(1, 2)`
with the factor `cos θ` (`eight_mul_scale_mul_eval_gradientTrig`). The entry `(2, 2)` follows from
the vanishing trace of the derivative of a divergence-free field: `∑ᵢ G_{ii} = 0` on
`[0, π/2] × [0, π]` (`sum_eval_gradientTrig_diag_eq_zero`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open scoped RealInnerProductSpace

/-! ### The ten factors -/

/-- The coefficient array (`0` radial, `1` polar, `2` swirl) of the gradient factor `v`. -/
def gradFactorArray (v : ℕ) : ℕ := List.getD [0, 1, 2, 0, 1, 2, 1, 0, 2, 2] v 0

/-- The `β` part of the gradient factor `v`: the radial derivative mode (`false`) or the quotient
mode (`true`). -/
def gradFactorBeta (v : ℕ) : Bool := Nat.ble 3 v

/-- The angular kind of the gradient factor `v`. -/
def gradFactorAngular (v : ℕ) : ℕ := List.getD [0, 2, 4, 1, 2, 4, 3, 0, 6, 5] v 0

/-- The two-stage row of the gradient factor `v` at the `β` node `a`: data rows `rad`, `pol`,
`sw`, the biased `β` coefficients of `gradientBetaCoef` and the angular rows `Θ κ`. -/
def gradientFactorRow (N M L lit a w₁ w₂ P : ℕ) (rad pol sw : ℕ → ℕ) (Θ : ℕ → ℕ → ℕ)
    (v : ℕ) : ℕ :=
  twoStageRow w₁ L (cond (Nat.beq (gradFactorArray v) 1) (M + 1) M) (gradientOffset M)
    (gradientBetaCoef (gradFactorBeta v) N M lit a)
    (cond (Nat.beq (gradFactorArray v) 0) rad (cond (Nat.beq (gradFactorArray v) 1) pol sw))
    w₂ (P + 1) (Θ (gradFactorAngular v))

variable {M L : ℕ}

/-- The value of the gradient factor `v` of a field at the modes `A`, `Θ`. -/
def gradientFactorValue (B : DecayingCoefficients M L) (A Θ : Fin 2 → ℕ → ℝ) (v : ℕ) : ℝ :=
  cond (Nat.beq (gradFactorArray v) 0)
    (∑ l : Fin L, (∑ m : Fin M, B.radial m l * gradientBetaPart (gradFactorBeta v) A m) *
      angularPart L (gradFactorAngular v) Θ l)
    (cond (Nat.beq (gradFactorArray v) 1)
      (∑ l : Fin L, (∑ m : Fin (M + 1),
        B.overwrittenPolar m l * gradientBetaPart (gradFactorBeta v) A m) *
          angularPart L (gradFactorAngular v) Θ l)
      (∑ l : Fin L, (∑ m : Fin M, B.swirl m l * gradientBetaPart (gradFactorBeta v) A m) *
        angularPart L (gradFactorAngular v) Θ l))

namespace DecayingCoefficients

variable (B : DecayingCoefficients M L)

/-- Gradient factor 0 is eight times the radial-row contribution with radial gradient β weights. -/
theorem gradientFactorValue_zero (A Θ : Fin 2 → ℕ → ℝ) :
    gradientFactorValue B A Θ 0 =
    8 * ∑ l : Fin L, (∑ m : Fin M, B.radial m l * gradientRadialPart A m) * radialPart L Θ l := by
  rw [show gradientFactorValue B A Θ 0 = ∑ l : Fin L, (∑ m : Fin M,
    B.radial m l * (8 * gradientRadialPart A m)) * radialPart L Θ l from rfl, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← mul_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun m _ ↦ by ring

/-- Gradient factor 1 is eight times the overwritten-polar contribution with radial gradient β
weights. -/
theorem gradientFactorValue_one (A Θ : Fin 2 → ℕ → ℝ) :
    gradientFactorValue B A Θ 1 =
    8 * ∑ l : Fin L, (∑ m : Fin (M + 1), B.overwrittenPolar m l * gradientRadialPart A m) *
      polarPart L Θ l := by
  rw [show gradientFactorValue B A Θ 1 = ∑ l : Fin L, (∑ m : Fin (M + 1),
    B.overwrittenPolar m l * (8 * gradientRadialPart A m)) * polarPart L Θ l from rfl, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← mul_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun m _ ↦ by ring

/-- Gradient factor 2 is eight times the swirl contribution with radial gradient β weights. -/
theorem gradientFactorValue_two (A Θ : Fin 2 → ℕ → ℝ) :
    gradientFactorValue B A Θ 2 =
    8 * ∑ l : Fin L, (∑ m : Fin M, B.swirl m l * gradientRadialPart A m) * swirlPart Θ l := by
  rw [show gradientFactorValue B A Θ 2 = ∑ l : Fin L, (∑ m : Fin M,
    B.swirl m l * (8 * gradientRadialPart A m)) * swirlPart Θ l from rfl, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← mul_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun m _ ↦ by ring

/-- Gradient factor 3 is eight times the radial angular-derivative contribution with quotient β
weights. -/
theorem gradientFactorValue_three (A Θ : Fin 2 → ℕ → ℝ) :
    gradientFactorValue B A Θ 3 =
    8 * ∑ l : Fin L, (∑ m : Fin M, B.radial m l * gradientQuotPart A m) * radialDθPart L Θ l := by
  rw [show gradientFactorValue B A Θ 3 = ∑ l : Fin L, (∑ m : Fin M,
    B.radial m l * (8 * gradientQuotPart A m)) * radialDθPart L Θ l from rfl, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← mul_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun m _ ↦ by ring

/-- Gradient factor 4 is eight times the polar angular contribution with quotient β weights. -/
theorem gradientFactorValue_four (A Θ : Fin 2 → ℕ → ℝ) :
    gradientFactorValue B A Θ 4 =
    8 * ∑ l : Fin L, (∑ m : Fin (M + 1), B.overwrittenPolar m l * gradientQuotPart A m) *
      polarPart L Θ l := by
  rw [show gradientFactorValue B A Θ 4 = ∑ l : Fin L, (∑ m : Fin (M + 1),
    B.overwrittenPolar m l * (8 * gradientQuotPart A m)) * polarPart L Θ l from rfl, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← mul_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun m _ ↦ by ring

/-- Gradient factor 5 is eight times the swirl angular contribution with quotient β weights. -/
theorem gradientFactorValue_five (A Θ : Fin 2 → ℕ → ℝ) :
    gradientFactorValue B A Θ 5 =
    8 * ∑ l : Fin L, (∑ m : Fin M, B.swirl m l * gradientQuotPart A m) * swirlPart Θ l := by
  rw [show gradientFactorValue B A Θ 5 = ∑ l : Fin L, (∑ m : Fin M,
    B.swirl m l * (8 * gradientQuotPart A m)) * swirlPart Θ l from rfl, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← mul_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun m _ ↦ by ring

/-- Gradient factor 6 is eight times the polar angular-derivative contribution with quotient β
weights. -/
theorem gradientFactorValue_six (A Θ : Fin 2 → ℕ → ℝ) :
    gradientFactorValue B A Θ 6 =
    8 * ∑ l : Fin L, (∑ m : Fin (M + 1), B.overwrittenPolar m l * gradientQuotPart A m) *
      polarDθPart L Θ l := by
  rw [show gradientFactorValue B A Θ 6 = ∑ l : Fin L, (∑ m : Fin (M + 1),
    B.overwrittenPolar m l * (8 * gradientQuotPart A m)) * polarDθPart L Θ l from rfl, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← mul_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun m _ ↦ by ring

/-- Gradient factor 7 is eight times the radial angular contribution with quotient β weights. -/
theorem gradientFactorValue_seven (A Θ : Fin 2 → ℕ → ℝ) :
    gradientFactorValue B A Θ 7 =
    8 * ∑ l : Fin L, (∑ m : Fin M, B.radial m l * gradientQuotPart A m) * radialPart L Θ l := by
  rw [show gradientFactorValue B A Θ 7 = ∑ l : Fin L, (∑ m : Fin M,
    B.radial m l * (8 * gradientQuotPart A m)) * radialPart L Θ l from rfl, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← mul_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun m _ ↦ by ring

/-- Gradient factor 8 is eight times the sine-divided swirl contribution with quotient β weights. -/
theorem gradientFactorValue_eight (A Θ : Fin 2 → ℕ → ℝ) :
    gradientFactorValue B A Θ 8 =
    8 * ∑ l : Fin L, (∑ m : Fin M, B.swirl m l * gradientQuotPart A m) * swirlDivSinPart Θ l := by
  rw [show gradientFactorValue B A Θ 8 = ∑ l : Fin L, (∑ m : Fin M,
    B.swirl m l * (8 * gradientQuotPart A m)) * swirlDivSinPart Θ l from rfl, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← mul_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun m _ ↦ by ring

/-- Gradient factor 9 is eight times the swirl angular-derivative contribution with quotient β
weights. -/
theorem gradientFactorValue_nine (A Θ : Fin 2 → ℕ → ℝ) :
    gradientFactorValue B A Θ 9 =
    8 * ∑ l : Fin L, (∑ m : Fin M, B.swirl m l * gradientQuotPart A m) * swirlDθPart Θ l := by
  rw [show gradientFactorValue B A Θ 9 = ∑ l : Fin L, (∑ m : Fin M,
    B.swirl m l * (8 * gradientQuotPart A m)) * swirlDθPart Θ l from rfl, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← mul_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun m _ ↦ by ring

/-- **The scaled gradient tables from the factor values.** -/
theorem eight_mul_scale_mul_eval_gradientTrig (hs : B.scale ≠ 0) (β θ : ℝ) :
    let V := gradientFactorValue B (trigModes β) (trigModes θ)
    8 * B.scale * (B.gradientTrig 0 0).eval β θ = V 0 ∧
    8 * B.scale * (B.gradientTrig 0 1).eval β θ = V 3 - V 4 ∧
    8 * B.scale * (B.gradientTrig 0 2).eval β θ = -V 5 ∧
    8 * B.scale * (B.gradientTrig 1 0).eval β θ = V 1 ∧
    8 * B.scale * (B.gradientTrig 1 1).eval β θ = V 6 + V 7 ∧
    8 * B.scale * (B.gradientTrig 1 2).eval β θ = -(Real.cos θ * V 8) ∧
    8 * B.scale * (B.gradientTrig 2 0).eval β θ = V 2 ∧
    8 * B.scale * (B.gradientTrig 2 1).eval β θ = V 9 := by
  intro V
  simp only [V, gradientFactorValue_zero, gradientFactorValue_one, gradientFactorValue_two,
    gradientFactorValue_three, gradientFactorValue_four, gradientFactorValue_five,
    gradientFactorValue_six, gradientFactorValue_seven, gradientFactorValue_eight,
    gradientFactorValue_nine, eval_eq_approxEval, approxEval_gradientTrig_zero_zero,
    approxEval_gradientTrig_zero_one, approxEval_gradientTrig_zero_two,
    approxEval_gradientTrig_one_zero, approxEval_gradientTrig_one_one,
    approxEval_gradientTrig_one_two, approxEval_gradientTrig_two_zero,
    approxEval_gradientTrig_two_one, swirlDivSinPart_mulModes_trigModes]
  have h8 : ∀ x : ℝ, 8 * B.scale * (B.scale⁻¹ * x) = 8 * x := fun x ↦ by
    field_simp
  refine ⟨h8 _, ?_, ?_, h8 _, ?_, ?_, h8 _, h8 _⟩
  · rw [h8]; ring
  · rw [neg_mul_eq_mul_neg, h8]; ring
  · rw [h8]; ring
  · have : ∀ l : Fin L, (∑ m : Fin M, B.swirl m l * gradientQuotPart (trigModes β) m) *
        (Real.cos θ * swirlDivSinPart (trigModes θ) l) = Real.cos θ *
        ((∑ m : Fin M, B.swirl m l * gradientQuotPart (trigModes β) m) *
          swirlDivSinPart (trigModes θ) l) := fun l ↦ by ring
    rw [sum_congr rfl fun l _ ↦ this l, ← mul_sum, neg_mul_eq_mul_neg, h8]
    ring

/-! ### The vanishing trace -/

private theorem sum_inner_frame_apply (T : ℝ^3 →L[ℝ] ℝ^3) (θ φ : ℝ) :
    ∑ i, ⟪frame θ φ i, T (frame θ φ i)⟫ = ∑ i : Fin 3, T (EuclideanSpace.single i 1) i := by
  have h1 := LinearMap.trace_eq_sum_inner (T : ℝ^3 →ₗ[ℝ] ℝ^3) (frameBasis θ φ)
  have h2 := LinearMap.trace_eq_sum_inner (T : ℝ^3 →ₗ[ℝ] ℝ^3)
    (EuclideanSpace.basisFun (Fin 3) ℝ)
  simp only [frameBasis_apply, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe] at h1 h2
  rw [← h1, h2]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.inner_single_left]
  simp

/-- The trace of the gradient tables. -/
def gradientTrace (p : ℝ × ℝ) : ℝ := ∑ i, (B.gradientTrig i i).eval p.1 p.2

/-- The trace of the trigonometric gradient matrix is continuous in both compactified
coordinates. -/
theorem continuous_gradientTrace : Continuous B.gradientTrace :=
  continuous_finsetSum _ fun i _ ↦ (B.gradientTrig i i).continuous_eval

/-- For a positive spatial scale, the gradient trace vanishes on the open compactified coordinate
domain. -/
theorem gradientTrace_eq_zero_of_mem_Ioo (hs : 0 < B.scale) {β θ : ℝ}
    (hβ : β ∈ Set.Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    B.gradientTrace (β, θ) = 0 := by
  have hx : point (B.scale * Real.tan β) θ 0 ≠ 0 := point_ne_zero (mul_tan_pos hs hβ) θ 0
  have h : ∀ i, (B.gradientTrig i i).eval β θ = ⟪frame θ 0 i, fderiv ℝ B.cartesianVelocity
      (point (B.scale * Real.tan β) θ 0) (frame θ 0 i)⟫ := fun i ↦
    (B.inner_frame_fderiv_cartesianVelocity_point hs hβ hθ 0 i i).symm
  have hd := (B.contDiffAt_cartesianVelocity hx).differentiableAt (by simp)
  change ∑ i, (B.gradientTrig i i).eval β θ = 0
  rw [sum_congr rfl fun i _ ↦ h i, sum_inner_frame_apply, ← divergence_eq_sum_fderiv hd]
  exact B.divergence_cartesianVelocity hx

/-- **The vanishing trace.** The diagonal of the gradient tables of a decaying field sums to zero
on `[0, π/2] × [0, π]`, by the divergence of the field off the origin and continuity. -/
theorem sum_eval_gradientTrig_diag_eq_zero (hs : 0 < B.scale) {β θ : ℝ}
    (hβ : β ∈ Set.Icc 0 (Real.pi / 2)) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    ∑ i, (B.gradientTrig i i).eval β θ = 0 := by
  have hbox : Set.Ioo 0 (Real.pi / 2) ×ˢ Set.Ioo 0 Real.pi ⊆ {p | B.gradientTrace p = 0} :=
    fun p hp ↦ B.gradientTrace_eq_zero_of_mem_Ioo hs hp.1 hp.2
  have hcl := closure_minimal hbox (isClosed_eq B.continuous_gradientTrace continuous_const)
  have h0 : (0 : ℝ) ≠ Real.pi / 2 := (div_pos Real.pi_pos two_pos).ne
  rw [closure_prod_eq, closure_Ioo h0, closure_Ioo Real.pi_pos.ne] at hcl
  have h := hcl (Set.mk_mem_prod hβ hθ)
  rw [Set.mem_ofPred_eq, gradientTrace] at h
  exact h

/-- The entry `(2, 2)` on `[0, π/2] × [0, π]`. -/
theorem eight_mul_scale_mul_eval_gradientTrig_two_two (hs : 0 < B.scale) {β θ : ℝ}
    (hβ : β ∈ Set.Icc 0 (Real.pi / 2)) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    8 * B.scale * (B.gradientTrig 2 2).eval β θ =
      -(gradientFactorValue B (trigModes β) (trigModes θ) 0 +
        gradientFactorValue B (trigModes β) (trigModes θ) 6 +
        gradientFactorValue B (trigModes β) (trigModes θ) 7) := by
  have htr := B.sum_eval_gradientTrig_diag_eq_zero hs hβ hθ
  obtain ⟨h00, -, -, -, h11, -, -, -⟩ := B.eight_mul_scale_mul_eval_gradientTrig hs.ne' β θ
  rw [Fin.sum_univ_three] at htr
  linear_combination 8 * B.scale * htr - h00 - h11

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
