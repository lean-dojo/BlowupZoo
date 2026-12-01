/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CandidateTrig
import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Parity

/-!
# The compactified residual of a candidate as trigonometric tables

`residualTrig c` is the table `CompactifiedTrig.residual` of the candidate's velocity and
pressure tables: the frame component `c` (radial, polar, azimuthal) of the stationary residual
`E = -(U + x·∇U)/2 + (U·∇)U - ΔU - ∇P` (stored pressure `P`) weighted by `sin β / cos² β`, a
trigonometric polynomial of degree `(4M + 10, 4L + 10)`. Its value is the sum of the values of the
drift, convection, Laplacian and pressure tables (`eval_residualTrig`), each written out by
`CompactifiedTrig.eval_drift` and the other value lemmas.

The residual tables are even in `β` about `0` and odd about `π/2`; in `θ` the radial table is even
about `0` and `π/2`, the polar table odd about both, and the swirl table odd about `0` and even
about `π/2` (`residualTrig_parity`). These are the hypotheses of the exact quadrant rule
`TrigPoly2.integral_integral_sum_sq_mul_sin_eq_rule`; the squares are symmetric about the equator
(`sq_eval_residualTrig_pi_sub`). The parities follow from those of the four base tables by
`trig_parity`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CompactifiedTrig

variable {M L : ℕ}

namespace CandidateCoefficients

variable (B : CandidateCoefficients M L)

/-- The frame components of the compactified stationary residual
`(sin β / cos² β) E(s tan β ω)` as tables in `(β, θ)`, in the order radial, polar, azimuthal.
The coefficients are real because those of `B` are. -/
def residualTrig : Fin 3 → TrigPoly2 (4 * M + 10) (4 * L + 10) ℝ :=
  CompactifiedTrig.residual B.scale B.velocityTrig B.pressureTrig

/-- The value of a residual table is the drift plus the convection minus the Laplacian and the
pressure gradient. -/
theorem eval_residualTrig (c : Fin 3) (β θ : ℝ) : (B.residualTrig c).eval β θ =
    (drift B.velocityTrig c : TrigPoly2 (4 * M + 10) (4 * L + 10) ℝ).eval β θ +
      (convection B.scale B.velocityTrig B.velocityTrig c :
        TrigPoly2 (4 * M + 10) (4 * L + 10) ℝ).eval β θ -
      (radialLaplacian B.scale B.velocityTrig c : TrigPoly2 (4 * M + 10) (4 * L + 10) ℝ).eval β θ -
      (angularLaplacian B.scale B.velocityTrig c :
        TrigPoly2 (4 * M + 10) (4 * L + 10) ℝ).eval β θ -
      (pressureGradient B.scale B.pressureTrig c :
        TrigPoly2 (4 * M + 10) (4 * L + 10) ℝ).eval β θ := by
  simp only [residualTrig, CompactifiedTrig.residual, eval_add, eval_sub]

/-! ### Parities -/

private theorem residualTrig_supports :
    (∀ j k l, B.radialTrig.coeff 0 j k l = 0) ∧ (∀ j k l, B.polarTrig.coeff 0 j k l = 0) ∧
    (∀ j k l, B.swirlTrig.coeff 0 j k l = 0) ∧ (∀ i k l, B.swirlTrig.coeff i 0 k l = 0) ∧
    (∀ i k l, (divSinβ B.radialTrig).dθ.coeff i 0 k l = 0) ∧
    (∀ i k l, (divSinβ B.polarTrig).coeff i 0 k l = 0) ∧
    (∀ i k l, (divSinβ B.swirlTrig).coeff i 0 k l = 0) :=
  ⟨B.radialTrig_coeff_cos_β, B.polarTrig_coeff_cos_β, B.swirlTrig_coeff_cos_β,
    B.swirlTrig_coeff_cos_θ,
    coeff_dθ_zero_of_coeff_one
      (coeff_divSinβ_of_coeff_one fun k l ↦ B.radialTrig_coeff_sin_θ 1 k l),
    coeff_divSinβ_of_coeff_one fun k l ↦ B.polarTrig_coeff_cos_θ 1 k l,
    coeff_divSinβ_of_coeff_one fun k l ↦ B.swirlTrig_coeff_cos_θ 1 k l⟩

/-- The residual tables are even in `β` about `0`. -/
theorem residualTrig_parityAtβ_zero (c : Fin 3) : (B.residualTrig c).ParityAtβ 0 true := by
  obtain ⟨s0, s1, s2, t2, u0, u1, u2⟩ := B.residualTrig_supports
  have h0 := parityAtβ_false_iff.mpr B.radialTrig_isOddAtβ_zero
  have h1 := parityAtβ_false_iff.mpr B.polarTrig_isOddAtβ_zero
  have h2 := parityAtβ_false_iff.mpr B.swirlTrig_isOddAtβ_zero
  have hP := parityAtβ_true_iff.mpr B.pressureTrig_isEvenAtβ_zero
  fin_cases c <;>
    simp only [residualTrig, CompactifiedTrig.residual, drift, convection, radialLaplacian,
      angularLaplacian, pressureGradient, swirlDivSinθ, radialDθDivSinβθ, polarDivSinβθ,
      swirlDivSinβθ, velocityTrig, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] <;>
    trig_parity

/-- The residual tables are odd in `β` about `π/2`. -/
theorem residualTrig_parityAtβ_pi_div_two (c : Fin 3) :
    (B.residualTrig c).ParityAtβ (Real.pi / 2) false := by
  obtain ⟨s0, s1, s2, t2, u0, u1, u2⟩ := B.residualTrig_supports
  have h0 := parityAtβ_true_iff.mpr B.radialTrig_isEvenAtβ_pi_div_two
  have h1 := parityAtβ_true_iff.mpr B.polarTrig_isEvenAtβ_pi_div_two
  have h2 := parityAtβ_true_iff.mpr B.swirlTrig_isEvenAtβ_pi_div_two
  have hP := parityAtβ_false_iff.mpr B.pressureTrig_isOddAtβ_pi_div_two
  fin_cases c <;>
    simp only [residualTrig, CompactifiedTrig.residual, drift, convection, radialLaplacian,
      angularLaplacian, pressureGradient, swirlDivSinθ, radialDθDivSinβθ, polarDivSinβθ,
      swirlDivSinβθ, velocityTrig, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] <;>
    trig_parity

/-- In `θ` about `0` the radial residual table is even and the polar and swirl tables are odd. -/
theorem residualTrig_parityAtθ_zero :
    (B.residualTrig 0).ParityAtθ 0 true ∧ (B.residualTrig 1).ParityAtθ 0 false ∧
      (B.residualTrig 2).ParityAtθ 0 false := by
  obtain ⟨s0, s1, s2, t2, u0, u1, u2⟩ := B.residualTrig_supports
  have h0 := parityAtθ_true_iff.mpr B.radialTrig_isEvenAtθ_zero
  have h1 := parityAtθ_false_iff.mpr B.polarTrig_isOddAtθ_zero
  have h2 := parityAtθ_false_iff.mpr B.swirlTrig_isOddAtθ_zero
  have hP := parityAtθ_true_iff.mpr B.pressureTrig_isEvenAtθ_zero
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [residualTrig, CompactifiedTrig.residual, drift, convection, radialLaplacian,
      angularLaplacian, pressureGradient, swirlDivSinθ, radialDθDivSinβθ, polarDivSinβθ,
      swirlDivSinβθ, velocityTrig, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

/-- In `θ` about `π/2` the radial and swirl residual tables are even and the polar table is
odd. -/
theorem residualTrig_parityAtθ_pi_div_two :
    (B.residualTrig 0).ParityAtθ (Real.pi / 2) true ∧
      (B.residualTrig 1).ParityAtθ (Real.pi / 2) false ∧
      (B.residualTrig 2).ParityAtθ (Real.pi / 2) true := by
  obtain ⟨s0, s1, s2, t2, u0, u1, u2⟩ := B.residualTrig_supports
  have h0 := parityAtθ_true_iff.mpr B.radialTrig_isEvenAtθ_pi_div_two
  have h1 := parityAtθ_false_iff.mpr B.polarTrig_isOddAtθ_pi_div_two
  have h2 := parityAtθ_true_iff.mpr B.swirlTrig_isEvenAtθ_pi_div_two
  have hP := parityAtθ_true_iff.mpr B.pressureTrig_isEvenAtθ_pi_div_two
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [residualTrig, CompactifiedTrig.residual, drift, convection, radialLaplacian,
      angularLaplacian, pressureGradient, swirlDivSinθ, radialDθDivSinβθ, polarDivSinβθ,
      swirlDivSinβθ, velocityTrig, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

/-- Every residual table is even or odd about `0` and about `π/2` in each variable, the
hypotheses of the exact quadrant rule `TrigPoly2.integral_integral_sum_sq_mul_sin_eq_rule`. -/
theorem residualTrig_parity (c : Fin 3) :
    ((B.residualTrig c).IsEvenAtβ 0 ∨ (B.residualTrig c).IsOddAtβ 0) ∧
    ((B.residualTrig c).IsEvenAtβ (Real.pi / 2) ∨ (B.residualTrig c).IsOddAtβ (Real.pi / 2)) ∧
    ((B.residualTrig c).IsEvenAtθ 0 ∨ (B.residualTrig c).IsOddAtθ 0) ∧
    ((B.residualTrig c).IsEvenAtθ (Real.pi / 2) ∨ (B.residualTrig c).IsOddAtθ (Real.pi / 2)) := by
  obtain ⟨z0, z1, z2⟩ := B.residualTrig_parityAtθ_zero
  obtain ⟨p0, p1, p2⟩ := B.residualTrig_parityAtθ_pi_div_two
  refine ⟨Or.inl (parityAtβ_true_iff.mp (B.residualTrig_parityAtβ_zero c)),
    Or.inr (parityAtβ_false_iff.mp (B.residualTrig_parityAtβ_pi_div_two c)), ?_, ?_⟩ <;>
    fin_cases c
  · exact Or.inl (parityAtθ_true_iff.mp z0)
  · exact Or.inr (parityAtθ_false_iff.mp z1)
  · exact Or.inr (parityAtθ_false_iff.mp z2)
  · exact Or.inl (parityAtθ_true_iff.mp p0)
  · exact Or.inr (parityAtθ_false_iff.mp p1)
  · exact Or.inl (parityAtθ_true_iff.mp p2)

/-- The squared residual tables are symmetric about the equator. -/
theorem sq_eval_residualTrig_pi_sub (c : Fin 3) (β θ : ℝ) :
    (B.residualTrig c).eval β (Real.pi - θ) ^ 2 = (B.residualTrig c).eval β θ ^ 2 := by
  have h : Real.pi - θ = 2 * (Real.pi / 2) - θ := by ring
  rw [h]
  rcases (B.residualTrig_parity c).2.2.2 with he | ho
  · rw [he β θ]
  · rw [ho β θ, neg_sq]

end CandidateCoefficients

end NavierStokes.SpectralProfile
