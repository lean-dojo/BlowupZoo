/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientTrig

/-!
# Equatorial symmetry of the gradient tables

The radial and azimuthal velocity tables are even and the polar table is odd about the equator
`θ = π/2`, so the frame matrix of the velocity derivative changes sign exactly in the entries
with one polar index: `G i j (β, π - θ) = ε i ε j G i j (β, θ)` with `ε = (1, -1, 1)`
(`gradientTrig_eval_pi_sub`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2

namespace CandidateCoefficients

variable {M L : ℕ} (B : CandidateCoefficients M L)

/-- The equatorial sign of the frame direction `i`: `-1` for the polar direction. -/
def equatorialSign (i : Fin 3) : ℝ := if i = 1 then -1 else 1

private theorem gradientTrig_supports :
    (∀ j k l, B.radialTrig.coeff 0 j k l = 0) ∧ (∀ j k l, B.polarTrig.coeff 0 j k l = 0) ∧
    (∀ j k l, B.swirlTrig.coeff 0 j k l = 0) ∧ (∀ i k l, B.swirlTrig.coeff i 0 k l = 0) ∧
    (∀ i k l, (divSinβ B.polarTrig).coeff i 0 k l = 0) ∧
    (∀ i k l, (divSinβ B.swirlTrig).coeff i 0 k l = 0) :=
  ⟨B.radialTrig_coeff_cos_β, B.polarTrig_coeff_cos_β, B.swirlTrig_coeff_cos_β,
    B.swirlTrig_coeff_cos_θ,
    coeff_divSinβ_of_coeff_one fun k l ↦ B.polarTrig_coeff_cos_θ 1 k l,
    coeff_divSinβ_of_coeff_one fun k l ↦ B.swirlTrig_coeff_cos_θ 1 k l⟩

private theorem parityAtθ_cos_cos {Mβ Mθ : ℕ} {e : Bool} {X : TrigPoly2 Mβ Mθ ℝ}
    (h : ParityAtθ (Real.pi / 2) e X) :
    ParityAtθ (Real.pi / 2) e ((cosβ : TrigPoly2 1 0 ℝ).mul ((cosβ : TrigPoly2 1 0 ℝ).mul X)) :=
  (parityAtθ_cosβ _).mul (g := e) ((parityAtθ_cosβ _).mul (g := e) h (by cases e <;> rfl))
    (by cases e <;> rfl)

private theorem parityAtθ_radialDerivative {Mβ Mθ : ℕ} {e : Bool} {X : TrigPoly2 Mβ Mθ ℝ}
    (h : ParityAtθ (Real.pi / 2) e X) :
    ParityAtθ (Real.pi / 2) e
      ((cosβ : TrigPoly2 1 0 ℝ).mul X.dβ - (sinβ : TrigPoly2 1 0 ℝ).mul X) :=
  ((parityAtθ_cosβ _).mul (g := e) h.dβ (by cases e <;> rfl)).sub
    ((parityAtθ_sinβ _).mul (g := e) h (by cases e <;> rfl))

/-- About the equator the gradient entries with exactly one polar index are odd, the others
even. -/
theorem gradientTrig_parityAtθ_pi_div_two (i j : Fin 3) :
    (B.gradientTrig i j).ParityAtθ (Real.pi / 2) ((i == 1) == (j == 1)) := by
  obtain ⟨s0, s1, s2, t2, u1, u2⟩ := B.gradientTrig_supports
  have h0 := parityAtθ_true_iff.mpr B.radialTrig_isEvenAtθ_pi_div_two
  have h1 := parityAtθ_false_iff.mpr B.polarTrig_isOddAtθ_pi_div_two
  have h2 := parityAtθ_true_iff.mpr B.swirlTrig_isEvenAtθ_pi_div_two
  have q0 := h0.divSinβ s0
  have q1 := h1.divSinβ s1
  have q2 := h2.divSinβ s2
  fin_cases i <;> fin_cases j <;>
    simp only [gradientTrig, CompactifiedTrig.gradient, CompactifiedTrig.swirlDivSinβθ,
      CompactifiedTrig.polarDivSinβθ, velocityTrig, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.isValue, beq_self_eq_true, Fin.reduceBEq]
  · exact ((parityAtθ_cos_cos (parityAtθ_radialDerivative h0)).resize (by omega)
      (by omega)).smul _
  · exact ((parityAtθ_cos_cos ((q0.dθ rfl).sub q1)).resize (by omega) (by omega)).smul _
  · exact ((parityAtθ_cos_cos q2).resize (by omega) (by omega)).smul _
  · exact ((parityAtθ_cos_cos (parityAtθ_radialDerivative h1)).resize (by omega)
      (by omega)).smul _
  · exact ((parityAtθ_cos_cos ((q1.dθ rfl).add q0)).resize (by omega) (by omega)).smul _
  · exact ((parityAtθ_cos_cos
      (parityAtθ_pi_div_two_cosθ.mul (q2.divSinθ_pi_div_two u2) rfl)).resize
        (by omega) (by omega)).smul _
  · exact ((parityAtθ_cos_cos (parityAtθ_radialDerivative h2)).resize (by omega)
      (by omega)).smul _
  · exact ((parityAtθ_cos_cos (q2.dθ rfl)).resize (by omega) (by omega)).smul _
  · exact (((parityAtθ_cos_cos q0).resize (by omega) (by omega)).add
      ((parityAtθ_cos_cos (parityAtθ_pi_div_two_cosθ.mul (q1.divSinθ_pi_div_two u1) rfl)).resize
        (by omega) (by omega))).smul _

/-- The equatorial reflection of the gradient entries. -/
theorem gradientTrig_eval_pi_sub (i j : Fin 3) (β θ : ℝ) :
    (B.gradientTrig i j).eval β (Real.pi - θ) =
      equatorialSign i * equatorialSign j * (B.gradientTrig i j).eval β θ := by
  have h := B.gradientTrig_parityAtθ_pi_div_two i j β θ
  rw [show 2 * (Real.pi / 2) - θ = Real.pi - θ by ring] at h
  rw [h]
  fin_cases i <;> fin_cases j <;> simp [equatorialSign]

end CandidateCoefficients

end NavierStokes.SpectralProfile
