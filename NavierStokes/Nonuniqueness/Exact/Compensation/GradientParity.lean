/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientSymmetry

/-!
# The parities of the frame matrix of the velocity derivative

## Motivation

A bound of a table on the plane from its values on the quarter period `[0, π/2]²` needs the
reflections of the table at `0` and at `π/2` in both variables. Level 8 has the reflection of
the gradient tables at the equator. Which parities do they have at `β = 0`, at `β = π/2` and
at the axis `θ = 0`?

## The idea

The three velocity tables are odd in `β` about `0` and even about `π/2`; in `θ` about `0` the
radial table is even and the other two are odd. Every entry of the gradient is `cos² β` times
a combination of derivatives and quotients by `sin β` and `sin θ` of these tables, and each of
these operations has a rule for the parity. In `β` every entry comes out even at both ends:
the frame matrix depends on `β` through `cos(2kβ)` only. About the axis an entry is even when
none or both of its indices are the radial one.

## Main results

All for every candidate (scope: all).

* `CandidateCoefficients.gradientTrig_parityAtβ_zero`,
  `gradientTrig_parityAtβ_pi_div_two`: every entry is even in `β` about `0` and about `π/2`.
* `CandidateCoefficients.gradientTrig_parityAtθ_zero`: the entry `(i, j)` is even in `θ` about
  `0` when `(i = 0) = (j = 0)`, and odd otherwise.

## Relations

`CandidateCoefficients.gradientTrig_parityAtθ_pi_div_two` (level 8,
`Profile/GradientSymmetry.lean`) is the fourth parity, and the proofs follow it. The rules are
PDEAtlas's `TrigPoly2.ParityAtβ`, `ParityAtθ` lemmas. `Compensation/GradientNodes.lean` uses the
four for the symmetric part.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2

variable {M L : ℕ}

namespace CandidateCoefficients

variable (B : CandidateCoefficients M L)

/-- Two factors `cos β` keep a parity in `θ`. -/
private theorem parityAtθ_cos_cos {Mβ Mθ : ℕ} {a : ℝ} {e : Bool} {X : TrigPoly2 Mβ Mθ ℝ}
    (h : ParityAtθ a e X) :
    ParityAtθ a e ((cosβ : TrigPoly2 1 0 ℝ).mul ((cosβ : TrigPoly2 1 0 ℝ).mul X)) :=
  (parityAtθ_cosβ _).mul (g := e) ((parityAtθ_cosβ _).mul (g := e) h (by cases e <;> rfl))
    (by cases e <;> rfl)

/-- The radial derivative `cos β ∂β X - sin β X` keeps a parity in `θ`. -/
private theorem parityAtθ_radialDerivative {Mβ Mθ : ℕ} {a : ℝ} {e : Bool}
    {X : TrigPoly2 Mβ Mθ ℝ} (h : ParityAtθ a e X) :
    ParityAtθ a e ((cosβ : TrigPoly2 1 0 ℝ).mul X.dβ - (sinβ : TrigPoly2 1 0 ℝ).mul X) :=
  ((parityAtθ_cosβ _).mul (g := e) h.dβ (by cases e <;> rfl)).sub
    ((parityAtθ_sinβ _).mul (g := e) h (by cases e <;> rfl))

/-- Two factors `cos β` keep a parity in `β` about `0`. -/
private theorem parityAtβ_zero_cos_cos {Mβ Mθ : ℕ} {e : Bool} {X : TrigPoly2 Mβ Mθ ℝ}
    (h : ParityAtβ 0 e X) :
    ParityAtβ 0 e ((cosβ : TrigPoly2 1 0 ℝ).mul ((cosβ : TrigPoly2 1 0 ℝ).mul X)) :=
  parityAtβ_zero_cosβ.mul (g := e) (parityAtβ_zero_cosβ.mul (g := e) h (by cases e <;> rfl))
    (by cases e <;> rfl)

/-- The radial derivative of a table that is odd in `β` about `0` is even about `0`. -/
private theorem parityAtβ_zero_radialDerivative {Mβ Mθ : ℕ} {X : TrigPoly2 Mβ Mθ ℝ}
    (h : ParityAtβ 0 false X) :
    ParityAtβ 0 true ((cosβ : TrigPoly2 1 0 ℝ).mul X.dβ - (sinβ : TrigPoly2 1 0 ℝ).mul X) :=
  (parityAtβ_zero_cosβ.mul (g := true) (h.dβ rfl) rfl).sub
    (parityAtβ_zero_sinβ.mul (g := true) h rfl)

/-- Two factors `cos β` keep a parity in `β` about `π/2`. -/
private theorem parityAtβ_pi_div_two_cos_cos {Mβ Mθ : ℕ} {e : Bool} {X : TrigPoly2 Mβ Mθ ℝ}
    (h : ParityAtβ (Real.pi / 2) e X) :
    ParityAtβ (Real.pi / 2) e
      ((cosβ : TrigPoly2 1 0 ℝ).mul ((cosβ : TrigPoly2 1 0 ℝ).mul X)) :=
  parityAtβ_pi_div_two_cosβ.mul (g := e)
    (parityAtβ_pi_div_two_cosβ.mul (g := !e) h (by cases e <;> rfl)) (by cases e <;> rfl)

/-- The radial derivative of a table that is even in `β` about `π/2` is even about `π/2`. -/
private theorem parityAtβ_pi_div_two_radialDerivative {Mβ Mθ : ℕ} {X : TrigPoly2 Mβ Mθ ℝ}
    (h : ParityAtβ (Real.pi / 2) true X) :
    ParityAtβ (Real.pi / 2) true
      ((cosβ : TrigPoly2 1 0 ℝ).mul X.dβ - (sinβ : TrigPoly2 1 0 ℝ).mul X) :=
  (parityAtβ_pi_div_two_cosβ.mul (g := true) (h.dβ rfl) rfl).sub
    (parityAtβ_pi_div_two_sinβ.mul (g := true) h rfl)

/-- **Every entry of the gradient tables is even in `β` about `0`.** -/
theorem gradientTrig_parityAtβ_zero (i j : Fin 3) : (B.gradientTrig i j).ParityAtβ 0 true := by
  have h0 := parityAtβ_false_iff.mpr B.radialTrig_isOddAtβ_zero
  have h1 := parityAtβ_false_iff.mpr B.polarTrig_isOddAtβ_zero
  have h2 := parityAtβ_false_iff.mpr B.swirlTrig_isOddAtβ_zero
  have q0 := parityAtβ_zero_divSinβ B.radialTrig
  have q1 := parityAtβ_zero_divSinβ B.polarTrig
  have q2 := parityAtβ_zero_divSinβ B.swirlTrig
  have u1 : ∀ i k l, (divSinβ B.polarTrig).coeff i 0 k l = 0 :=
    coeff_divSinβ_of_coeff_one fun k l ↦ B.polarTrig_coeff_cos_θ 1 k l
  have u2 : ∀ i k l, (divSinβ B.swirlTrig).coeff i 0 k l = 0 :=
    coeff_divSinβ_of_coeff_one fun k l ↦ B.swirlTrig_coeff_cos_θ 1 k l
  fin_cases i <;> fin_cases j <;>
    simp only [gradientTrig, CompactifiedTrig.gradient, CompactifiedTrig.swirlDivSinβθ,
      CompactifiedTrig.polarDivSinβθ, velocityTrig, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.isValue]
  · exact ((parityAtβ_zero_cos_cos (parityAtβ_zero_radialDerivative h0)).resize (by omega)
      (by omega)).smul _
  · exact ((parityAtβ_zero_cos_cos (q0.dθ.sub q1)).resize (by omega) (by omega)).smul _
  · exact ((parityAtβ_zero_cos_cos q2).resize (by omega) (by omega)).smul _
  · exact ((parityAtβ_zero_cos_cos (parityAtβ_zero_radialDerivative h1)).resize (by omega)
      (by omega)).smul _
  · exact ((parityAtβ_zero_cos_cos (q1.dθ.add q0)).resize (by omega) (by omega)).smul _
  · exact ((parityAtβ_zero_cos_cos ((parityAtβ_cosθ 0).mul (q2.divSinθ u2) rfl)).resize
      (by omega) (by omega)).smul _
  · exact ((parityAtβ_zero_cos_cos (parityAtβ_zero_radialDerivative h2)).resize (by omega)
      (by omega)).smul _
  · exact ((parityAtβ_zero_cos_cos q2.dθ).resize (by omega) (by omega)).smul _
  · exact (((parityAtβ_zero_cos_cos q0).resize (by omega) (by omega)).add
      ((parityAtβ_zero_cos_cos ((parityAtβ_cosθ 0).mul (q1.divSinθ u1) rfl)).resize
        (by omega) (by omega))).smul _

/-- **Every entry of the gradient tables is even in `β` about `π/2`.** -/
theorem gradientTrig_parityAtβ_pi_div_two (i j : Fin 3) :
    (B.gradientTrig i j).ParityAtβ (Real.pi / 2) true := by
  have h0 := parityAtβ_true_iff.mpr B.radialTrig_isEvenAtβ_pi_div_two
  have h1 := parityAtβ_true_iff.mpr B.polarTrig_isEvenAtβ_pi_div_two
  have h2 := parityAtβ_true_iff.mpr B.swirlTrig_isEvenAtβ_pi_div_two
  have q0 := h0.divSinβ_pi_div_two B.radialTrig_coeff_cos_β
  have q1 := h1.divSinβ_pi_div_two B.polarTrig_coeff_cos_β
  have q2 := h2.divSinβ_pi_div_two B.swirlTrig_coeff_cos_β
  have u1 : ∀ i k l, (divSinβ B.polarTrig).coeff i 0 k l = 0 :=
    coeff_divSinβ_of_coeff_one fun k l ↦ B.polarTrig_coeff_cos_θ 1 k l
  have u2 : ∀ i k l, (divSinβ B.swirlTrig).coeff i 0 k l = 0 :=
    coeff_divSinβ_of_coeff_one fun k l ↦ B.swirlTrig_coeff_cos_θ 1 k l
  fin_cases i <;> fin_cases j <;>
    simp only [gradientTrig, CompactifiedTrig.gradient, CompactifiedTrig.swirlDivSinβθ,
      CompactifiedTrig.polarDivSinβθ, velocityTrig, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.isValue]
  · exact ((parityAtβ_pi_div_two_cos_cos (parityAtβ_pi_div_two_radialDerivative h0)).resize
      (by omega) (by omega)).smul _
  · exact ((parityAtβ_pi_div_two_cos_cos (q0.dθ.sub q1)).resize (by omega) (by omega)).smul _
  · exact ((parityAtβ_pi_div_two_cos_cos q2).resize (by omega) (by omega)).smul _
  · exact ((parityAtβ_pi_div_two_cos_cos (parityAtβ_pi_div_two_radialDerivative h1)).resize
      (by omega) (by omega)).smul _
  · exact ((parityAtβ_pi_div_two_cos_cos (q1.dθ.add q0)).resize (by omega) (by omega)).smul _
  · exact ((parityAtβ_pi_div_two_cos_cos
      ((parityAtβ_cosθ _).mul (q2.divSinθ u2) rfl)).resize (by omega) (by omega)).smul _
  · exact ((parityAtβ_pi_div_two_cos_cos (parityAtβ_pi_div_two_radialDerivative h2)).resize
      (by omega) (by omega)).smul _
  · exact ((parityAtβ_pi_div_two_cos_cos q2.dθ).resize (by omega) (by omega)).smul _
  · exact (((parityAtβ_pi_div_two_cos_cos q0).resize (by omega) (by omega)).add
      ((parityAtβ_pi_div_two_cos_cos ((parityAtβ_cosθ _).mul (q1.divSinθ u1) rfl)).resize
        (by omega) (by omega))).smul _

/-- **The parity of the gradient tables about the axis.** About `θ = 0` the entry `(i, j)` is
even when none or both of its indices are the radial one, and odd otherwise. -/
theorem gradientTrig_parityAtθ_zero (i j : Fin 3) :
    (B.gradientTrig i j).ParityAtθ 0 ((i == 0) == (j == 0)) := by
  have h0 := parityAtθ_true_iff.mpr B.radialTrig_isEvenAtθ_zero
  have h1 := parityAtθ_false_iff.mpr B.polarTrig_isOddAtθ_zero
  have h2 := parityAtθ_false_iff.mpr B.swirlTrig_isOddAtθ_zero
  have q0 := h0.divSinβ B.radialTrig_coeff_cos_β
  have q1 := h1.divSinβ B.polarTrig_coeff_cos_β
  have q2 := h2.divSinβ B.swirlTrig_coeff_cos_β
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
      (parityAtθ_zero_cosθ.mul (parityAtθ_zero_divSinθ _) rfl)).resize
        (by omega) (by omega)).smul _
  · exact ((parityAtθ_cos_cos (parityAtθ_radialDerivative h2)).resize (by omega)
      (by omega)).smul _
  · exact ((parityAtθ_cos_cos (q2.dθ rfl)).resize (by omega) (by omega)).smul _
  · exact (((parityAtθ_cos_cos q0).resize (by omega) (by omega)).add
      ((parityAtθ_cos_cos (parityAtθ_zero_cosθ.mul (parityAtθ_zero_divSinθ _) rfl)).resize
        (by omega) (by omega))).smul _

end CandidateCoefficients

end NavierStokes.SpectralProfile
