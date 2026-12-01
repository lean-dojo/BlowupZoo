/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompactifiedTrigFrame
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2QuotientParity
import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Parity

/-!
# The table of `(a·∇)u + (u·∇)a` for two fields of tables

## Motivation

The fields `F_j^U = (φ_j^U · ∇) v̄ + (v̄ · ∇) φ_j^U` of (4.57) of arXiv:2509.25116v3 (p. 40)
are symmetric transports of two fields that are given by tables in `(β, θ)`. Which table has
the weighted frame components of such a field, and which parities does it have?

## The idea

Level 8 has the table `convection s A U` of the transport `(a·∇)u` for any two families of
tables. The symmetric transport is the sum of the two convection tables, `forcing s A U`. A
convection table is a sum of products of the tables, their derivatives, `sin β`, `cos β` and
`cos θ`, so its parities are products of signs. About `β = 0` the sign of `forcing s A U` is
the product of the signs of `A` and `U`; about `β = π/2` it is minus that product. Where both
families are odd about `β = 0` the table is even there, and it still vanishes at `β = 0`,
because every term has a factor `sin β` or a value of a table of `A` or of `U`.

## Main results

All for tables with real coefficients of any degrees, with the output degrees large enough
(scope: all).

* `forcing`, `eval_forcing`, `inner_frame_forcing`: the table and its meaning at a point off
  the axis.
* `forcing_parityAtβ_zero_of_odd_of_odd`, `forcing_parityAtβ_zero_of_odd_of_even`,
  `forcing_parityAtβ_pi_div_two`: the parities in `β` in the three cases that occur for an even
  field against a part of a stored odd field.
* `forcing_parityAtθ_zero`, `forcing_parityAtθ_pi_div_two`: the parities in `θ`.
* `eval_forcing_zero`: the value at `β = 0` when both families are odd there.

## Relations

`convection`, `eval_convection_zero`, `eval_convection_one`, `eval_convection_two`
(`Profile/CompactifiedTrig.lean`), `inner_frame_convection` (`Profile/CompactifiedTrigFrame.lean`)
and the tactic `trig_parity` of PDEAtlas are used as they are. Level 8's
`DecayingCoefficients.interactionTrig` (`Profile/FiniteRank/Interaction.lean`) is one of the two
convection tables, for two even fields. `Exact/Transport/RawForcing.lean` applies this module to
an even field and the two parts of a stored odd field.

## What stays open

The case of two families that are both even about `β = 0` is not stated: it does not occur.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical Set
open scoped RealInnerProductSpace

variable {Mβ Mθ Kβ Kθ Nβ Nθ : ℕ}

/-- The weighted table of `(a·∇)u + (u·∇)a` in frame components, for the velocity tables `A` of
`a` and `U` of `u`: the sum of the two convection tables. -/
def forcing {R : Type} [Field R] (s : R) (A : Fin 3 → TrigPoly2 Kβ Kθ R)
    (U : Fin 3 → TrigPoly2 Mβ Mθ R) (k : Fin 3) : TrigPoly2 Nβ Nθ R :=
  convection s A U k + convection s U A k

/-- The value of `forcing` is the sum of the values of the two convection tables. -/
theorem eval_forcing (s : ℝ) (A : Fin 3 → TrigPoly2 Kβ Kθ ℝ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ)
    (k : Fin 3) (β θ : ℝ) :
    (forcing s A U k : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      (convection s A U k : TrigPoly2 Nβ Nθ ℝ).eval β θ +
        (convection s U A k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  rw [forcing, eval_add]

/-- **The weighted frame components of `(a·∇)u + (u·∇)a` are the values of `forcing`**, for the
fields `a`, `u` of any two families of tables whose swirl tables have no cosine in `θ`, at
every point off the axis. It is `inner_frame_convection` for each of the two transports. -/
theorem inner_frame_forcing {s β θ : ℝ} (hs : 0 < s) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) {A : Fin 3 → TrigPoly2 Kβ Kθ ℝ}
    {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ} (hA : ∀ i k l, (A 2).coeff i 0 k l = 0)
    (hU : ∀ i k l, (U 2).coeff i 0 k l = 0) (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k,
        PDE.advectiveDerivative (field s A) (field s U) (point (s * Real.tan β) θ φ) +
          PDE.advectiveDerivative (field s U) (field s A) (point (s * Real.tan β) θ φ)⟫ =
      (forcing s A U k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  rw [inner_add_right, mul_add,
    inner_frame_convection (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ hA hU h₁ h₂ k,
    inner_frame_convection (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ hU hA (by omega) (by omega) k,
    eval_forcing]

section Parity

variable {s : ℝ} {A : Fin 3 → TrigPoly2 Kβ Kθ ℝ} {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ}

/-- The proof of a parity in `β` of the three tables `forcing s A U k` from the parities `hA`,
`hU` of the tables of `A` and of `U`: name the six parities, unfold the table of each component
and let `trig_parity` multiply the signs. It is level 8's proof of
`interactionTrig_parityAtβ_zero`. -/
local macro "forcing_parity_β " hA:ident hU:ident k:ident : tactic =>
  `(tactic| (
    have a0 := $hA 0
    have a1 := $hA 1
    have a2 := $hA 2
    have u0 := $hU 0
    have u1 := $hU 1
    have u2 := $hU 2
    fin_cases $k:ident <;>
      simp only [forcing, convection, swirlDivSinθ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] <;>
      trig_parity))

/-- If all tables of `A` and of `U` are odd about `β = 0`, the table `forcing s A U k` is even
about `β = 0`. -/
theorem forcing_parityAtβ_zero_of_odd_of_odd (hA2 : ∀ i k l, (A 2).coeff i 0 k l = 0)
    (hU2 : ∀ i k l, (U 2).coeff i 0 k l = 0) (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (hA : ∀ k, ParityAtβ 0 false (A k)) (hU : ∀ k, ParityAtβ 0 false (U k)) (k : Fin 3) :
    ParityAtβ 0 true (forcing s A U k : TrigPoly2 Nβ Nθ ℝ) := by
  forcing_parity_β hA hU k

/-- If all tables of `A` are odd and all tables of `U` are even about `β = 0`, the table
`forcing s A U k` is odd about `β = 0`. -/
theorem forcing_parityAtβ_zero_of_odd_of_even (hA2 : ∀ i k l, (A 2).coeff i 0 k l = 0)
    (hU2 : ∀ i k l, (U 2).coeff i 0 k l = 0) (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (hA : ∀ k, ParityAtβ 0 false (A k)) (hU : ∀ k, ParityAtβ 0 true (U k)) (k : Fin 3) :
    ParityAtβ 0 false (forcing s A U k : TrigPoly2 Nβ Nθ ℝ) := by
  forcing_parity_β hA hU k

/-- If all tables of `A` and of `U` are odd about `β = π/2`, the table `forcing s A U k` is odd
about `β = π/2`. -/
theorem forcing_parityAtβ_pi_div_two (hA2 : ∀ i k l, (A 2).coeff i 0 k l = 0)
    (hU2 : ∀ i k l, (U 2).coeff i 0 k l = 0) (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (hA : ∀ k, ParityAtβ (Real.pi / 2) false (A k))
    (hU : ∀ k, ParityAtβ (Real.pi / 2) false (U k)) (k : Fin 3) :
    ParityAtβ (Real.pi / 2) false (forcing s A U k : TrigPoly2 Nβ Nθ ℝ) := by
  forcing_parity_β hA hU k

/-- If the tables of `A` and of `U` have the parities of an axisymmetric velocity about `θ = 0`
(radial even, polar and swirl odd), so does `forcing s A U`. The quotients by `sin θ` are even
about `θ = 0` for every table, so no support condition is needed. -/
theorem forcing_parityAtθ_zero (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (hA : ∀ k, ParityAtθ 0 (![true, false, false] k) (A k))
    (hU : ∀ k, ParityAtθ 0 (![true, false, false] k) (U k)) (k : Fin 3) :
    ParityAtθ 0 (![true, false, false] k) (forcing s A U k : TrigPoly2 Nβ Nθ ℝ) := by
  have a0 : ParityAtθ 0 true (A 0) := hA 0
  have a1 : ParityAtθ 0 false (A 1) := hA 1
  have a2 : ParityAtθ 0 false (A 2) := hA 2
  have u0 : ParityAtθ 0 true (U 0) := hU 0
  have u1 : ParityAtθ 0 false (U 1) := hU 1
  have u2 : ParityAtθ 0 false (U 2) := hU 2
  fin_cases k <;>
    simp only [forcing, convection, swirlDivSinθ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] <;>
    trig_parity

/-- If the tables of `A` have the parities of a velocity even in `z` about `θ = π/2` (radial and
swirl even, polar odd) and those of `U` the parities of a velocity odd in `z` (radial and swirl
odd, polar even), then `forcing s A U` has the parities of a velocity odd in `z`. -/
theorem forcing_parityAtθ_pi_div_two (hA2 : ∀ i k l, (A 2).coeff i 0 k l = 0)
    (hU2 : ∀ i k l, (U 2).coeff i 0 k l = 0) (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (hA : ∀ k, ParityAtθ (Real.pi / 2) (![true, false, true] k) (A k))
    (hU : ∀ k, ParityAtθ (Real.pi / 2) (![false, true, false] k) (U k)) (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (![false, true, false] k)
      (forcing s A U k : TrigPoly2 Nβ Nθ ℝ) := by
  have a0 : ParityAtθ (Real.pi / 2) true (A 0) := hA 0
  have a1 : ParityAtθ (Real.pi / 2) false (A 1) := hA 1
  have a2 : ParityAtθ (Real.pi / 2) true (A 2) := hA 2
  have u0 : ParityAtθ (Real.pi / 2) false (U 0) := hU 0
  have u1 : ParityAtθ (Real.pi / 2) true (U 1) := hU 1
  have u2 : ParityAtθ (Real.pi / 2) false (U 2) := hU 2
  fin_cases k <;>
    simp only [forcing, convection, swirlDivSinθ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] <;>
    trig_parity

/-- A convection table vanishes at `β = 0` when the transporting tables `A` and the polar table
of `U` vanish there: every term has the factor `sin β`, a value of `A 1` or `A 2`, or the value
of `U 1`. -/
theorem eval_convection_beta_zero (s : ℝ) (A : Fin 3 → TrigPoly2 Kβ Kθ ℝ)
    (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ) (θ : ℝ)
    (hA : ∀ k, (A k).eval 0 θ = 0) (hU : (U 1).eval 0 θ = 0) (k : Fin 3) :
    (convection s A U k : TrigPoly2 Nβ Nθ ℝ).eval 0 θ = 0 := by
  fin_cases k
  · change (convection s A U 0 : TrigPoly2 Nβ Nθ ℝ).eval 0 θ = 0
    rw [eval_convection_zero s A U 0 θ h₁ h₂, hA 1, hA 2, Real.sin_zero]
    ring
  · change (convection s A U 1 : TrigPoly2 Nβ Nθ ℝ).eval 0 θ = 0
    rw [eval_convection_one s A U 0 θ h₁ h₂, hA 1, hA 2, Real.sin_zero]
    ring
  · change (convection s A U 2 : TrigPoly2 Nβ Nθ ℝ).eval 0 θ = 0
    rw [eval_convection_two s A U 0 θ h₁ h₂, hA 1, hA 2, hU, Real.sin_zero]
    ring

/-- If all tables of `A` and of `U` are odd about `β = 0`, the table `forcing s A U k` vanishes
at `β = 0`. It is even there, so this does not follow from its parity. -/
theorem eval_forcing_zero (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (hA : ∀ k, ParityAtβ 0 false (A k)) (hU : ∀ k, ParityAtβ 0 false (U k)) (k : Fin 3)
    (θ : ℝ) : (forcing s A U k : TrigPoly2 Nβ Nθ ℝ).eval 0 θ = 0 := by
  have hA0 : ∀ k, (A k).eval 0 θ = 0 := fun k ↦ eval_zero_of_parityAtβ_zero_false (hA k) θ
  have hU0 : ∀ k, (U k).eval 0 θ = 0 := fun k ↦ eval_zero_of_parityAtβ_zero_false (hU k) θ
  rw [eval_forcing, eval_convection_beta_zero s A U h₁ h₂ θ hA0 (hU0 1) k,
    eval_convection_beta_zero s U A (by omega) (by omega) θ hU0 (hA0 1) k, add_zero]

end Parity

end NavierStokes.SpectralProfile.CompactifiedTrig
