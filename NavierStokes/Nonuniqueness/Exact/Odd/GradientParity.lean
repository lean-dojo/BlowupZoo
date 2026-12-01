/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Odd.GradientSup
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.WeightedParity
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientMesh
public import NavierStokes.Nonuniqueness.Profile.GradientSymmetry

/-!
# The parities of the gradient tables of a stored odd field

## Motivation

The grid bound (7.2) of arXiv:2509.25116v3 (p. 67) bounds a table at every point by its values
at the nodes of a rectangle that carries every value of the table. Under which reflections of
`β` and of `θ` do the nine gradient tables of a stored odd field keep their values up to a sign,
and what are their values at `-β`?

## The idea

Each entry of the frame matrix of the derivative is `cos² β` times `cos β ∂_β U - sin β U`, or
`cos² β / sin β` times a combination of the velocity tables `U`, of their derivatives in `θ`
and of `cos θ / sin θ`. So its parity about a point follows from the parities there of `cos β`,
`sin β`, `cos θ`, `sin θ` and of `U`. This is proved once for each of level 8's two matrices of
tables: `gradient`, for tables of sines in `β`, and `originGradient`, for tables of cosines in
`β` with the values of a constant axial field at `β = 0`.

About `β = π/2`, `cos β` is odd and `sin β` is even, so every entry has the parity of the
velocity tables. About `β = 0`, `cos β` is even and `sin β` is odd, so every entry has the
parity opposite to that of the velocity tables: the entries of `gradient` are even and those of
`originGradient` are odd. In `θ` the parities are those of the frame matrix of the derivative of
an axisymmetric velocity: level 8's `gradientParityθ₀` about `0`, and about `π/2` level 8's
`gradientParityθπ` for a field odd in `z` and the opposite signs for a field even in `z`.

A stored odd field has both kinds of tables: `gradientTrig` is `originGradient` of its first
column plus `gradient` of its later columns. Both parts are odd about `β = π/2` and have the
same parities in `θ`, so `gradientTrig` has them. About `β = 0` the first part is odd and the
second is even, so `gradientTrig` has no parity there. Its value at `-β` is minus the value at
`β` of a second matrix of tables, `reflectedGradientTrig`: the first part minus the second.

## Main results

* `CompactifiedTrig.Supported.gradient_parityAtβ_zero`, `gradient_parityAtβ_pi_div_two`,
  `gradient_parityAtθ_zero`, `gradient_parityAtθ_pi_div_two` (scope: all supported tables with
  the parities named in the hypotheses, all degrees that hold the entries): the parities of the
  nine entries of `gradient s U` about `β = 0`, `β = π/2`, `θ = 0`, `θ = π/2`.
* `CompactifiedTrig.OriginSupported.originGradient_parityAtβ_zero`,
  `originGradient_parityAtβ_pi_div_two`, `originGradient_parityAtθ_zero`,
  `originGradient_parityAtθ_pi_div_two` (scope: all origin supported tables with the parities
  named in the hypotheses): the same for `originGradient s U`.
* `Eigenpair.CandidateCoefficients.reflectedGradientTrig` (definition) and
  `eval_gradientTrig_neg` (all stored odd fields, all `β`, `θ`):
  `G_ij(-β, θ) = -H_ij(β, θ)` with `H = reflectedGradientTrig`.
* `Eigenpair.CandidateCoefficients.gradientTrig_parityAtβ_pi_div_two`,
  `gradientTrig_parityAtθ_zero`, `gradientTrig_parityAtθ_pi_div_two` (all stored odd fields):
  every entry of `gradientTrig` is odd in `β` about `π/2` and has the parities
  `gradientParityθ₀`, `gradientParityθπ` of level 8 in `θ`.
* Three `example`s at the end of the module (scope: all decaying even fields of level 8, all
  profiles): level 8's `FiniteRank.DecayingCoefficients.gradientTrig_parityAtθ_zero`,
  `gradientTrig_parityAtθ_pi_div_two` and
  `SpectralProfile.CandidateCoefficients.gradientTrig_parityAtθ_pi_div_two` are cases of the
  general statements for `gradient` (with `e = true` about `θ = π/2`).

## Relations

The proofs are those of level 8 for the weighted tables of an odd field
(`FiniteRank.OddCoefficients.weightedGradientTrig_parityAtβ_zero` and its three companions in
`Profile/FiniteRank/Odd/WeightedParity.lean`), with the tactic `trig_parity`, the quotient
identities of `CompactifiedTrig.OriginSupported` and `ParityAtβ.of_mul_sin_zero`,
`ParityAtβ.of_mul_sin_pi_div_two`, `ParityAtθ.of_mul_sin`. Level 8 has the parities in `θ` of
`gradient` for two layouts with fields even in `z`: its decaying even fields
(`FiniteRank.DecayingCoefficients.gradientTrig_parityAtθ_zero`, `gradientTrig_parityAtθ_pi_div_two`
in `Profile/FiniteRank/GradientMesh.lean`) and the profile about `θ = π/2`
(`Profile/GradientSymmetry.lean`); the examples at the end of the module derive these three
statements from the general ones. The instances here use
`FiniteRank.OddCoefficients.velocityTrig_originSupported`, `laterVelocityTrig_supported` and
the parities of the two families of velocity tables (`WeightedParity.lean`,
`Exact/Odd/SineTables.lean`). `Exact/Odd/GradientGrid.lean` uses the results for the bound of
the gradient from the nodes of a grid.

## What stays open

About `β = 0` and `θ = 0` the parities of the velocity tables follow from their supports; they
are asked as hypotheses, since no lemma turns a support of coefficients into a parity. The
tables `reflectedGradientTrig` are not the frame matrix of the derivative of a field at a point
of space: they are the values of the gradient tables at `-β`, up to the sign.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig.Supported

open PDE.Analysis PDE.Analysis.TrigPoly2
open NavierStokes.Nonuniqueness.FiniteRank (gradientParityθ₀ gradientParityθπ)

variable {Mβ Mθ Nβ Nθ : ℕ} {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ}

/-- **The gradient tables of tables of sines are even about `β = 0`.** For supported tables `U`
that are odd in `β` about `0`, every entry of `gradient s U`, in any degree at least
`(Mβ + 3, Mθ + 1)`, is even in `β` about `0`: `cos β` is even and `sin β` is odd there, and the
quotients by `sin β` are even. -/
theorem gradient_parityAtβ_zero (hU : Supported U) (s : ℝ) (h : ∀ k, ParityAtβ 0 false (U k))
    (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) (i j : Fin 3) :
    ParityAtβ 0 true (gradient s U i j : TrigPoly2 Nβ Nθ ℝ) := by
  have u1 := hU.divSinβ_polar_coeff_cos_θ
  have u2 := hU.divSinβ_swirl_coeff_cos_θ
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases i <;> fin_cases j <;>
    simp only [gradient, polarDivSinβθ, swirlDivSinβθ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    trig_parity

/-- **About `β = π/2` the gradient tables have the parity of the velocity tables.** For
supported tables `U` that all have the parity `e` in `β` about `π/2`, every entry of
`gradient s U`, in any degree at least `(Mβ + 3, Mθ + 1)`, has the parity `e` in `β` about
`π/2`: `cos β` is odd and `sin β` is even there, and a derivative in `β` changes the parity. -/
theorem gradient_parityAtβ_pi_div_two (hU : Supported U) (s : ℝ) {e : Bool}
    (h : ∀ k, ParityAtβ (Real.pi / 2) e (U k)) (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ)
    (i j : Fin 3) : ParityAtβ (Real.pi / 2) e (gradient s U i j : TrigPoly2 Nβ Nθ ℝ) := by
  have s0 := hU.coeff_cos_β 0
  have s1 := hU.coeff_cos_β 1
  have s2 := hU.coeff_cos_β 2
  have u1 := hU.divSinβ_polar_coeff_cos_θ
  have u2 := hU.divSinβ_swirl_coeff_cos_θ
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  -- The signs are computed for the two values of `e`.
  cases e <;> fin_cases i <;> fin_cases j <;>
    simp only [gradient, polarDivSinβθ, swirlDivSinβθ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    trig_parity

/-- **The parities of the gradient tables about `θ = 0`.** For supported tables `U` with the
parities in `θ` about `0` of an axisymmetric velocity (radial even, polar and swirl odd), the
entry `(i, j)` of `gradient s U`, in any degree at least `(Mβ + 3, Mθ + 1)`, has the parity
`gradientParityθ₀ i j` of level 8: even when both or none of `i`, `j` is the radial index. -/
theorem gradient_parityAtθ_zero (hU : Supported U) (s : ℝ) (h0 : ParityAtθ 0 true (U 0))
    (h1 : ParityAtθ 0 false (U 1)) (h2 : ParityAtθ 0 false (U 2)) (h₁ : Mβ + 3 ≤ Nβ)
    (h₂ : Mθ + 1 ≤ Nθ) (i j : Fin 3) :
    ParityAtθ 0 (gradientParityθ₀ i j) (gradient s U i j : TrigPoly2 Nβ Nθ ℝ) := by
  have s0 := hU.coeff_cos_β 0
  have s1 := hU.coeff_cos_β 1
  have s2 := hU.coeff_cos_β 2
  -- A derivative in `θ` changes the parity. Under a sum the tactic would leave the changed sign
  -- unevaluated, so the two derivatives enter as tables of known parity, as in level 8's
  -- `DecayingCoefficients.gradientTrig_parityAtθ_zero`.
  have a0 : ParityAtθ 0 false (divSinβ (U 0)).dθ := by trig_parity
  have a1 : ParityAtθ 0 true (divSinβ (U 1)).dθ := by trig_parity
  fin_cases i <;> fin_cases j <;>
    simp only [gradient, polarDivSinβθ, swirlDivSinβθ, gradientParityθ₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals
    set A0 := (divSinβ (U 0)).dθ
    set A1 := (divSinβ (U 1)).dθ
    trig_parity

/-- **The parities of the gradient tables about `θ = π/2`.** Let the supported tables `U` have
the parities in `θ` about `π/2` of an axisymmetric velocity: `e` for the radial and the swirl
table and the opposite for the polar table. Here `e = false` is a field odd in `z` and
`e = true` a field even in `z`. Then the entry `(i, j)` of `gradient s U`, in any degree at
least `(Mβ + 3, Mθ + 1)`, has the parity `e == !gradientParityθπ i j`: level 8's
`gradientParityθπ i j` for a field odd in `z` and the opposite for a field even in `z`. -/
theorem gradient_parityAtθ_pi_div_two (hU : Supported U) (s : ℝ) {e : Bool}
    (h0 : ParityAtθ (Real.pi / 2) e (U 0)) (h1 : ParityAtθ (Real.pi / 2) (!e) (U 1))
    (h2 : ParityAtθ (Real.pi / 2) e (U 2)) (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ)
    (i j : Fin 3) :
    ParityAtθ (Real.pi / 2) (e == !gradientParityθπ i j)
      (gradient s U i j : TrigPoly2 Nβ Nθ ℝ) := by
  have s0 := hU.coeff_cos_β 0
  have s1 := hU.coeff_cos_β 1
  have s2 := hU.coeff_cos_β 2
  have u1 := hU.divSinβ_polar_coeff_cos_θ
  have u2 := hU.divSinβ_swirl_coeff_cos_θ
  -- As about `θ = 0`: the two derivatives in `θ` enter as tables of known parity.
  have a0 : ParityAtθ (Real.pi / 2) (!e) (divSinβ (U 0)).dθ := by trig_parity
  -- the sign equation of `a1` is `e = !!e`, which holds by reduction for each value of `e`
  have a1 : ParityAtθ (Real.pi / 2) e (divSinβ (U 1)).dθ := by cases e <;> trig_parity
  cases e <;> fin_cases i <;> fin_cases j <;>
    simp only [gradient, polarDivSinβθ, swirlDivSinβθ, gradientParityθπ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals
    set A0 := (divSinβ (U 0)).dθ
    set A1 := (divSinβ (U 1)).dθ
    trig_parity

end NavierStokes.SpectralProfile.CompactifiedTrig.Supported

namespace NavierStokes.SpectralProfile.CompactifiedTrig.OriginSupported

open PDE.Analysis PDE.Analysis.TrigPoly2
open NavierStokes.Nonuniqueness.FiniteRank (gradientParityθ₀ gradientParityθπ)

variable {Mβ Mθ Nβ Nθ : ℕ} {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ}

/-- **The gradient tables of tables of cosines are odd about `β = 0`.** For origin supported
tables `U` that are even in `β` about `0`, every entry of `originGradient s U`, in any degree at
least `(Mβ + 3, Mθ + 1)`, is odd in `β` about `0`: `cos β` is even there, a derivative in `β`
and the quotient by `sin β` change the parity. -/
theorem originGradient_parityAtβ_zero (hU : OriginSupported U) (s : ℝ)
    (h : ∀ k, ParityAtβ 0 true (U k)) (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) (i j : Fin 3) :
    ParityAtβ 0 false (originGradient s U i j : TrigPoly2 Nβ Nθ ℝ) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have n01 : ParityAtβ 0 true ((U 0).dθ - U 1) := by trig_parity
  have n11 : ParityAtβ 0 true ((U 1).dθ + U 0) := by trig_parity
  have n21 : ParityAtβ 0 true (U 2).dθ := by trig_parity
  have n22 : ParityAtβ 0 true (polarFluxNumerator U) := by
    unfold polarFluxNumerator
    trig_parity
  have q01 := ParityAtβ.of_mul_sin_zero hU.eval_divSinβOfCos_radialDθ_sub n01
  have q02 := ParityAtβ.of_mul_sin_zero hU.eval_divSinβOfCos_swirl h2
  have q11 := ParityAtβ.of_mul_sin_zero hU.eval_divSinβOfCos_polarDθ_add n11
  have q21 := ParityAtβ.of_mul_sin_zero hU.eval_divSinβOfCos_swirlDθ n21
  have q22 := ParityAtβ.of_mul_sin_zero hU.eval_divSinβOfCos_polarFluxNumerator n22
  have c2 := OriginSupported.coeff_cos_θ_divSinβOfCos hU.swirl_coeff_cos_θ
  have cF := OriginSupported.coeff_cos_θ_divSinβOfCos hU.coeff_cos_θ_polarFluxNumerator
  fin_cases i <;> fin_cases j <;>
    simp only [originGradient, gradient, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    trig_parity

/-- **About `β = π/2` the gradient tables of tables of cosines have the parity of the velocity
tables.** For origin supported tables `U` that all have the parity `e` in `β` about `π/2`,
every entry of `originGradient s U`, in any degree at least `(Mβ + 3, Mθ + 1)`, has the parity
`e` in `β` about `π/2`. -/
theorem originGradient_parityAtβ_pi_div_two (hU : OriginSupported U) (s : ℝ) {e : Bool}
    (h : ∀ k, ParityAtβ (Real.pi / 2) e (U k)) (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ)
    (i j : Fin 3) :
    ParityAtβ (Real.pi / 2) e (originGradient s U i j : TrigPoly2 Nβ Nθ ℝ) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have n01 : ParityAtβ (Real.pi / 2) e ((U 0).dθ - U 1) := by trig_parity
  have n11 : ParityAtβ (Real.pi / 2) e ((U 1).dθ + U 0) := by trig_parity
  have n21 : ParityAtβ (Real.pi / 2) e (U 2).dθ := by trig_parity
  have n22 : ParityAtβ (Real.pi / 2) e (polarFluxNumerator U) := by
    unfold polarFluxNumerator
    cases e <;> trig_parity
  have q01 := ParityAtβ.of_mul_sin_pi_div_two hU.eval_divSinβOfCos_radialDθ_sub n01
  have q02 := ParityAtβ.of_mul_sin_pi_div_two hU.eval_divSinβOfCos_swirl h2
  have q11 := ParityAtβ.of_mul_sin_pi_div_two hU.eval_divSinβOfCos_polarDθ_add n11
  have q21 := ParityAtβ.of_mul_sin_pi_div_two hU.eval_divSinβOfCos_swirlDθ n21
  have q22 := ParityAtβ.of_mul_sin_pi_div_two hU.eval_divSinβOfCos_polarFluxNumerator n22
  have c2 := OriginSupported.coeff_cos_θ_divSinβOfCos hU.swirl_coeff_cos_θ
  have cF := OriginSupported.coeff_cos_θ_divSinβOfCos hU.coeff_cos_θ_polarFluxNumerator
  -- The signs are computed for the two values of `e`.
  cases e <;> fin_cases i <;> fin_cases j <;>
    simp only [originGradient, gradient, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    trig_parity

/-- **The parities of the gradient tables of tables of cosines about `θ = 0`.** For origin
supported tables `U` with the parities in `θ` about `0` of an axisymmetric velocity (radial
even, polar and swirl odd), the entry `(i, j)` of `originGradient s U`, in any degree at least
`(Mβ + 3, Mθ + 1)`, has the parity `gradientParityθ₀ i j` of level 8. -/
theorem originGradient_parityAtθ_zero (hU : OriginSupported U) (s : ℝ)
    (h0 : ParityAtθ 0 true (U 0)) (h1 : ParityAtθ 0 false (U 1)) (h2 : ParityAtθ 0 false (U 2))
    (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) (i j : Fin 3) :
    ParityAtθ 0 (gradientParityθ₀ i j) (originGradient s U i j : TrigPoly2 Nβ Nθ ℝ) := by
  have n01 : ParityAtθ 0 false ((U 0).dθ - U 1) := by trig_parity
  have n11 : ParityAtθ 0 true ((U 1).dθ + U 0) := by trig_parity
  have n21 : ParityAtθ 0 true (U 2).dθ := by trig_parity
  have n22 : ParityAtθ 0 false (polarFluxNumerator U) := by
    unfold polarFluxNumerator
    trig_parity
  have q01 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_radialDθ_sub n01
  have q02 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_swirl h2
  have q11 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_polarDθ_add n11
  have q21 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_swirlDθ n21
  have q22 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_polarFluxNumerator n22
  have c2 := OriginSupported.coeff_cos_θ_divSinβOfCos hU.swirl_coeff_cos_θ
  have cF := OriginSupported.coeff_cos_θ_divSinβOfCos hU.coeff_cos_θ_polarFluxNumerator
  fin_cases i <;> fin_cases j <;>
    simp only [originGradient, gradient, gradientParityθ₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    trig_parity

/-- **The parities of the gradient tables of tables of cosines about `θ = π/2`.** Let the
origin supported tables `U` have the parities in `θ` about `π/2` of an axisymmetric velocity:
`e` for the radial and the swirl table and the opposite for the polar table (`e = false` is a
field odd in `z`). Then the entry `(i, j)` of `originGradient s U`, in any degree at least
`(Mβ + 3, Mθ + 1)`, has the parity `e == !gradientParityθπ i j`: level 8's
`gradientParityθπ i j` for a field odd in `z` and the opposite for a field even in `z`. -/
theorem originGradient_parityAtθ_pi_div_two (hU : OriginSupported U) (s : ℝ) {e : Bool}
    (h0 : ParityAtθ (Real.pi / 2) e (U 0)) (h1 : ParityAtθ (Real.pi / 2) (!e) (U 1))
    (h2 : ParityAtθ (Real.pi / 2) e (U 2)) (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ)
    (i j : Fin 3) :
    ParityAtθ (Real.pi / 2) (e == !gradientParityθπ i j)
      (originGradient s U i j : TrigPoly2 Nβ Nθ ℝ) := by
  have n01 : ParityAtθ (Real.pi / 2) (!e) ((U 0).dθ - U 1) := by trig_parity
  have n11 : ParityAtθ (Real.pi / 2) e ((U 1).dθ + U 0) := by cases e <;> trig_parity
  have n21 : ParityAtθ (Real.pi / 2) (!e) (U 2).dθ := by trig_parity
  have n22 : ParityAtθ (Real.pi / 2) e (polarFluxNumerator U) := by
    unfold polarFluxNumerator
    cases e <;> trig_parity
  have q01 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_radialDθ_sub n01
  have q02 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_swirl h2
  have q11 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_polarDθ_add n11
  have q21 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_swirlDθ n21
  have q22 := ParityAtθ.of_mul_sin hU.eval_divSinβOfCos_polarFluxNumerator n22
  have c2 := OriginSupported.coeff_cos_θ_divSinβOfCos hU.swirl_coeff_cos_θ
  have cF := OriginSupported.coeff_cos_θ_divSinβOfCos hU.coeff_cos_θ_polarFluxNumerator
  -- The signs are computed for the two values of `e`.
  cases e <;> fin_cases i <;> fin_cases j <;>
    simp only [originGradient, gradient, gradientParityθπ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    trig_parity

end NavierStokes.SpectralProfile.CompactifiedTrig.OriginSupported

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open PDE.Analysis PDE.Analysis.TrigPoly2
open NavierStokes.Nonuniqueness.FiniteRank (gradientParityθ₀ gradientParityθπ velocityParityθ₀
  velocityParityθπ)

variable {M L : ℕ} (B : CandidateCoefficients M L)

/-- **The reflected gradient tables of a stored odd field.** Entry `(i, j)` is level 8's
`originGradient` of the tables of the first column minus level 8's `gradient` of the tables of
the later columns, in the degree `(2M + 6, 2L + 1)` of `gradientTrig`, which is the sum of the
same two tables. Up to the sign of the whole matrix these are the values of `gradientTrig` at
`-β` (`eval_gradientTrig_neg`). -/
def reflectedGradientTrig (i j : Fin 3) : TrigPoly2 (2 * M + 6) (2 * L + 1) ℝ :=
  (CompactifiedTrig.originGradient B.scale B.firstColumn.velocityTrig i j :
      TrigPoly2 (2 * M + 6) (2 * L + 1) ℝ) -
    (CompactifiedTrig.gradient B.scale B.laterVelocityTrig i j :
      TrigPoly2 (2 * M + 6) (2 * L + 1) ℝ)

/-- **The gradient tables at `-β`.** For every stored odd field and all `β`, `θ`, the value of
`gradientTrig i j` at `(-β, θ)` is minus the value of `reflectedGradientTrig i j` at `(β, θ)`:
the part of the first column is odd in `β` about `0` and the part of the later columns is
even. -/
theorem eval_gradientTrig_neg (i j : Fin 3) (β θ : ℝ) :
    (B.gradientTrig i j).eval (-β) θ = -(B.reflectedGradientTrig i j).eval β θ := by
  have pF := B.firstColumn.velocityTrig_originSupported.originGradient_parityAtβ_zero B.scale
    B.firstColumn.velocityTrig_parityAtβ_zero (Nβ := 2 * M + 6) (Nθ := 2 * L + 1) (by omega)
    (by omega) i j
  have pV := B.laterVelocityTrig_supported.gradient_parityAtβ_zero B.scale
    B.laterVelocityTrig_parityAtβ_zero (Nβ := 2 * M + 6) (Nθ := 2 * L + 1) (by omega)
    (by omega) i j
  have hF := pF θ β
  have hV := pV θ β
  rw [mul_zero, zero_sub] at hF hV
  rw [gradientTrig, reflectedGradientTrig, eval_add, eval_sub, hF, hV]
  simp only [Bool.cond_false, Bool.cond_true]
  ring

/-- **Every gradient table of a stored odd field is odd in `β` about `π/2`.** Both parts are:
the tables of the first column and of the later columns are odd about `β = π/2`. -/
theorem gradientTrig_parityAtβ_pi_div_two (i j : Fin 3) :
    ParityAtβ (Real.pi / 2) false (B.gradientTrig i j) :=
  (B.firstColumn.velocityTrig_originSupported.originGradient_parityAtβ_pi_div_two B.scale
    B.firstColumn.velocityTrig_parityAtβ_pi_div_two (Nβ := 2 * M + 6) (Nθ := 2 * L + 1)
    (by omega) (by omega) i j).add
    (B.laterVelocityTrig_supported.gradient_parityAtβ_pi_div_two B.scale
      B.laterVelocityTrig_parityAtβ_pi_div_two (Nβ := 2 * M + 6) (Nθ := 2 * L + 1)
      (by omega) (by omega) i j)

/-- **The parities of the gradient tables of a stored odd field about `θ = 0`.** The entry
`(i, j)` of `gradientTrig` has the parity `gradientParityθ₀ i j` of level 8: even when both or
none of `i`, `j` is the radial index. Both parts have it. -/
theorem gradientTrig_parityAtθ_zero (i j : Fin 3) :
    ParityAtθ 0 (gradientParityθ₀ i j) (B.gradientTrig i j) := by
  have f0 := B.firstColumn.velocityTrig_parityAtθ_zero 0
  have f1 := B.firstColumn.velocityTrig_parityAtθ_zero 1
  have f2 := B.firstColumn.velocityTrig_parityAtθ_zero 2
  have v0 := B.laterVelocityTrig_parityAtθ_zero 0
  have v1 := B.laterVelocityTrig_parityAtθ_zero 1
  have v2 := B.laterVelocityTrig_parityAtθ_zero 2
  simp only [velocityParityθ₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at f0 f1 f2 v0 v1 v2
  exact (B.firstColumn.velocityTrig_originSupported.originGradient_parityAtθ_zero B.scale f0 f1
    f2 (Nβ := 2 * M + 6) (Nθ := 2 * L + 1) (by omega) (by omega) i j).add
    (B.laterVelocityTrig_supported.gradient_parityAtθ_zero B.scale v0 v1 v2 (Nβ := 2 * M + 6)
      (Nθ := 2 * L + 1) (by omega) (by omega) i j)

/-- **The parities of the gradient tables of a stored odd field about `θ = π/2`.** The entry
`(i, j)` of `gradientTrig` has the parity `gradientParityθπ i j` of level 8: even when exactly
one of `i`, `j` is the polar index. Both parts have it: the radial and the swirl tables of both
are odd about `θ = π/2` and the polar tables are even. -/
theorem gradientTrig_parityAtθ_pi_div_two (i j : Fin 3) :
    ParityAtθ (Real.pi / 2) (gradientParityθπ i j) (B.gradientTrig i j) := by
  have f0 := B.firstColumn.velocityTrig_parityAtθ_pi_div_two 0
  have f1 := B.firstColumn.velocityTrig_parityAtθ_pi_div_two 1
  have f2 := B.firstColumn.velocityTrig_parityAtθ_pi_div_two 2
  have v0 := B.laterVelocityTrig_parityAtθ_pi_div_two 0
  have v1 := B.laterVelocityTrig_parityAtθ_pi_div_two 1
  have v2 := B.laterVelocityTrig_parityAtθ_pi_div_two 2
  simp only [velocityParityθπ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at f0 f1 f2 v0 v1 v2
  have h := (B.firstColumn.velocityTrig_originSupported.originGradient_parityAtθ_pi_div_two
    B.scale (e := false) f0 f1 f2 (Nβ := 2 * M + 6) (Nθ := 2 * L + 1) (by omega) (by omega)
    i j).add
    (B.laterVelocityTrig_supported.gradient_parityAtθ_pi_div_two B.scale (e := false) v0 v1 v2
      (Nβ := 2 * M + 6) (Nθ := 2 * L + 1) (by omega) (by omega) i j)
  -- For `e = false` the sign `e == !g` of the two general statements is `g`.
  have he : (false == !gradientParityθπ i j) = gradientParityθπ i j := by
    cases gradientParityθπ i j <;> rfl
  rw [he] at h
  exact h

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

/-! ### The older statements for single layouts are cases of the general ones

Level 8 proves the parities in `θ` of the gradient tables of two layouts whose fields are even in
`z`: its decaying even fields and the profile. Each is `Supported.gradient_parityAtθ_zero` or
`Supported.gradient_parityAtθ_pi_div_two` with `e = true` for the velocity tables of the layout.
The three examples below restate the older theorems by `type_of%` and prove them in this way. -/

namespace NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients

open PDE.Analysis PDE.Analysis.TrigPoly2

/-- Level 8's parities about `θ = 0` of the gradient tables of a decaying even field are the
general statement for supported tables with the parities of an axisymmetric velocity. -/
example : type_of% @gradientTrig_parityAtθ_zero := by
  intro M L B
  have h0 : ParityAtθ 0 true (B.velocityTrig 0) :=
    parityAtθ_true_iff.mpr B.radialTrig_isEvenAtθ_zero
  have h1 : ParityAtθ 0 false (B.velocityTrig 1) :=
    parityAtθ_false_iff.mpr B.polarTrig_isOddAtθ_zero
  have h2 : ParityAtθ 0 false (B.velocityTrig 2) :=
    parityAtθ_false_iff.mpr B.swirlTrig_isOddAtθ_zero
  have key := fun (i j : Fin 3) ↦ B.velocityTrig_supported.gradient_parityAtθ_zero B.scale h0 h1
    h2 (Nβ := 2 * M + 5) (Nθ := 2 * L + 1) (by omega) (by omega) i j
  exact ⟨key 0 0, key 0 1, key 0 2, key 1 0, key 1 1, key 1 2, key 2 0, key 2 1, key 2 2⟩

/-- Level 8's parities about `θ = π/2` of the gradient tables of a decaying even field are the
general statement with `e = true`: the field is even in `z`. -/
example : type_of% @gradientTrig_parityAtθ_pi_div_two := by
  intro M L B
  have h0 : ParityAtθ (Real.pi / 2) true (B.velocityTrig 0) :=
    parityAtθ_true_iff.mpr B.radialTrig_isEvenAtθ_pi_div_two
  have h1 : ParityAtθ (Real.pi / 2) false (B.velocityTrig 1) :=
    parityAtθ_false_iff.mpr B.polarTrig_isOddAtθ_pi_div_two
  have h2 : ParityAtθ (Real.pi / 2) true (B.velocityTrig 2) :=
    parityAtθ_true_iff.mpr B.swirlTrig_isEvenAtθ_pi_div_two
  have key := fun (i j : Fin 3) ↦ B.velocityTrig_supported.gradient_parityAtθ_pi_div_two B.scale
    (e := true) h0 h1 h2 (Nβ := 2 * M + 5) (Nθ := 2 * L + 1) (by omega) (by omega) i j
  exact ⟨key 0 0, key 0 1, key 0 2, key 1 0, key 1 1, key 1 2, key 2 0, key 2 1, key 2 2⟩

end NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients

namespace NavierStokes.SpectralProfile.CandidateCoefficients

open PDE.Analysis PDE.Analysis.TrigPoly2
open NavierStokes.Nonuniqueness.FiniteRank (gradientParityθπ)

/-- The parities about `θ = π/2` of the gradient tables of the profile are the general
statement with `e = true`: the profile is even in `z`. The sign `(i == 1) == (j == 1)` of the
older statement is `true == !gradientParityθπ i j`. -/
example : type_of% @gradientTrig_parityAtθ_pi_div_two := by
  intro M L B i j
  have h0 := B.velocityTrig_parityAtθ_pi_div_two 0
  have h1 := B.velocityTrig_parityAtθ_pi_div_two 1
  have h2 := B.velocityTrig_parityAtθ_pi_div_two 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h0 h1 h2
  have he : (true == !gradientParityθπ i j) = ((i == 1) == (j == 1)) := by
    fin_cases i <;> fin_cases j <;> rfl
  have h := B.velocityTrig_supported.gradient_parityAtθ_pi_div_two B.scale (e := true) h0 h1 h2
    (Nβ := 2 * M + 4) (Nθ := 2 * L + 4) (by omega) (by omega) i j
  rw [he] at h
  exact h

end NavierStokes.SpectralProfile.CandidateCoefficients
