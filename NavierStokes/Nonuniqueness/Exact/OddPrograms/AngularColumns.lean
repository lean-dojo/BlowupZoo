/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.FieldLaurent
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Lines

/-!
# The angular Laplacian of tables that are sums over the odd angular columns

## Motivation

The tables of the weighted angular Laplacian of a velocity are written with quotients by
`sin θ` (`CompactifiedTrig.angularLaplacian`, `angularLaplacianNumerator`). A row program holds
a velocity as sums over the angular columns `l`: numbers times the zonal harmonic of degree
`2l+1`, its polar companion and `sin ((2l+2)θ)`. What are the three combinations of quotient
tables then, in the same columns?

## The idea

Let `S_l` be the zonal harmonic `P_{2l+1}(cos θ)` and `Π_l = -S_l'`. The spherical equation is
`(sin θ Π_l)' = μ_l sin θ S_l` with `μ_l = (2l+1)(2l+2)`. If, at one `β`, a table is
`∑_l F_l S_l` and another is `∑_l G_l Π_l`, then every `θ` derivative of them is the same sum
with the derivative of the angular function, because a derivative is unique. A quotient table
`q` with `q sin θ = p` is found where `sin θ ≠ 0` and then at every `θ` by continuity. With the
spherical equation the radial and the polar combination become diagonal in `l`:
`-∑_l ((μ_l + 2) F_l + 2 μ_l G_l) S_l` and `-∑_l (μ_l G_l + 2 F_l) Π_l`. The azimuthal one is
`∑_l H_l η_l` with level 8's sine series `η_l` (`swirlLapLaurent`).

Nothing is assumed about the tables but their values on the line of one `β` and the quotient
identities. So the same statements serve tables in cosines of `β` (level 8's odd fields), their
quotients by `sin β` (the columns `l ≥ 1` of a stored odd field), and any other layout.

## Main results

All for real tables of every degree, every `β`, every `θ` (scope: all).

* `TrigPoly2.eval_dθ_of_eval_eq_sum`: the `θ` derivative of a table that is a finite sum of
  numbers times functions of `θ` on the line of one `β`.
* `Determinant.eval_eq_sum_swirlQuot_of_mul_sin`: the quotient by `sin θ` of a table
  `∑_l H_l sin ((2l+2)θ)` is `∑_l H_l D_l`, `D_l = 2 ∑_{k ≤ l} cos ((2k+1)θ)`.
* `Determinant.cos_mul_eval_eq_sum_of_mul_sin`: `cos θ` times the quotient by `sin θ` of a
  table `∑_l c_l Π_l` is `∑_l c_l (μ_l S_l - Π_l')`.
* `Determinant.radialNumerator_eq_sum_of_columns`,
  `Determinant.polarNumerator_eq_sum_of_columns`,
  `Determinant.swirlNumerator_eq_sum_of_columns`: the three combinations of the angular
  Laplacian in the columns.

## Relations

Level 8 has the three combinations for its own odd fields: `Determinant.eval_numerator_zero`,
`eval_numerator_one`, `eval_numerator_two`, with `cos_mul_radialQuotient`,
`cos_mul_polarQuotient` and `eval_swirlQuotient` (`Determinant/FieldLaurent.lean`). They are
the case of the tables `B.velocityTrig` and the numbers `B.radialRowOf cosMode l β`,
`B.polarRowOf cosMode l β`, `B.swirlRowOf cosMode l β`; three examples at the end of this
module derive them from the statements here. The proofs here follow those proofs and use the
same facts about the angular functions: `polar_flux`, `polar_second`, `hasDerivAt_polarDeriv`,
`hasDerivAt_swirlQuot`, `hasDerivAt_swirlQuotD`, `laurentSin_swirlLapLaurent`,
`FiniteRank.two_mul_sin_mul_sum_cos`, `FiniteRank.hasDerivAt_polarAngularBasis`,
`Eigenpair.hasDerivAt_scalarAngularBasis`. `FiniteRank.OddCoefficients.eval_dθ_of_eq_sum` is
the case of `TrigPoly2.eval_dθ_of_eval_eq_sum` in which the sum is known at every `β`. The
quotient identities come from PDEAtlas's `TrigPoly2.eval_divSinθ_mul_sin`, and their
derivatives from `TrigPoly2.eval_dθ_mul_sin_θ`, `eval_dθ_dθ_mul_sin_θ`.
`OddPrograms.FieldOnlyValues` uses the three combinations for the tables of the later columns
of a stored odd field divided by `sin β`.

## What stays open

The even layout (`EvenResidual.eval_angularLaplacian_zero_eq` and its companions) has other
angular functions and its own proofs; one statement for both families of angular functions is
not written.
-/

@[expose] public noncomputable section

namespace PDE.Analysis.TrigPoly2

open Finset

variable {Mβ Mθ : ℕ}

/-- **The `θ` derivative of a table that is a finite sum on a line.** If a real table has the
value `∑_x c_x g_x(t)` at every `(β, t)` of the line of one `β`, with numbers `c_x`, and each
`g_x` has the derivative `g'_x`, then its `θ` derivative has the value `∑_x c_x g'_x(θ)` at
`(β, θ)`. For all tables, all finite index sets, all `β`, `θ`. Both are derivatives of one
function. -/
theorem eval_dθ_of_eval_eq_sum {p : TrigPoly2 Mβ Mθ ℝ} {β : ℝ} {ι : Type*} {s : Finset ι}
    {c : ι → ℝ} {g g' : ι → ℝ → ℝ} (hp : ∀ θ, p.eval β θ = ∑ x ∈ s, c x * g x θ)
    (hg : ∀ x θ, HasDerivAt (g x) (g' x θ) θ) (θ : ℝ) :
    p.dθ.eval β θ = ∑ x ∈ s, c x * g' x θ := by
  have h1 := p.hasDerivAt_eval_θ β θ
  have h2 : HasDerivAt (p.eval β) (∑ x ∈ s, c x * g' x θ) θ := by
    have : p.eval β = fun t ↦ ∑ x ∈ s, c x * g x t := funext hp
    rw [this]
    exact HasDerivAt.fun_sum fun x _ ↦ (hg x θ).const_mul _
  exact h1.unique h2

end PDE.Analysis.TrigPoly2

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset FiniteRank FiniteRank.OddCoefficients
open NavierStokes.SpectralProfile.Eigenpair (scalarAngularBasis polarAngularBasis
  angularEigenvalue hasDerivAt_scalarAngularBasis)
open NavierStokes.SpectralProfile.CompactifiedTrig (angularLaplacianNumerator
  eval_angularLaplacianNumerator_zero eval_angularLaplacianNumerator_one
  eval_angularLaplacianNumerator_two)

variable {Mβ Mθ Nβ Nθ Mβ' Mθ' Nβ' Nθ' L : ℕ}

/-! ### Quotients by `sin θ` of sums over the columns -/

/-- **The quotient by `sin θ` of a sum of even sines.** Let `q` be a table with
`q sin θ = p` at every point. If, at one `β`, `p` is `∑_l H_l sin ((2l+2)θ)` for all `θ`, then
`q` is `∑_l H_l D_l(θ)` there, with `D_l = 2 ∑_{k ≤ l} cos ((2k+1)θ)` (`swirlQuot`), at every
`θ`, also where `sin θ = 0`. For all real tables `p`, `q` and all numbers `H_l`. -/
theorem eval_eq_sum_swirlQuot_of_mul_sin {p : TrigPoly2 Mβ Mθ ℝ} {q : TrigPoly2 Nβ Nθ ℝ}
    (hq : ∀ β θ, q.eval β θ * Real.sin θ = p.eval β θ) {β : ℝ} {H : Fin L → ℝ}
    (hp : ∀ θ, p.eval β θ = ∑ l : Fin L, H l * Real.sin ((2 * (l : ℝ) + 2) * θ)) (θ : ℝ) :
    q.eval β θ = ∑ l : Fin L, H l * swirlQuot l θ := by
  have hQ : ∀ l : ℕ, Continuous (swirlQuot l) := fun l ↦ by
    unfold swirlQuot; fun_prop
  have hcont : Continuous fun t ↦ ∑ l : Fin L, H l * swirlQuot l t :=
    continuous_finsetSum _ fun l _ ↦ continuous_const.mul (hQ l)
  refine congrFun (Continuous.ext_on dense_sin_ne_zero (q.continuous_eval_θ β) hcont
    fun t (ht : Real.sin t ≠ 0) ↦ ?_) θ
  refine mul_right_cancel₀ ht ?_
  rw [hq, hp, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [mul_assoc, swirlQuot, ← mul_sum, ← two_mul_sin_mul_sum_cos]
  ring

/-- **`cos θ` times the quotient by `sin θ` of a sum of polar angular functions.** Let `q` be a
table with `q sin θ = r` at every point. If, at one `β`, `r` is `∑_l c_l Π_l(θ)` for all `θ`,
then `cos θ · q = ∑_l c_l (μ_l S_l - Π_l')` there, at every `θ`: the spherical equation
`cos θ Π_l + sin θ Π_l' = μ_l sin θ S_l` (`polar_flux`), divided by `sin θ`. For all real
tables `r`, `q` and all numbers `c_l`. -/
theorem cos_mul_eval_eq_sum_of_mul_sin {r : TrigPoly2 Mβ Mθ ℝ} {q : TrigPoly2 Nβ Nθ ℝ}
    (hq : ∀ β θ, q.eval β θ * Real.sin θ = r.eval β θ) {β : ℝ} {c : Fin L → ℝ}
    (hr : ∀ θ, r.eval β θ = ∑ l, c l * polarAngularBasis L l θ) (θ : ℝ) :
    Real.cos θ * q.eval β θ =
      ∑ l, c l * (angularEigenvalue l * scalarAngularBasis L l θ -
        laurentCos (2 * L) (polarDerivLaurent L l) θ) := by
  have hS : ∀ l : Fin L, Continuous (scalarAngularBasis L l) := fun l ↦ by
    unfold scalarAngularBasis; fun_prop
  have hcont : Continuous fun t ↦ ∑ l, c l * (angularEigenvalue l * scalarAngularBasis L l t -
      laurentCos (2 * L) (polarDerivLaurent L l) t) :=
    continuous_finsetSum _ fun l _ ↦ continuous_const.mul ((continuous_const.mul (hS l)).sub
      (continuous_laurentCos _ _))
  refine congrFun (Continuous.ext_on dense_sin_ne_zero
    (Real.continuous_cos.mul (q.continuous_eval_θ β)) hcont
    fun t (ht : Real.sin t ≠ 0) ↦ ?_) θ
  refine mul_right_cancel₀ ht ?_
  rw [Pi.mul_apply, mul_assoc, hq, hr, mul_sum, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  have := polar_flux l t
  linear_combination (c l) * this

/-! ### The three combinations of the angular Laplacian -/

/-- **The radial combination of the angular Laplacian, in the columns.** Let `p₀`, `p₁` be real
tables that at one `β` are `∑_l F_l S_l(θ)` and `∑_l G_l Π_l(θ)` for all `θ`, and `q₀`, `q₁`
tables with `q₀ sin θ = ∂_θ p₀` and `q₁ sin θ = p₁` at every point. Then at `(β, θ)`
`2 cos θ q₀ + sin θ ∂_θ q₀ - 2 p₀ - 4 cos θ q₁ - 2 sin θ ∂_θ q₁ =
-∑_l ((μ_l + 2) F_l + 2 μ_l G_l) S_l(θ)`, `μ_l = (2l+1)(2l+2)`. For all tables of every
degree and all numbers `F_l`, `G_l`; nothing is assumed about `sin θ`. The left side is the
bracket of `CompactifiedTrig.eval_angularLaplacian_zero` and, in another order, of
`eval_angularLaplacianNumerator_zero`. -/
theorem radialNumerator_eq_sum_of_columns {p₀ : TrigPoly2 Mβ Mθ ℝ} {p₁ : TrigPoly2 Mβ' Mθ' ℝ}
    {q₀ : TrigPoly2 Nβ Nθ ℝ} {q₁ : TrigPoly2 Nβ' Nθ' ℝ}
    (hq₀ : ∀ β θ, q₀.eval β θ * Real.sin θ = p₀.dθ.eval β θ)
    (hq₁ : ∀ β θ, q₁.eval β θ * Real.sin θ = p₁.eval β θ) {β : ℝ} {F G : Fin L → ℝ}
    (h₀ : ∀ θ, p₀.eval β θ = ∑ l, F l * scalarAngularBasis L l θ)
    (h₁ : ∀ θ, p₁.eval β θ = ∑ l, G l * polarAngularBasis L l θ) (θ : ℝ) :
    2 * Real.cos θ * q₀.eval β θ + Real.sin θ * q₀.dθ.eval β θ - 2 * p₀.eval β θ -
        4 * Real.cos θ * q₁.eval β θ - 2 * Real.sin θ * q₁.dθ.eval β θ =
      ∑ l, -((angularEigenvalue l + 2) * F l + 2 * angularEigenvalue l * G l) *
        scalarAngularBasis L l θ := by
  have hd₀ : ∀ t, p₀.dθ.eval β t = ∑ l, -F l * polarAngularBasis L l t := fun t ↦ by
    rw [eval_dθ_of_eval_eq_sum h₀ (fun l x ↦ hasDerivAt_scalarAngularBasis L l x) t]
    exact sum_congr rfl fun l _ ↦ by ring
  have hdd₀ : p₀.dθ.dθ.eval β θ =
      ∑ l, -F l * laurentCos (2 * L) (polarDerivLaurent L l) θ :=
    eval_dθ_of_eval_eq_sum hd₀ (fun l x ↦ hasDerivAt_polarAngularBasis l x) θ
  have hd₁ : p₁.dθ.eval β θ = ∑ l, G l * laurentCos (2 * L) (polarDerivLaurent L l) θ :=
    eval_dθ_of_eval_eq_sum h₁ (fun l x ↦ hasDerivAt_polarAngularBasis l x) θ
  have c₀ := cos_mul_eval_eq_sum_of_mul_sin hq₀ hd₀ θ
  have c₁ := cos_mul_eval_eq_sum_of_mul_sin hq₁ h₁ θ
  have g₀ := eval_dθ_mul_sin_θ hq₀ β θ
  have g₁ := eval_dθ_mul_sin_θ hq₁ β θ
  have e : 2 * Real.cos θ * q₀.eval β θ + Real.sin θ * q₀.dθ.eval β θ - 2 * p₀.eval β θ -
        4 * Real.cos θ * q₁.eval β θ - 2 * Real.sin θ * q₁.dθ.eval β θ =
      Real.cos θ * q₀.eval β θ - 2 * (Real.cos θ * q₁.eval β θ) + p₀.dθ.dθ.eval β θ -
        2 * p₁.dθ.eval β θ - 2 * p₀.eval β θ := by
    linear_combination g₀ - 2 * g₁
  rw [e, c₀, c₁, hdd₀, hd₁, h₀ θ]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by ring

/-- **The polar combination of the angular Laplacian, in the columns.** Let `p₀`, `p₁` be real
tables that at one `β` are `∑_l F_l S_l(θ)` and `∑_l G_l Π_l(θ)` for all `θ`, and `q₁` a table
with `q₁ sin θ = p₁` at every point. Then at `(β, θ)`
`-2 sin θ q₁ + 3 cos θ ∂_θ q₁ + sin θ ∂_θ² q₁ + 2 ∂_θ p₀ = -∑_l (μ_l G_l + 2 F_l) Π_l(θ)`.
For all tables of every degree and all numbers `F_l`, `G_l`. Both sides are continuous in `θ`;
where `sin θ ≠ 0` the identity times `sin² θ` is the second form of the spherical equation
(`polar_second`). The left side is the bracket of `CompactifiedTrig.eval_angularLaplacian_one`
and of `eval_angularLaplacianNumerator_one`. -/
theorem polarNumerator_eq_sum_of_columns {p₀ : TrigPoly2 Mβ Mθ ℝ} {p₁ : TrigPoly2 Mβ' Mθ' ℝ}
    {q₁ : TrigPoly2 Nβ' Nθ' ℝ} (hq₁ : ∀ β θ, q₁.eval β θ * Real.sin θ = p₁.eval β θ) {β : ℝ}
    {F G : Fin L → ℝ} (h₀ : ∀ θ, p₀.eval β θ = ∑ l, F l * scalarAngularBasis L l θ)
    (h₁ : ∀ θ, p₁.eval β θ = ∑ l, G l * polarAngularBasis L l θ) (θ : ℝ) :
    -2 * Real.sin θ * q₁.eval β θ + 3 * Real.cos θ * q₁.dθ.eval β θ +
        Real.sin θ * q₁.dθ.dθ.eval β θ + 2 * p₀.dθ.eval β θ =
      ∑ l, -(angularEigenvalue l * G l + 2 * F l) * polarAngularBasis L l θ := by
  have hP : ∀ l : Fin L, Continuous (polarAngularBasis L l) := fun l ↦ by
    unfold polarAngularBasis; fun_prop
  have hcont : Continuous fun t ↦ ∑ l, -(angularEigenvalue l * G l + 2 * F l) *
      polarAngularBasis L l t :=
    continuous_finsetSum _ fun l _ ↦ continuous_const.mul (hP l)
  have hlhs : Continuous fun t ↦ -2 * Real.sin t * q₁.eval β t +
      3 * Real.cos t * q₁.dθ.eval β t + Real.sin t * q₁.dθ.dθ.eval β t +
      2 * p₀.dθ.eval β t := by
    have := q₁.continuous_eval_θ β
    have := q₁.dθ.continuous_eval_θ β
    have := q₁.dθ.dθ.continuous_eval_θ β
    have := p₀.dθ.continuous_eval_θ β
    fun_prop
  refine congrFun (Continuous.ext_on dense_sin_ne_zero hlhs hcont
    fun t (ht : Real.sin t ≠ 0) ↦ ?_) θ
  have hs2 : Real.sin t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  refine mul_left_cancel₀ hs2 ?_
  have hX := hq₁ β t
  have h2 := eval_dθ_mul_sin_θ hq₁ β t
  have h2' := eval_dθ_dθ_mul_sin_θ hq₁ β t
  have hd₁ : ∀ x, p₁.dθ.eval β x = ∑ l, G l * laurentCos (2 * L) (polarDerivLaurent L l) x :=
    eval_dθ_of_eval_eq_sum h₁ fun l x ↦ hasDerivAt_polarAngularBasis l x
  have hdd₁ : p₁.dθ.dθ.eval β t =
      ∑ l, G l * laurentSin (2 * L) (polarDeriv2Laurent L l) t :=
    eval_dθ_of_eval_eq_sum hd₁ (fun l x ↦ hasDerivAt_polarDeriv l x) t
  have hd₀ : p₀.dθ.eval β t = ∑ l, F l * -polarAngularBasis L l t :=
    eval_dθ_of_eval_eq_sum h₀ (fun l x ↦ hasDerivAt_scalarAngularBasis L l x) t
  have hsec : ∑ l, G l * (Real.sin t ^ 2 * laurentSin (2 * L) (polarDeriv2Laurent L l) t +
        Real.sin t * Real.cos t * laurentCos (2 * L) (polarDerivLaurent L l) t -
        polarAngularBasis L l t) =
      ∑ l, G l * -(angularEigenvalue l * Real.sin t ^ 2 * polarAngularBasis L l t) :=
    sum_congr rfl fun l _ ↦ by rw [polar_second l t]
  have hsum1 : ∑ l, G l * (Real.sin t ^ 2 * laurentSin (2 * L) (polarDeriv2Laurent L l) t +
        Real.sin t * Real.cos t * laurentCos (2 * L) (polarDerivLaurent L l) t -
        polarAngularBasis L l t) =
      Real.sin t ^ 2 * p₁.dθ.dθ.eval β t + Real.sin t * Real.cos t * p₁.dθ.eval β t -
        p₁.eval β t := by
    rw [h₁ t, hd₁ t, hdd₁, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  have hsum2 : Real.sin t ^ 2 * ∑ l, -(angularEigenvalue l * G l + 2 * F l) *
        polarAngularBasis L l t =
      ∑ l, G l * -(angularEigenvalue l * Real.sin t ^ 2 * polarAngularBasis L l t) +
        2 * Real.sin t ^ 2 * p₀.dθ.eval β t := by
    rw [hd₀, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  rw [hsum2, ← hsec, hsum1]
  linear_combination Real.sin t ^ 2 * h2' + Real.sin t * Real.cos t * h2 - hX -
    Real.sin t * q₁.eval β t * Real.sin_sq_add_cos_sq t

/-- **The azimuthal combination of the angular Laplacian, in the columns.** Let `p` be a real
table that at one `β` is `∑_l H_l sin ((2l+2)θ)` for all `θ`, and `q` a table with
`q sin θ = p` at every point. Then at `(β, θ)`
`-2 sin θ q + 3 cos θ ∂_θ q + sin θ ∂_θ² q = ∑_l H_l η_l(θ)`, with level 8's sine series
`η_l` (`swirlLapLaurent`). For all tables of every degree and all numbers `H_l`. The left side
is the bracket of `CompactifiedTrig.eval_angularLaplacian_two` and of
`eval_angularLaplacianNumerator_two`. -/
theorem swirlNumerator_eq_sum_of_columns {p : TrigPoly2 Mβ Mθ ℝ} {q : TrigPoly2 Nβ Nθ ℝ}
    (hq : ∀ β θ, q.eval β θ * Real.sin θ = p.eval β θ) {β : ℝ} {H : Fin L → ℝ}
    (hp : ∀ θ, p.eval β θ = ∑ l : Fin L, H l * Real.sin ((2 * (l : ℝ) + 2) * θ)) (θ : ℝ) :
    -2 * Real.sin θ * q.eval β θ + 3 * Real.cos θ * q.dθ.eval β θ +
        Real.sin θ * q.dθ.dθ.eval β θ =
      ∑ l : Fin L, H l * laurentSin (2 * L) (swirlLapLaurent L l) θ := by
  have hX : ∀ t, q.eval β t = ∑ l : Fin L, H l * swirlQuot l t :=
    eval_eq_sum_swirlQuot_of_mul_sin hq hp
  have hD : ∀ t, q.dθ.eval β t = ∑ l : Fin L, H l * swirlQuotD l t :=
    eval_dθ_of_eval_eq_sum hX fun l t ↦ hasDerivAt_swirlQuot l t
  have hDD : q.dθ.dθ.eval β θ = ∑ l : Fin L, H l * swirlQuotDD l θ :=
    eval_dθ_of_eval_eq_sum hD (fun l t ↦ hasDerivAt_swirlQuotD l t) θ
  rw [hX θ, hD θ, hDD, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [laurentSin_swirlLapLaurent]
  ring

/-! ### Level 8's odd fields are a case -/

section Links

variable {M : ℕ} (B : OddCoefficients M L)

/-- Level 8's `eval_numerator_zero` is `radialNumerator_eq_sum_of_columns` at the tables of an
odd field and its row coefficients. -/
example (β θ : ℝ) :
    (angularLaplacianNumerator B.velocityTrig 0).eval β θ =
      ∑ l : Fin L, -((angularEigenvalue l + 2) * B.radialRowOf cosMode l β +
        2 * angularEigenvalue l * B.polarRowOf cosMode l β) * scalarAngularBasis L l θ := by
  have hU := B.velocityTrig_originSupported
  rw [eval_angularLaplacianNumerator_zero]
  linear_combination radialNumerator_eq_sum_of_columns hU.eval_radialDθDivSinθ_mul_sin
    hU.eval_polarDivSinθ_mul_sin (B.eval_velocityTrig_zero β) (B.eval_velocityTrig_one β) θ

/-- Level 8's `eval_numerator_one` is `polarNumerator_eq_sum_of_columns` at the tables of an
odd field and its row coefficients. -/
example (β θ : ℝ) :
    (angularLaplacianNumerator B.velocityTrig 1).eval β θ =
      ∑ l : Fin L, -(angularEigenvalue l * B.polarRowOf cosMode l β +
        2 * B.radialRowOf cosMode l β) * polarAngularBasis L l θ := by
  have hU := B.velocityTrig_originSupported
  rw [eval_angularLaplacianNumerator_one]
  exact polarNumerator_eq_sum_of_columns hU.eval_polarDivSinθ_mul_sin
    (B.eval_velocityTrig_zero β) (B.eval_velocityTrig_one β) θ

/-- Level 8's `eval_numerator_two` is `swirlNumerator_eq_sum_of_columns` at the tables of an
odd field and its row coefficients. -/
example (β θ : ℝ) :
    (angularLaplacianNumerator B.velocityTrig 2).eval β θ =
      ∑ l : Fin L, B.swirlRowOf cosMode l β * laurentSin (2 * L) (swirlLapLaurent L l) θ := by
  have hU := B.velocityTrig_originSupported
  rw [eval_angularLaplacianNumerator_two]
  exact swirlNumerator_eq_sum_of_columns hU.eval_swirlDivSinθ_mul_sin
    (B.eval_velocityTrig_two β) θ

end Links

end NavierStokes.Nonuniqueness.Determinant
