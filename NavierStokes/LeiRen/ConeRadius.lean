/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Profiles.Activation.ContinuationBarriers
import Mathlib.Tactic.Linarith
import Questions.NavierStokes

/-!
# An explicit stability radius for the admissible stress cone

## Motivation

Lei and Ren write the admissible cone condition of their construction, together with `a > 0`,
as four strict polynomial inequalities `G_j(X) > 0` in a state `X = (a, b, p₁, p₂)` of four
real numbers: the shear over the swirl is `S/F = (-a, b)` and the inertial stress over the
swirl is `I/F = (p₁, p₂)`. How far can a state be moved before the cone is lost? This belongs
to Question `perturbation` (Hou's first question: a small change of the force or of the start),
thought experiment `perturb`: the answer is an explicit radius, the size of a change of the
four coordinates that the cone survives with half of its margin. It is a statement about
quadruples of real numbers, not about a profile or a flow.

## The idea

The four cone functions are the polynomials

* `G₁ = a`,
* `G₂ = a² + b² - 2a`,
* `G₃ = p₁ a - p₂ b - a² - b²`,
* `G₄ = 2 a G₃² - G₂ (p₁ b + p₂ a)²`.

For a compact family of states with all `G_j ≥ g > 0` Lei and Ren take `H` to be `2` plus the
largest absolute value of a coordinate in the family and use the radius `min 1 (g / (512 H⁵))`:
a state within this distance of the family in the maximum norm has all `G_j ≥ g / 2`. This
module proves the pointwise estimate with these constants, for one state with a given bound `H`
and a given margin `g`; it applies uniformly to a compact family once such a bound and a
positive margin are supplied. On the box of size `H ≥ 2` each `G_j` changes by at most
`148 H⁵ ρ` when every coordinate changes by at most `ρ`. A state within `ρ ≤ 1` of a state of
the box of size `H - 1` lies in the box of size `H`, and `148 H⁵ ρ ≤ g / 2` for
`ρ ≤ g / (512 H⁵)`. The source gets the constant `148 H⁵` from a bound for the partial
derivatives of the `G_j`. Here the corresponding Lipschitz bounds on the box of size `H` are
proved from differences of products, and no derivative is used.

The module also links the four inequalities to the cone test of `NavierStokes.ConeAlgebra`.
With `v = (a² + b²)/a`, `P = (p₁ a - p₂ b)/a` and `J = (p₁ b + p₂ a)/a` one has, for `a ≠ 0`,
`v - 2 = G₂/a` and `2 (P - v)² - (v - 2) J² = G₄/a³`, and for every `a`, `P - v = G₃/a`
(`speed_sub_two`, `cone_test_eq`, `stressP_sub_speed`). So for `a > 0` the inequalities
`G₂ > 0`, `G₃ > 0`, `G₄ > 0` hold if and only if `v > 2`, `v < P` and
`(v - 2) J² < 2 (P - v)²` (`cone_iff`), and if and only if `v > 2`, `P > 2` and
`v < ConeAlgebra.coneBound P J` (`cone_iff_coneBound`). These three inequalities are called the
cone test below.

## Main results

* **definition** `NavierStokes.LeiRen.ConeRadius.State`: a quadruple `(a, b, p₁, p₂)`, with the
  cone functions `State.G₁`, `State.G₂`, `State.G₃`, `State.G₄` and the cross term
  `State.cross = p₁ b + p₂ a`. `State.speed`, `State.stressP`, `State.stressJ` are the variables
  `v`, `P` and `J` of the cone test. `State.InBox X H`: all four coordinates of `X` have
  absolute value at most `H`. `State.Near X Y ρ`: each coordinate of `Y` differs from the same
  coordinate of `X` by at most `ρ`. `State.HasMargin X g`: all four cone functions of `X` are
  at least `g`.
* **definition** `NavierStokes.LeiRen.ConeRadius.radius`: the stability radius
  `radius g H = min 1 (g / (512 H⁵))`.
* **general lemma** `NavierStokes.LeiRen.ConeRadius.half_margin`: let `H ≥ 2`, let all coordinates
  of a state `X` have absolute value at most `H - 1`, and let all `G_j(X) ≥ g`. Then every state `Y`
  whose coordinates differ from those of `X` by at most `radius g H` has all `G_j(Y) ≥ g / 2`.
  This holds for all states.
* **general lemma** `NavierStokes.LeiRen.ConeRadius.relaxed_of_near`: if also `g > 0`, then `Y` has
  `v > 2` and satisfies the strict relaxed cone condition
  `NavierStokes.ActivationContinuation.Relaxed` of the default library at `(a, -b, p₁, p₂)`.
* **general lemma** `NavierStokes.LeiRen.ConeRadius.cone_of_near`: under the same hypotheses `Y` has
  `a > 0` and passes the cone test.
* **general lemma** `NavierStokes.LeiRen.ConeRadius.pos_iff_cone`,
  `NavierStokes.LeiRen.ConeRadius.pos_iff_relaxed`: the four inequalities `G_j > 0` hold if and
  only if `a > 0` and the cone test holds, and if and only if `v > 2` and the relaxed cone
  condition holds at `(a, -b, p₁, p₂)`.
* **general lemma** `NavierStokes.LeiRen.ConeRadius.abs_G_sub_le`: for `H ≥ 2` and two states in the
  box of size `H` whose coordinates differ by at most `ρ`, each of the four cone functions differs
  by at most `148 H⁵ ρ`. The single bounds `abs_G₁_sub_le`, `abs_G₂_sub_le`, `abs_G₃_sub_le`,
  `abs_G₄_sub_le` are `ρ`, `5 H ρ`, `8 H ρ` and `148 H⁵ ρ`. (These shared hypotheses are
  sufficient; `abs_G₁_sub_le` needs no box and `abs_G₃_sub_le` no lower bound for `H`.)
* **general lemma** `NavierStokes.LeiRen.ConeRadius.sub_le_of_near`: for `H ≥ 2`, a state `X` in the
  box of size `H - 1` and a state `Y` whose coordinates differ from those of `X` by at most
  `ρ ≤ 1`, `G_j(X) - 148 H⁵ ρ ≤ G_j(Y)` for `j = 1, 2, 3, 4`.
* **one example** `NavierStokes.LeiRen.ConeRadius.sample_stable`: the instance `H = 5`, `g = 3`,
  `X = (3, 0, 4, 0)`, where `radius 3 5 = 3/1600000` (`radius_three_five`). Every state whose
  coordinates differ from those of `(3, 0, 4, 0)` by at most `3/1600000` has all four cone
  functions at least `3/2`, has `a > 0` and passes the cone test. `sample_values` computes the
  cone functions of `X` (`3`, `3`, `3` and `54`), and `sample_hypotheses` says that the
  hypotheses of `half_margin` hold for `H = 5`, `g = 3` and `X = Y = (3, 0, 4, 0)`.

## Relations

* The cone test is that of `NavierStokes.ConeAlgebra.true_cone_iff`, with the bound
  `NavierStokes.ConeAlgebra.coneBound` of the default library.
* The relaxed cone is `NavierStokes.ActivationContinuation.Relaxed`, with
  `NavierStokes.ActivationContinuation.shearSize`,
  `NavierStokes.ActivationContinuation.projection` and
  `NavierStokes.ActivationContinuation.transverse`. `shearSize_neg`, `projection_neg` and
  `transverse_neg` identify them with `v`, `P` and `J` at the shear `(a, -b)`; the sign of `b`
  is the convention of Lei and Ren.
* Inside the module, `half_margin` follows from `sub_le_of_near`, which follows from
  `abs_G_sub_le`. `cone_of_near` and `relaxed_of_near` are corollaries of `half_margin`, through
  `State.HasMargin.cone` and `pos_iff_relaxed`. `sample_stable` is the instance of
  `half_margin` and `cone_of_near` at the state `sample`.
* No later module uses this one.

## What stays open

All statements are about arbitrary quadruples of real numbers. The stability statements are for
one state `X` at a time and need `H ≥ 2` and coordinates of `X` of absolute value at most
`H - 1`; the choice of `H` in the source implies both. The file contains no velocity profile, no
compact family of states and no bound for the distance between the states of two profiles. The
constants `148` and `512` are not claimed to be the best ones, and nothing is proved about a
perturbed flow.

## References

* Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part I*,
  arXiv:2609.35406v3, Section 7.4: the four cone functions (7.29), and the bound, the margin
  and the radius of (7.30). The variables `κ`, `H(t₀)` and `J(t₀)` are in (7.3) of Section 7.1.
-/

noncomputable section

namespace NavierStokes.LeiRen.ConeRadius

/-! ### Two inequalities for products of real numbers -/

/-- If `|x| ≤ A` and `|y| ≤ B`, then `|x * y| ≤ A * B`. -/
private theorem abs_mul_le_mul {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

/-- The difference of two products: if `|x| ≤ A`, `|y'| ≤ B`, `|x' - x| ≤ δ` and `|y' - y| ≤ ε`,
then `|x' * y' - x * y| ≤ A * ε + B * δ`. -/
private theorem abs_mul_sub_mul_le {x y x' y' A B δ ε : ℝ} (hx : |x| ≤ A) (hy' : |y'| ≤ B)
    (hdx : |x' - x| ≤ δ) (hdy : |y' - y| ≤ ε) : |x' * y' - x * y| ≤ A * ε + B * δ := by
  rw [show x' * y' - x * y = x * (y' - y) + y' * (x' - x) by ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_mul_le_mul hx hdy) (abs_mul_le_mul hy' hdx))

/-! ### States, cone functions and cone variables -/

/-- A state `(a, b, p₁, p₂)` of the cone test. In the notation of Lei and Ren the shear over the
swirl is `S/F = (-a, b)` and the inertial stress over the swirl is `I/F = (p₁, p₂)`. The fields
`p₁`, `p₂` are these stress coordinates, not the functions `NaturalEntrance.p1` and
`NaturalEntrance.p2` of the default library. -/
structure State where
  /-- The shear coordinate `a`: the first component of the shear over the swirl is `-a`. -/
  a : ℝ
  /-- The shear coordinate `b`: the second component of the shear over the swirl is `b`. -/
  b : ℝ
  /-- The first component of the inertial stress over the swirl. -/
  p₁ : ℝ
  /-- The second component of the inertial stress over the swirl. -/
  p₂ : ℝ

namespace State

/-- The cone function `G₁ = a`. -/
def G₁ (X : State) : ℝ := X.a

/-- The cone function `G₂ = a² + b² - 2a`. -/
def G₂ (X : State) : ℝ := X.a ^ 2 + X.b ^ 2 - 2 * X.a

/-- The cone function `G₃ = p₁ a - p₂ b - a² - b²`. -/
def G₃ (X : State) : ℝ := X.p₁ * X.a - X.p₂ * X.b - X.a ^ 2 - X.b ^ 2

/-- The cross term `p₁ b + p₂ a` of the inertial stress and the shear. -/
def cross (X : State) : ℝ := X.p₁ * X.b + X.p₂ * X.a

/-- The cone function `G₄ = 2 a G₃² - G₂ (p₁ b + p₂ a)²`. -/
def G₄ (X : State) : ℝ := 2 * X.a * X.G₃ ^ 2 - X.G₂ * X.cross ^ 2

/-- The cone speed `v = (a² + b²) / a`, the variable `v` of `ConeAlgebra.true_cone_iff`. For
`a > 0` it is the `κ` of Lei and Ren. The definition covers all states by the total division of
Lean. -/
def speed (X : State) : ℝ := (X.a ^ 2 + X.b ^ 2) / X.a

/-- The stress variable `P = (p₁ a - p₂ b) / a` of `ConeAlgebra.true_cone_iff`. For `a ≠ 0` and
`t₀ = -b/a` it is `p₁ + p₂ t₀`, which Lei and Ren write `H(t₀)` in (7.3). -/
def stressP (X : State) : ℝ := (X.p₁ * X.a - X.p₂ * X.b) / X.a

/-- The stress variable `J = (p₁ b + p₂ a) / a` of `ConeAlgebra.true_cone_iff`. For `a ≠ 0` and
`t₀ = -b/a` it is `p₂ - p₁ t₀`, which Lei and Ren write `J(t₀)` in (7.3). -/
def stressJ (X : State) : ℝ := X.cross / X.a

/-- All four coordinates of `X` have absolute value at most `H`: the state lies in the box of
size `H`. -/
def InBox (X : State) (H : ℝ) : Prop := |X.a| ≤ H ∧ |X.b| ≤ H ∧ |X.p₁| ≤ H ∧ |X.p₂| ≤ H

/-- Each coordinate of `Y` differs from the same coordinate of `X` by at most `ρ`. -/
def Near (X Y : State) (ρ : ℝ) : Prop :=
  |Y.a - X.a| ≤ ρ ∧ |Y.b - X.b| ≤ ρ ∧ |Y.p₁ - X.p₁| ≤ ρ ∧ |Y.p₂ - X.p₂| ≤ ρ

/-- All four cone functions of `X` are at least `g`. -/
def HasMargin (X : State) (g : ℝ) : Prop := g ≤ X.G₁ ∧ g ≤ X.G₂ ∧ g ≤ X.G₃ ∧ g ≤ X.G₄

/-- A state in the box of size `H` lies in the box of every size `K ≥ H`. -/
theorem InBox.mono {H K : ℝ} {X : State} (hX : X.InBox H) (hHK : H ≤ K) : X.InBox K :=
  ⟨hX.1.trans hHK, hX.2.1.trans hHK, hX.2.2.1.trans hHK, hX.2.2.2.trans hHK⟩

/-- If the coordinates of two states differ by at most `ρ`, then `ρ ≥ 0`. -/
theorem Near.nonneg {ρ : ℝ} {X Y : State} (hXY : X.Near Y ρ) : 0 ≤ ρ :=
  (abs_nonneg _).trans hXY.1

/-- For `ρ ≥ 0`, the coordinates of a state differ from themselves by at most `ρ`. -/
theorem Near.refl {ρ : ℝ} (hρ : 0 ≤ ρ) (X : State) : X.Near X ρ := by
  simp [Near, hρ]

/-- If `X` lies in the box of size `H` and the coordinates of `Y` differ from those of `X` by at
most `ρ`, then `Y` lies in the box of size `H + ρ`. -/
theorem InBox.of_near {H ρ : ℝ} {X Y : State} (hX : X.InBox H) (hXY : X.Near Y ρ) :
    Y.InBox (H + ρ) := by
  obtain ⟨ha, hb, hp₁, hp₂⟩ := hX
  obtain ⟨hda, hdb, hdp₁, hdp₂⟩ := hXY
  exact ⟨by linarith [abs_sub_abs_le_abs_sub Y.a X.a],
    by linarith [abs_sub_abs_le_abs_sub Y.b X.b],
    by linarith [abs_sub_abs_le_abs_sub Y.p₁ X.p₁],
    by linarith [abs_sub_abs_le_abs_sub Y.p₂ X.p₂]⟩

end State

open State

/-! ### The link to the cone test of `NavierStokes.ConeAlgebra` -/

/-- For `a ≠ 0`, `v - 2 = G₂ / a`. -/
theorem speed_sub_two {X : State} (ha : X.a ≠ 0) : X.speed - 2 = X.G₂ / X.a := by
  rw [speed, G₂, eq_div_iff ha, sub_mul, div_mul_cancel₀ _ ha]

/-- The identity `P - v = G₃ / a`. It needs no hypothesis on `a`: for `a = 0` both sides are `0`,
because `x / 0 = 0` for real numbers in Mathlib. -/
theorem stressP_sub_speed (X : State) : X.stressP - X.speed = X.G₃ / X.a := by
  rw [stressP, speed, G₃, ← sub_div, sub_add_eq_sub_sub]

/-- For `a ≠ 0`, `2 (P - v)² - (v - 2) J² = G₄ / a³`. -/
theorem cone_test_eq {X : State} (ha : X.a ≠ 0) :
    2 * (X.stressP - X.speed) ^ 2 - (X.speed - 2) * X.stressJ ^ 2 = X.G₄ / X.a ^ 3 := by
  rw [stressP_sub_speed, speed_sub_two ha, stressJ, G₄]
  field_simp

/-- For `a > 0`, the inequalities `G₂ > 0`, `G₃ > 0` and `G₄ > 0` hold if and only if `v > 2`,
`v < P` and `(v - 2) J² < 2 (P - v)²`. The right side is the quadratic test of
`ConeAlgebra.true_cone_iff`, together with its hypothesis `v > 2`. -/
theorem cone_iff {X : State} (ha : 0 < X.a) :
    (0 < X.G₂ ∧ 0 < X.G₃ ∧ 0 < X.G₄) ↔
      (2 < X.speed ∧ X.speed < X.stressP ∧
        (X.speed - 2) * X.stressJ ^ 2 < 2 * (X.stressP - X.speed) ^ 2) := by
  have h₂ : 2 < X.speed ↔ 0 < X.G₂ :=
    sub_pos.symm.trans (by rw [speed_sub_two ha.ne', div_pos_iff_of_pos_right ha])
  have h₃ : X.speed < X.stressP ↔ 0 < X.G₃ :=
    sub_pos.symm.trans (by rw [stressP_sub_speed, div_pos_iff_of_pos_right ha])
  have h₄ : (X.speed - 2) * X.stressJ ^ 2 < 2 * (X.stressP - X.speed) ^ 2 ↔ 0 < X.G₄ :=
    sub_pos.symm.trans
      (by rw [cone_test_eq ha.ne', div_pos_iff_of_pos_right (pow_pos ha 3)])
  exact (and_congr h₂ (and_congr h₃ h₄)).symm

/-- For `a > 0`, the inequalities `G₂ > 0`, `G₃ > 0` and `G₄ > 0` hold if and only if `v > 2`,
`P > 2` and `v < U(P, J)`, where `U` is `ConeAlgebra.coneBound`. -/
theorem cone_iff_coneBound {X : State} (ha : 0 < X.a) :
    (0 < X.G₂ ∧ 0 < X.G₃ ∧ 0 < X.G₄) ↔
      (2 < X.speed ∧ 2 < X.stressP ∧ X.speed < ConeAlgebra.coneBound X.stressP X.stressJ) :=
  (cone_iff ha).trans (and_congr_right fun hv ↦ (ConeAlgebra.true_cone_iff hv).symm)

/-- The four inequalities `G₁ > 0`, `G₂ > 0`, `G₃ > 0`, `G₄ > 0` hold if and only if `a > 0`,
`v > 2`, `P > 2` and `v < U(P, J)`, where `U` is `ConeAlgebra.coneBound`.

Why it matters: the four polynomial inequalities of Lei and Ren are the cone test of the
default library together with `a > 0`, for every state.
Proof idea: `G₁ = a`, and for `a > 0` the other three are `cone_iff_coneBound`. -/
theorem pos_iff_cone (X : State) :
    (0 < X.G₁ ∧ 0 < X.G₂ ∧ 0 < X.G₃ ∧ 0 < X.G₄) ↔
      (0 < X.a ∧ 2 < X.speed ∧ 2 < X.stressP ∧
        X.speed < ConeAlgebra.coneBound X.stressP X.stressJ) :=
  and_congr_right fun ha ↦ cone_iff_coneBound ha

/-- A state whose four cone functions are at least `g > 0` has `a > 0` and passes the cone test:
`v > 2`, `P > 2` and `v < U(P, J)`, where `U` is `ConeAlgebra.coneBound`. -/
theorem State.HasMargin.cone {g : ℝ} {X : State} (hg : 0 < g) (hX : X.HasMargin g) :
    0 < X.a ∧ 2 < X.speed ∧ 2 < X.stressP ∧
      X.speed < ConeAlgebra.coneBound X.stressP X.stressJ :=
  (pos_iff_cone X).mp
    ⟨hg.trans_le hX.1, hg.trans_le hX.2.1, hg.trans_le hX.2.2.1, hg.trans_le hX.2.2.2⟩

/-! ### Bounds and Lipschitz bounds on a box -/

/-- If all coordinates of `X` have absolute value at most `H`, then `|p₁ b + p₂ a| ≤ 2 H²`. -/
theorem abs_cross_le {H : ℝ} {X : State} (hX : X.InBox H) : |X.cross| ≤ 2 * H ^ 2 := by
  obtain ⟨ha, hb, hp₁, hp₂⟩ := hX
  have h₁ := abs_le.mp (abs_mul_le_mul hp₁ hb)
  have h₂ := abs_le.mp (abs_mul_le_mul hp₂ ha)
  rw [cross, abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- If `H ≥ 2` and all coordinates of `X` have absolute value at most `H`, then
`|G₂(X)| ≤ 3 H²`. -/
theorem abs_G₂_le {H : ℝ} {X : State} (hH : 2 ≤ H) (hX : X.InBox H) : |X.G₂| ≤ 3 * H ^ 2 := by
  have h₁ := abs_le.mp (abs_mul_le_mul hX.1 hX.1)
  have h₂ := abs_le.mp (abs_mul_le_mul hX.2.1 hX.2.1)
  have h₃ := abs_le.mp hX.1
  have hH₂ : 0 ≤ (H - 2) * H := mul_nonneg (sub_nonneg.mpr hH) (by linarith)
  rw [G₂, abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, hH₂]

/-- If all coordinates of `X` have absolute value at most `H`, then `|G₃(X)| ≤ 4 H²`. -/
theorem abs_G₃_le {H : ℝ} {X : State} (hX : X.InBox H) : |X.G₃| ≤ 4 * H ^ 2 := by
  obtain ⟨ha, hb, hp₁, hp₂⟩ := hX
  have h₁ := abs_le.mp (abs_mul_le_mul hp₁ ha)
  have h₂ := abs_le.mp (abs_mul_le_mul hp₂ hb)
  have h₃ := abs_le.mp (abs_mul_le_mul ha ha)
  have h₄ := abs_le.mp (abs_mul_le_mul hb hb)
  rw [G₃, abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]

/-- If all coordinates of `X` and `Y` have absolute value at most `H` and the coordinates of `Y`
differ from those of `X` by at most `ρ`, then the cross terms `p₁ b + p₂ a` of `X` and `Y` differ
by at most `4 H ρ`. -/
theorem abs_cross_sub_le {H ρ : ℝ} {X Y : State} (hX : X.InBox H) (hY : Y.InBox H)
    (hXY : X.Near Y ρ) : |Y.cross - X.cross| ≤ 4 * H * ρ := by
  obtain ⟨-, -, hp₁, hp₂⟩ := hX
  obtain ⟨ha', hb', -, -⟩ := hY
  obtain ⟨hda, hdb, hdp₁, hdp₂⟩ := hXY
  have h₁ := abs_le.mp (abs_mul_sub_mul_le hp₁ hb' hdp₁ hdb)
  have h₂ := abs_le.mp (abs_mul_sub_mul_le hp₂ ha' hdp₂ hda)
  rw [cross, cross, abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- If the coordinates of `Y` differ from those of `X` by at most `ρ`, then
`|G₁(Y) - G₁(X)| ≤ ρ`.

Why it matters: it is the first of the four Lipschitz bounds behind `abs_G_sub_le`.
Proof idea: `G₁` is the coordinate `a`. -/
theorem abs_G₁_sub_le {ρ : ℝ} {X Y : State} (hXY : X.Near Y ρ) : |Y.G₁ - X.G₁| ≤ ρ :=
  hXY.1

/-- If `H ≥ 2`, all coordinates of `X` and `Y` have absolute value at most `H` and the
coordinates of `Y` differ from those of `X` by at most `ρ`, then `|G₂(Y) - G₂(X)| ≤ 5 H ρ`.

Why it matters: it is the second of the four Lipschitz bounds behind `abs_G_sub_le`.
Proof idea: the squares `a²` and `b²` change by at most `2 H ρ` each, and `2a` by at most
`2 ρ ≤ H ρ`. -/
theorem abs_G₂_sub_le {H ρ : ℝ} {X Y : State} (hH : 2 ≤ H) (hX : X.InBox H) (hY : Y.InBox H)
    (hXY : X.Near Y ρ) : |Y.G₂ - X.G₂| ≤ 5 * H * ρ := by
  have h₁ := abs_le.mp (abs_mul_sub_mul_le hX.1 hY.1 hXY.1 hXY.1)
  have h₂ := abs_le.mp (abs_mul_sub_mul_le hX.2.1 hY.2.1 hXY.2.1 hXY.2.1)
  have h₃ := abs_le.mp hXY.1
  have hρ : 0 ≤ (H - 2) * ρ := mul_nonneg (sub_nonneg.mpr hH) hXY.nonneg
  rw [G₂, G₂, abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, hρ]

/-- If all coordinates of `X` and `Y` have absolute value at most `H` and the coordinates of `Y`
differ from those of `X` by at most `ρ`, then `|G₃(Y) - G₃(X)| ≤ 8 H ρ`. No lower bound for `H`
is needed.

Why it matters: it is the third of the four Lipschitz bounds behind `abs_G_sub_le`.
Proof idea: `G₃` is a sum of four products of two coordinates, and each product changes by at
most `2 H ρ`. -/
theorem abs_G₃_sub_le {H ρ : ℝ} {X Y : State} (hX : X.InBox H) (hY : Y.InBox H)
    (hXY : X.Near Y ρ) : |Y.G₃ - X.G₃| ≤ 8 * H * ρ := by
  obtain ⟨ha, hb, hp₁, hp₂⟩ := hX
  obtain ⟨ha', hb', -, -⟩ := hY
  obtain ⟨hda, hdb, hdp₁, hdp₂⟩ := hXY
  have h₁ := abs_le.mp (abs_mul_sub_mul_le hp₁ ha' hdp₁ hda)
  have h₂ := abs_le.mp (abs_mul_sub_mul_le hp₂ hb' hdp₂ hdb)
  have h₃ := abs_le.mp (abs_mul_sub_mul_le ha ha' hda hda)
  have h₄ := abs_le.mp (abs_mul_sub_mul_le hb hb' hdb hdb)
  rw [G₃, G₃, abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]

/-- If `H ≥ 2`, all coordinates of `X` and `Y` have absolute value at most `H` and the
coordinates of `Y` differ from those of `X` by at most `ρ`, then
`|G₄(Y) - G₄(X)| ≤ 148 H⁵ ρ`.

Why it matters: this is the largest of the four Lipschitz constants, the `148 H⁵` that the
stability radius divides by.
Proof idea: the term `2 a G₃²` contributes `160 H⁴ ρ ≤ 80 H⁵ ρ` and the term
`G₂ (p₁ b + p₂ a)²` contributes `68 H⁵ ρ`. -/
theorem abs_G₄_sub_le {H ρ : ℝ} {X Y : State} (hH : 2 ≤ H) (hX : X.InBox H) (hY : Y.InBox H)
    (hXY : X.Near Y ρ) : |Y.G₄ - X.G₄| ≤ 148 * H ^ 5 * ρ := by
  have hG₃ := abs_G₃_le hX
  have hG₃' := abs_G₃_le hY
  have hdG₃ := abs_G₃_sub_le hX hY hXY
  have hQ := abs_cross_le hX
  have hQ' := abs_cross_le hY
  have hdQ := abs_cross_sub_le hX hY hXY
  -- `|a' G₃'² - a G₃²| ≤ 80 H⁴ ρ`
  have h₁ := abs_le.mp (abs_mul_sub_mul_le hX.1 (abs_mul_le_mul hG₃' hG₃') hXY.1
    (abs_mul_sub_mul_le hG₃ hG₃' hdG₃ hdG₃))
  -- `|G₂' Q'² - G₂ Q²| ≤ 68 H⁵ ρ`
  have h₂ := abs_le.mp (abs_mul_sub_mul_le (abs_G₂_le hH hX) (abs_mul_le_mul hQ' hQ')
    (abs_G₂_sub_le hH hX hY hXY) (abs_mul_sub_mul_le hQ hQ' hdQ hdQ))
  have hρ : 0 ≤ (H - 2) * (H ^ 4 * ρ) :=
    mul_nonneg (sub_nonneg.mpr hH) (mul_nonneg (by positivity) hXY.nonneg)
  rw [G₄, G₄, abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, hρ]

/-- The uniform form of the four Lipschitz bounds. If `H ≥ 2`, all coordinates of `X` and `Y`
have absolute value at most `H` and the coordinates of `Y` differ from those of `X` by at most
`ρ`, then `|G_j(Y) - G_j(X)| ≤ 148 H⁵ ρ` for `j = 1, 2, 3, 4`.

Why it matters: one constant for the four cone functions is what the stability radius divides
by.
Proof idea: the single bounds `ρ`, `5 H ρ`, `8 H ρ` and `148 H⁵ ρ` of `abs_G₁_sub_le` to
`abs_G₄_sub_le`, and `1 ≤ 5 H ≤ 8 H ≤ 148 H⁵` for `H ≥ 2`. -/
theorem abs_G_sub_le {H ρ : ℝ} {X Y : State} (hH : 2 ≤ H) (hX : X.InBox H) (hY : Y.InBox H)
    (hXY : X.Near Y ρ) :
    |Y.G₁ - X.G₁| ≤ 148 * H ^ 5 * ρ ∧ |Y.G₂ - X.G₂| ≤ 148 * H ^ 5 * ρ ∧
      |Y.G₃ - X.G₃| ≤ 148 * H ^ 5 * ρ ∧ |Y.G₄ - X.G₄| ≤ 148 * H ^ 5 * ρ := by
  have hρ := hXY.nonneg
  have hK : 8 * H ≤ 148 * H ^ 5 := by
    have h := mul_nonneg (by linarith : (0 : ℝ) ≤ H)
      (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hH 4))
    linarith
  exact ⟨(abs_G₁_sub_le hXY).trans (le_mul_of_one_le_left hρ (by linarith)),
    (abs_G₂_sub_le hH hX hY hXY).trans (mul_le_mul_of_nonneg_right (by linarith) hρ),
    (abs_G₃_sub_le hX hY hXY).trans (mul_le_mul_of_nonneg_right hK hρ),
    abs_G₄_sub_le hH hX hY hXY⟩

/-! ### The stability radius -/

/-- The stability radius `min 1 (g / (512 H⁵))` for the margin `g` and the bound `H`. -/
def radius (g H : ℝ) : ℝ := min 1 (g / (512 * H ^ 5))

/-- The stability radius is at most `1`. -/
theorem radius_le_one (g H : ℝ) : radius g H ≤ 1 := min_le_left _ _

/-- The stability radius is positive for `g > 0` and `H > 0`. -/
theorem radius_pos {g H : ℝ} (hg : 0 < g) (hH : 0 < H) : 0 < radius g H :=
  lt_min one_pos (div_pos hg (mul_pos (by norm_num) (pow_pos hH 5)))

/-- For `H > 0`, `512 H⁵ · radius g H ≤ g`. -/
theorem radius_mul_le (g : ℝ) {H : ℝ} (hH : 0 < H) : radius g H * (512 * H ^ 5) ≤ g :=
  (le_div_iff₀ (mul_pos (by norm_num) (pow_pos hH 5))).mp (min_le_right _ _)

/-- The loss of margin with the constant `148 H⁵`. Let `H ≥ 2`, let all coordinates of `X` have
absolute value at most `H - 1`, and let the coordinates of `Y` differ from those of `X` by at
most `ρ ≤ 1`. Then `G_j(X) - 148 H⁵ ρ ≤ G_j(Y)` for `j = 1, 2, 3, 4`.

Why it matters: it bounds the loss of each cone function for every distance `ρ ≤ 1`, before a
radius is chosen.
Proof idea: `Y` lies in the box of size `H - 1 + ρ ≤ H`, so `abs_G_sub_le` applies on the box
of size `H`. -/
theorem sub_le_of_near {H ρ : ℝ} {X Y : State} (hH : 2 ≤ H) (hρ : ρ ≤ 1)
    (hX : X.InBox (H - 1)) (hXY : X.Near Y ρ) :
    X.G₁ - 148 * H ^ 5 * ρ ≤ Y.G₁ ∧ X.G₂ - 148 * H ^ 5 * ρ ≤ Y.G₂ ∧
      X.G₃ - 148 * H ^ 5 * ρ ≤ Y.G₃ ∧ X.G₄ - 148 * H ^ 5 * ρ ≤ Y.G₄ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := abs_G_sub_le hH (hX.mono (by linarith))
    ((hX.of_near hXY).mono (by linarith)) hXY
  exact ⟨by linarith [(abs_le.mp h₁).1], by linarith [(abs_le.mp h₂).1],
    by linarith [(abs_le.mp h₃).1], by linarith [(abs_le.mp h₄).1]⟩

/-- **The stability radius keeps half of the margin.** Let `H ≥ 2`, let all coordinates of `X`
have absolute value at most `H - 1`, and let all four cone functions of `X` be at least `g`. If
the coordinates of `Y` differ from those of `X` by at most
`radius g H = min 1 (g / (512 H⁵))`, then all four cone functions of `Y` are at least `g / 2`.
The hypothesis `g > 0` is not needed: the last hypothesis implies `radius g H ≥ 0` and so
`g ≥ 0`. The statement is for all states `X` and `Y`.

Why it matters: this is the pointwise estimate behind the radius (7.30) of Lei and Ren. A
change of every coordinate by at most the radius costs at most half of the margin of the
admissible cone.
Proof idea: `sub_le_of_near` bounds the loss of each `G_j` by `148 H⁵ · radius g H`, and this
is at most `g / 2` because `512 H⁵ · radius g H ≤ g`. -/
@[answers perturbation : lemma]
theorem half_margin {H g : ℝ} {X Y : State} (hH : 2 ≤ H) (hX : X.InBox (H - 1))
    (hXg : X.HasMargin g) (hXY : X.Near Y (radius g H)) : Y.HasMargin (g / 2) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := sub_le_of_near hH (radius_le_one g H) hX hXY
  obtain ⟨g₁, g₂, g₃, g₄⟩ := hXg
  have hr := radius_mul_le g (by linarith : 0 < H)
  have h0 : 0 ≤ radius g H * H ^ 5 := mul_nonneg hXY.nonneg (pow_nonneg (by linarith) 5)
  have hloss : 148 * H ^ 5 * radius g H ≤ g / 2 := by linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Under the hypotheses of `half_margin` and `g > 0`, the state `Y` has `a > 0` and passes the
cone test: `v > 2`, `P > 2` and `v < U(P, J)`, where `U` is `ConeAlgebra.coneBound`.

Why it matters: the radius is then a statement about the cone test of `NavierStokes.ConeAlgebra`:
every state within the radius of a state with a positive margin is in the cone.
Proof idea: `half_margin` gives all `G_j(Y) ≥ g / 2 > 0`, and `State.HasMargin.cone`
translates the four inequalities. -/
theorem cone_of_near {H g : ℝ} {X Y : State} (hH : 2 ≤ H) (hg : 0 < g) (hX : X.InBox (H - 1))
    (hXg : X.HasMargin g) (hXY : X.Near Y (radius g H)) :
    0 < Y.a ∧ 2 < Y.speed ∧ 2 < Y.stressP ∧
      Y.speed < ConeAlgebra.coneBound Y.stressP Y.stressJ :=
  (half_margin hH hX hXg hXY).cone (half_pos hg)

/-! ### The relaxed cone of the default library -/

section Relaxed

open NavierStokes.ActivationContinuation

/-- The cone speed `v_s` of the default library at the shear `(a, -b)` is `v`, for every
state. For `a = 0` both sides are `0`, because `x / 0 = 0` for real numbers in Mathlib. -/
theorem shearSize_neg (X : State) : shearSize X.a (-X.b) = X.speed := by
  rcases eq_or_ne X.a 0 with ha | ha
  · simp [shearSize, State.speed, ha]
  · unfold shearSize State.speed
    field_simp

/-- For `a ≠ 0`, the projection `P_c` of the default library at the shear `(a, -b)` is `P`. -/
theorem projection_neg (X : State) (ha : X.a ≠ 0) :
    projection X.p₁ X.p₂ X.a (-X.b) = X.stressP := by
  unfold projection State.stressP
  field_simp
  ring

/-- For `a ≠ 0`, the transverse component `J_c` of the default library at the shear `(a, -b)`
is `J`. -/
theorem transverse_neg (X : State) (ha : X.a ≠ 0) :
    transverse X.p₁ X.p₂ X.a (-X.b) = X.stressJ := by
  unfold transverse State.stressJ State.cross
  field_simp
  ring

/-- The four inequalities `G_j > 0` hold if and only if `v > 2` and the strict relaxed cone
condition `ActivationContinuation.Relaxed` of the default library holds for the shear `(a, -b)`
and the coefficients `(p₁, p₂)`. The sign of `b` is the convention of Lei and Ren, whose tilt
is `-b/a` where the default library has `t_s = b/a`.

Why it matters: the four polynomial inequalities of Lei and Ren and the relaxed cone (4.21) of
the paper, in the form of the default library, are the same condition once `v > 2` is added.
Proof idea: `pos_iff_cone`, with `shearSize_neg`, `projection_neg` and `transverse_neg` to
rewrite `v`, `P` and `J` in the variables of the default library. -/
theorem pos_iff_relaxed (X : State) :
    (0 < X.G₁ ∧ 0 < X.G₂ ∧ 0 < X.G₃ ∧ 0 < X.G₄) ↔
      (2 < X.speed ∧ Relaxed X.a (-X.b) X.p₁ X.p₂) := by
  rw [pos_iff_cone]
  constructor
  · rintro ⟨ha, hv, hP, hU⟩
    refine ⟨hv, ha, ?_, ?_⟩
    · rw [projection_neg X ha.ne']
      exact hP
    · rw [shearSize_neg X, projection_neg X ha.ne', transverse_neg X ha.ne']
      exact hU
  · rintro ⟨hv, ha, hP, hU⟩
    rw [projection_neg X ha.ne'] at hP
    rw [shearSize_neg X, projection_neg X ha.ne', transverse_neg X ha.ne'] at hU
    exact ⟨ha, hv, hP, hU⟩

/-- **The stability radius in the variables of the default library.** Let `H ≥ 2` and `g > 0`,
let all coordinates of `X` have absolute value at most `H - 1`, and let all four cone functions
of `X` be at least `g`. Then every state `Y` whose coordinates differ from those of `X` by at
most `radius g H` has `v > 2` and satisfies the strict relaxed cone condition
`ActivationContinuation.Relaxed` at `(a, -b, p₁, p₂)`. These are the hypotheses of `half_margin`
with `g > 0`; the statement is for all states `X` and `Y`.

Why it matters: the explicit radius is then a statement about the relaxed cone (4.21) of the
paper in the form that the default library uses.
Proof idea: `half_margin` gives all `G_j(Y) ≥ g / 2 > 0`, and `pos_iff_relaxed` translates the
four inequalities. -/
@[answers perturbation : lemma]
theorem relaxed_of_near {H g : ℝ} {X Y : State} (hH : 2 ≤ H) (hg : 0 < g)
    (hX : X.InBox (H - 1)) (hXg : X.HasMargin g) (hXY : X.Near Y (radius g H)) :
    2 < Y.speed ∧ Relaxed Y.a (-Y.b) Y.p₁ Y.p₂ := by
  obtain ⟨h1, h2, h3, h4⟩ := half_margin hH hX hXg hXY
  have hpos : 0 < g / 2 := half_pos hg
  exact (pos_iff_relaxed Y).mp ⟨by linarith, by linarith, by linarith, by linarith⟩

end Relaxed

/-! ### An explicit state in the cone -/

/-- The state `(a, b, p₁, p₂) = (3, 0, 4, 0)`. -/
def sample : State := ⟨3, 0, 4, 0⟩

/-- The cone functions of the state `(3, 0, 4, 0)` are `G₁ = 3`, `G₂ = 3`, `G₃ = 3` and
`G₄ = 54`.

Why it matters: these values give the margin `g = 3` of `sample_hypotheses`. One example.
Proof idea: evaluation of the four polynomials. -/
theorem sample_values : sample.G₁ = 3 ∧ sample.G₂ = 3 ∧ sample.G₃ = 3 ∧ sample.G₄ = 54 := by
  norm_num [sample, G₁, G₂, G₃, G₄, cross]

/-- The hypotheses of `half_margin` are satisfiable. For `H = 5` and `g = 3`, all coordinates of
the state `X = (3, 0, 4, 0)` have absolute value at most `H - 1`, all four cone functions of `X`
are at least `g`, and the coordinates of `Y = X` differ from those of `X` by at most
`radius g H`.

Why it matters: `half_margin` is not an empty statement. One example.
Proof idea: the box by evaluation, the margin from `sample_values`, and the last part because
`radius 3 5 > 0`. -/
theorem sample_hypotheses :
    sample.InBox (5 - 1) ∧ sample.HasMargin 3 ∧ sample.Near sample (radius 3 5) := by
  refine ⟨by norm_num [sample, InBox], ?_, Near.refl (radius_pos (by norm_num) (by norm_num)).le _⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := sample_values
  exact ⟨h₁.ge, h₂.ge, h₃.ge, by rw [h₄]; norm_num⟩

/-- The stability radius for `g = 3` and `H = 5` is `3 / 1600000`.

Why it matters: it turns the radius of `sample_stable` into a number. One example.
Proof idea: `3 / (512 · 5⁵) = 3 / 1600000 ≤ 1`, so the minimum is the second entry. -/
theorem radius_three_five : radius 3 5 = 3 / 1600000 := by
  have h : (3 : ℝ) / (512 * 5 ^ 5) ≤ 1 := by norm_num
  rw [radius, min_eq_right h]
  norm_num

/-- The instance `H = 5`, `g = 3`, `X = (3, 0, 4, 0)` of `half_margin` and `cone_of_near`. Every
state `Y` whose coordinates differ from those of `(3, 0, 4, 0)` by at most `3 / 1600000` has all
four cone functions at least `3 / 2`, has `a > 0` and passes the cone test: `v > 2`, `P > 2` and
`v < U(P, J)`, where `U` is `ConeAlgebra.coneBound`.

Why it matters: the hypotheses of `half_margin` and `cone_of_near` are satisfiable, with a
radius that is a positive number. One example.
Proof idea: `sample_hypotheses` gives the box and the margin, and `radius_three_five` evaluates
the radius. -/
theorem sample_stable {Y : State} (hY : sample.Near Y (3 / 1600000)) :
    Y.HasMargin (3 / 2) ∧ 0 < Y.a ∧ 2 < Y.speed ∧ 2 < Y.stressP ∧
      Y.speed < ConeAlgebra.coneBound Y.stressP Y.stressJ := by
  rw [← radius_three_five] at hY
  obtain ⟨hbox, hmargin, -⟩ := sample_hypotheses
  exact ⟨half_margin (by norm_num) hbox hmargin hY,
    cone_of_near (by norm_num) (by norm_num) hbox hmargin hY⟩

end NavierStokes.LeiRen.ConeRadius

end
