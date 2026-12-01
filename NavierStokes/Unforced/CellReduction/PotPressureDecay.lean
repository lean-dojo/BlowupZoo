/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CellReduction.PotPressureDecayProfile
public import PDE.Analysis.Complex.Exponential
public import PDE.Analysis.Complex.Numbers
public import PDE.Analysis.Scalar.Inequalities

/-!
# The pressure potential decays like `(1 + |y|)⁻²`, its gradient like `|y|⁻¹ (1 + |y|)⁻²`

The pressure potential of a potential series is not smooth, and its angular factor is singular on
the axis. `Breakdown.PotentialShape.pressureValue_decay_bounds` gives, for valid data, a `C` with
`|pressureValue| ≤ C/(1 + |y|)²` everywhere and, at each time and almost every `y`, `|y| |∇p| ≤ C`
and `|y|³ |∇p| ≤ C`. The gradient bound comes from a Lipschitz constant `K/(|y| (1 + |y|)²)` on the
ball about `y` of half the distance to the axis.
`NavierStokes.Unforced.CellReduction.PotentialPartsClosed` passes the result to
`Breakdown.PotentialShape.pressurePotentialRegular_of`.

## Motivation

The adjoint defect bridge needs the pressure potential of a potential series to be at most
`C/(1 + |y|)²`, and its gradient to satisfy `|y| |∇p| ≤ C` and `|y|³ |∇p| ≤ C`. The pressure
is continuous but not smooth, and its angular factor is singular on the axis. Do the bounds
hold? This module proves them. It serves the potentials of the adjoint defect in the cell
layer, for the clause `adjoint_defect` of the extended certificate (question `unforced`).

## The idea

Each key of the pressure is `e^{ia} e^{iMθ} e^{ijΦ(|y|²)} Ψ(t, x)` with the profile
`Ψ(t, x) = (1 - x²)^k t^l (1 - t)^h A(t, x)`. The profile satisfies
`|Ψ| ≤ C (1 - t)² (1 - x²)^k` and Lipschitz bounds in `t` and in `x`; with
`1 - t ≤ max(L, 1)/(1 + |y|)` this gives the decay of the value. For the gradient the module
compares the key at two points of the ball about `y` of radius `ρ/2`, where `ρ` is the
distance of `y` to the axis. The angular phase varies by a multiple of `|M| |z - w|/ρ`, and
the factor `(1 - x²)^k`, with `k ≥ 1` when `M ≠ 0`, cancels `1/ρ`; the radial phase varies by
a multiple of `|z - w|/|y|`; the profile varies by its Lipschitz bounds. The result is a
Lipschitz constant `K/(|y| (1 + |y|)²)` on that ball, hence the same bound for the gradient
at almost every point.

## Main results

* **all** `Breakdown.PotentialShape.pressureValue_decay_bounds`: for valid shape parameters
  and a valid potential series there is `C` such that `|pressureValue| ≤ C/(1 + |y|)²`
  everywhere and, at each time and for almost every `y`, `|y| |∇p| ≤ C` and `|y|³ |∇p| ≤ C`.
* **all** `Breakdown.PotentialShape.Internal.PressureDecay.pressureKey_bounds`: for one key of
  the series, the value bound `V/(1 + |y|)²` and the Lipschitz bound
  `K/(|y| (1 + |y|)²) |z - w|` for `z`, `w` in the ball about `y` of half the distance to the
  axis.
* **definition** `Breakdown.PotentialShape.Internal.PressureDecay.phasedProfile`: the function
  `e^{i(a + Mθ + jΦ(|y|²))} Ψ(t, x)` for a general profile `Ψ`.
* **all** `Breakdown.PotentialShape.Internal.PressureDecay.phasedProfile_value`,
  `Breakdown.PotentialShape.Internal.PressureDecay.phasedProfile_slope`: the two bounds for a
  profile with the value bound and the Lipschitz bounds in `t` and `x` stated above.
* **general lemma** `Breakdown.PotentialShape.Internal.PressureDecay.angleTerm_bound`,
  `Breakdown.PotentialShape.Internal.PressureDecay.radialPhaseTerm_bound`,
  `Breakdown.PotentialShape.Internal.PressureDecay.profileDiff_bound`: the three differences
  of the idea, each bounded by a multiple of `|z - w|`.
* **general lemma** `Breakdown.PotentialShape.Internal.PressureDecay.phase_slope`: for a radial
  phase `F` there is `B` with `|F(u) - F(v)| ≤ (B/c) |u - v|` for `u, v ≥ c > 0`.

There are 25 further definitions and lemmas.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.PotPressureDecayProfile`, which
bounds the profile of a key.
`NavierStokes.Unforced.CellReduction.PotentialPartsClosed` passes the result to
`Breakdown.PotentialShape.pressurePotentialRegular_of`.

## What stays open

Nothing: the statement is proved for all valid potential series. The constant is not
explicit.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff Topology
open MeasureTheory Filter Set

noncomputable section

namespace Breakdown

namespace PotentialShape

open CertCell CertCell.GivenShape
open CellCert.GivenFields (Spline cellIndex cellCount weightPoly heightRatio)

namespace Internal.PressureDecay

def planePoint (y : Space) : ℂ := ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I

theorem norm_planePoint_sq (v : Space) : ‖planePoint v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  unfold planePoint
  rw [Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]

theorem planePoint_sub (z w : Space) : planePoint z - planePoint w = planePoint (z - w) := by
  unfold planePoint
  simp only [PiLp.sub_apply]
  push_cast
  ring

theorem norm_planePoint_le (v : Space) : ‖planePoint v‖ ≤ ‖v‖ := by
  have h1 := norm_planePoint_sq v
  have h2 := norm_sq_three v
  have h3 : ‖planePoint v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h1, h2]
    nlinarith [sq_nonneg (v 2)]
  nlinarith [norm_nonneg (planePoint v), norm_nonneg v]

theorem planePoint_slopeBound (z w : Space) : ‖planePoint z - planePoint w‖ ≤ ‖z - w‖ := by
  rw [planePoint_sub]
  exact norm_planePoint_le _

theorem one_sub_height_sq {y : Space} (hy : y ≠ 0) : 1 - heightRatio y ^ 2 = ‖planePoint y‖ ^ 2 / ‖y‖ ^ 2 := by
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h3 := norm_sq_three y
  rw [norm_planePoint_sq, CellCert.GivenFields.heightRatio, div_pow, eq_div_iff (by positivity), sub_mul, one_mul,
    div_mul_cancel₀ _ (by positivity)]
  linarith

/-- For a radial phase `F` there is `B` with `|F(u) - F(v)| ≤ (B/c) |u - v|` for `u, v ≥ c > 0`. -/
theorem phase_slope {F : ℝ → ℝ} (hF : IsRadialPhase F) :
    ∃ B, 0 ≤ B ∧ ∀ c > 0, ∀ u v, c ≤ u → c ≤ v → |F u - F v| ≤ B / c * |u - v| := by
  obtain ⟨B, hB, hd⟩ := GivenShape.Internal.radialPhase_derivs hF
  refine ⟨B, hB, fun c hc u v hu hv => ?_⟩
  have hder : ∀ x ∈ Ici c, HasDerivWithinAt F (deriv F x) (Ici c) x :=
    fun x hx => ((hd x (hc.trans_le hx)).1).hasDerivWithinAt
  have hbd : ∀ x ∈ Ici c, ‖deriv F x‖ ≤ B / c := by
    intro x hx
    have hx0 : 0 < x := hc.trans_le hx
    have h1 := (hd x hx0).2.2.2.1
    rw [abs_mul, abs_of_pos hx0] at h1
    rw [Real.norm_eq_abs, le_div_iff₀ hc]
    calc |deriv F x| * c ≤ |deriv F x| * x := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      _ = x * |deriv F x| := mul_comm _ _
      _ ≤ B := h1
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Ici c) hv hu
  simpa [Real.norm_eq_abs] using this

theorem chart_diff (P : ShapeParams) (hL : 0 < P.chartLength) (z w : Space) :
    |chartCoord P z - chartCoord P w| ≤
      (1 - chartCoord P z) * (1 - chartCoord P w) / P.chartLength * ‖z - w‖ := by
  have hz : 0 < ‖z‖ + P.chartLength := by positivity
  have hw : 0 < ‖w‖ + P.chartLength := by positivity
  rw [show chartCoord P z - chartCoord P w = (1 - chartCoord P w) - (1 - chartCoord P z) by ring,
    GivenShape.Internal.one_sub_chartCoord P hL z, GivenShape.Internal.one_sub_chartCoord P hL w]
  have e : P.chartLength / (‖w‖ + P.chartLength) - P.chartLength / (‖z‖ + P.chartLength) =
      P.chartLength / (‖z‖ + P.chartLength) * (P.chartLength / (‖w‖ + P.chartLength)) / P.chartLength *
        (‖z‖ - ‖w‖) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z w) (by positivity)

theorem one_sub_chart_le_double (P : ShapeParams) (hL : 0 < P.chartLength) {r : ℝ} (hr : 0 ≤ r) {v : Space}
    (hv : r / 2 ≤ ‖v‖) : 1 - chartCoord P v ≤ 2 * (P.chartLength / (r + P.chartLength)) := by
  rw [GivenShape.Internal.one_sub_chartCoord P hL v, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem half_ball_bounds {y v : Space} (hv : v ∈ Metric.ball y (‖planePoint y‖ / 2)) :
    ‖y‖ / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 3 * ‖y‖ / 2 ∧ ‖planePoint y‖ / 2 ≤ ‖planePoint v‖ := by
  rw [Metric.mem_ball, dist_eq_norm] at hv
  have h1 := abs_le.1 (abs_norm_sub_norm_le v y)
  have h2 := abs_le.1 (abs_norm_sub_norm_le (planePoint v) (planePoint y))
  have h3 := planePoint_slopeBound v y
  have h4 := norm_planePoint_le y
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The function `y ↦ e^{i(a + Mθ + jφ(|y|²))} Φ(t, x)` on `ℝ³`, for a general profile `Φ` of two
variables. Here `θ = pointAngle y` is the angle about the axis, `φ` is the radial phase of the shape
parameters `P`, `t = chartCoord P y` and `x = heightRatio y`. -/
def phasedProfile (P : ShapeParams) (Φ : ℝ → ℝ → ℂ) (M j : ℤ) (a : ℝ) (y : Space) : ℂ :=
  Complex.exp (((a + (M : ℝ) * pointAngle y + (j : ℝ) * P.radialPhase (‖y‖ ^ 2) : ℝ) : ℂ) * Complex.I) *
    Φ (chartCoord P y) (heightRatio y)

theorem phasedProfile_split (P : ShapeParams) (Φ : ℝ → ℝ → ℂ) (M j : ℤ) (a : ℝ) (y : Space) :
    phasedProfile P Φ M j a y = Complex.exp ((a : ℂ) * Complex.I) *
      (Complex.exp ((((M : ℝ) * pointAngle y : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((j : ℝ) * P.radialPhase (‖y‖ ^ 2) : ℝ) : ℂ) * Complex.I)) *
      Φ (chartCoord P y) (heightRatio y) := by
  unfold phasedProfile
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem phasedProfile_value (P : ShapeParams) (hL : 0 < P.chartLength) (Φ : ℝ → ℝ → ℂ) (k : ℕ) (Cv : ℝ)
    (hCv : 0 ≤ Cv) (hv : ∀ t x, 0 ≤ t → t ≤ 1 → |x| ≤ 1 → ‖Φ t x‖ ≤ Cv * (1 - t) ^ 2 * (1 - x ^ 2) ^ k)
    (M j : ℤ) (a : ℝ) (y : Space) :
    ‖phasedProfile P Φ M j a y‖ ≤ Cv * max P.chartLength 1 ^ 2 / (1 + ‖y‖) ^ 2 := by
  unfold phasedProfile
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  obtain ⟨ht0, ht1⟩ := CertCell.GivenShape.chart_bounds P hL y
  have hx := CellCert.GivenFields.height_abs_le y
  refine (hv _ _ ht0 ht1 hx).trans ?_
  have hA := one_sub_sq_pow_le_one k hx
  have hA0 := one_sub_sq_pow_nonneg k hx
  have hu := div_add_le_max_div_one_add P.chartLength ‖y‖ hL (norm_nonneg y)
  rw [← GivenShape.Internal.one_sub_chartCoord P hL y] at hu
  have hu0 : 0 ≤ 1 - chartCoord P y := by linarith
  have hsq : (1 - chartCoord P y) ^ 2 ≤ (max P.chartLength 1 / (1 + ‖y‖)) ^ 2 := pow_le_pow_left₀ hu0 hu 2
  rw [div_pow] at hsq
  calc Cv * (1 - chartCoord P y) ^ 2 * (1 - heightRatio y ^ 2) ^ k ≤ Cv * (1 - chartCoord P y) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ ≤ Cv * (max P.chartLength 1 ^ 2 / (1 + ‖y‖) ^ 2) * 1 := by gcongr
    _ = Cv * max P.chartLength 1 ^ 2 / (1 + ‖y‖) ^ 2 := by ring

theorem angleTerm_bound (M : ℤ) (k : ℕ) (hMk : M ≠ 0 → 1 ≤ k) {Cv : ℝ} (hCv : 0 ≤ Cv) {z w : Space} (hplz : planePoint z ≠ 0)
    (hplw : planePoint w ≠ 0) {c : ℂ} {tz u r : ℝ} (hc : ‖c‖ ≤ Cv * (1 - tz) ^ 2 * (1 - heightRatio z ^ 2) ^ k)
    (huz2 : (1 - tz) ^ 2 ≤ 4 * u ^ 2) (hnz : r / 2 ≤ ‖z‖) (hr : 0 < r) :
    ‖Complex.exp ((((M : ℝ) * pointAngle z : ℝ) : ℂ) * Complex.I) -
        Complex.exp ((((M : ℝ) * pointAngle w : ℝ) : ℂ) * Complex.I)‖ * ‖c‖ ≤
      16 * |(M : ℝ)| * Cv * (u ^ 2 / r) * ‖z - w‖ := by
  have hpz : 0 < ‖planePoint z‖ := norm_pos_iff.2 hplz
  have hnz0 : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 hnz0
  have hxz := CellCert.GivenFields.height_abs_le z
  have hD0 : 0 ≤ ‖z - w‖ := norm_nonneg _
  have A1 : ‖Complex.exp ((((M : ℝ) * pointAngle z : ℝ) : ℂ) * Complex.I) -
      Complex.exp ((((M : ℝ) * pointAngle w : ℝ) : ℂ) * Complex.I)‖ ≤ |(M : ℝ)| * (2 * ‖z - w‖ / ‖planePoint z‖) := by
    rw [show pointAngle z = Complex.arg (planePoint z) from rfl, show pointAngle w = Complex.arg (planePoint w) from rfl,
      exp_mul_arg_eq_inv_mul_zpow M hplz, exp_mul_arg_eq_inv_mul_zpow M hplw]
    refine (norm_zpow_sub_zpow_le _ _ (norm_inv_norm_mul_eq_one hplz) (norm_inv_norm_mul_eq_one hplw) M).trans ?_
    refine mul_le_mul_of_nonneg_left ((norm_inv_norm_mul_sub_le hplz hplw).trans ?_) (abs_nonneg _)
    exact div_le_div_of_nonneg_right (by linarith [planePoint_slopeBound z w]) hpz.le
  have A2 : |(M : ℝ)| * ‖c‖ ≤ |(M : ℝ)| * (Cv * (1 - tz) ^ 2 * (‖planePoint z‖ ^ 2 / ‖z‖ ^ 2)) := by
    by_cases hM : M = 0
    · simp [hM]
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine hc.trans ?_
      have hk := hMk hM
      have h1 : (1 - heightRatio z ^ 2) ^ k ≤ 1 - heightRatio z ^ 2 := by
        calc (1 - heightRatio z ^ 2) ^ k ≤ (1 - heightRatio z ^ 2) ^ 1 :=
              pow_le_pow_of_le_one (one_sub_sq_nonneg_of_abs_le hxz) (one_sub_sq_le_one _) hk
          _ = _ := pow_one _
      exact mul_le_mul_of_nonneg_left (h1.trans (le_of_eq (one_sub_height_sq hz0))) (by positivity)
  have A3 : 2 * ‖z - w‖ / ‖planePoint z‖ * (|(M : ℝ)| * (Cv * (1 - tz) ^ 2 * (‖planePoint z‖ ^ 2 / ‖z‖ ^ 2))) ≤
      2 * |(M : ℝ)| * Cv * ((1 - tz) ^ 2 / ‖z‖) * ‖z - w‖ := by
    have e : 2 * ‖z - w‖ / ‖planePoint z‖ * (|(M : ℝ)| * (Cv * (1 - tz) ^ 2 * (‖planePoint z‖ ^ 2 / ‖z‖ ^ 2))) =
        2 * |(M : ℝ)| * Cv * ((1 - tz) ^ 2 / ‖z‖) * ‖z - w‖ * (‖planePoint z‖ / ‖z‖) := by
      field_simp
    rw [e]
    have h1 : ‖planePoint z‖ / ‖z‖ ≤ 1 := (div_le_one hnz0).2 (norm_planePoint_le z)
    have h2 : 0 ≤ 2 * |(M : ℝ)| * Cv * ((1 - tz) ^ 2 / ‖z‖) * ‖z - w‖ := by positivity
    calc _ ≤ 2 * |(M : ℝ)| * Cv * ((1 - tz) ^ 2 / ‖z‖) * ‖z - w‖ * 1 := mul_le_mul_of_nonneg_left h1 h2
      _ = _ := mul_one _
  have A4 : (1 - tz) ^ 2 / ‖z‖ ≤ 8 * (u ^ 2 / r) := by
    have hinv : 1 / ‖z‖ ≤ 2 / r := by
      rw [div_le_div_iff₀ hnz0 hr]
      linarith
    calc (1 - tz) ^ 2 / ‖z‖ = (1 - tz) ^ 2 * (1 / ‖z‖) := by ring
      _ ≤ (4 * u ^ 2) * (2 / r) := mul_le_mul huz2 hinv (by positivity) (by positivity)
      _ = 8 * (u ^ 2 / r) := by ring
  calc _ ≤ |(M : ℝ)| * (2 * ‖z - w‖ / ‖planePoint z‖) * ‖c‖ := mul_le_mul_of_nonneg_right A1 (norm_nonneg _)
    _ = 2 * ‖z - w‖ / ‖planePoint z‖ * (|(M : ℝ)| * ‖c‖) := by ring
    _ ≤ 2 * ‖z - w‖ / ‖planePoint z‖ * (|(M : ℝ)| * (Cv * (1 - tz) ^ 2 * (‖planePoint z‖ ^ 2 / ‖z‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left A2 (by positivity)
    _ ≤ 2 * |(M : ℝ)| * Cv * ((1 - tz) ^ 2 / ‖z‖) * ‖z - w‖ := A3
    _ ≤ 2 * |(M : ℝ)| * Cv * (8 * (u ^ 2 / r)) * ‖z - w‖ := by gcongr
    _ = 16 * |(M : ℝ)| * Cv * (u ^ 2 / r) * ‖z - w‖ := by ring

theorem radialPhaseTerm_bound (j : ℤ) (F : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hph : ∀ c > 0, ∀ u v, c ≤ u → c ≤ v → |F u - F v| ≤ B / c * |u - v|) {z w : Space} {c : ℂ}
    {Cv u r : ℝ} (hc : ‖c‖ ≤ 4 * Cv * u ^ 2) (hr : 0 < r) (hz1 : r / 2 ≤ ‖z‖)
    (hz2 : ‖z‖ ≤ 3 * r / 2) (hw1 : r / 2 ≤ ‖w‖) (hw2 : ‖w‖ ≤ 3 * r / 2) :
    ‖Complex.exp ((((j : ℝ) * F (‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) -
        Complex.exp ((((j : ℝ) * F (‖w‖ ^ 2) : ℝ) : ℂ) * Complex.I)‖ * ‖c‖ ≤
      48 * |(j : ℝ)| * B * Cv * (u ^ 2 / r) * ‖z - w‖ := by
  have hD0 : 0 ≤ ‖z - w‖ := norm_nonneg _
  have B1 : ‖Complex.exp ((((j : ℝ) * F (‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) -
      Complex.exp ((((j : ℝ) * F (‖w‖ ^ 2) : ℝ) : ℂ) * Complex.I)‖ ≤ |(j : ℝ)| * |F (‖z‖ ^ 2) - F (‖w‖ ^ 2)| := by
    refine (norm_exp_mul_I_sub_le _ _).trans (le_of_eq ?_)
    rw [← mul_sub, abs_mul]
  have hc4 : 0 < r ^ 2 / 4 := by positivity
  have hcz : r ^ 2 / 4 ≤ ‖z‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ r / 2) hz1 2
    linarith [show (r / 2) ^ 2 = r ^ 2 / 4 by ring]
  have hcw : r ^ 2 / 4 ≤ ‖w‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ r / 2) hw1 2
    linarith [show (r / 2) ^ 2 = r ^ 2 / 4 by ring]
  have B2 := hph _ hc4 _ _ hcz hcw
  have B3 : |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ 3 * r * ‖z - w‖ := by
    rw [show ‖z‖ ^ 2 - ‖w‖ ^ 2 = (‖z‖ - ‖w‖) * (‖z‖ + ‖w‖) by ring, abs_mul,
      abs_of_pos (by linarith : 0 < ‖z‖ + ‖w‖)]
    have h1 := abs_norm_sub_norm_le z w
    have h2 : ‖z‖ + ‖w‖ ≤ 3 * r := by linarith
    calc |‖z‖ - ‖w‖| * (‖z‖ + ‖w‖) ≤ ‖z - w‖ * (3 * r) := mul_le_mul h1 h2 (by positivity) hD0
      _ = 3 * r * ‖z - w‖ := by ring
  have B4 : |(j : ℝ)| * |F (‖z‖ ^ 2) - F (‖w‖ ^ 2)| ≤ 12 * |(j : ℝ)| * B / r * ‖z - w‖ := by
    have hr' : r ≠ 0 := hr.ne'
    calc |(j : ℝ)| * |F (‖z‖ ^ 2) - F (‖w‖ ^ 2)| ≤ |(j : ℝ)| * (B / (r ^ 2 / 4) * |‖z‖ ^ 2 - ‖w‖ ^ 2|) :=
          mul_le_mul_of_nonneg_left B2 (abs_nonneg _)
      _ ≤ |(j : ℝ)| * (B / (r ^ 2 / 4) * (3 * r * ‖z - w‖)) := by gcongr
      _ = 12 * |(j : ℝ)| * B / r * ‖z - w‖ := by
        field_simp
        ring
  calc _ ≤ (12 * |(j : ℝ)| * B / r * ‖z - w‖) * (4 * Cv * u ^ 2) :=
        mul_le_mul (B1.trans B4) hc (norm_nonneg _) (by positivity)
    _ = 48 * |(j : ℝ)| * B * Cv * (u ^ 2 / r) * ‖z - w‖ := by ring

theorem profileDiff_bound (P : ShapeParams) (hL : 0 < P.chartLength) (Φ : ℝ → ℝ → ℂ) {Ct Cx : ℝ} (hCt : 0 ≤ Ct)
    (hCx : 0 ≤ Cx)
    (ht : ∀ x, |x| ≤ 1 → ∀ t t', 0 ≤ t → t ≤ 1 → 0 ≤ t' → t' ≤ 1 →
      ‖Φ t x - Φ t' x‖ ≤ Ct * max (1 - t) (1 - t') * |t - t'|)
    (hx : ∀ t, 0 ≤ t → t ≤ 1 → ∀ x x', |x| ≤ 1 → |x'| ≤ 1 →
      ‖Φ t x - Φ t x'‖ ≤ Cx * (1 - t) ^ 2 * |x - x'|) {z w : Space} {u r : ℝ} (hu0 : 0 ≤ u) (hr : 0 < r)
    (huz : 1 - chartCoord P z ≤ 2 * u) (huw : 1 - chartCoord P w ≤ 2 * u) (hw1 : r / 2 ≤ ‖w‖) :
    ‖Φ (chartCoord P z) (heightRatio z) - Φ (chartCoord P w) (heightRatio w)‖ ≤
      8 * Ct * (u ^ 3 / P.chartLength) * ‖z - w‖ + 16 * Cx * (u ^ 2 / r) * ‖z - w‖ := by
  have hD0 : 0 ≤ ‖z - w‖ := norm_nonneg _
  obtain ⟨htz0, htz1⟩ := CertCell.GivenShape.chart_bounds P hL z
  obtain ⟨htw0, htw1⟩ := CertCell.GivenShape.chart_bounds P hL w
  have hxz := CellCert.GivenFields.height_abs_le z
  have hxw := CellCert.GivenFields.height_abs_le w
  have C0 := norm_sub_le_norm_sub_add_norm_sub (Φ (chartCoord P z) (heightRatio z))
    (Φ (chartCoord P w) (heightRatio z)) (Φ (chartCoord P w) (heightRatio w))
  have C1 := ht (heightRatio z) hxz (chartCoord P z) (chartCoord P w) htz0 htz1 htw0 htw1
  have C2 := hx (chartCoord P w) htw0 htw1 (heightRatio z) (heightRatio w) hxz hxw
  have hmax : max (1 - chartCoord P z) (1 - chartCoord P w) ≤ 2 * u := max_le huz huw
  have hmax0 : 0 ≤ max (1 - chartCoord P z) (1 - chartCoord P w) := le_max_of_le_left (by linarith)
  have huw2 : (1 - chartCoord P w) ^ 2 ≤ 4 * u ^ 2 := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - chartCoord P w) huw 2
    linarith [show (2 * u) ^ 2 = 4 * u ^ 2 by ring]
  have hdt' : |chartCoord P z - chartCoord P w| ≤ 4 * u ^ 2 / P.chartLength * ‖z - w‖ := by
    refine (chart_diff P hL z w).trans ?_
    have h1 : (1 - chartCoord P z) * (1 - chartCoord P w) ≤ (2 * u) * (2 * u) :=
      mul_le_mul huz huw (by linarith) (by positivity)
    calc (1 - chartCoord P z) * (1 - chartCoord P w) / P.chartLength * ‖z - w‖ ≤
          (2 * u) * (2 * u) / P.chartLength * ‖z - w‖ := by gcongr
      _ = 4 * u ^ 2 / P.chartLength * ‖z - w‖ := by ring
  have hdh : |heightRatio z - heightRatio w| ≤ 4 * ‖z - w‖ / r := by
    have h1 := CertCell.Instance.Internal.Slope.height_slope z w
    have h2 := mul_le_mul_of_nonneg_right hw1 (abs_nonneg (heightRatio z - heightRatio w))
    rw [le_div_iff₀ hr]
    linarith
  have C3 : Ct * max (1 - chartCoord P z) (1 - chartCoord P w) * |chartCoord P z - chartCoord P w| ≤
      8 * Ct * (u ^ 3 / P.chartLength) * ‖z - w‖ := by
    calc Ct * max (1 - chartCoord P z) (1 - chartCoord P w) * |chartCoord P z - chartCoord P w| ≤
          Ct * (2 * u) * (4 * u ^ 2 / P.chartLength * ‖z - w‖) := by gcongr
      _ = 8 * Ct * (u ^ 3 / P.chartLength) * ‖z - w‖ := by ring
  have C4 : Cx * (1 - chartCoord P w) ^ 2 * |heightRatio z - heightRatio w| ≤ 16 * Cx * (u ^ 2 / r) * ‖z - w‖ := by
    calc Cx * (1 - chartCoord P w) ^ 2 * |heightRatio z - heightRatio w| ≤
          Cx * (4 * u ^ 2) * (4 * ‖z - w‖ / r) := by gcongr
      _ = 16 * Cx * (u ^ 2 / r) * ‖z - w‖ := by ring
  linarith

/-- A phased profile `e^{i(a + Mθ + jΦ(|y|²))} Ψ(t, x)` is Lipschitz near `y` with constant
`K/(|y| (1 + |y|)²)`. This holds on the ball about `y` of half the distance to the axis, for a
profile with `|Ψ| ≤ Cv (1 - t)² (1 - x²)^k`, Lipschitz bounds in `t` and in `x`, and `k ≥ 1` if
`M ≠ 0`. The proof splits the difference into three terms, for the angular phase, the radial phase
and the profile, and bounds them by `angleTerm_bound`, `radialPhaseTerm_bound` and
`profileDiff_bound`. -/
theorem phasedProfile_slope (P : ShapeParams) (hP : IsShapeParams P) (Φ : ℝ → ℝ → ℂ) (k : ℕ) (M j : ℤ)
    (hMk : M ≠ 0 → 1 ≤ k) (Cv Ct Cx : ℝ) (hCv : 0 ≤ Cv) (hCt : 0 ≤ Ct) (hCx : 0 ≤ Cx)
    (hv : ∀ t x, 0 ≤ t → t ≤ 1 → |x| ≤ 1 → ‖Φ t x‖ ≤ Cv * (1 - t) ^ 2 * (1 - x ^ 2) ^ k)
    (ht : ∀ x, |x| ≤ 1 → ∀ t t', 0 ≤ t → t ≤ 1 → 0 ≤ t' → t' ≤ 1 →
      ‖Φ t x - Φ t' x‖ ≤ Ct * max (1 - t) (1 - t') * |t - t'|)
    (hx : ∀ t, 0 ≤ t → t ≤ 1 → ∀ x x', |x| ≤ 1 → |x'| ≤ 1 →
      ‖Φ t x - Φ t x'‖ ≤ Cx * (1 - t) ^ 2 * |x - x'|) :
    ∃ K, 0 ≤ K ∧ ∀ (a : ℝ) (y : Space), 0 < ‖planePoint y‖ → ∀ z ∈ Metric.ball y (‖planePoint y‖ / 2),
      ∀ w ∈ Metric.ball y (‖planePoint y‖ / 2),
        ‖phasedProfile P Φ M j a z - phasedProfile P Φ M j a w‖ ≤ K / (‖y‖ * (1 + ‖y‖) ^ 2) * ‖z - w‖ := by
  have hL := hP.chartLength_pos
  obtain ⟨B, hB, hph⟩ := phase_slope hP.phase
  refine ⟨(16 * |(M : ℝ)| * Cv + 48 * |(j : ℝ)| * B * Cv + 16 * Cx) * max P.chartLength 1 ^ 2 +
    8 * Ct * max P.chartLength 1 ^ 3 / P.chartLength, by positivity, ?_⟩
  intro a y hy z hz w hw
  obtain ⟨hz1, hz2, hz3⟩ := half_ball_bounds hz
  obtain ⟨hw1, hw2, hw3⟩ := half_ball_bounds hw
  have hρr := norm_planePoint_le y
  have hr : 0 < ‖y‖ := hy.trans_le hρr
  have hplz : planePoint z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hplw : planePoint w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hD0 : 0 ≤ ‖z - w‖ := norm_nonneg _
  have huc := div_add_le_max_div_one_add P.chartLength ‖y‖ hL hr.le
  have hu0 : 0 ≤ P.chartLength / (‖y‖ + P.chartLength) := by positivity
  obtain ⟨htz0, htz1⟩ := CertCell.GivenShape.chart_bounds P hL z
  have huz := one_sub_chart_le_double P hL hr.le hz1
  have huw := one_sub_chart_le_double P hL hr.le hw1
  have hxz := CellCert.GivenFields.height_abs_le z
  have huz2 : (1 - chartCoord P z) ^ 2 ≤ 4 * (P.chartLength / (‖y‖ + P.chartLength)) ^ 2 := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - chartCoord P z) huz 2
    linarith [show (2 * (P.chartLength / (‖y‖ + P.chartLength))) ^ 2 =
      4 * (P.chartLength / (‖y‖ + P.chartLength)) ^ 2 by ring]
  have hΦz := hv _ _ htz0 htz1 hxz
  have hΦz4 : ‖Φ (chartCoord P z) (heightRatio z)‖ ≤ 4 * Cv * (P.chartLength / (‖y‖ + P.chartLength)) ^ 2 := by
    refine hΦz.trans ?_
    have h1 := one_sub_sq_pow_le_one k hxz
    have h2 := one_sub_sq_pow_nonneg k hxz
    calc Cv * (1 - chartCoord P z) ^ 2 * (1 - heightRatio z ^ 2) ^ k ≤
          Cv * (4 * (P.chartLength / (‖y‖ + P.chartLength)) ^ 2) * 1 := by gcongr
      _ = _ := by ring
  have TA := angleTerm_bound M k hMk hCv hplz hplw hΦz huz2 hz1 hr
  have TB := radialPhaseTerm_bound j P.radialPhase hB hph hΦz4 hr hz1 hz2 hw1 hw2
  have TC := profileDiff_bound P hL Φ hCt hCx ht hx hu0 hr huz huw hw1
  have fc := sq_div_add_cube_div_le (A := 16 * |(M : ℝ)| * Cv + 48 * |(j : ℝ)| * B * Cv + 16 * Cx) hu0 hr hL
    (by positivity) hCt huc
  rw [phasedProfile_split, phasedProfile_split]
  refine (norm_mul_mul_sub_mul_mul_le (Complex.norm_exp_ofReal_mul_I a) (Complex.norm_exp_ofReal_mul_I _)
    (Complex.norm_exp_ofReal_mul_I _) (Complex.norm_exp_ofReal_mul_I _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right fc hD0)
  have e : ((16 * |(M : ℝ)| * Cv + 48 * |(j : ℝ)| * B * Cv + 16 * Cx) *
      ((P.chartLength / (‖y‖ + P.chartLength)) ^ 2 / ‖y‖) +
      8 * Ct * ((P.chartLength / (‖y‖ + P.chartLength)) ^ 3 / P.chartLength)) * ‖z - w‖ =
      16 * |(M : ℝ)| * Cv * ((P.chartLength / (‖y‖ + P.chartLength)) ^ 2 / ‖y‖) * ‖z - w‖ +
      48 * |(j : ℝ)| * B * Cv * ((P.chartLength / (‖y‖ + P.chartLength)) ^ 2 / ‖y‖) * ‖z - w‖ +
      (8 * Ct * ((P.chartLength / (‖y‖ + P.chartLength)) ^ 3 / P.chartLength) * ‖z - w‖ +
        16 * Cx * ((P.chartLength / (‖y‖ + P.chartLength)) ^ 2 / ‖y‖) * ‖z - w‖) := by ring
  rw [e]
  exact add_le_add (add_le_add TA TB) TC

theorem planePoint_pos_of_first {y : Space} (h : y 0 ≠ 0) : 0 < ‖planePoint y‖ := by
  refine norm_pos_iff.2 fun h0 => h ?_
  have := congrArg Complex.re h0
  simpa [planePoint] using this

theorem scalarValue_eq (P : ShapeParams) (κ : FieldKey) (M : ℤ) (S : PotScalar) (σ : ℝ) (y : Space) :
    scalarValue P κ M false S σ y =
      phasedProfile P (axisProfile S) M κ.phaseIndex (2 * Real.pi * (labelTime κ.label : ℝ) * σ) y := by
  unfold scalarValue phasedProfile axisProfile weightedSpline
  simp only [Bool.false_eq_true, ite_false, mul_one]
  push_cast
  ring

/-- One key of the pressure potential is at most `V/(1 + |y|)²` and is Lipschitz near `y` with
constant `K/(|y| (1 + |y|)²)`. The Lipschitz bound holds on the ball about `y` of half the distance
to the axis, for a key of a valid potential series. The proof writes the key as a `phasedProfile` of
`axisProfile` (`scalarValue_eq`), takes the bounds of the profile from `axisProfile_bounds`, and
applies `phasedProfile_value` and `phasedProfile_slope`. -/
theorem pressureKey_bounds (P : ShapeParams) (hP : IsShapeParams P) (F : PotentialSeries) (hF : IsPotentialSeries F)
    (κ : FieldKey) (hκ : κ ∈ F.keys) :
    ∃ V K : ℝ, 0 ≤ V ∧ 0 ≤ K ∧
      (∀ σ y, ‖scalarValue P κ (labelAzimuth P.azimuthOrder κ.label) false (F.data κ).pressure σ y‖ ≤
        V / (1 + ‖y‖) ^ 2) ∧
      ∀ σ (y : Space), 0 < ‖planePoint y‖ → ∀ z ∈ Metric.ball y (‖planePoint y‖ / 2), ∀ w ∈ Metric.ball y (‖planePoint y‖ / 2),
        ‖scalarValue P κ (labelAzimuth P.azimuthOrder κ.label) false (F.data κ).pressure σ z -
          scalarValue P κ (labelAzimuth P.azimuthOrder κ.label) false (F.data κ).pressure σ w‖ ≤
          K / (‖y‖ * (1 + ‖y‖) ^ 2) * ‖z - w‖ := by
  have hcl := hF.pressure_class κ hκ
  have hend : EndOrderBound (F.data κ).pressure := hF.pressure_end κ hκ
  obtain ⟨Cv, Ct, Cx, hCv, hCt, hCx, hv, ht, hx⟩ := axisProfile_bounds _ hcl hend
  have hMk : labelAzimuth P.azimuthOrder κ.label ≠ 0 → 1 ≤ (F.data κ).pressure.axisPower := by
    intro hM
    have hne : κ.label.1 ≠ 0 := by
      intro h0
      apply hM
      simp [labelAzimuth, h0]
    exact (hF.pressure_axis κ hκ hne).1
  obtain ⟨K, hK, hlip⟩ := phasedProfile_slope P hP (axisProfile (F.data κ).pressure) (F.data κ).pressure.axisPower
    (labelAzimuth P.azimuthOrder κ.label) κ.phaseIndex hMk Cv Ct Cx hCv hCt hCx hv ht hx
  refine ⟨Cv * max P.chartLength 1 ^ 2, K, by positivity, hK, fun σ y => ?_, fun σ y hy z hz w hw => ?_⟩
  · rw [scalarValue_eq]
    exact phasedProfile_value P hP.chartLength_pos _ _ Cv hCv hv _ _ _ y
  · rw [scalarValue_eq, scalarValue_eq]
    exact hlip _ y hy z hz w hw

end Internal.PressureDecay

open Internal.PressureDecay in
/-- For a valid potential series, `|pressureValue| ≤ C/(1 + |y|)²`, and `|y| |∇p| ≤ C` and
`|y|³ |∇p| ≤ C` almost everywhere. The proof sums the bounds of `pressureKey_bounds` over the keys.
At a point off the plane `y₁ = 0` the pressure is then Lipschitz on a ball with a constant of the
form `K/(|y| (1 + |y|)²)`, which bounds the gradient there. -/
theorem pressureValue_decay_bounds : ∀ (P : ShapeParams) (F : PotentialSeries), IsShapeParams P →
    IsPotentialSeries F → ∃ C : ℝ, (∀ σ y, |pressureValue P F σ y| ≤ C / (1 + ‖y‖) ^ 2) ∧
      ∀ σ, ∀ᵐ y, ‖y‖ * ‖gradientAt (pressureValue P F σ) y‖ ≤ C ∧
        ‖y‖ ^ 3 * ‖gradientAt (pressureValue P F σ) y‖ ≤ C := by
  intro P F hP hF
  have hkey := pressureKey_bounds P hP F hF
  choose! V K hV hK hval hlip using hkey
  set SV := ∑ κ ∈ F.keys, V κ with hSV
  set SK := ∑ κ ∈ F.keys, K κ with hSK
  have hSV0 : 0 ≤ SV := Finset.sum_nonneg fun κ hκ => hV κ hκ
  have hSK0 : 0 ≤ SK := Finset.sum_nonneg fun κ hκ => hK κ hκ
  refine ⟨SV + 3 * SK, fun σ y => ?_, fun σ => ?_⟩
  · have h1 : |pressureValue P F σ y| ≤ SV / (1 + ‖y‖) ^ 2 := by
      unfold pressureValue
      refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      rw [hSV, Finset.sum_div]
      exact Finset.sum_le_sum fun κ hκ => hval κ hκ σ y
    have h2 : SV / (1 + ‖y‖) ^ 2 ≤ (SV + 3 * SK) / (1 + ‖y‖) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  · filter_upwards [ae_first_ne_zero] with y hy0
    have hy := planePoint_pos_of_first hy0
    have hr : 0 < ‖y‖ := hy.trans_le (norm_planePoint_le y)
    have hD : 0 < ‖y‖ * (1 + ‖y‖) ^ 2 := by positivity
    have hlipq : ∀ z ∈ Metric.ball y (‖planePoint y‖ / 2), ∀ w ∈ Metric.ball y (‖planePoint y‖ / 2),
        dist (pressureValue P F σ z) (pressureValue P F σ w) ≤ SK / (‖y‖ * (1 + ‖y‖) ^ 2) * dist z w := by
      intro z hz w hw
      rw [Real.dist_eq, dist_eq_norm]
      unfold pressureValue
      rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
      refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      rw [hSK, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_le_sum fun κ hκ => hlip κ hκ σ y hy z hz w hw
    have hL : LipschitzOnWith (SK / (‖y‖ * (1 + ‖y‖) ^ 2)).toNNReal (pressureValue P F σ)
        (Metric.ball y (‖planePoint y‖ / 2)) := by
      refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      exact hlipq z hz w hw
    have hfd := norm_fderiv_le_of_lipschitzOn ℝ (Metric.ball_mem_nhds y (by positivity)) hL
    rw [Real.coe_toNNReal _ (by positivity)] at hfd
    have hg : ‖gradientAt (pressureValue P F σ) y‖ ≤ 3 * (SK / (‖y‖ * (1 + ‖y‖) ^ 2)) :=
      (norm_gradientAt_le _ y).trans (by linarith)
    have hg0 : 0 ≤ ‖gradientAt (pressureValue P F σ) y‖ := norm_nonneg _
    have e1 : ‖y‖ * (3 * (SK / (‖y‖ * (1 + ‖y‖) ^ 2))) = 3 * SK / (1 + ‖y‖) ^ 2 := by
      field_simp
    have e2 : ‖y‖ ^ 3 * (3 * (SK / (‖y‖ * (1 + ‖y‖) ^ 2))) = 3 * SK * (‖y‖ / (1 + ‖y‖)) ^ 2 := by
      field_simp
    have h1p : 1 ≤ (1 + ‖y‖) ^ 2 := by nlinarith
    have hq : (‖y‖ / (1 + ‖y‖)) ^ 2 ≤ 1 := by
      have : ‖y‖ / (1 + ‖y‖) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      have : 0 ≤ ‖y‖ / (1 + ‖y‖) := by positivity
      nlinarith
    constructor
    · calc ‖y‖ * ‖gradientAt (pressureValue P F σ) y‖ ≤ ‖y‖ * (3 * (SK / (‖y‖ * (1 + ‖y‖) ^ 2))) :=
            mul_le_mul_of_nonneg_left hg hr.le
        _ = 3 * SK / (1 + ‖y‖) ^ 2 := e1
        _ ≤ 3 * SK := div_le_self (by positivity) h1p
        _ ≤ SV + 3 * SK := by linarith
    · calc ‖y‖ ^ 3 * ‖gradientAt (pressureValue P F σ) y‖ ≤ ‖y‖ ^ 3 * (3 * (SK / (‖y‖ * (1 + ‖y‖) ^ 2))) :=
            mul_le_mul_of_nonneg_left hg (by positivity)
        _ = 3 * SK * (‖y‖ / (1 + ‖y‖)) ^ 2 := e2
        _ ≤ 3 * SK * 1 := mul_le_mul_of_nonneg_left hq (by positivity)
        _ ≤ SV + 3 * SK := by linarith


end PotentialShape

end Breakdown
