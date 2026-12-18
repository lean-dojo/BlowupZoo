/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import NavierStokes.Robustness.ForceGevrey
import Questions.NavierStokes

/-!
# A smooth flat function in no Gevrey class

## Motivation

Question `analytic` (Hou's third question; thought experiment `analytic-force`). The criteria
`NavierStokes.FlatAt.not_gevreyAt` and `NavierStokes.ForceGevrey.not_gevreyAt_of_band_lower`
exclude every Gevrey class for a function that is flat at a point and at least `exp (-K l²)` at
points that approach it like `2⁻ˡ`. Is there a smooth function that satisfies their hypotheses?
This module gives one, so the two theorems are not empty: the band sum
`∑ₗ exp (-l²) ψ (8 (2ˡ x - 1))` on the line, with `ψ` a fixed bump, and the same function of
`1 - t` on space-time.

## The idea

Put one bump of height `exp (-l²)` around the point `2⁻ˡ` of the line, for every `l`. The bumps
are so narrow that at the point `2⁻ˡ` only the bump `l` is not zero. So the sum equals
`exp (-l²)` there, which is the lower bound of the criteria with `K = 1`. The sum is smooth: the
derivative of order `m` of the bump `l` is at most a constant times `exp (-l²) (8 · 2ˡ)ᵐ`, and
for every `m` these numbers are summable in `l`, because `exp (-l²)` decays faster than every
geometric sequence grows. The sum vanishes on the half-line `x < 0`, and a smooth function that
vanishes on an open set is flat at every point of the closure of that set. So the sum is flat
at `0`. As a function of the time left `1 - t` it is a smooth function on space-time that is
flat at `(1, 0)` and has the lower bound at the times `1 - 2⁻ˡ`.

## Main results

* **definition** `NavierStokes.FlatExample.bump`: a smooth function `ψ : ℝ → ℝ` with values in
  `[0, 1]`, equal to `1` on `[-1, 1]` and to `0` outside `(-2, 2)`.
* **definition** `NavierStokes.FlatExample.bandTerm`: `bandTerm l` is the function
  `x ↦ exp (-l²) ψ (8 (2ˡ x - 1))`. It vanishes outside `3/4 < 2ˡ x < 5/4`.
* **definition** `NavierStokes.FlatExample.bandSum`: the sum of the terms over `l : ℕ`.
* **definition** `NavierStokes.FlatExample.timeBand`: the function `(t, x) ↦ bandSum (1 - t)` on
  space-time.
* **one example** `NavierStokes.FlatExample.bandSum_contDiff`,
  `NavierStokes.FlatExample.bandSum_flatAt`, `NavierStokes.FlatExample.bandSum_apply`: the band
  sum is smooth on the line, flat at `0`, and equal to `exp (-l²)` at `x = (1/2)ˡ`, for every
  `l`.
* **one example** `NavierStokes.FlatExample.bandSum_not_gevreyAt`: the band sum is of Gevrey
  class `s` near `0` for no real `s`.
* **one example** `NavierStokes.FlatExample.timeBand_contDiff`,
  `NavierStokes.FlatExample.timeBand_flatAt`, `NavierStokes.FlatExample.timeBand_apply`: the
  function `timeBand` is smooth on space-time, flat at the point `(1, 0)`, and equal to
  `exp (-l²)` at time `1 - (1/2)ˡ`.
* **one example** `NavierStokes.FlatExample.timeBand_band_lower`: for every `0 < h < 1/2` and
  every `l` there is a point `w` with `t < 1`, similarity scale `q ≤ 2 · 2⁻ˡ`, `r = 0` and
  `exp (-l²) ≤ ‖timeBand w‖`. This is the hypothesis of
  `NavierStokes.ForceGevrey.not_gevreyAt_of_band_lower` with `X_b = 0` and `K = 1`, for every `l`.
* **one example** `NavierStokes.FlatExample.timeBand_not_gevreyAt`: `timeBand` is of Gevrey class
  `s` near `(1, 0)` for no real `s`.

## Relations

* `bandSum_not_gevreyAt` is the instance of `NavierStokes.FlatAt.not_gevreyAt` at the points
  `x l = (1/2)ˡ`, with `C₀ = 1`, `r = 1/2` and `K = 1`.
* `timeBand_not_gevreyAt` is the instance of
  `NavierStokes.ForceGevrey.not_gevreyAt_of_band_lower` with `h = 1/4`, `X_b = 0` and `K = 1`. Its
  hypothesis is `timeBand_band_lower`.
* The flatness uses `NavierStokes.flatAt_of_mem_closure`. The bound for the similarity scale in
  `timeBand_band_lower` uses `NavierStokes.LateRest.physicalQ_le_of_norm_sq_le`.
* No module of the libraries imports this one. Its statements are the instances that show that
  the hypotheses of the two criteria can hold together.

## What stays open

The band sum is a toy function with the band structure: one bump of size `exp (-l²)` at distance
`2⁻ˡ` from the flat point. It is not the force of the forced Navier–Stokes blowup, and nothing
here is a statement about that force. `timeBand` is a scalar function that depends on the time
only; it has no compact support in space and solves no equation. The file shows that the
hypotheses of the two theorems hold together for some smooth function. For the force of one flow
with the properties of Theorem 1.1 a lower bound in infinitely many bands is
`NavierStokes.StageWindow.exists_force_band_lower_at`.

## Implementation notes

The smoothness of the sum is Mathlib's `contDiff_tsum`: the derivative of order `m` of term `l` is
at most `exp (-l²) (8 · 2ˡ)ᵐ sup ‖Dᵐ ψ‖`, and `∑ₗ exp (-l²) Rˡ` converges for every `R ≥ 0`.
Flatness is not read off the series: the sum vanishes on the open half-line `x < 0`, and a smooth
function that vanishes on an open set is flat on its closure (`NavierStokes.flatAt_of_mem_closure`).
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.FlatExample

open ProblemStatement

/-! ## The terms -/

/-- The bump of the example: a smooth function `ψ : ℝ → ℝ` with values in `[0, 1]`, equal to `1`
on `[-1, 1]` and to `0` outside `(-2, 2)`. -/
def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- Term `l` of the band sum: `x ↦ exp (-l²) ψ (8 (2ˡ x - 1))` with `ψ = bump`. It vanishes
outside `3/4 < 2ˡ x < 5/4` (`bandTerm_eq_zero`) and equals `exp (-l²)` at `x = (1/2)ˡ`
(`bandTerm_self`). -/
def bandTerm (l : ℕ) (x : ℝ) : ℝ := Real.exp (-(l : ℝ) ^ 2) * bump (8 * 2 ^ l * x - 8)

/-- The band sum `x ↦ ∑ₗ exp (-l²) ψ (8 (2ˡ x - 1))`, over `l : ℕ`. At `x = (1/2)ˡ` only term `l`
is not zero (`bandTerm_ne`), and for `x ≤ 0` every term vanishes (`bandSum_of_nonpos`). -/
def bandSum (x : ℝ) : ℝ := ∑' l : ℕ, bandTerm l x

/-- The bump is smooth. -/
private theorem bump_contDiff : ContDiff ℝ ∞ (bump : ℝ → ℝ) := bump.contDiff

/-- Every term of the band sum is smooth. -/
theorem bandTerm_contDiff (l : ℕ) : ContDiff ℝ ∞ (bandTerm l) := by
  change ContDiff ℝ ∞ fun x : ℝ ↦ Real.exp (-(l : ℝ) ^ 2) * bump (8 * 2 ^ l * x - 8)
  exact contDiff_const.mul
    (bump_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- Term `l` vanishes at `x` when `2 ≤ |8 (2ˡ x - 1)|`, that is outside `3/4 < 2ˡ x < 5/4`. -/
theorem bandTerm_eq_zero {l : ℕ} {x : ℝ} (hx : 2 ≤ |8 * 2 ^ l * x - 8|) : bandTerm l x = 0 := by
  have h : bump (8 * 2 ^ l * x - 8) = 0 :=
    bump.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
  rw [bandTerm, h, mul_zero]

/-- Term `l` equals `exp (-l²)` at `x = (1/2)ˡ`. -/
theorem bandTerm_self (l : ℕ) : bandTerm l ((1 / 2) ^ l) = Real.exp (-(l : ℝ) ^ 2) := by
  have hone : (2 : ℝ) ^ l * (1 / 2) ^ l = 1 := by
    rw [← mul_pow]
    norm_num
  have harg : 8 * 2 ^ l * (1 / 2 : ℝ) ^ l - 8 = 0 := by linear_combination 8 * hone
  have h : bump (8 * 2 ^ l * (1 / 2 : ℝ) ^ l - 8) = 1 := by
    rw [harg]
    exact bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  rw [bandTerm, h, mul_one]

/-- Term `i` vanishes at `x = (1/2)ˡ` for `i ≠ l`. -/
theorem bandTerm_ne {i l : ℕ} (h : i ≠ l) : bandTerm i ((1 / 2) ^ l) = 0 := by
  have hl : (0 : ℝ) < (1 / 2) ^ l := by positivity
  have hone : (2 : ℝ) ^ l * (1 / 2) ^ l = 1 := by
    rw [← mul_pow]
    norm_num
  have harg : 8 * (2 : ℝ) ^ i * (1 / 2) ^ l - 8 = 8 * ((2 : ℝ) ^ i * (1 / 2) ^ l) - 8 := by ring
  apply bandTerm_eq_zero
  rw [harg]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · -- `i < l`: `2ⁱ (1/2)ˡ ≤ 1/2`.
    have hpow : (2 : ℝ) ^ (i + 1) ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hlt
    have hmul := mul_le_mul_of_nonneg_right hpow hl.le
    rw [hone, pow_succ] at hmul
    exact le_trans (by linarith) (neg_le_abs _)
  · -- `l < i`: `2 ≤ 2ⁱ (1/2)ˡ`.
    have hpow : (2 : ℝ) ^ (l + 1) ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hgt
    have hmul := mul_le_mul_of_nonneg_right hpow hl.le
    rw [pow_succ, mul_right_comm, hone] at hmul
    exact le_trans (by linarith) (le_abs_self _)

/-! ## The band sum -/

/-- The band sum vanishes on the half-line `x ≤ 0`. -/
theorem bandSum_of_nonpos {x : ℝ} (hx : x ≤ 0) : bandSum x = 0 := by
  have h : ∀ l : ℕ, bandTerm l x = 0 := fun l ↦ bandTerm_eq_zero <| by
    have h1 : 8 * 2 ^ l * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hx
    exact le_trans (by linarith) (neg_le_abs _)
  simp only [bandSum, h, tsum_zero]

/-- **The band sum on its bands.** For every `l`, the band sum at `x = (1/2)ˡ` is `exp (-l²)`.

Why it matters: these values are the lower bound `exp (-K l²)` of the criteria, with `K = 1`, at
points at distance `(1/2)ˡ` from the flat point.
Proof idea: at `x = (1/2)ˡ` term `l` equals `exp (-l²)` (`bandTerm_self`) and every other term
vanishes (`bandTerm_ne`). -/
theorem bandSum_apply (l : ℕ) : bandSum ((1 / 2) ^ l) = Real.exp (-(l : ℝ) ^ 2) := by
  rw [bandSum, tsum_eq_single l fun i hi ↦ bandTerm_ne hi, bandTerm_self]

/-- `∑ₗ exp (-l²) Rˡ` converges for every `R ≥ 0`. -/
private theorem summable_exp_neg_sq_mul_pow {R : ℝ} (hR : 0 ≤ R) :
    Summable fun l : ℕ ↦ Real.exp (-(l : ℝ) ^ 2) * R ^ l := by
  -- With `N = R + 1`: `-l² ≤ N² - 2 N l` and `R exp (-2 N) < 1`.
  have hRN : R < Real.exp (R + 1) := by linarith [Real.add_one_le_exp (R + 1)]
  have hρ0 : 0 ≤ R * Real.exp (-(2 * (R + 1))) := mul_nonneg hR (Real.exp_pos _).le
  have hρ1 : R * Real.exp (-(2 * (R + 1))) < 1 :=
    calc
      R * Real.exp (-(2 * (R + 1))) < Real.exp (R + 1) * Real.exp (-(2 * (R + 1))) :=
        mul_lt_mul_of_pos_right hRN (Real.exp_pos _)
      _ = Real.exp (-(R + 1)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg hR l))
    (fun l ↦ ?_)
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (Real.exp ((R + 1) ^ 2)))
  have hsq : -(l : ℝ) ^ 2 ≤ (R + 1) ^ 2 + l * (-(2 * (R + 1))) := by
    nlinarith [sq_nonneg ((l : ℝ) - (R + 1))]
  calc
    Real.exp (-(l : ℝ) ^ 2) * R ^ l ≤
        Real.exp ((R + 1) ^ 2 + l * (-(2 * (R + 1)))) * R ^ l :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hsq) (pow_nonneg hR l)
    _ = Real.exp ((R + 1) ^ 2) * (R * Real.exp (-(2 * (R + 1)))) ^ l := by
      rw [Real.exp_add, Real.exp_natCast_mul, mul_pow]
      ring

/-- For every order `m`, the derivative of order `m` of the bump is bounded on the line. -/
theorem exists_bump_bound (m : ℕ) : ∃ C : ℝ, ∀ y : ℝ, ‖iteratedFDeriv ℝ m bump y‖ ≤ C :=
  (bump_contDiff.continuous_iteratedFDeriv (m := m)
    (mod_cast le_top)).bounded_above_of_compact_support (bump.hasCompactSupport.iteratedFDeriv m)

/-- If `C` bounds the derivative of order `m` of the bump, then the derivative of order `m` of
term `l` is at most `exp (-l²) (8 · 2ˡ)ᵐ C` at every point. -/
theorem norm_iteratedFDeriv_bandTerm_le {m : ℕ} {C : ℝ}
    (hC : ∀ y : ℝ, ‖iteratedFDeriv ℝ m bump y‖ ≤ C) (l : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ m (bandTerm l) x‖ ≤ Real.exp (-(l : ℝ) ^ 2) * (8 * 2 ^ l) ^ m * C := by
  have hg : ContDiff ℝ m fun y : ℝ ↦ bump (y - 8) :=
    (bump_contDiff.comp (contDiff_id.sub contDiff_const)).of_le (mod_cast le_top)
  have hshift : iteratedDeriv m (fun y : ℝ ↦ bump (y - 8)) =
      fun t ↦ iteratedDeriv m bump (t - 8) := iteratedDeriv_comp_sub_const m bump 8
  have hscale : iteratedDeriv m (fun x : ℝ ↦ bump (8 * 2 ^ l * x - 8)) =
      fun x ↦ (8 * 2 ^ l) ^ m * iteratedDeriv m (fun y : ℝ ↦ bump (y - 8)) (8 * 2 ^ l * x) :=
    iteratedDeriv_comp_const_mul hg (8 * 2 ^ l)
  have hmul : iteratedDeriv m (bandTerm l) x =
      Real.exp (-(l : ℝ) ^ 2) * iteratedDeriv m (fun x : ℝ ↦ bump (8 * 2 ^ l * x - 8)) x :=
    iteratedDeriv_const_mul_field (Real.exp (-(l : ℝ) ^ 2))
      fun x : ℝ ↦ bump (8 * 2 ^ l * x - 8)
  have hder : iteratedDeriv m (bandTerm l) x =
      Real.exp (-(l : ℝ) ^ 2) *
        ((8 * 2 ^ l) ^ m * iteratedDeriv m bump (8 * 2 ^ l * x - 8)) := by
    rw [hmul, hscale, hshift]
  have hb : ‖iteratedDeriv m bump (8 * 2 ^ l * x - 8)‖ ≤ C := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC _
  have h8 : ‖(8 * 2 ^ l : ℝ)‖ = 8 * 2 ^ l := Real.norm_of_nonneg (by positivity)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hder, norm_mul, norm_mul, norm_pow, h8,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    Real.exp (-(l : ℝ) ^ 2) *
          ((8 * 2 ^ l) ^ m * ‖iteratedDeriv m bump (8 * 2 ^ l * x - 8)‖) ≤
        Real.exp (-(l : ℝ) ^ 2) * ((8 * 2 ^ l) ^ m * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity))
        (Real.exp_pos _).le
    _ = Real.exp (-(l : ℝ) ^ 2) * (8 * 2 ^ l) ^ m * C := by ring

/-- **The band sum is smooth.** The function `bandSum` is smooth on the line.

Why it matters: the example has derivatives of every order. That it is in no Gevrey class is
then a statement about the growth of these derivatives, not about their existence.
Proof idea: Mathlib's theorem on series of smooth functions (`contDiff_tsum`). The derivative of
order `m` of term `l` is at most `exp (-l²) (8 · 2ˡ)ᵐ C_m` (`norm_iteratedFDeriv_bandTerm_le`),
and for every `m` these bounds are summable in `l`. -/
theorem bandSum_contDiff : ContDiff ℝ ∞ bandSum := by
  choose C hC using exists_bump_bound
  have hsum : ∀ m : ℕ,
      Summable fun l : ℕ ↦ Real.exp (-(l : ℝ) ^ 2) * (8 * 2 ^ l) ^ m * C m := by
    intro m
    refine ((summable_exp_neg_sq_mul_pow (R := 2 ^ m) (by positivity)).mul_left
      (8 ^ m * C m)).congr fun l ↦ ?_
    rw [mul_pow, ← pow_right_comm (2 : ℝ) m l]
    ring
  change ContDiff ℝ ∞ fun x : ℝ ↦ ∑' l : ℕ, bandTerm l x
  exact contDiff_tsum (N := ⊤)
    (v := fun (m l : ℕ) ↦ Real.exp (-(l : ℝ) ^ 2) * (8 * 2 ^ l) ^ m * C m) bandTerm_contDiff
    (fun m _ ↦ hsum m) fun m l x _ ↦ norm_iteratedFDeriv_bandTerm_le (hC m) l x

/-- **The band sum is flat at `0`.** All its derivatives vanish there.

Why it matters: flatness at the point is the first hypothesis of `FlatAt.not_gevreyAt`.
Proof idea: the band sum is smooth and vanishes on the open half-line `x < 0`, and `0` lies in
the closure of that half-line (`flatAt_of_mem_closure`). -/
theorem bandSum_flatAt : FlatAt bandSum 0 :=
  flatAt_of_mem_closure bandSum_contDiff (isOpen_Iio : IsOpen (Iio (0 : ℝ)))
    (fun _ hx ↦ bandSum_of_nonpos (mem_Iio.1 hx).le)
    (by rw [closure_Iio]; exact self_mem_Iic)

/-- **The band sum is in no Gevrey class near `0`.** For every real `s`, on no ball around `0`
is the band sum smooth with bounds `C Rᵐ (m!)ˢ` on its derivatives. This is
`FlatAt.not_gevreyAt` at the points `x l = (1/2)ˡ`, with `C₀ = 1`, `r = 1/2` and `K = 1`.

Why it matters: the hypotheses of the criterion `FlatAt.not_gevreyAt` hold for a smooth function,
so the criterion is not empty. This is one explicit function, not the force of a flow.
Proof idea: the band sum is flat at `0` (`bandSum_flatAt`), the point `(1/2)ˡ` has distance
`(1/2)ˡ` from `0`, and the value there is `exp (-l²)` (`bandSum_apply`). -/
@[answers analytic : example]
theorem bandSum_not_gevreyAt (s : ℝ) : ¬ GevreyAt s bandSum 0 := by
  refine bandSum_flatAt.not_gevreyAt (x := fun l ↦ (1 / 2 : ℝ) ^ l) (C₀ := 1) (r := 1 / 2)
    (K := 1) (by norm_num) (by norm_num) (Frequently.of_forall fun l ↦ ⟨?_, ?_⟩) s
  · have h : ‖(1 / 2 : ℝ) ^ l - 0‖ = 1 * (1 / 2) ^ l := by
      rw [sub_zero, one_mul, Real.norm_of_nonneg (by positivity)]
    exact h.le
  · have h : ‖bandSum ((1 / 2) ^ l)‖ = Real.exp (-1 * (l : ℝ) ^ 2) := by
      rw [bandSum_apply, Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul]
    exact h.ge

/-! ## The band sum on space-time -/

/-- The band sum as a function of the time left on space-time: `(t, x) ↦ bandSum (1 - t)`. It
has a bump of size `exp (-l²)` at the time `1 - (1/2)ˡ`, for every `l`. It is a toy function, not
the force of the construction. -/
def timeBand (w : SpaceTime) : ℝ := bandSum (1 - w.1)

/-- `timeBand` is smooth on space-time.

Why it matters: the example on space-time is smooth, as the force of a flow with the properties
of Theorem 1.1 is.
Proof idea: it is the smooth band sum composed with the smooth map `(t, x) ↦ 1 - t`. -/
theorem timeBand_contDiff : ContDiff ℝ ∞ timeBand := by
  change ContDiff ℝ ∞ fun w : SpaceTime ↦ bandSum (1 - w.1)
  exact bandSum_contDiff.comp (contDiff_const.sub contDiff_fst)

/-- `timeBand` is flat at the point `(t, x) = (1, 0)`: it vanishes for `t > 1`.

Why it matters: flatness at `(1, 0)` is the first hypothesis of
`ForceGevrey.not_gevreyAt_of_band_lower`.
Proof idea: `timeBand` is smooth and vanishes on the open set `t > 1`, and `(1, 0)` lies in the
closure of that set (`flatAt_of_mem_closure`). -/
theorem timeBand_flatAt : FlatAt timeBand ((1 : ℝ), (0 : ℝ^3)) := by
  refine flatAt_of_mem_closure timeBand_contDiff
    (U := Ioi (1 : ℝ) ×ˢ (univ : Set (ℝ^3))) (isOpen_Ioi.prod isOpen_univ)
    (fun w hw ↦ bandSum_of_nonpos (sub_nonpos.2 (mem_Ioi.1 hw.1).le)) ?_
  rw [closure_prod_eq, closure_Ioi, closure_univ]
  exact ⟨self_mem_Ici, mem_univ _⟩

/-- For every `l` and every `x`, `timeBand` at the time `1 - (1/2)ˡ` is `exp (-l²)`.

Why it matters: these values give the lower bound on the bands (`timeBand_band_lower`).
Proof idea: `bandSum_apply` at the time left `1 - t = (1/2)ˡ`. -/
theorem timeBand_apply (l : ℕ) (x : ℝ^3) :
    timeBand ((1 - (1 / 2) ^ l, x)) = Real.exp (-(l : ℝ) ^ 2) := by
  change bandSum (1 - (1 - (1 / 2) ^ l)) = _
  rw [sub_sub_cancel, bandSum_apply]

/-- **The lower bound on every band.** For every `0 < h < 1/2` and every `l` there is a point `w`
of space-time with `t < 1`, similarity scale `q ≤ 2 · 2⁻ˡ`, `r² / 2 ≤ 0 · q` and
`exp (-l²) ≤ ‖timeBand w‖`: the point `(1 - (1/2)ˡ, 0)`. This is the hypothesis of
`ForceGevrey.not_gevreyAt_of_band_lower` with `X_b = 0` and `K = 1`, for every `l`.

Why it matters: the hypothesis of the criterion in the similarity variables holds for a smooth
flat function, in every band.
Proof idea: at the point `(1 - (1/2)ˡ, 0)` of the axis the similarity scale is at most
`2 · (1/2)ˡ` (`LateRest.physicalQ_le_of_norm_sq_le`), and the value there is `exp (-l²)`
(`timeBand_apply`). -/
theorem timeBand_band_lower {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (l : ℕ) :
    ∃ w : SpaceTime, w.1 < 1 ∧
      PhysicalWaveSum.physicalQ h w ≤ 2 * ChartScales.Q l ∧
      AxisymmetricFields.radialEnergy w.2 ≤ 0 * PhysicalWaveSum.physicalQ h w ∧
      Real.exp (-1 * (l : ℝ) ^ 2) ≤ ‖timeBand w‖ := by
  have hpos : (0 : ℝ) < (1 / 2) ^ l := by positivity
  have hle : (1 / 2 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hQ : ChartScales.Q l = (1 / 2 : ℝ) ^ l := by
    change (2 : ℝ) ^ (-(l : ℝ)) = _
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have hx : ‖(0 : ℝ^3)‖ ^ 2 ≤ (1 - (1 - (1 / 2 : ℝ) ^ l)) / 2 := by
    rw [norm_zero, zero_pow two_ne_zero]
    linarith
  have hq := LateRest.physicalQ_le_of_norm_sq_le hh hh1
    (t := 1 - (1 / 2) ^ l) (by linarith) (by linarith) hx
  have hr : AxisymmetricFields.radialEnergy (0 : ℝ^3) = 0 := by
    simp [AxisymmetricFields.radialEnergy]
  have hf : ‖timeBand ((1 - (1 / 2) ^ l, (0 : ℝ^3)))‖ = Real.exp (-1 * (l : ℝ) ^ 2) := by
    rw [timeBand_apply, Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul]
  refine ⟨(1 - (1 / 2) ^ l, 0), sub_lt_self _ hpos, ?_, (hr.trans (zero_mul _).symm).le,
    hf.ge⟩
  rw [hQ]
  linarith

/-- **`timeBand` is in no Gevrey class near `(1, 0)`.** For every real `s`, on no ball around
`(1, 0)` is `timeBand` smooth with bounds `C Rᵐ (m!)ˢ` on its derivatives. This is
`ForceGevrey.not_gevreyAt_of_band_lower` with `h = 1/4`, `X_b = 0` and `K = 1`; its hypothesis is
`timeBand_band_lower`.

Why it matters: the criterion `ForceGevrey.not_gevreyAt_of_band_lower` has an instance, so it is
not empty. The function is a toy function, not the force of a flow.
Proof idea: `timeBand` is flat at `(1, 0)` (`timeBand_flatAt`) and has the lower bound in every
band (`timeBand_band_lower`). -/
theorem timeBand_not_gevreyAt (s : ℝ) : ¬ GevreyAt s timeBand ((1 : ℝ), (0 : ℝ^3)) :=
  ForceGevrey.not_gevreyAt_of_band_lower (h := 1 / 4) (by norm_num) (by norm_num)
    timeBand_flatAt (Xb := 0) (K := 1) le_rfl
    (Frequently.of_forall fun l ↦ timeBand_band_lower (by norm_num) (by norm_num) l) s

end NavierStokes.FlatExample
