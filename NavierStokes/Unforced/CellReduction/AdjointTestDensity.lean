/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.AdjointTestDensityLimits
import PDE.Analysis.Calculus.ContDiff
import PDE.Analysis.Order.MinMax
import PDE.Analysis.Topology.Compactness

/-!
# A time cutoff of an adjoint field is a limit of divergence-free test fields

A time cutoff `ψ(s) ζ(s, y)` of an adjoint field is only `C¹` and has no compact support, but it is
a limit of smooth divergence-free fields of compact support.
`Breakdown.AdjointDefect.testFieldDensityHolds_proof` proves `TestFieldDensityHolds`: if `ζ` has a
curl potential, the limit holds in `L²` with the gradient, and in the mixed norm with the time
derivative and `(y·∇)`. `NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` passes it to
`Breakdown.AdjointDefect.representationHolds_of_density`.

## Motivation

The representation identity tests the weak equation with `ψ(s) ζ(s, y)`. This is not a test
field: `ζ` is only `C¹`, and it decays but has no compact support. Is it a limit of smooth
divergence-free fields of compact support, in the norms that the identity needs? This module
proves that it is. It serves the cell chain, in the step from a cell system to an extended
certificate (question `unforced`).

## The idea

A plain cutoff in space would destroy the condition `div ζ = 0`. Since `ζ = curl A`, the field
`ψ(s) curl (χ_R A) = ψ(s) (χ_R ζ + ∇χ_R × A)` is divergence free, has compact support, and
equals `ψ ζ` for `|y| < R`. This field, its gradient and its time derivative are bounded by
`C/(1 + |y|)^p`, `C/(1 + |y|)^(p+1)` and `C/(1 + |y|)^p` with `p = min(γ, β + 1) > 5/2`,
uniformly in `R ≥ 1`. A mollification in time and space with a kernel of small support makes
it smooth, keeps these bounds up to constants, and changes the field and the two derivatives
by at most `1/(n + 1)` uniformly. Dominated convergence gives the five limits of the
statement.

## Main results

* **general lemma** `Breakdown.AdjointDefect.testFieldDensityHolds_proof`: `TestFieldDensityHolds`.
  Let `ζ` be an adjoint field with constants `C`, `γ`, let `A` be a curl potential of `ζ` with
  constants `C`, `β`, and let `ψ : ℝ → ℝ` be smooth with compact support. Then there are space-time
  test fields `φ_n`, all vanishing for times outside one bounded interval, such that `φ_n → ψ ζ` and
  `∇φ_n → ∇(ψ ζ)` in `L²(ℝ × ℝ³)`, and `φ_n - ψ ζ`, `∂σφ_n - ∂σ(ψ ζ)` and `(y·∇)(φ_n - ψ ζ)` tend to
  zero in the mixed norm.

This is the only declaration of the module.

## Relations

`Breakdown.AdjointDefect.TestFieldDensityHolds` is defined in
`NavierStokes.Unforced.CellReduction.AdjointStatements`. The cut field and its bounds are in
`NavierStokes.Unforced.CellReduction.AdjointTestDensityCutoff`, the limits in
`NavierStokes.Unforced.CellReduction.AdjointTestDensityLimits`, and the mollification is the
one of `NavierStokes.Unforced.CertCell.ActuatorPairingDensity`.
`Breakdown.AdjointDefect.representationHolds_of_density` takes the result as its hypothesis.

## What stays open

Nothing: the lemma is proved for every adjoint field with a curl potential. That the adjoint
fields of a cell system have curl potentials is derived in
`Breakdown.CellReduction.Instantiation.adjointField_holds_of` from
`Breakdown.CellReduction.Instantiation.fieldPotential_holds`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace AdjointDefect

attribute [local instance] CertCell.Internal.ActuatorPairingDensity.prodVolume_addInvariant
attribute [local instance] CertCell.Internal.ActuatorPairingDensity.prodVolume_isNegInvariant

open Internal.TestDensity in
open CertCell.Internal.ActuatorPairingDensity in
/-- A time cutoff `ψ ζ` of an adjoint field with a curl potential is a limit of divergence-free test
fields (`TestFieldDensityHolds`). For smooth compactly supported `ψ`, the `φ_n` vanish outside one
bounded time interval, `φ_n → ψ ζ` and `∇φ_n → ∇(ψ ζ)` in `L²(ℝ × ℝ³)`, and `φ_n - ψ ζ`, its time
derivative and `(y·∇)(φ_n - ψ ζ)` tend to zero in `mixedNorm`. The proof cuts `ζ` off in space with
`trunc` at the radius `n + 1`, mollifies with a kernel that moves the field and its two derivatives
by at most `1/(n + 1)`, and gets the five limits from `sq_lintegral_tendsto` and `mixed_tendsto`. -/
theorem testFieldDensityHolds_proof : TestFieldDensityHolds := by
  intro C γ β ζ A ψ hζ hA hψ hψc
  -- Constants: the rate `p := min γ (β + 1)`, above `5 / 2`, a bound `S` of the support of `ψ`, and
  -- bounds `P0`, `P1` of `ψ` and `deriv ψ`.
  obtain ⟨c, hc0, hc⟩ := round_bounds
  have hC := field_C_nonneg hζ
  have hγ := hζ.rate_gt
  have hβ := hA.rate_gt
  set p := min γ (β + 1) with hpdef
  have hpγ : p ≤ γ := min_le_left _ _
  have hpβ : p ≤ β + 1 := min_le_right _ _
  have hp : 5 / 2 < p := lt_min hγ (by linarith)
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨S, hS⟩ := exists_deriv_eq_zero_of_hasCompactSupport hψc
  obtain ⟨P0, hP0⟩ := (contDiff_one_of_contDiff_infty hψ).continuous.bounded_above_of_compact_support hψc
  obtain ⟨P1, hP1⟩ := ((contDiff_one_of_contDiff_infty hψ).continuous_deriv le_rfl).bounded_above_of_compact_support
    (hψc.deriv (𝕜 := ℝ))
  have hψ0 : ∀ s, |ψ s| ≤ P0 := fun s => by simpa [Real.norm_eq_abs] using hP0 s
  have hψ1 : ∀ s, |deriv ψ s| ≤ P1 := fun s => by simpa [Real.norm_eq_abs] using hP1 s
  have hP00 : 0 ≤ P0 := (abs_nonneg _).trans (hψ0 0)
  have hP10 : 0 ≤ P1 := (abs_nonneg _).trans (hψ1 0)
  have hψ01 : ∀ s, |ψ s| + |deriv ψ s| ≤ P0 + P1 := fun s => add_le_add (hψ0 s) (hψ1 s)
  have hψ01' : ∀ s, 0 ≤ |ψ s| + |deriv ψ s| := fun s => by positivity
  have hBn := norm_nonneg (crossGrad)
  set M := C + ‖crossGrad‖ * (3 * c) * C with hM
  set M1 := C + 3 * c * C + ‖crossGrad‖ * (3 * c) * C + ‖crossGrad‖ * (9 * c) * C with hStrain
  have hCM : C ≤ M := by
    have : 0 ≤ ‖crossGrad‖ * (3 * c) * C := by positivity
    linarith
  have hCM1 : C ≤ M1 := by
    have : 0 ≤ 3 * c * C + ‖crossGrad‖ * (3 * c) * C + ‖crossGrad‖ * (9 * c) * C := by positivity
    linarith
  have hM0 : 0 ≤ M := hC.trans hCM
  have hM10 : 0 ≤ M1 := hC.trans hCM1
  -- The truncated fields `h n`, with `trunc` at radius `(n : ℝ) + 1`: bounds for value, gradient
  -- and time derivative that decay in `y` uniformly in `n`.
  set h : ℕ → ℝ → Space → Space := fun n => trunc ψ ζ A ((n : ℝ) + 1) with hh
  have hR : ∀ n : ℕ, 1 ≤ (n : ℝ) + 1 := fun n => by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hR0 : ∀ n : ℕ, 0 < (n : ℝ) + 1 := fun n => by positivity
  have hcd : ∀ n, ContDiff ℝ 1 (fun z : ℝ × Space => h n z.1 z.2) :=
    fun n => trunc_contDiff hψ hζ.smooth hA.smooth _
  have hb0 : ∀ n s y, ‖h n s y‖ ≤ |ψ s| * (M / (1 + ‖y‖) ^ p) :=
    fun n s y => trunc_bound hζ hA hc0 (fun x => (hc x).1) (hR n) hpγ hpβ s y
  have hb1 : ∀ n s y, ‖gradField (h n) s y‖ ≤ |ψ s| * (M1 / (1 + ‖y‖) ^ (p + 1)) :=
    fun n s y => trunc_grad_bound hζ hA hc0 hc (hR n) hpγ hpβ s y
  have hb2 : ∀ n s y, ‖timeDerivative (h n) s y‖ ≤ (|ψ s| + |deriv ψ s|) * (M / (1 + ‖y‖) ^ p) :=
    fun n s y => trunc_time_bound hψ hζ hA hc0 (fun x => (hc x).1) (hR n) hpγ hpβ s y
  have hg0 : ∀ n s y, ‖h n s y‖ ≤ P0 * M :=
    fun n s y => (hb0 n s y).trans (glob_le hM0 hp0 (abs_nonneg _) (hψ0 s) y)
  have hg1 : ∀ n s y, ‖gradField (h n) s y‖ ≤ P0 * M1 :=
    fun n s y => (hb1 n s y).trans (glob_le hM10 (by linarith) (abs_nonneg _) (hψ0 s) y)
  have hg2 : ∀ n s y, ‖timeDerivative (h n) s y‖ ≤ (P0 + P1) * M :=
    fun n s y => (hb2 n s y).trans (glob_le hM0 hp0 (hψ01' s) (hψ01 s) y)
  -- The field `h n` and its two derivatives vanish for `S < |s|` or `2 * ((n : ℝ) + 1) < ‖y‖`, so
  -- they have compact support.
  have hz0 : ∀ (n : ℕ) s y, S < |s| ∨ 2 * ((n : ℝ) + 1) < ‖y‖ → h n s y = 0 :=
    fun n s y hsy => trunc_zero0 (hR0 n) hS s y hsy
  have hz1 : ∀ (n : ℕ) s y, S < |s| ∨ 2 * ((n : ℝ) + 1) < ‖y‖ → gradField (h n) s y = 0 :=
    fun n s y hsy => trunc_zero1 (hR0 n) hS s y hsy
  have hz2 : ∀ (n : ℕ) s y, S < |s| ∨ 2 * ((n : ℝ) + 1) < ‖y‖ → timeDerivative (h n) s y = 0 :=
    fun n s y hsy => trunc_zero2 hψ hζ.smooth hA.smooth (hR0 n) hS s y hsy
  have hcs0 : ∀ n, HasCompactSupport (fun z : ℝ × Space => h n z.1 z.2) :=
    fun n => box_support (fun s y hsy => hz0 n s y hsy)
  have hcs1 : ∀ n, HasCompactSupport (fun z : ℝ × Space => gradField (h n) z.1 z.2) :=
    fun n => box_support (fun s y hsy => hz1 n s y hsy)
  have hcs2 : ∀ n, HasCompactSupport (fun z : ℝ × Space => timeDerivative (h n) z.1 z.2) :=
    fun n => box_support (fun s y hsy => hz2 n s y hsy)
  -- For each `n` there is a mollifier index `m n` that moves `h n`, its gradient and its time
  -- derivative by at most `1 / ((n : ℝ) + 1)` at every point.
  have hex : ∀ n : ℕ, ∃ m : ℕ,
      (∀ z : ℝ × Space, ‖(∫ w, kernel m w • h n (z.1 - w.1) (z.2 - w.2)) - h n z.1 z.2‖ ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ z : ℝ × Space, ‖(∫ w, kernel m w • gradField (h n) (z.1 - w.1) (z.2 - w.2))
        - gradField (h n) z.1 z.2‖ ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ z : ℝ × Space, ‖(∫ w, kernel m w • timeDerivative (h n) (z.1 - w.1) (z.2 - w.2))
        - timeDerivative (h n) z.1 z.2‖ ≤ 1 / ((n : ℝ) + 1)) := by
    intro n
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have : CompleteSpace (Space →L[ℝ] Space) := complete_of_proper
    exact ((kernel_uniform (hcd n).continuous (hcs0 n) hδ).and
      ((kernel_uniform (continuous_slice_fderiv (hcd n)) (hcs1 n) hδ).and
        (kernel_uniform (time_deriv_continuous (hcd n)) (hcs2 n) hδ))).exists
  choose m hm using hex
  -- The fields `φ n` are the mollified `h n`. They are smooth, and their gradient and time
  -- derivative are the mollified ones of `h n` (`ef1`, `ef2`).
  set φ : ℕ → ℝ → Space → Space := fun n => smoothed (h n) (m n) with hφ
  have hφc : ∀ n, ContDiff ℝ ∞ (fun z : ℝ × Space => φ n z.1 z.2) :=
    fun n => smoothed_contDiff (hcd n).continuous (m n)
  have hφ1 : ∀ n, ContDiff ℝ 1 (fun z : ℝ × Space => φ n z.1 z.2) := fun n => contDiff_one_of_contDiff_infty (hφc n)
  have hu1 := cutoff_contDiff hψ hζ.smooth
  have ef0 : ∀ n s y, φ n s y = ∫ w : ℝ × Space, kernel (m n) w • h n (s - w.1) (y - w.2) :=
    fun n s y => smoothed_eq (h n) (m n) s y
  have ef1 : ∀ n s y, fderiv ℝ (φ n s) y =
      ∫ w : ℝ × Space, kernel (m n) w • gradField (h n) (s - w.1) (y - w.2) :=
    fun n s y => smoothed_fderiv (hcd n) (hg0 n) (hg1 n) (m n) s y
  have ef2 : ∀ n s y, timeDerivative (φ n) s y =
      ∫ w : ℝ × Space, kernel (m n) w • timeDerivative (h n) (s - w.1) (y - w.2) :=
    fun n s y => smoothed_timeDerivative (hcd n) (hg0 n) (hg2 n) (m n) s y
  -- Decay bounds and vanishing for `S + 1 < |s|`, first for `φ n` (`bφ0` to `zφ2`), then for the
  -- limit `timeCutoff ψ ζ` (`bu0` to `zu2`).
  have bφ0 : ∀ n s y, ‖φ n s y‖ ≤ P0 * (2 ^ p * M / (1 + ‖y‖) ^ p) := by
    intro n s y
    rw [ef0]
    exact sm_bound (m n) hM0 hp0 (fun s => abs_nonneg (ψ s)) hψ0 (hb0 n) s y
  have bφ1 : ∀ n s y, ‖fderiv ℝ (φ n s) y‖ ≤ P0 * (2 ^ (p + 1) * M1 / (1 + ‖y‖) ^ (p + 1)) := by
    intro n s y
    rw [ef1]
    exact sm_bound (m n) hM10 (by linarith) (fun s => abs_nonneg (ψ s)) hψ0 (hb1 n) s y
  have bφ2 : ∀ n s y, ‖timeDerivative (φ n) s y‖ ≤ (P0 + P1) * (2 ^ p * M / (1 + ‖y‖) ^ p) := by
    intro n s y
    rw [ef2]
    exact sm_bound (m n) hM0 hp0 hψ01' hψ01 (hb2 n) s y
  have zφ0 : ∀ n s y, S + 1 < |s| → φ n s y = 0 := by
    intro n s y hs
    rw [ef0]
    exact sm_zero (m n) (fun s y hs => hz0 n s y (Or.inl hs)) s y hs
  have zφ1 : ∀ n s y, S + 1 < |s| → fderiv ℝ (φ n s) y = 0 := by
    intro n s y hs
    rw [ef1]
    exact sm_zero (m n) (fun s y hs => hz1 n s y (Or.inl hs)) s y hs
  have zφ2 : ∀ n s y, S + 1 < |s| → timeDerivative (φ n) s y = 0 := by
    intro n s y hs
    rw [ef2]
    exact sm_zero (m n) (fun s y hs => hz2 n s y (Or.inl hs)) s y hs
  have bu0 : ∀ s y, ‖timeCutoff ψ ζ s y‖ ≤ P0 * (M / (1 + ‖y‖) ^ p) := by
    intro s y
    unfold timeCutoff
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hψ0 s) ((hζ.decay s y).1.trans (weight_le_of_le hC hCM hpγ y)) (norm_nonneg _) hP00
  have bu1 : ∀ s y, ‖fderiv ℝ (timeCutoff ψ ζ s) y‖ ≤ P0 * (M1 / (1 + ‖y‖) ^ (p + 1)) := by
    intro s y
    rw [cutoff_spaceDeriv hζ.smooth, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hψ0 s) ((hζ.decay s y).2.2.trans (weight_le_of_le hC hCM1 (by linarith) y))
      (norm_nonneg _) hP00
  have bu2 : ∀ s y, ‖timeDerivative (timeCutoff ψ ζ) s y‖ ≤ (P0 + P1) * (M / (1 + ‖y‖) ^ p) := by
    intro s y
    rw [cutoff_time hψ hζ.smooth, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hψ0 s) ((hζ.decay s y).2.1.trans (weight_le_of_le hC hCM hpγ y)) (norm_nonneg _) hP00
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hψ1 s) ((hζ.decay s y).1.trans (weight_le_of_le hC hCM hpγ y)) (norm_nonneg _) hP10
  have zu0 : ∀ s y, S + 1 < |s| → timeCutoff ψ ζ s y = 0 := by
    intro s y hs
    simp [timeCutoff, (hS s (by linarith)).1]
  have zu1 : ∀ s y, S + 1 < |s| → fderiv ℝ (timeCutoff ψ ζ s) y = 0 := by
    intro s y hs
    rw [cutoff_spaceDeriv hζ.smooth, (hS s (by linarith)).1, zero_smul]
  have zu2 : ∀ s y, S + 1 < |s| → timeDerivative (timeCutoff ψ ζ) s y = 0 := by
    intro s y hs
    rw [cutoff_time hψ hζ.smooth, (hS s (by linarith)).1, (hS s (by linarith)).2, zero_smul, zero_smul, add_zero]
  -- At each point, `h n` and its two derivatives agree with those of `timeCutoff ψ ζ` for all large
  -- `n`.
  have ev : ∀ (s : ℝ) (y : Space), ∀ᶠ n : ℕ in atTop, h n s y = timeCutoff ψ ζ s y ∧
      gradField (h n) s y = fderiv ℝ (timeCutoff ψ ζ s) y ∧
      timeDerivative (h n) s y = timeDerivative (timeCutoff ψ ζ) s y := by
    intro s y
    filter_upwards [eventually_ge_atTop ⌈‖y‖⌉₊] with n hn
    have hy : ‖y‖ < (n : ℝ) + 1 := by
      have h1 := Nat.le_ceil ‖y‖
      have h2 : (⌈‖y‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    refine ⟨(trunc_near (hR0 n) s hy).eq_of_nhds, (trunc_near (hR0 n) s hy).fderiv_eq, ?_⟩
    have e : (fun s' => h n s' y) = fun s' => timeCutoff ψ ζ s' y :=
      funext fun s' => (trunc_near (hR0 n) s' hy).eq_of_nhds
    unfold timeDerivative
    rw [e]
  -- Hence `φ n`, its gradient, its time derivative and `fderiv ℝ (φ n s) y y` converge pointwise to
  -- those of `timeCutoff ψ ζ` (`lim0` to `lim3`).
  have lim0 : ∀ s y, Tendsto (fun n => φ n s y - timeCutoff ψ ζ s y) atTop (𝓝 0) := by
    intro s y
    refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ev s y] with n hn
    rw [← hn.1, ef0]
    exact (hm n).1 (s, y)
  have lim1 : ∀ s y, Tendsto (fun n => fderiv ℝ (φ n s) y - fderiv ℝ (timeCutoff ψ ζ s) y) atTop (𝓝 0) := by
    intro s y
    refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ev s y] with n hn
    rw [← hn.2.1, ef1]
    exact (hm n).2.1 (s, y)
  have lim2 : ∀ s y, Tendsto (fun n => timeDerivative (φ n) s y - timeDerivative (timeCutoff ψ ζ) s y) atTop
      (𝓝 0) := by
    intro s y
    refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ev s y] with n hn
    rw [← hn.2.2, ef2]
    exact (hm n).2.2 (s, y)
  have lim3 : ∀ s y, Tendsto (fun n => fderiv ℝ (φ n s) y y - fderiv ℝ (timeCutoff ψ ζ s) y y) atTop (𝓝 0) := by
    intro s y
    have h1 := ((ContinuousLinearMap.apply ℝ Space y).continuous.tendsto 0).comp (lim1 s y)
    simpa [Function.comp_def] using h1
  -- Bounds for the three differences that decay in `y` and do not depend on `n`: `bd0`, `bd1`,
  -- `bd2`.
  have bd0 : ∀ n s y, ‖φ n s y - timeCutoff ψ ζ s y‖ ≤ (P0 * (2 ^ p * M) + P0 * M) / (1 + ‖y‖) ^ p := by
    intro n s y
    calc ‖φ n s y - timeCutoff ψ ζ s y‖ ≤ ‖φ n s y‖ + ‖timeCutoff ψ ζ s y‖ := norm_sub_le _ _
      _ ≤ P0 * (2 ^ p * M / (1 + ‖y‖) ^ p) + P0 * (M / (1 + ‖y‖) ^ p) := add_le_add (bφ0 n s y) (bu0 s y)
      _ = (P0 * (2 ^ p * M) + P0 * M) / (1 + ‖y‖) ^ p := by ring
  have bd1 : ∀ n s y, ‖fderiv ℝ (φ n s) y - fderiv ℝ (timeCutoff ψ ζ s) y‖ ≤
      (P0 * (2 ^ (p + 1) * M1) + P0 * M1) / (1 + ‖y‖) ^ (p + 1) := by
    intro n s y
    calc ‖fderiv ℝ (φ n s) y - fderiv ℝ (timeCutoff ψ ζ s) y‖
        ≤ ‖fderiv ℝ (φ n s) y‖ + ‖fderiv ℝ (timeCutoff ψ ζ s) y‖ := norm_sub_le _ _
      _ ≤ P0 * (2 ^ (p + 1) * M1 / (1 + ‖y‖) ^ (p + 1)) + P0 * (M1 / (1 + ‖y‖) ^ (p + 1)) :=
          add_le_add (bφ1 n s y) (bu1 s y)
      _ = (P0 * (2 ^ (p + 1) * M1) + P0 * M1) / (1 + ‖y‖) ^ (p + 1) := by ring
  have bd2 : ∀ n s y, ‖timeDerivative (φ n) s y - timeDerivative (timeCutoff ψ ζ) s y‖ ≤
      ((P0 + P1) * (2 ^ p * M) + (P0 + P1) * M) / (1 + ‖y‖) ^ p := by
    intro n s y
    calc ‖timeDerivative (φ n) s y - timeDerivative (timeCutoff ψ ζ) s y‖
        ≤ ‖timeDerivative (φ n) s y‖ + ‖timeDerivative (timeCutoff ψ ζ) s y‖ := norm_sub_le _ _
      _ ≤ (P0 + P1) * (2 ^ p * M / (1 + ‖y‖) ^ p) + (P0 + P1) * (M / (1 + ‖y‖) ^ p) :=
          add_le_add (bφ2 n s y) (bu2 s y)
      _ = ((P0 + P1) * (2 ^ p * M) + (P0 + P1) * M) / (1 + ‖y‖) ^ p := by ring
  have hK0 : 0 ≤ P0 * (2 ^ p * M) + P0 * M := by positivity
  have hK1 : 0 ≤ P0 * (2 ^ (p + 1) * M1) + P0 * M1 := by positivity
  have hK2 : 0 ≤ (P0 + P1) * (2 ^ p * M) + (P0 + P1) * M := by positivity
  -- The sequence is `φ`. Each `φ n` is smooth, compactly supported and divergence free, and all
  -- vanish for times outside `-(S + 1)` to `S + 1`.
  refine ⟨φ, fun n => ⟨hφc n, ?_, fun s y => ?_⟩, ⟨-(S + 1), S + 1, fun n s y hs => zφ0 n s y (lt_abs_of_notMem_Icc hs)⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact (bumpSeq (m n)).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) (hcs0 n)
  · exact smoothed_divergence (hcd n) (hg0 n) (hg1 n)
      (fun σ y => trunc_divergence hζ.smooth hA.smooth hζ.divergence_free hA.curl_eq _ σ y) (m n) s y
  -- The first two limits, the square integrals of the difference to `timeCutoff ψ ζ` and of its
  -- gradient: `sq_lintegral_tendsto`, with `matNorm_le`.
  · exact sq_lintegral_tendsto (v := fun n s y => φ n s y - timeCutoff ψ ζ s y)
      (fun n => (hφ1 n).continuous.sub hu1.continuous) (by linarith) bd0 (S := S + 1)
      (fun n s y hs => by rw [zφ0 n s y hs, zu0 s y hs, sub_zero]) lim0
  · have hsq := sq_lintegral_tendsto (v := fun n s y => fderiv ℝ (φ n s) y - fderiv ℝ (timeCutoff ψ ζ s) y)
      (fun n => (continuous_slice_fderiv (hφ1 n)).sub (continuous_slice_fderiv hu1)) (by linarith) bd1
      (S := S + 1) (fun n s y hs => by rw [zφ1 n s y hs, zu1 s y hs, sub_zero]) lim1
    have h3 := ENNReal.Tendsto.const_mul hsq (Or.inr (ENNReal.ofReal_ne_top (r := 3)))
    rw [mul_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun n => zero_le) (fun n => ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (matNorm_le _)
  -- The three limits in the mixed norm, for the difference, its time derivative and its derivative
  -- at `y` applied to `y`, each by `mixed_tendsto`.
  · exact mixed_tendsto (v := fun n s y => φ n s y - timeCutoff ψ ζ s y)
      (fun n => (hφ1 n).continuous.sub hu1.continuous) hK0 hp bd0 (S := S + 1)
      (fun n s y hs => by rw [zφ0 n s y hs, zu0 s y hs, sub_zero]) lim0
  · exact mixed_tendsto (v := fun n s y => timeDerivative (φ n) s y - timeDerivative (timeCutoff ψ ζ) s y)
      (fun n => (time_deriv_continuous (hφ1 n)).sub (time_deriv_continuous hu1)) hK2 hp bd2 (S := S + 1)
      (fun n s y hs => by rw [zφ2 n s y hs, zu2 s y hs, sub_zero]) lim2
  · refine mixed_tendsto (v := fun n s y => fderiv ℝ (φ n s) y y - fderiv ℝ (timeCutoff ψ ζ s) y y)
      (fun n => ((continuous_slice_fderiv (hφ1 n)).clm_apply continuous_snd).sub
        ((continuous_slice_fderiv hu1).clm_apply continuous_snd)) hK1 hp (fun n s y => ?_) (S := S + 1)
      (fun n s y hs => by rw [zφ1 n s y hs, zu1 s y hs, zero_apply, sub_zero])
      lim3
    rw [← sub_apply]
    exact apply_self_le hK1 y (bd1 n s y)

end AdjointDefect

end Breakdown
