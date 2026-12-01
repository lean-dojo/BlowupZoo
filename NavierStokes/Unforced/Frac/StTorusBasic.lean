/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.Mild
public import NavierStokes.Unforced.Torus.StatementsAnalysis
public import NavierStokes.Unforced.Frac.Defs
public import PDE.Analysis.Complex.Definitions

/-!
# The fractional heat flow, the bilinear term and mild solutions on the torus

## Motivation

On the torus the proof works in the space `V` of Fourier coefficients of periodic
divergence-free fields. What are the heat flow, the bilinear term and a mild solution there
when the dissipation is `(-Δ)^α`? This module defines them and states their basic properties
as propositions. It serves the analogue with fractional dissipation of the setting of the
torus chain (question `unforced`).

## The idea

Everything is diagonal in the Fourier coefficients. The heat flow multiplies the coefficient
at `k` by `exp(-(2π|k|)^(2α) t)`. The bilinear term at a time `τ > 0` has the coefficient
`-½ exp(-(2π|k|)^(2α) τ) P_k (adv(u, v)(k) + adv(v, u)(k))`, where `adv` is the coefficient
of the advection and `P_k` removes the component along `k`. Each operator is defined as some
bounded operator with these coefficients if one exists, and as zero otherwise. The
propositions say that one exists and list the laws: semigroup, contraction, symmetry, the
shift `G(s) B(τ) = B(s + τ)`, and the bound `‖B(τ)‖ ≤ C τ^(-3/(4α))` for `0 < τ ≤ 1`. A mild
solution is a continuous curve with `u(t) = G(t-a) u(a) + ∫ B(t-s)(u(s), u(s)) ds`. The last
proposition is the uniqueness of mild solutions.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions.

* **definition** `Breakdown.Periodic.fracLatticeFactor`: `exp(-(2π|k|)^(2α) max(t, 0))`.
* **definition** `Breakdown.Periodic.fracTorusHeat`: the heat flow on `V`, defined by choice
  from the specification `Breakdown.Periodic.FracTorusHeatSpec`, with the default zero.
* **definition** `Breakdown.Periodic.fracTorusKernel`: the bilinear term on `V`, defined by
  choice from `Breakdown.Periodic.FracTorusKernelSpec` (coefficients
  `Breakdown.Periodic.fracTorusKernelCoef`), with the default zero.
  `Breakdown.Periodic.FracTorusKernelExists` says that such an operator exists for every `τ`.
* **definition** `Breakdown.Periodic.IsFracTorusMildOn`,
  `Breakdown.Periodic.IsFracTorusMildOnIcc`: a continuous curve in `V` with the Duhamel
  formula on `[a, b)`, respectively on `[a, b]`.
* **definition** `Breakdown.Periodic.FracTorusHeatAlgebra`: the coefficient formula,
  `G(0) = 1`, `G(s+t) = G(s) G(t)` for `s, t ≥ 0`, `‖G(t)‖ ≤ 1`, `G(t) = G(max(t, 0))`, and
  continuity of `t ↦ G(t) x`.
* **definition** `Breakdown.Periodic.FracTorusKernelAlgebra`: the coefficient formula,
  symmetry, continuity of `τ ↦ B(τ)(u, v)` on `(0, ∞)`, and `G(s) B(τ) = B(s + τ)` for
  `s ≥ 0`, `τ > 0`.
* **definition** `Breakdown.Periodic.FracTorusKernelSharpBound`: there is `C > 0` with
  `‖B(τ)‖ ≤ C τ^(-3/(4α))` for `0 < τ ≤ 1`.
* **definition** `Breakdown.Periodic.FracTorusMildUniqueness`: a mild solution on `[a, b)`
  and a mild solution on `[a, b]` with the same value at `a` agree on `[a, b)`.
* and one further definition.
* **general lemma** `Breakdown.Periodic.factor_nonneg`, `Breakdown.Periodic.factor_le_one`,
  `Breakdown.Periodic.factor_le_heat`, `Breakdown.Periodic.factor_neg`,
  `Breakdown.Periodic.continuous_factor` and 7 more, in the last section of the file: basic facts
  that several modules use. Each has its own docstring.

## Relations

The space `Breakdown.Periodic.V` and its coefficients are those of the folder `Torus`
(`NavierStokes.Unforced.Torus.Mild`, `NavierStokes.Unforced.Torus.StatementsAnalysis`). The
propositions are proved in `NavierStokes.Unforced.Frac.TorusHeat`,
`NavierStokes.Unforced.Frac.TorusKernel`, `NavierStokes.Unforced.Frac.TorusKernelBound` and
`NavierStokes.Unforced.Frac.TorusUnique`. `NavierStokes.Unforced.Frac.StTorusStep` builds the
frame of a time step from the two operators, and `NavierStokes.Unforced.Frac.StTorusReduce`
states the goal of the torus chain with these mild solutions.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here. The two operators are
defined by choice, so they have the stated coefficients only where the existence statements are
proved. -/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Periodic

def fracLatticeFactor (α t : ℝ) (k : Lattice) : ℝ :=
  Real.exp (-((2 * π * ‖freq k‖) ^ (2 * α) * max t 0))

def FracTorusHeatSpec (α t : ℝ) (H : V →L[ℝ] V) : Prop :=
  ∀ u k, coeff (H u) k = fracLatticeFactor α t k • coeff u k

open Classical in
def fracTorusHeat (α t : ℝ) : V →L[ℝ] V :=
  if h : ∃ H, FracTorusHeatSpec α t H then h.choose else 0

def fracTorusKernelCoef (α τ : ℝ) (u v : V) (k : Lattice) : Coef :=
  if 0 < τ then (-(1 / 2) * fracLatticeFactor α τ k) • divFree k (advCoef u v k + advCoef v u k)
  else 0

def FracTorusKernelSpec (α τ : ℝ) (B : V →L[ℝ] V →L[ℝ] V) : Prop :=
  ∀ u v k, coeff (B u v) k = fracTorusKernelCoef α τ u v k

open Classical in
def fracTorusKernel (α τ : ℝ) : V →L[ℝ] V →L[ℝ] V :=
  if h : ∃ B, FracTorusKernelSpec α τ B then h.choose else 0

def IsFracTorusMildOn (α : ℝ) (u : ℝ → V) (a b : ℝ) : Prop :=
  ContinuousOn u (Ico a b) ∧
    ∀ t ∈ Ico a b, IntervalIntegrable (fun s => fracTorusKernel α (t - s) (u s) (u s)) volume a t ∧
      u t = fracTorusHeat α (t - a) (u a) + ∫ s in a..t, fracTorusKernel α (t - s) (u s) (u s)

def IsFracTorusMildOnIcc (α : ℝ) (u : ℝ → V) (a b : ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧
    ∀ t ∈ Icc a b, IntervalIntegrable (fun s => fracTorusKernel α (t - s) (u s) (u s)) volume a t ∧
      u t = fracTorusHeat α (t - a) (u a) + ∫ s in a..t, fracTorusKernel α (t - s) (u s) (u s)

def FracTorusKernelExists (α : ℝ) : Prop := ∀ τ : ℝ, ∃ B, FracTorusKernelSpec α τ B

def FracTorusHeatAlgebra (α : ℝ) : Prop :=
  (∀ t u k, coeff (fracTorusHeat α t u) k = fracLatticeFactor α t k • coeff u k) ∧
  fracTorusHeat α 0 = ContinuousLinearMap.id ℝ V ∧
  (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → fracTorusHeat α (s + t) = (fracTorusHeat α s).comp (fracTorusHeat α t)) ∧
  (∀ t, ‖fracTorusHeat α t‖ ≤ 1) ∧
  (∀ t, fracTorusHeat α t = fracTorusHeat α (max t 0)) ∧
  ∀ x : V, Continuous (fun t => fracTorusHeat α t x)

def FracTorusKernelAlgebra (α : ℝ) : Prop :=
  (∀ τ u v k, coeff (fracTorusKernel α τ u v) k = fracTorusKernelCoef α τ u v k) ∧
  (∀ τ u v, fracTorusKernel α τ u v = fracTorusKernel α τ v u) ∧
  (∀ u v, ContinuousOn (fun τ => fracTorusKernel α τ u v) (Ioi 0)) ∧
  ∀ s τ : ℝ, 0 ≤ s → 0 < τ → ∀ u v,
    fracTorusHeat α s (fracTorusKernel α τ u v) = fracTorusKernel α (s + τ) u v

def FracTorusKernelSharpBound (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ‖fracTorusKernel α τ‖ ≤ C * τ ^ (-(3 / (4 * α)))

def FracTorusMildUniqueness (α : ℝ) : Prop :=
  ∀ (u v : ℝ → V) (a b : ℝ), IsFracTorusMildOn α u a b → IsFracTorusMildOnIcc α v a b → u a = v a →
    EqOn u v (Ico a b)

end Breakdown.Periodic

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Periodic

open MeasureTheory Set Real in
/-- For all real `α`, `τ` and every lattice point `k`, `fracLatticeFactor α τ k ≤ 1`, where
`fracLatticeFactor α τ k = Real.exp (-((2 * π * ‖freq k‖) ^ (2 * α) * max τ 0))`. -/
theorem factor_le_one (α τ : ℝ) (k : Lattice) : fracLatticeFactor α τ k ≤ 1 := by
  rw [fracLatticeFactor, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (le_max_right _ _)

section

open MeasureTheory Set Real Filter Topology

/-- The factor `fracLatticeFactor` is even in the lattice point:
`fracLatticeFactor α t (-k) = fracLatticeFactor α t k` for all real `α`, `t` and every lattice
point `k`. -/
theorem factor_neg (α t : ℝ) (k : Lattice) :
    fracLatticeFactor α t (-k) = fracLatticeFactor α t k := by
  simp [fracLatticeFactor, freq_neg, norm_neg]

/-- For every real `α` and every lattice point `k`, the map `t ↦ fracLatticeFactor α t k` is
continuous on `ℝ`. -/
theorem continuous_factor (α : ℝ) (k : Lattice) : Continuous fun t => fracLatticeFactor α t k := by
  unfold fracLatticeFactor
  exact Real.continuous_exp.comp ((continuous_const.mul (continuous_id.max continuous_const)).neg)

/-- For all real `α`, `t` and every lattice point `k`, `0 ≤ fracLatticeFactor α t k`. -/
theorem factor_nonneg (α t : ℝ) (k : Lattice) : 0 ≤ fracLatticeFactor α t k := (Real.exp_pos _).le

/-- If `1 ≤ α`, then `fracLatticeFactor α t k ≤ heatFactor t k` for every real `t` and every
lattice point `k`. On the lattice `4 * π ^ 2 * ‖freq k‖ ^ 2 ≤ (2 * π * ‖freq k‖) ^ (2 * α)`,
and the exponential is monotone. -/
theorem factor_le_heat {α : ℝ} (hα : 1 ≤ α) (t : ℝ) (k : Lattice) :
    fracLatticeFactor α t k ≤ heatFactor t k := by
  unfold fracLatticeFactor heatFactor
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact mul_le_mul_of_nonneg_right (sq_le_rpow hα k) (le_max_right _ _)

end

section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff

/-- Assume `FracTorusKernelAlgebra α`. If `0 < σ` and `σ ≤ τ`, then for all `x`, `y` in `V`,
`fracTorusKernel α τ x y = fracTorusHeat α (τ - σ) (fracTorusKernel α σ x y)`. This is the
shift identity of the kernel algebra with `s = τ - σ`. -/
theorem kernel_eq_heat {α : ℝ} (hK : FracTorusKernelAlgebra α) {σ τ : ℝ} (hσ : 0 < σ) (h : σ ≤ τ)
    (x y : V) : fracTorusKernel α τ x y = fracTorusHeat α (τ - σ) (fracTorusKernel α σ x y) := by
  rw [hK.2.2.2 (τ - σ) σ (sub_nonneg.2 h) hσ, sub_add_cancel]

/-- Assume `FracTorusHeatAlgebra α`. If `σ a` tends to `σ₀` in `ℝ` and `w a` tends to `w₀` in `V`
along a filter `l`, then `fracTorusHeat α (σ a) (w a)` tends to `fracTorusHeat α σ₀ w₀` along
`l`. The heat operators have norm at most one, and `t ↦ fracTorusHeat α t w₀` is continuous. -/
theorem heat_tendsto {α : ℝ} (hH : FracTorusHeatAlgebra α) {ι : Type*} {l : Filter ι} {σ : ι → ℝ}
    {w : ι → V} {σ₀ : ℝ} {w₀ : V} (hσ : Tendsto σ l (𝓝 σ₀)) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun a => fracTorusHeat α (σ a) (w a)) l (𝓝 (fracTorusHeat α σ₀ w₀)) := by
  have h1 : Tendsto (fun a => fracTorusHeat α (σ a) w₀) l (𝓝 (fracTorusHeat α σ₀ w₀)) :=
    ((hH.2.2.2.2.2 w₀).tendsto σ₀).comp hσ
  have h2 : Tendsto (fun a => fracTorusHeat α (σ a) (w a) - fracTorusHeat α (σ a) w₀) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun a => norm_nonneg _) (fun a => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 hw)
    rw [← map_sub]
    calc ‖fracTorusHeat α (σ a) (w a - w₀)‖ ≤ ‖fracTorusHeat α (σ a)‖ * ‖w a - w₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖w a - w₀‖ := by gcongr; exact hH.2.2.2.1 _
      _ = ‖w a - w₀‖ := one_mul _
  simpa using h2.add h1

end

section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff

/-- Assume `FracTorusHeatAlgebra α` and `FracTorusKernelAlgebra α`. If `τ a`, `x a`, `y a` tend to
`τ₀`, `x₀`, `y₀` along a filter `l` and `0 < τ₀`, then `fracTorusKernel α (τ a) (x a) (y a)`
tends to `fracTorusKernel α τ₀ x₀ y₀` along `l`. Eventually the kernel at `τ a` is the heat
operator at `τ a - τ₀ / 2` applied to the kernel at `τ₀ / 2`. -/
theorem kernel_tendsto {α : ℝ} (hH : FracTorusHeatAlgebra α) (hK : FracTorusKernelAlgebra α)
    {ι : Type*} {l : Filter ι} {τ : ι → ℝ} {x y : ι → V} {τ₀ : ℝ} {x₀ y₀ : V}
    (h0 : 0 < τ₀) (hτ : Tendsto τ l (𝓝 τ₀)) (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun a => fracTorusKernel α (τ a) (x a) (y a)) l (𝓝 (fracTorusKernel α τ₀ x₀ y₀)) := by
  have hσ : 0 < τ₀ / 2 := half_pos h0
  have hx' : Tendsto (fun a => fracTorusKernel α (τ₀ / 2) (x a)) l
      (𝓝 (fracTorusKernel α (τ₀ / 2) x₀)) :=
    ((fracTorusKernel α (τ₀ / 2)).continuous.tendsto x₀).comp hx
  have hB : Tendsto (fun a => fracTorusKernel α (τ₀ / 2) (x a) (y a)) l
      (𝓝 (fracTorusKernel α (τ₀ / 2) x₀ y₀)) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V)).continuous.tendsto
      (fracTorusKernel α (τ₀ / 2) x₀, y₀)).comp (hx'.prodMk_nhds hy)
  have hH' := heat_tendsto hH (hτ.sub_const (τ₀ / 2)) hB
  have hev : ∀ᶠ a in l, τ₀ / 2 ≤ τ a := hτ.eventually (le_mem_nhds (half_lt_self h0))
  rw [kernel_eq_heat hK hσ (half_le_self h0.le) x₀ y₀]
  exact hH'.congr' (hev.mono fun a ha => (kernel_eq_heat hK hσ ha (x a) (y a)).symm)

/-- Assume `FracTorusHeatAlgebra α` and `FracTorusKernelAlgebra α`. If `0 < σ` and `σ ≤ τ`, then
`‖fracTorusKernel α τ‖ ≤ ‖fracTorusKernel α σ‖`. The kernel at `τ` is the heat operator at
`τ - σ`, of norm at most one, applied to the kernel at `σ`. -/
theorem kernel_opNorm_anti {α : ℝ} (hH : FracTorusHeatAlgebra α) (hK : FracTorusKernelAlgebra α)
    {σ τ : ℝ} (hσ : 0 < σ) (h : σ ≤ τ) : ‖fracTorusKernel α τ‖ ≤ ‖fracTorusKernel α σ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun x y => ?_
  rw [kernel_eq_heat hK hσ h x y]
  calc ‖fracTorusHeat α (τ - σ) (fracTorusKernel α σ x y)‖
        ≤ ‖fracTorusHeat α (τ - σ)‖ * ‖fracTorusKernel α σ x y‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖fracTorusKernel α σ x y‖ := by gcongr; exact hH.2.2.2.1 _
    _ ≤ ‖fracTorusKernel α σ‖ * ‖x‖ * ‖y‖ := by
        rw [one_mul]; exact ContinuousLinearMap.le_opNorm₂ _ _ _

end

open MeasureTheory Set Real Filter Topology in
open scoped ContDiff in
/-- Assume `FracTorusHeatAlgebra α`, `FracTorusKernelAlgebra α` and `FracTorusKernelSharpBound α`.
Then there is `C > 0` such that for every `τ > 0` and all `x`, `y` in `V`,
`‖fracTorusKernel α τ x y‖ ≤ (C * τ ^ (-(3 / (4 * α))) + C) * ‖x‖ * ‖y‖`. For `τ ≤ 1` this is
the assumed bound, and for `1 < τ` the operator norm is at most the one at time one. -/
theorem kernel_norm_le {α : ℝ} (hH : FracTorusHeatAlgebra α) (hK : FracTorusKernelAlgebra α)
    (hS : FracTorusKernelSharpBound α) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → ∀ x y : V,
      ‖Periodic.fracTorusKernel α τ x y‖ ≤ (C * τ ^ (-(3 / (4 * α))) + C) * ‖x‖ * ‖y‖ := by
  obtain ⟨C, hC, hb⟩ := hS
  refine ⟨C, hC, fun τ hτ x y => ?_⟩
  have h3 : 0 ≤ C * τ ^ (-(3 / (4 * α))) := mul_nonneg hC.le (rpow_nonneg hτ.le _)
  have hop : ‖Periodic.fracTorusKernel α τ‖ ≤ C * τ ^ (-(3 / (4 * α))) + C := by
    rcases le_or_gt τ 1 with h | h
    · linarith [hb τ hτ h]
    · have h1 := hb 1 one_pos le_rfl
      rw [one_rpow, mul_one] at h1
      have h2 := kernel_opNorm_anti hH hK one_pos h.le
      linarith
  calc ‖Periodic.fracTorusKernel α τ x y‖ ≤ ‖Periodic.fracTorusKernel α τ‖ * ‖x‖ * ‖y‖ :=
        ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ (C * τ ^ (-(3 / (4 * α))) + C) * ‖x‖ * ‖y‖ := by gcongr

end Breakdown.Periodic

namespace Breakdown.Periodic

open MeasureTheory Set Real in
/-- The factor `fracLatticeFactor α τ k = exp (-((2 * π * ‖freq k‖) ^ (2 * α) * max τ 0))` is
positive for all real `α`, `τ` and every lattice point `k`. -/
theorem factor_pos (α τ : ℝ) (k : Lattice) : 0 < fracLatticeFactor α τ k := Real.exp_pos _

end Breakdown.Periodic

namespace Breakdown.Periodic

open MeasureTheory Set Real Filter Topology in
/-- The factor of the fractional heat flow at a lattice point is multiplicative in time: for
`s, t ≥ 0`, `fracLatticeFactor α (s + t) k = fracLatticeFactor α s k * fracLatticeFactor α t k`. -/
theorem fracLatticeFactor_add (α : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (k : Lattice) :
    fracLatticeFactor α (s + t) k = fracLatticeFactor α s k * fracLatticeFactor α t k := by
  unfold fracLatticeFactor
  rw [max_eq_left (add_nonneg hs ht), max_eq_left hs, max_eq_left ht, ← Real.exp_add]
  ring_nf

end Breakdown.Periodic
