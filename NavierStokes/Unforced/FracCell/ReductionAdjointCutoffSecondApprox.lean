/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ReductionAdjointDefs
public import NavierStokes.Unforced.FracCert.InverseSquare
public import NavierStokes.Unforced.FracCert.LinearStateClosed
public import NavierStokes.Unforced.FracCell.AdjointConvectionPairing

/-!
# Approximation of a smooth field by test fields in first and second derivatives: the cutoff

## Motivation

The pairing identities of the adjoint bounds are proved for test fields and extended by
approximation. A second order field is approximated in two steps: by smooth fields (a
mollification), and then by smooth fields with compact support. This module does the second
step. It serves the analogue with fractional dissipation, in the adjoint clauses of the
fractional certificate (question `unforced`). The module is also in the import closure of the
cell layer of the unforced equations.

## The idea

Let `w` be smooth and in `L⁶`, with `∇w` and `∇²w` square integrable. Put `u_k = χ_k w`, where
`χ_k` is the radial cutoff of radius `k + 1`: it is `1` for `|y| ≤ k + 1` and `0` for
`|y| ≥ 2(k + 1)`. For a radius `R ≥ 1` the derivative of order `i ≥ 1` of the cutoff is at most
`c_i R^(-i)` and vanishes for `|y| > 2R`, so it is at most `2 c_i/|y|`. By the product rule
`|∇u_k - ∇w|²` and `|∇²u_k - ∇²w|²` are then bounded, for all `k`, by fixed multiples of
`|∇w|²`, `|∇²w|²` and `|w|²/|y|²`. These are integrable: `∫ |w|²/|y|² ≤ 4 ∫ |∇w|²` is the
inverse square inequality (Hardy's inequality). At each point the two differences vanish for
large `k`. Dominated convergence gives the limit zero for both integrals.

## Main results

* **definition** `Breakdown.CellCert.Reduction.CutoffSecondApproxStatement`: for every smooth
  `w : ℝ³ → ℝ³` in `L⁶` with `entrySq (∇w)` and `fullSecondSq (∇²w)` integrable, and every
  `ε > 0`, there is a test field `u` (smooth with compact support) such that
  `∫ entrySq (∇u - ∇w) ≤ ε` and `∫ fullSecondSq (∇²u - ∇²w) ≤ ε`, with both integrands
  integrable.
* **general lemma** `Breakdown.CellCert.Reduction.cutoffSecondApprox`: the statement holds.
* **general lemma** `Breakdown.CellCert.Reduction.CutoffSecondApproxInternal.iter_cutoff_le`: for
  each order `i` there is `c ≥ 0` such that the derivative of order `i` of `radialCutoff r` has norm
  at most `c r^(-i)` at every point, for every `r > 0`.
* **general lemma** `Breakdown.CellCert.Reduction.CutoffSecondApproxInternal.iter_cutoff_far`: for
  `r > 0` and `|x| > 2r`, every derivative of `radialCutoff r` vanishes at `x`.
* **general lemma** `Breakdown.CellCert.Reduction.CutoffSecondApproxInternal.first_bound`,
  `Breakdown.CellCert.Reduction.CutoffSecondApproxInternal.second_bound`: for a smooth `w`,
  `R ≥ 1` and `y ≠ 0`, `‖∇(χ_R w)(y)‖ ≤ ‖∇w(y)‖ + 2 c₁ ‖w(y)‖/|y|` and
  `‖∇²(χ_R w)(y)‖ ≤ ‖∇²w(y)‖ + 2 c₁ ‖∇w(y)‖ + 2 c₂ ‖w(y)‖/|y|`, where `c₁`, `c₂` bound the
  first and second derivatives of the cutoff as in `iter_cutoff_le`.
* **general lemma** `Breakdown.CellCert.Reduction.CutoffSecondApproxInternal.fullSecondSq_le_norm`,
  `Breakdown.CellCert.Reduction.CutoffSecondApproxInternal.norm_sq_le_fullSecondSq`: for a
  bilinear map `B` of `ℝ³`, `‖B‖² ≤ fullSecondSq B ≤ 9 ‖B‖²`.

The module has 5 further lemmas: `scale_eq` (the cutoff of radius `r` is the cutoff of radius
`1` composed with the dilation by `1/r`), `cut_term`, `entrySq_cont`, `fullSecondSq_cont` and
`iter_two`.

## Relations

Uses `Breakdown.radialCutoff` of `NavierStokes.Unforced.Uniqueness.Basic` and
`Breakdown.SteadyCert.inverseSquareBound` of `NavierStokes.Unforced.FracCert.InverseSquare`.
`NavierStokes.Unforced.FracCell.ReductionAdjointGradientSecondApprox` combines
`Breakdown.CellCert.Reduction.cutoffSecondApprox` with the mollification step
`Breakdown.CellCert.Reduction.mollifySecondApprox`.
`NavierStokes.Unforced.CellReduction.AdjointPotentialBoundPairing` uses the lemma `smooth_weak`.

The module uses the shared lemmas `Breakdown.SteadyCert.weak_of_C1`,
`Breakdown.SteadyCert.entrySq_le` and `Breakdown.SteadyCert.norm_sq_le_entrySq` of
`NavierStokes.Unforced.FracCert.DefsLemmas`.

## What stays open

Nothing: the approximation is proved as stated. It gives a test field for each `ε`, not a
rate.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert

namespace CutoffSecondApproxInternal

theorem fullSecondSq_le_norm (B : Space →L[ℝ] Space →L[ℝ] Space) :
    CellCert.fullSecondSq B ≤ 9 * ‖B‖ ^ 2 := by
  unfold CellCert.fullSecondSq
  have h : ∀ a b : Fin 3, ‖B (unitVector a) (unitVector b)‖ ^ 2 ≤ ‖B‖ ^ 2 := fun a b => by
    have h1 := (B (unitVector a)).le_opNorm (unitVector b)
    have h2 := B.le_opNorm (unitVector a)
    rw [norm_unitVector, mul_one] at h1 h2
    exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
  calc ∑ a : Fin 3, ∑ b : Fin 3, ‖B (unitVector a) (unitVector b)‖ ^ 2 ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, ‖B‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b
    _ = 9 * ‖B‖ ^ 2 := by norm_num; ring

theorem norm_sq_le_fullSecondSq (B : Space →L[ℝ] Space →L[ℝ] Space) : ‖B‖ ^ 2 ≤ CellCert.fullSecondSq B := by
  have h0 : 0 ≤ CellCert.fullSecondSq B :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key : ∀ x, entrySq (B x) ≤ CellCert.fullSecondSq B * ‖x‖ ^ 2 := by
    intro x
    unfold entrySq CellCert.fullSecondSq
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    have := SteadyCert.op_entry (B.flip (unitVector b)) x
    simpa [entrySq, ContinuousLinearMap.flip_apply] using this
  have : ‖B‖ ≤ Real.sqrt (CellCert.fullSecondSq B) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => by
      rw [← Real.sqrt_sq (norm_nonneg (B x)), ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul h0]
      exact Real.sqrt_le_sqrt ((SteadyCert.norm_sq_le_entrySq (B x)).trans (key x))
  calc ‖B‖ ^ 2 ≤ Real.sqrt (CellCert.fullSecondSq B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = CellCert.fullSecondSq B := Real.sq_sqrt h0

theorem iter_cutoff_le (i : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ r, 0 < r → ∀ x,
    ‖iteratedFDeriv ℝ i (radialCutoff r) x‖ ≤ c * r⁻¹ ^ i := by
  obtain ⟨C, hC⟩ := ((contDiff_radialCutoff one_pos).continuous_iteratedFDeriv (m := i) (by first | exact_mod_cast le_top)).bounded_above_of_compact_support
    ((hasCompactSupport_radialCutoff one_pos).iteratedFDeriv (𝕜 := ℝ) i)
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun r hr x => ?_⟩
  have hn : ‖r⁻¹ • ContinuousLinearMap.id ℝ Space‖ ≤ r⁻¹ := by
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
    exact mul_le_of_le_one_right (inv_pos.2 hr).le ContinuousLinearMap.norm_id_le
  rw [Breakdown.radialCutoff_scale hr, ContinuousLinearMap.iteratedFDeriv_comp_right _ (contDiff_radialCutoff one_pos) x (by first | exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (hC _) (pow_le_pow_left₀ (norm_nonneg _) hn i) (by positivity) ((norm_nonneg _).trans (hC 0))

theorem iter_cutoff_far {r : ℝ} (hr : 0 < r) {x : Space} (hx : 2 * r < ‖x‖) (i : ℕ) :
    iteratedFDeriv ℝ i (radialCutoff r) x = 0 := by
  have h : radialCutoff r =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
    exact radialCutoff_eq_zero hr hz.le
  rw [(h.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]
  simp

theorem cut_term {c : ℝ} (hc : 0 ≤ c) {R : ℝ} (hR : 1 ≤ R) {i : ℕ} (hi : 1 ≤ i)
    (hC : ∀ x, ‖iteratedFDeriv ℝ i (radialCutoff R) x‖ ≤ c * R⁻¹ ^ i) {y : Space} (hy : y ≠ 0)
    (a : ℝ) (ha : 0 ≤ a) : ‖iteratedFDeriv ℝ i (radialCutoff R) y‖ * a ≤ 2 * c * (a / ‖y‖) := by
  have hR0 : 0 < R := by linarith
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  by_cases hfar : 2 * R < ‖y‖
  · rw [iter_cutoff_far hR0 hfar i, norm_zero, zero_mul]
    positivity
  · push Not at hfar
    have h1 : R⁻¹ ^ i ≤ R⁻¹ := pow_le_of_le_one (inv_nonneg.2 hR0.le) (inv_le_one_of_one_le₀ hR) (by omega)
    have h2 : R⁻¹ ≤ 2 / ‖y‖ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hR0 hy0]
      linarith
    calc ‖iteratedFDeriv ℝ i (radialCutoff R) y‖ * a ≤ (c * (2 / ‖y‖)) * a := by
          gcongr
          exact (hC y).trans (mul_le_mul_of_nonneg_left (h1.trans h2) hc)
      _ = 2 * c * (a / ‖y‖) := by ring


theorem fullSecondSq_cont : Continuous CellCert.fullSecondSq := by
  unfold CellCert.fullSecondSq
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (((continuous_id.clm_apply continuous_const).clm_apply continuous_const).norm.pow 2)

theorem iter_two (f : Space → Space) (y : Space) :
    ‖iteratedFDeriv ℝ 2 f y‖ = ‖fderiv ℝ (fderiv ℝ f) y‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

theorem first_bound {w : Space → Space} (hw : ContDiff ℝ ∞ w) {c1 : ℝ} (hc1 : 0 ≤ c1)
    (hC1 : ∀ r, 0 < r → ∀ x, ‖iteratedFDeriv ℝ 1 (radialCutoff r) x‖ ≤ c1 * r⁻¹ ^ 1)
    {R : ℝ} (hR : 1 ≤ R) {y : Space} (hy : y ≠ 0) :
    ‖fderiv ℝ (fun z => radialCutoff R z • w z) y‖ ≤ ‖fderiv ℝ w y‖ + 2 * c1 * (‖w y‖ / ‖y‖) := by
  have hR0 : 0 < R := by linarith
  have hL := norm_iteratedFDeriv_smul_le (contDiff_radialCutoff hR0) hw y (n := 1) (by first | exact_mod_cast le_top)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right, Nat.choose_self,
    Nat.cast_one, one_mul, Nat.sub_zero, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one] at hL
  rw [show (1 : ℕ) - 1 = 0 from rfl, norm_iteratedFDeriv_zero] at hL
  have h0 : ‖radialCutoff R y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg _ _)]
    exact radialCutoff_le_one _ _
  have ht := cut_term hc1 hR le_rfl (hC1 R hR0) hy ‖w y‖ (norm_nonneg _)
  rw [norm_iteratedFDeriv_one] at ht
  exact hL.trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _) h0) ht)

theorem second_bound {w : Space → Space} (hw : ContDiff ℝ ∞ w) {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hC1 : ∀ r, 0 < r → ∀ x, ‖iteratedFDeriv ℝ 1 (radialCutoff r) x‖ ≤ c1 * r⁻¹ ^ 1)
    (hC2 : ∀ r, 0 < r → ∀ x, ‖iteratedFDeriv ℝ 2 (radialCutoff r) x‖ ≤ c2 * r⁻¹ ^ 2)
    {R : ℝ} (hR : 1 ≤ R) {y : Space} (hy : y ≠ 0) :
    ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff R z • w z)) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ w) y‖ + 2 * c1 * ‖fderiv ℝ w y‖ + 2 * c2 * (‖w y‖ / ‖y‖) := by
  have hR0 : 0 < R := by linarith
  have hw2 : ContDiff ℝ 2 w := hw.of_le (WithTop.coe_le_coe.mpr le_top)
  have hc2' : ContDiff ℝ 2 (radialCutoff R) := (contDiff_radialCutoff hR0).of_le (WithTop.coe_le_coe.mpr le_top)
  have hL := norm_iteratedFDeriv_smul_le hc2' hw2 y (n := 2) (by first | simp)
  norm_num [Finset.sum_range_succ, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one] at hL
  rw [show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl, norm_iteratedFDeriv_one,
    norm_iteratedFDeriv_zero, ← Real.norm_eq_abs] at hL
  rw [iter_two, iter_two] at hL
  have h0 : ‖radialCutoff R y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg _ _)]
    exact radialCutoff_le_one _ _
  have h1 : ‖fderiv ℝ (radialCutoff R) y‖ ≤ c1 := by
    have := hC1 R hR0 y
    rw [norm_iteratedFDeriv_one, pow_one] at this
    exact this.trans (mul_le_of_le_one_right hc1 (inv_le_one_of_one_le₀ hR))
  have ht := cut_term hc2 hR (by norm_num) (hC2 R hR0) hy ‖w y‖ (norm_nonneg _)
  have hm : 2 * ‖fderiv ℝ (radialCutoff R) y‖ * ‖fderiv ℝ w y‖ ≤ 2 * c1 * ‖fderiv ℝ w y‖ := by
    gcongr
  have hz : ‖radialCutoff R y‖ * ‖fderiv ℝ (fderiv ℝ w) y‖ ≤ ‖fderiv ℝ (fderiv ℝ w) y‖ :=
    mul_le_of_le_one_left (norm_nonneg _) h0
  linarith

end CutoffSecondApproxInternal


def CutoffSecondApproxStatement : Prop :=
  ∀ w : Space → Space, ContDiff ℝ ∞ w → MemLp w 6 volume → Integrable (fun y => entrySq (fderiv ℝ w y)) →
    Integrable (fun y => CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ w) y)) → ∀ ε : ℝ, 0 < ε →
    ∃ u : Space → Space, IsTestVectorField u ∧
      Integrable (fun y => entrySq (fderiv ℝ u y - fderiv ℝ w y)) ∧
      ∫ y, entrySq (fderiv ℝ u y - fderiv ℝ w y) ≤ ε ∧
      Integrable (fun y => CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ w) y)) ∧
      ∫ y, CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ w) y) ≤ ε

open CutoffSecondApproxInternal in
theorem cutoffSecondApprox : CutoffSecondApproxStatement := by
  intro w hw h6 hE hS ε hε
  obtain ⟨c1, hc1, hC1⟩ := iter_cutoff_le 1
  obtain ⟨c2, hc2, hC2⟩ := iter_cutoff_le 2
  have hq : Integrable (fun y => ‖w y‖ ^ 2 / ‖y‖ ^ 2) :=
    (inverseSquareBound w (fun y => fderiv ℝ w y) hw.continuous.aestronglyMeasurable h6 hE
      (SteadyCert.weak_of_C1 (hw.of_le (by simp)))).1
  have hR0 : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  have hR1 : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) + 1 := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  set u : ℕ → Space → Space := fun k z => radialCutoff ((k : ℝ) + 1) z • w z with hu_def
  have hu : ∀ k, ContDiff ℝ ∞ (u k) := fun k => (contDiff_radialCutoff (hR0 k)).smul hw
  have hut : ∀ k, IsTestVectorField (u k) := fun k =>
    ⟨hu k, (hasCompactSupport_radialCutoff (hR0 k)).smul_right⟩
  have hev : ∀ y, ∀ᶠ k in atTop, fderiv ℝ (u k) y = fderiv ℝ w y ∧
      fderiv ℝ (fderiv ℝ (u k)) y = fderiv ℝ (fderiv ℝ w) y := by
    intro y
    filter_upwards [eventually_ge_atTop ⌈‖y‖⌉₊] with k hk
    have hy : ‖y‖ < (k : ℝ) + 1 := by
      have h1 := Nat.le_ceil ‖y‖
      have h2 : (⌈‖y‖⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have he : u k =ᶠ[𝓝 y] w := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
      simp only [hu_def, radialCutoff_eq_one (hR0 k) hz.le, one_smul]
    exact ⟨he.fderiv_eq, he.fderiv.fderiv_eq⟩
  have hne : ∀ᵐ y ∂(volume : Measure Space), y ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  have b1 : ∀ k y, y ≠ 0 → entrySq (fderiv ℝ (u k) y - fderiv ℝ w y) ≤
      24 * entrySq (fderiv ℝ w y) + 24 * c1 ^ 2 * (‖w y‖ ^ 2 / ‖y‖ ^ 2) := by
    intro k y hy
    have hb : ‖fderiv ℝ (u k) y‖ ≤ ‖fderiv ℝ w y‖ + 2 * c1 * (‖w y‖ / ‖y‖) :=
      first_bound hw hc1 hC1 (hR1 k) hy
    have hn := norm_sub_le (fderiv ℝ (u k) y) (fderiv ℝ w y)
    have hDw := SteadyCert.norm_sq_le_entrySq (fderiv ℝ w y)
    have e1 := SteadyCert.entrySq_le (fderiv ℝ (u k) y - fderiv ℝ w y)
    have ht0 : 0 ≤ ‖w y‖ / ‖y‖ := by positivity
    have hd : ‖fderiv ℝ (u k) y - fderiv ℝ w y‖ ≤ 2 * ‖fderiv ℝ w y‖ + 2 * c1 * (‖w y‖ / ‖y‖) := by linarith
    rw [← div_pow]
    calc entrySq (fderiv ℝ (u k) y - fderiv ℝ w y) ≤ 3 * ‖fderiv ℝ (u k) y - fderiv ℝ w y‖ ^ 2 := e1
      _ ≤ 3 * (2 * ‖fderiv ℝ w y‖ + 2 * c1 * (‖w y‖ / ‖y‖)) ^ 2 := by gcongr
      _ ≤ 24 * ‖fderiv ℝ w y‖ ^ 2 + 24 * c1 ^ 2 * (‖w y‖ / ‖y‖) ^ 2 := by
          nlinarith [sq_nonneg (‖fderiv ℝ w y‖ - c1 * (‖w y‖ / ‖y‖))]
      _ ≤ 24 * entrySq (fderiv ℝ w y) + 24 * c1 ^ 2 * (‖w y‖ / ‖y‖) ^ 2 := by gcongr
  have b2 : ∀ k y, y ≠ 0 → CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ (u k)) y - fderiv ℝ (fderiv ℝ w) y) ≤
      108 * CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ w) y) + 108 * c1 ^ 2 * entrySq (fderiv ℝ w y) +
        108 * c2 ^ 2 * (‖w y‖ ^ 2 / ‖y‖ ^ 2) := by
    intro k y hy
    have hb : ‖fderiv ℝ (fderiv ℝ (u k)) y‖ ≤
        ‖fderiv ℝ (fderiv ℝ w) y‖ + 2 * c1 * ‖fderiv ℝ w y‖ + 2 * c2 * (‖w y‖ / ‖y‖) :=
      second_bound hw hc1 hc2 hC1 hC2 (hR1 k) hy
    have hn := norm_sub_le (fderiv ℝ (fderiv ℝ (u k)) y) (fderiv ℝ (fderiv ℝ w) y)
    have hDw := SteadyCert.norm_sq_le_entrySq (fderiv ℝ w y)
    have hD2w := norm_sq_le_fullSecondSq (fderiv ℝ (fderiv ℝ w) y)
    have e1 := fullSecondSq_le_norm (fderiv ℝ (fderiv ℝ (u k)) y - fderiv ℝ (fderiv ℝ w) y)
    have ht0 : 0 ≤ ‖w y‖ / ‖y‖ := by positivity
    have hd : ‖fderiv ℝ (fderiv ℝ (u k)) y - fderiv ℝ (fderiv ℝ w) y‖ ≤
        2 * ‖fderiv ℝ (fderiv ℝ w) y‖ + 2 * c1 * ‖fderiv ℝ w y‖ + 2 * c2 * (‖w y‖ / ‖y‖) := by
      nlinarith [norm_nonneg (fderiv ℝ w y)]
    rw [← div_pow]
    calc CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ (u k)) y - fderiv ℝ (fderiv ℝ w) y)
        ≤ 9 * ‖fderiv ℝ (fderiv ℝ (u k)) y - fderiv ℝ (fderiv ℝ w) y‖ ^ 2 := e1
      _ ≤ 9 * (2 * ‖fderiv ℝ (fderiv ℝ w) y‖ + 2 * c1 * ‖fderiv ℝ w y‖ + 2 * c2 * (‖w y‖ / ‖y‖)) ^ 2 := by
          gcongr
      _ ≤ 108 * ‖fderiv ℝ (fderiv ℝ w) y‖ ^ 2 + 108 * c1 ^ 2 * ‖fderiv ℝ w y‖ ^ 2 +
            108 * c2 ^ 2 * (‖w y‖ / ‖y‖) ^ 2 := by
          nlinarith [sq_nonneg (‖fderiv ℝ (fderiv ℝ w) y‖ - c1 * ‖fderiv ℝ w y‖),
            sq_nonneg (‖fderiv ℝ (fderiv ℝ w) y‖ - c2 * (‖w y‖ / ‖y‖)),
            sq_nonneg (c1 * ‖fderiv ℝ w y‖ - c2 * (‖w y‖ / ‖y‖))]
      _ ≤ _ := by gcongr
  have F1i : Integrable (fun y => 24 * entrySq (fderiv ℝ w y) + 24 * c1 ^ 2 * (‖w y‖ ^ 2 / ‖y‖ ^ 2)) :=
    (hE.const_mul 24).add (hq.const_mul _)
  have F2i : Integrable (fun y => 108 * CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ w) y) +
      108 * c1 ^ 2 * entrySq (fderiv ℝ w y) + 108 * c2 ^ 2 * (‖w y‖ ^ 2 / ‖y‖ ^ 2)) :=
    ((hS.const_mul 108).add (hE.const_mul _)).add (hq.const_mul _)
  have hwd1 : Continuous (fun y => fderiv ℝ w y) := hw.continuous_fderiv (by simp)
  have hwd2 : Continuous (fun y => fderiv ℝ (fderiv ℝ w) y) :=
    (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hw).2).2.continuous
  have m1 : ∀ k, AEStronglyMeasurable (fun y => entrySq (fderiv ℝ (u k) y - fderiv ℝ w y)) volume := fun k =>
    (SteadyCert.entrySq_cont'.comp (((hu k).continuous_fderiv (by simp)).sub hwd1)).aestronglyMeasurable
  have m2 : ∀ k, AEStronglyMeasurable
      (fun y => CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ (u k)) y - fderiv ℝ (fderiv ℝ w) y)) volume := fun k =>
    (fullSecondSq_cont.comp
      ((contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 (hu k)).2).2.continuous.sub hwd2)).aestronglyMeasurable
  have nn1 : ∀ k y, 0 ≤ entrySq (fderiv ℝ (u k) y - fderiv ℝ w y) := fun k y =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have nn2 : ∀ k y, 0 ≤ CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ (u k)) y - fderiv ℝ (fderiv ℝ w) y) :=
    fun k y => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have d1 : ∀ k, ∀ᵐ y ∂volume, ‖entrySq (fderiv ℝ (u k) y - fderiv ℝ w y)‖ ≤
      24 * entrySq (fderiv ℝ w y) + 24 * c1 ^ 2 * (‖w y‖ ^ 2 / ‖y‖ ^ 2) := fun k =>
    hne.mono fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (nn1 k y)]
      exact b1 k y hy
  have d2 : ∀ k, ∀ᵐ y ∂volume, ‖CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ (u k)) y - fderiv ℝ (fderiv ℝ w) y)‖ ≤
      108 * CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ w) y) + 108 * c1 ^ 2 * entrySq (fderiv ℝ w y) +
        108 * c2 ^ 2 * (‖w y‖ ^ 2 / ‖y‖ ^ 2) := fun k =>
    hne.mono fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (nn2 k y)]
      exact b2 k y hy
  have T1 : Tendsto (fun k => ∫ y, entrySq (fderiv ℝ (u k) y - fderiv ℝ w y)) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) _ m1 F1i d1 (ae_of_all _ fun y =>
      tendsto_const_nhds.congr' ((hev y).mono fun k hk => by
        show (0 : ℝ) = entrySq (fderiv ℝ (u k) y - fderiv ℝ w y)
        rw [hk.1, sub_self]
        simp [entrySq]))
    simpa using h
  have T2 : Tendsto (fun k => ∫ y, CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ (u k)) y -
      fderiv ℝ (fderiv ℝ w) y)) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) _ m2 F2i d2 (ae_of_all _ fun y =>
      tendsto_const_nhds.congr' ((hev y).mono fun k hk => by
        show (0 : ℝ) = CellCert.fullSecondSq (fderiv ℝ (fderiv ℝ (u k)) y - fderiv ℝ (fderiv ℝ w) y)
        rw [hk.2, sub_self]
        simp [CellCert.fullSecondSq]))
    simpa using h
  obtain ⟨k, hk1, hk2⟩ := ((T1.eventually (gt_mem_nhds hε)).and (T2.eventually (gt_mem_nhds hε))).exists
  exact ⟨u k, hut k, F1i.mono' (m1 k) (d1 k), hk1.le, F2i.mono' (m2 k) (d2 k), hk2.le⟩

end Reduction

end CellCert

end Breakdown
