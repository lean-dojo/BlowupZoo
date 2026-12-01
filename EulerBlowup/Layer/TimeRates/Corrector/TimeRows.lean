/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.ParamLinearOp
import BoussinesqBlowup.Layer.Stage.StageProposition.Force
import BoussinesqBlowup.Layer.TimeRates.Force.Corrector
import EulerBlowup.Layer.TimeRates.Fields.Velocity
import EulerBlowup.Layer.TimeRates.MovingNode
import EulerBlowup.Layer.TimeRates.RowsO7O9O10

public import EulerBlowup.Layer.TimeRates.Corrector.Smoothness

/-!
# Time rows of products, advections and node-frame fields

We collect the rules for time rows used by the corrector residual: sums, products and partial
derivatives (`time_rates_force_corr_ring_s_pot_8_aux_rows_mul`), advections `u · ∇G`, and the
passage from rows on a set to global rows through smooth cutoffs. We decompose the vorticity
corrector residual (`time_rates_force_corr_ring_s_pot_8_aux_decomp_om`) and give the time rows
of the fields read in the frame of the moving node: the inverse radius, the radial node velocity,
the cutoff total velocity and the cutoff bump velocity
(`time_rates_force_corr_ring_s_rd_1_aux_Krows`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {g : RingGeom}

/-- A smooth compactly supported cutoff equal to 1 on the closed disc of radius `r₀ / 2`, supported
in the half-plane `x 1 > -3 r₀ / 4`, which contains the disc of radius `2 R₀`. -/
theorem time_rates_force_corr_ring_s_pot_8_aux_cutoff (g : RingGeom) :
    ∃ ψ : R2 → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
    (∀ x ∈ Metric.closedBall (0 : R2) (g.r₀ / 2), ψ x = 1) ∧
    tsupport ψ ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) ∧
    Metric.closedBall (0 : R2) (2 * g.R₀) ⊆ Metric.closedBall (0 : R2) (g.r₀ / 2) := by
  have hr := g.r₀_pos
  let χ : ContDiffBump (0 : R2) := ⟨g.r₀ / 2, 5 * g.r₀ / 8, by positivity, by linarith⟩
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, fun x hx ↦ χ.one_of_mem_closedBall hx, ?_, ?_⟩
  · rw [χ.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have h1 : |x 1| ≤ ‖x‖ := by
      have := PiLp.norm_apply_le x 1
      rwa [Real.norm_eq_abs] at this
    change -(3 * g.r₀ / 4) < x 1
    have h2 : |x 1| ≤ 5 * g.r₀ / 8 := h1.trans hx
    linarith [neg_abs_le (x 1)]
  · exact Metric.closedBall_subset_closedBall (by linarith [g.R₀_le])

/-- A smooth compactly supported cutoff equal to 1 on the disc of radius `R₀ / 2` and supported in
the half-plane `x 1 > -r₀ / 2`. -/
theorem time_rates_force_corr_ring_s_pot_8_aux_cutoffU (g : RingGeom) :
    ∃ ψ : R2 → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
    (∀ x ∈ Metric.closedBall (0 : R2) (g.R₀ / 2), ψ x = 1) ∧
    tsupport ψ ⊆ Ring3D.halfPlane (g.r₀ / 2) := by
  have hR := g.R₀_pos
  let χ : ContDiffBump (0 : R2) := ⟨g.R₀ / 2, g.R₀, by positivity, by linarith⟩
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, fun x hx ↦ χ.one_of_mem_closedBall hx, ?_⟩
  rw [χ.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have h1 : |x 1| ≤ ‖x‖ := by
    have := PiLp.norm_apply_le x 1
    rwa [Real.norm_eq_abs] at this
  change -(g.r₀ / 2) < x 1
  linarith [neg_abs_le (x 1), g.R₀_le]

/-- A cutoff times a field smooth on `S` with `C^k` norm at most `b` on `S` is globally smooth,
compactly supported, with `C^k` norm at most `2 ^ k Cψ b`. -/
private theorem time_rates_force_corr_ring_s_pot_8_aux_globalize {S : Set R2}
    (hS : IsOpen S) {ψ : R2 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψS : tsupport ψ ⊆ S) (k : ℕ) {Cψ : ℝ} (hCψ0 : 0 ≤ Cψ)
    (hCψ : Analysis.cnorm k ψ ≤ ENNReal.ofReal Cψ) {v : R2 → ℝ} (hv : ContDiffOn ℝ ∞ v S)
    {b : ℝ} (hb : 0 ≤ b)
    (hvb : Analysis.cnormOn S k v ≤ ENNReal.ofReal b) :
    ContDiff ℝ ∞ (fun x ↦ ψ x * v x) ∧ HasCompactSupport (fun x ↦ ψ x * v x) ∧
      Analysis.cnorm k (fun x ↦ ψ x * v x) ≤ ENNReal.ofReal (2 ^ k * Cψ * b) := by
  have hsm : ContDiff ℝ ∞ (fun x ↦ ψ x * v x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ S
    · exact ((hψ.contDiffOn.mul hv) x hx).contDiffAt (hS.mem_nhds hx)
    · have hx' : x ∉ tsupport ψ := fun h ↦ hx (hψS h)
      have h0 : (fun y ↦ ψ y * v y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        have hn : (tsupport ψ)ᶜ ∈ 𝓝 x := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hx'
        exact Filter.eventuallyEq_of_mem hn fun y hy ↦ by
          simp only [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0
  have hsupp : tsupport (fun x ↦ ψ x * v x) ⊆ S :=
    (tsupport_mul_subset_left (f := ψ) (g := v)).trans hψS
  refine ⟨hsm, hψc.mul_right, ?_⟩
  rw [← Analysis.cnormOn_eq_cnorm_of_tsupport_subset hsupp]
  have hψb : Analysis.cnormOn S k ψ ≤ ENNReal.ofReal Cψ :=
    ((Analysis.cnormOn_mono_set (subset_univ S) k ψ).trans (Analysis.cnormOn_univ k ψ).le).trans hCψ
  exact BoussinesqBlowup.Evolution.cnormOn_mul_le hS hψ.contDiffOn hv hCψ0 hb hψb hvb

/-- Inserting a cutoff equal to 1 on the support of `F` does not change the advection of `F` or the
products `u_i F`. -/
theorem time_rates_force_corr_ring_s_pot_8_aux_localize {ψ : R2 → ℝ} {ρ : ℝ}
    (hψ1 : ∀ x ∈ Metric.closedBall (0 : R2) ρ, ψ x = 1)
    (u : R2 → R2) {F : R2 → ℝ} (hF : tsupport F ⊆ Metric.closedBall (0 : R2) ρ) :
    advect u F = advect (fun x ↦ ψ x • u x) F ∧
      ∀ i : Fin 2, (fun x ↦ (u x) i * F x) = fun x ↦ (ψ x * (u x) i) * F x := by
  have hpd : ∀ i x, x ∉ Metric.closedBall (0 : R2) ρ → pd i F x = 0 := by
    intro i x hx
    have hx' : x ∉ tsupport F := fun h ↦ hx (hF h)
    have h := tsupport_fderiv_subset ℝ (f := F)
    have hx2 : x ∉ tsupport (fderiv ℝ F) := fun h' ↦ hx' (h h')
    simp only [pd, image_eq_zero_of_notMem_tsupport hx2, zero_apply]
  constructor
  · funext x
    unfold advect
    by_cases hx : x ∈ Metric.closedBall (0 : R2) ρ
    · simp only [PiLp.smul_apply, smul_eq_mul, hψ1 x hx, one_mul]
    · simp only [hpd 0 x hx, hpd 1 x hx, mul_zero]
  · intro i
    funext x
    by_cases hx : x ∈ Metric.closedBall (0 : R2) ρ
    · rw [hψ1 x hx, one_mul]
    · have hx' : x ∉ tsupport F := fun h ↦ hx (hF h)
      simp only [image_eq_zero_of_notMem_tsupport hx', mul_zero]

/-- Time rows of a product: from rows `Bf Λ ^ i` and `Bh Λ ^ i` the product has rows
`2 ^ n 2 ^ m Bf Bh Λ ^ i`. -/
private theorem time_rates_force_corr_ring_s_pot_8_aux_rows_mul {a b : ℝ} (hab : a < b)
    (f h : ℝ → R2 → ℝ)
    (hf : Layer.EnvSmooth (Icc a b) f)
    (hh : Layer.EnvSmooth (Icc a b) h) (m n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) {Bf Bh Λ : ℝ}
    (hBf : 0 ≤ Bf) (hBh : 0 ≤ Bh)
    (hΛ : 1 ≤ Λ)
    (hfr : ∀ i ≤ n, Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t) ≤
      ENNReal.ofReal (Bf * Λ ^ i))
    (hhr : ∀ i ≤ n, Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ h s x) (Icc a b) t) ≤
      ENNReal.ofReal (Bh * Λ ^ i)) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦ f s x * h s x) ∧
    ∀ i ≤ n, Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ f s x * h s x) (Icc a b) t) ≤
      ENNReal.ofReal (2 ^ n * 2 ^ m * Bf * Bh * Λ ^ i) := by
  have hUq := uniqueDiffOn_Icc hab
  have hle : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun k ↦ by exact_mod_cast le_top
  refine ⟨hf.mul hh, fun i hi ↦ ?_⟩
  have hLeib : (fun x ↦ iteratedDerivWithin i (fun s ↦ f s x * h s x) (Icc a b) t) =
      fun x ↦ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) *
        iteratedDerivWithin k (fun s ↦ f s x) (Icc a b) t * iteratedDerivWithin (i - k)
          (fun s ↦ h s x) (Icc a b) t := by
    funext x
    rw [show (fun s ↦ f s x * h s x) = (fun s ↦ f s x) * (fun s ↦ h s x) from rfl,
      iteratedDerivWithin_mul ht hUq
        (((Layer.timeRows_mul_fun_aux_tslice hab f hf x) t ht).of_le (hle i))
        (((Layer.timeRows_mul_fun_aux_tslice hab h hh x) t ht).of_le (hle i))]
  rw [hLeib]
  have hxf : ∀ k, ContDiff ℝ m (fun x ↦
      iteratedDerivWithin k (fun s ↦ f s x) (Icc a b) t) := fun k ↦
    (Layer.timeRows_mul_fun_aux_xsmooth hab f hf k t ht).of_le (hle m)
  have hxh : ∀ k, ContDiff ℝ m (fun x ↦
      iteratedDerivWithin k (fun s ↦ h s x) (Icc a b) t) := fun k ↦
    (Layer.timeRows_mul_fun_aux_xsmooth hab h hh k t ht).of_le (hle m)
  have hterm : ∀ k < i + 1, ContDiff ℝ m (fun x ↦ (i.choose k : ℝ) *
      iteratedDerivWithin k (fun s ↦ f s x) (Icc a b) t * iteratedDerivWithin (i - k)
        (fun s ↦ h s x) (Icc a b) t) :=
    fun k _ ↦ (contDiff_const.mul (hxf k)).mul (hxh (i - k))
  refine (Analysis.cnorm_finset_sum_le m _ (i + 1) hterm).trans ?_
  have hk : ∀ k ∈ Finset.range (i + 1), Analysis.cnorm m (fun x ↦ (i.choose k : ℝ) *
      iteratedDerivWithin k (fun s ↦ f s x) (Icc a b) t * iteratedDerivWithin (i - k)
        (fun s ↦ h s x) (Icc a b) t) ≤
      ENNReal.ofReal ((i.choose k : ℝ) * (2 ^ m * (Bf * Λ ^ k) * (Bh * Λ ^ (i - k)))) := by
    intro k hk
    have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 := Analysis.cnorm_mul_le (hxf k) (hxh (i - k))
    have h2 : Analysis.cnorm m (fun x ↦ iteratedDerivWithin k (fun s ↦ f s x) (Icc a b) t *
        iteratedDerivWithin (i - k) (fun s ↦ h s x) (Icc a b) t) ≤
          ENNReal.ofReal (2 ^ m * (Bf * Λ ^ k) * (Bh * Λ ^ (i - k))) := by
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        show (2 : ℝ≥0∞) ^ m = ENNReal.ofReal
          (2 ^ m) by rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]]
      exact mul_le_mul' (mul_le_mul' le_rfl (hfr k (hki.trans hi))) (hhr (i - k) (by omega))
    have e : (fun x ↦ (i.choose k : ℝ) * iteratedDerivWithin k (fun s ↦ f s x) (Icc a b) t *
        iteratedDerivWithin (i - k) (fun s ↦ h s x) (Icc a b) t) = fun x ↦ (i.choose k : ℝ) *
        (iteratedDerivWithin k (fun s ↦ f s x) (Icc a b) t * iteratedDerivWithin (i - k)
          (fun s ↦ h s x) (Icc a b) t) := by
      grind
    rw [e]
    refine (Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_)
    rw [Analysis.iterPartial_const_mul, abs_mul, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hfin : Analysis.cnorm m (fun x ↦ iteratedDerivWithin k (fun s ↦ f s x) (Icc a b) t *
        iteratedDerivWithin (i - k) (fun s ↦ h s x) (Icc a b) t) ≠
          ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
    have h3 := Analysis.abs_iterPartial_le_cn hfin w hw x
    refine h3.trans ?_
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  refine (Finset.sum_le_sum hk).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : ∀ k ∈ Finset.range (i + 1), Λ ^ k * Λ ^ (i - k) = Λ ^ i := fun k hk ↦ by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  calc ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (2 ^ m * (Bf * Λ ^ k) * (Bh * Λ ^ (i - k)))
      = ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (2 ^ m * Bf * Bh * Λ ^ i) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← hpow k hk]; ring
    _ = (2 : ℝ) ^ i * (2 ^ m * Bf * Bh * Λ ^ i) := by
        rw [← Finset.sum_mul]
        congr 1
        have := (Nat.sum_range_choose i)
        exact_mod_cast this
    _ ≤ 2 ^ n * (2 ^ m * Bf * Bh * Λ ^ i) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
    _ = 2 ^ n * 2 ^ m * Bf * Bh * Λ ^ i := by ring

/-- Iterated partial derivatives of a constant vanish except for the empty word. -/
private theorem time_rates_force_corr_ring_s_pot_8_aux_iterPartial_const (r : ℝ) :
    ∀ (w : List (Fin 2)),
    iteratedPartialDeriv w (fun _ : R2 ↦ r) = if w = [] then (fun _ ↦ r) else fun _ ↦ 0
  | [] => by simp [iteratedPartialDeriv_word]
  | i :: w => by
    have ih := time_rates_force_corr_ring_s_pot_8_aux_iterPartial_const r w
    change PDE.partialDeriv i (iteratedPartialDeriv w fun _ ↦ r) = _
    rw [ih]
    simp only [reduceCtorEq, ite_false]
    split <;> (funext x; simp [PDE.partialDeriv])

/-- A constant has `C^m` norm at most its absolute value. -/
theorem time_rates_force_corr_ring_s_pot_8_aux_cnorm_const (m : ℕ) (r : ℝ) :
    Analysis.cnorm m (fun _ : R2 ↦ r) ≤ ENNReal.ofReal |r| := by
  refine Analysis.cnorm_le_of_forall_le fun w _ x ↦ ?_
  rw [time_rates_force_corr_ring_s_pot_8_aux_iterPartial_const r w]
  split <;> simp

/-- The product `c h` of a function of time and a field has rows `2 ^ n 2 ^ m Tc Bh Λ ^ i`. -/
theorem time_rates_force_corr_ring_s_pot_8_aux_rows_cmul {a b : ℝ} (hab : a < b) (c : ℝ → ℝ)
    (hc : ContDiffOn ℝ ∞ c (Icc a b))
    (h : ℝ → R2 → ℝ) (hh : Layer.EnvSmooth (Icc a b) h) (m n : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b) {Tc Bh Λ : ℝ}
    (hTc : 0 ≤ Tc) (hBh : 0 ≤ Bh) (hΛ : 1 ≤ Λ)
    (hcr : ∀ i ≤ n, |iteratedDerivWithin i c (Icc a b) t| ≤ Tc * Λ ^ i)
    (hhr : ∀ i ≤ n, Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ h s x) (Icc a b) t) ≤
      ENNReal.ofReal (Bh * Λ ^ i)) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦ c s * h s x) ∧
    ∀ i ≤ n, Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ c s * h s x) (Icc a b) t) ≤
      ENNReal.ofReal (2 ^ n * 2 ^ m * Tc * Bh * Λ ^ i) := by
  have hcE : Layer.EnvSmooth (Icc a b) (fun s (_ : R2) ↦ c s) := by
    unfold Layer.EnvSmooth
    exact hc.comp contDiffOn_fst fun z hz ↦ (mem_prod.mp hz).1
  have hcr' : ∀ i ≤ n, Analysis.cnorm m (fun _ : R2 ↦
      iteratedDerivWithin i (fun s ↦ c s) (Icc a b) t) ≤
      ENNReal.ofReal (Tc * Λ ^ i) := fun i hi ↦
    (time_rates_force_corr_ring_s_pot_8_aux_cnorm_const m _).trans
      (ENNReal.ofReal_le_ofReal (hcr i hi))
  exact time_rates_force_corr_ring_s_pot_8_aux_rows_mul hab (fun s _ ↦ c s) h hcE hh m n ht hTc
      hBh hΛ hcr' hhr

/-- Time rows on `S` of a field become global time rows after multiplying by a cutoff supported in
`S`. -/
private theorem time_rates_force_corr_ring_s_pot_8_aux_globalize_rows {a b : ℝ}
    (hab : a < b) {S : Set R2}
    (hS : IsOpen S) {ψ : R2 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψS : tsupport ψ ⊆ S) (m : ℕ) {Cψ : ℝ}
    (hCψ0 : 0 ≤ Cψ)
    (hCψ : Analysis.cnorm m ψ ≤ ENNReal.ofReal Cψ) (f : ℝ → R2 → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ S)) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦ ψ x * f s x) ∧
    ∀ (j : ℕ) (t : ℝ), t ∈ Icc a b → ∀ bnd : ℝ, 0 ≤ bnd →
      Analysis.cnormOn S m (fun x ↦ iteratedDerivWithin j (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal bnd →
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin j (fun s ↦ ψ x * f s x) (Icc a b) t) ≤
        ENNReal.ofReal (2 ^ m * Cψ * bnd) := by
  have hE : Layer.EnvSmooth (Icc a b) (fun s x ↦ ψ x * f s x) := by
    intro z hz
    obtain ⟨hz1, -⟩ := mem_prod.mp hz
    by_cases hx : z.2 ∈ S
    · have hn : Icc a b ×ˢ S ∈ 𝓝[Icc a b ×ˢ univ] z := by
        have h1 : Icc a b ×ˢ S = (Icc a b ×ˢ univ) ∩ (univ ×ˢ S) := by ext w; simp [mem_prod]
        rw [h1]
        exact inter_mem_nhdsWithin _ ((isOpen_univ.prod hS).mem_nhds ⟨mem_univ _, hx⟩)
      have h2 : ContDiffWithinAt ℝ ∞ (fun z : ℝ × R2 ↦ ψ z.2 * f z.1 z.2) (Icc a b ×ˢ S) z :=
        ((hψ.comp contDiff_snd).contDiffWithinAt).mul (hf z ⟨hz1, hx⟩)
      exact h2.mono_of_mem_nhdsWithin hn
    · have hx' : z.2 ∉ tsupport ψ := fun h ↦ hx (hψS h)
      have hn : (univ ×ˢ (tsupport ψ)ᶜ : Set (ℝ × R2)) ∈ 𝓝 z :=
        (isOpen_univ.prod (isClosed_tsupport ψ).isOpen_compl).mem_nhds ⟨mem_univ _, hx'⟩
      have h0 : (fun z : ℝ × R2 ↦ ψ z.2 * f z.1 z.2) =ᶠ[𝓝 z] fun _ ↦ 0 :=
        Filter.eventuallyEq_of_mem hn fun w hw ↦ by
          simp only [image_eq_zero_of_notMem_tsupport (mem_prod.mp hw).2, zero_mul]
      exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0).contDiffWithinAt
  refine ⟨hE, fun j t ht bnd hbnd hrow ↦ ?_⟩
  have hslice : (fun x ↦ iteratedDerivWithin j (fun s ↦ ψ x * f s x) (Icc a b) t) =
      fun x ↦ ψ x * iteratedDerivWithin j (fun s ↦ f s x) (Icc a b) t := by norm_num
  rw [hslice]
  exact (time_rates_force_corr_ring_s_pot_8_aux_globalize hS hψ hψc hψS m hCψ0 hCψ
      (time_rates_force_good_brace_ring_s_for_3_aux_xsmoothU hab hS f hf j t ht) hbnd hrow).2.2

/-- Time rows of a partial derivative from `C^{m + 1}` time rows of the field. -/
private theorem time_rates_force_corr_ring_s_pot_8_aux_rows_pd {a b : ℝ} (hab : a < b)
    (G : ℝ → R2 → ℝ)
    (hG : Layer.EnvSmooth (Icc a b) G)
    (m n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) (i : Fin 2) {BG Λ : ℝ} (hBG : 0 ≤ BG) (hΛ : 0 ≤ Λ)
    (hGr : ∀ k ≤ n, Analysis.cnorm (m + 1) (fun x ↦
      iteratedDerivWithin k (fun s ↦ G s x) (Icc a b) t) ≤
      ENNReal.ofReal (BG * Λ ^ k)) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦ pd i (G s) x) ∧
    ∀ k ≤ n, Analysis.cnorm m (fun x ↦ iteratedDerivWithin k (fun s ↦ pd i (G s) x) (Icc a b) t) ≤
      ENNReal.ofReal (BG * Λ ^ k) := by
  refine ⟨Layer.timeRows_parA_aux_pdw G hG [i], fun k hk ↦ ?_⟩
  have e : (fun x ↦ iteratedDerivWithin k (fun s ↦ pd i (G s) x) (Icc a b) t) =
      pd i (fun x ↦ iteratedDerivWithin k (fun s ↦ G s x) (Icc a b) t) := by
    funext x; exact (Layer.timeRows_recip_aux_comm hab i k G hG t ht x).symm
  rw [e]
  have hfin : Analysis.cnorm (m + 1) (fun x ↦
      iteratedDerivWithin k (fun s ↦ G s x) (Icc a b) t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hGr k hk)
  refine (Layer.corrector_residual_small_pd_aux hfin i).1.trans (ENNReal.ofReal_le_ofReal ?_)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hGr k hk)

/-- Time rows of an advection `u · ∇G` from time rows of `u` and of `G`. -/
theorem time_rates_force_corr_ring_s_pot_8_aux_rows_advect {a b : ℝ} (hab : a < b)
    (u : ℝ → R2 → R2)
    (hu : ∀ i : Fin 2, Layer.EnvSmooth (Icc a b) (fun s x ↦ u s x i)) (G : ℝ → R2 → ℝ)
    (hG : Layer.EnvSmooth (Icc a b) G)
    (m n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) {Bu BG Λ : ℝ} (hBu : 0 ≤ Bu) (hBG : 0 ≤ BG) (hΛ : 1 ≤ Λ)
    (hur : ∀ i : Fin 2, ∀ k ≤ n,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin k (fun s ↦ u s x i) (Icc a b) t) ≤
      ENNReal.ofReal (Bu * Λ ^ k))
    (hGr : ∀ k ≤ n, Analysis.cnorm (m + 1) (fun x ↦
      iteratedDerivWithin k (fun s ↦ G s x) (Icc a b) t) ≤
      ENNReal.ofReal (BG * Λ ^ k)) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦ advect (u s) (G s) x) ∧
    ∀ k ≤ n, Analysis.cnorm m (fun x ↦
      iteratedDerivWithin k (fun s ↦ advect (u s) (G s) x) (Icc a b) t) ≤
      ENNReal.ofReal (2 * (2 ^ n * 2 ^ m * Bu * BG * Λ ^ k)) := by
  have hUq := uniqueDiffOn_Icc hab
  have hle : ∀ j : ℕ, (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun j ↦ by exact_mod_cast le_top
  have hP := fun i : Fin 2 ↦
      time_rates_force_corr_ring_s_pot_8_aux_rows_pd hab G hG m n ht i hBG
      (zero_le_one.trans hΛ) hGr
  have hM := fun i : Fin 2 ↦
      time_rates_force_corr_ring_s_pot_8_aux_rows_mul hab (fun s x ↦ u s x i)
      (fun s x ↦ pd i (G s) x) (hu i) (hP i).1
    m n ht hBu hBG hΛ (hur i) (hP i).2
  have hE : Layer.EnvSmooth (Icc a b) (fun s x ↦ advect (u s) (G s) x) := by
    unfold advect; exact (hM 0).1.add (hM 1).1
  refine ⟨hE, fun k hk ↦ ?_⟩
  have e : (fun x ↦ iteratedDerivWithin k (fun s ↦ advect (u s) (G s) x) (Icc a b) t) = fun x ↦
      iteratedDerivWithin k (fun s ↦ u s x 0 * pd 0 (G s) x) (Icc a b) t +
        iteratedDerivWithin k (fun s ↦ u s x 1 * pd 1 (G s) x) (Icc a b) t := by
    funext x
    unfold advect
    rw [show (fun s ↦ u s x 0 * pd 0 (G s) x + u s x 1 * pd 1 (G s) x) =
        ((fun s ↦ u s x 0 * pd 0 (G s) x) + fun s ↦ u s x 1 * pd 1 (G s) x) from rfl]
    exact iteratedDerivWithin_add ht hUq
      (((Layer.timeRows_mul_fun_aux_tslice hab _ (hM 0).1 x) t ht).of_le (hle k))
      (((Layer.timeRows_mul_fun_aux_tslice hab _ (hM 1).1 x) t ht).of_le (hle k))
  rw [e, two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (Analysis.cnorm_add_le
      ((Layer.timeRows_mul_fun_aux_xsmooth hab _ (hM 0).1 k t ht).of_le (hle m))
    ((Layer.timeRows_mul_fun_aux_xsmooth hab _ (hM 1).1 k t ht).of_le (hle m))).trans (add_le_add
      ((hM 0).2 k hk) ((hM 1).2 k hk))

/-- A smooth compactly supported `Φ` with `Φ(xc + x) = 1 / r` on the disc of radius `2 R₀` around
every admissible node. -/
private theorem time_rates_force_corr_ring_s_pot_8_aux_radInv2 (g : RingGeom) :
    ∃ Φ : R2 → ℝ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
    ∀ xc : R2, g.NodeOK xc → ∀ x ∈ Metric.closedBall (0 : R2) (2 * g.R₀), Φ (xc + x) =
      (g.radN xc x)⁻¹ := by
  have hr := g.r₀_pos
  have hR := g.R₀_pos
  have hR4 := g.R₀_le
  let χ : ContDiffBump (0 : R2) := ⟨5 * g.r₀ / 8, 11 * g.r₀ / 16, by positivity, by linarith⟩
  let S : Set R2 := {y | -(3 * g.r₀ / 4) < y 1}
  have hS : IsOpen S := isOpen_lt continuous_const (by fun_prop)
  have hχS : tsupport (χ : R2 → ℝ) ⊆ S := by
    rw [χ.tsupport_eq]
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have h1 : |y 1| ≤ ‖y‖ := by
      have := PiLp.norm_apply_le y 1
      rwa [Real.norm_eq_abs] at this
    have hy2 : ‖y‖ ≤ 11 * g.r₀ / 16 := hy
    change -(3 * g.r₀ / 4) < y 1
    linarith [neg_abs_le (y 1), h1.trans hy2]
  have hv : ContDiffOn ℝ ∞ (fun y : R2 ↦ (g.r₀ + y 1)⁻¹) S := by
    refine ContDiffOn.inv ?_ fun y hy ↦ ?_
    · exact (contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)).contDiffOn
    · have : -(3 * g.r₀ / 4) < y 1 := hy
      linarith
  refine ⟨fun y ↦ χ y * (g.r₀ + y 1)⁻¹, ?_, χ.hasCompactSupport.mul_right, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ S
    · exact ((χ.contDiff.contDiffOn.mul hv) y hy).contDiffAt (hS.mem_nhds hy)
    · have hy' : y ∉ tsupport (χ : R2 → ℝ) := fun h ↦ hy (hχS h)
      have h0 : (fun z ↦ χ z * (g.r₀ + z 1)⁻¹) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        have hn : (tsupport (χ : R2 → ℝ))ᶜ ∈ 𝓝 y := (isClosed_tsupport _).isOpen_compl.mem_nhds hy'
        exact Filter.eventuallyEq_of_mem hn fun z hz ↦ by
          simp only [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0
  · intro xc hxc x hx
    have h1 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have h2 : ‖xc + x‖ ≤ 5 * g.r₀ / 8 := by
      have := norm_add_le xc x; linarith
    have h3 : χ (xc + x) = 1 :=
      χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact h2)
    change χ (xc + x) * (g.r₀ + (xc + x) 1)⁻¹ = (g.radN xc x)⁻¹
    rw [h3, one_mul]
    rfl

/-- A sum `f + h` has time rows `(Bf + Bh) Λ ^ i`. -/
theorem time_rates_force_corr_ring_s_pot_8_aux_rows_add {a b : ℝ} (hab : a < b)
    (f h : ℝ → R2 → ℝ)
    (hf : Layer.EnvSmooth (Icc a b) f)
    (hh : Layer.EnvSmooth (Icc a b) h) (m n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) {Bf Bh Λ : ℝ}
    (hBf : 0 ≤ Bf) (hBh : 0 ≤ Bh)
    (hΛ : 0 ≤ Λ)
    (hfr : ∀ i ≤ n, Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t) ≤
      ENNReal.ofReal (Bf * Λ ^ i))
    (hhr : ∀ i ≤ n, Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ h s x) (Icc a b) t) ≤
      ENNReal.ofReal (Bh * Λ ^ i)) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦ f s x + h s x) ∧
    ∀ i ≤ n, Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ f s x + h s x) (Icc a b) t) ≤
      ENNReal.ofReal ((Bf + Bh) * Λ ^ i) := by
  have hUq := uniqueDiffOn_Icc hab
  have hle : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun k ↦ by exact_mod_cast le_top
  refine ⟨hf.add hh, fun i hi ↦ ?_⟩
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ f s x + h s x) (Icc a b) t) = fun x ↦
      iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t +
        iteratedDerivWithin i (fun s ↦ h s x) (Icc a b) t := by
    funext x
    rw [show (fun s ↦ f s x + h s x) = ((fun s ↦ f s x) + fun s ↦ h s x) from rfl]
    exact iteratedDerivWithin_add ht hUq
        (((Layer.timeRows_mul_fun_aux_tslice hab f hf x) t ht).of_le (hle i))
      (((Layer.timeRows_mul_fun_aux_tslice hab h hh x) t ht).of_le (hle i))
  rw [e, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (Analysis.cnorm_add_le ((Layer.timeRows_mul_fun_aux_xsmooth hab f hf i t ht).of_le (hle m))
    ((Layer.timeRows_mul_fun_aux_xsmooth hab h hh i t ht).of_le (hle m))).trans (add_le_add
      (hfr i hi) (hhr i hi))

/-- Time rows of a fixed function read in the frame of the moving node, `Φ(x + xc(s))`, from bounds
`Ξc Θ ^ n` on the node path. -/
private theorem time_rates_force_corr_ring_s_pot_8_aux_movingConst_rows (nt m : ℕ) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧
    ∀ {a b : ℝ}, a < b → ∀ (Φ : R2 → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
    ∀ (xc : ℝ → R2), ContDiffOn ℝ ∞ xc (Icc a b) → ∀ (Ξc Θ : ℝ), 0 ≤ Ξc → 1 ≤ Θ →
      (∀ n, 1 ≤ n → n ≤ nt → ∀ s ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) s‖ ≤ Ξc * Θ ^ n) →
      Layer.EnvSmooth (Icc a b) (fun s x ↦ Φ (x + xc s)) ∧
      ∀ n ≤ nt, ∀ t ∈ Icc a b, Analysis.cnorm m (fun x ↦
        iteratedDerivWithin n (fun s ↦ Φ (x + xc s)) (Icc a b) t) ≤
        ENNReal.ofReal (Cc * Analysis.cn (nt + m) Φ * ((1 + Ξc) * Θ) ^ n) := by
  obtain ⟨Cc, hCc0, hCc⟩ := timeRows_movingSource_ring nt m
  refine ⟨Cc, hCc0, ?_⟩
  intro a b hab Φ hΦ hΦc xc hxc Ξc Θ hΞc hΘ hpath
  have hle : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun k ↦ by exact_mod_cast le_top
  have hfin : Analysis.cnorm (nt + m) Φ ≠ ⊤ := (Analysis.cnorm_lt_top (hΦ.of_le (hle _)) hΦc).ne
  have hA0 : 0 ≤ Analysis.cn (nt + m) Φ := Analysis.cn_nonneg _ _
  have hΘ0 : 0 ≤ Θ := zero_le_one.trans hΘ
  have hΦj : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (fun (_ : ℝ) (y : R2) ↦ Φ y) z.1 z.2)
      (Icc a b ×ˢ univ) :=
    (hΦ.comp contDiff_snd).contDiffOn
  have hrows : ∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + m → ∀ s ∈ Icc a b, ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun σ ↦ (fun (_ : ℝ) (y : R2) ↦ Φ y) σ x) (Icc a b) s) y| ≤
        Analysis.cn (nt + m) Φ * Θ ^ n * (1 : ℝ) ^ w.length := by
    intro n hn w hw s _ y
    rw [one_pow, mul_one]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [iteratedDerivWithin_zero, pow_zero, mul_one]
      exact Analysis.abs_iterPartial_le_cn hfin w (by omega) y
    · have e : (fun x : R2 ↦ iteratedDerivWithin n (fun _ : ℝ ↦ Φ x) (Icc a b) s) = fun _ ↦ 0 := by
        funext x
        rw [iteratedDerivWithin_const]
        simp [hpos.ne']
      rw [e, time_rates_force_corr_ring_s_pot_8_aux_iterPartial_const 0 w]
      split <;> (simp only [abs_zero, ge_iff_le]; positivity)
  have hnxc : ContDiffOn ℝ ∞ (fun s ↦ -xc s) (Icc a b) := hxc.neg
  have hpath' : ∀ n, 1 ≤ n → n ≤ nt →
      ∀ s ∈ Icc a b, ‖iteratedDerivWithin n (fun s ↦ -xc s) (Icc a b) s‖ ≤ Ξc * Θ ^ n := by
    intro n h1 h2 s hs
    rw [show (fun s ↦ -xc s) = -xc from rfl, iteratedDerivWithin_neg, norm_neg]
    exact hpath n h1 h2 s hs
  obtain ⟨hE, hB⟩ := hCc hab (fun (_ : ℝ) (y : R2) ↦ Φ y) hΦj (fun s ↦ -xc s) hnxc
      (Analysis.cn (nt + m) Φ) Θ 1 Ξc
    hA0 hΘ0 le_rfl hΞc hrows hpath'
  have hsimp : (fun s x ↦ Φ (x + xc s)) = fun s x ↦ (fun (_ : ℝ) (y : R2) ↦ Φ y) s (x - -xc s) := by
    norm_num
  refine ⟨?_, fun n hn t ht ↦ ?_⟩
  · unfold Layer.EnvSmooth; rw [hsimp]; exact hE
  · have e2 : (fun x ↦ iteratedDerivWithin n (fun s ↦ Φ (x + xc s)) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin n (fun σ ↦ Φ (x - -xc σ)) (Icc a b) t := by norm_num
    rw [e2]
    refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
    have h := hB n w hn (by omega) t ht y
    simp only [mul_one, one_pow] at h
    exact h

/-- The vorticity corrector residual written as a sum of products of cutoff fields, node-frame
weights and the correction coefficient, ready for the time rows. -/
theorem time_rates_force_corr_ring_s_pot_8_aux_decomp_om {g : RingGeom}
    (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (χ₀ : R2 → ℝ)
    {ρU : ℝ} (hχs : tsupport χ₀ ⊆ Metric.closedBall (0 : R2) ρU)
    (hρU : Metric.closedBall (0 : R2) ρU ⊆ Metric.closedBall (0 : R2) (2 * g.R₀))
    {ψ : R2 → ℝ} (hψ1 : ∀ x ∈ Metric.closedBall (0 : R2) (2 * g.R₀), ψ x = 1)
    {ψU : R2 → ℝ} (hψU1 : ∀ x ∈ Metric.closedBall (0 : R2) ρU, ψU x = 1)
    {Φ : R2 → ℝ} (s : ℝ) (hΦ : ∀ x ∈ Metric.closedBall (0 : R2) (2 * g.R₀), Φ (B.xc s + x) =
      (g.radN (B.xc s) x)⁻¹)
    (hOm : tsupport (B.Om s) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀))
    (hω : tsupport (omegaPiecesR Pr p R Nprev s) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀))
    (x : R2) :
    corrResOm Kop Pr p R Nprev χ₀ s x =
      derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn s) s * χ₀ x
      + corrCoeffN Pr p R Nprev s * (∑ i : Fin 2,
          (ψU x * (B.U s x i + vLayer Kop Pr p R Nprev χ₀ s x i)) * pd i χ₀ x)
      + corrCoeffN Pr p R Nprev s * (∑ i : Fin 2,
          (ψ x * KN Kop (B.xc s) χ₀ x i) * pd i (fun y ↦
            B.Om s y + omegaPiecesR Pr p R Nprev s y) x)
      + corrCoeffN Pr p R Nprev s * ((-1) * (χ₀ x *
          ((ψU x * (B.U s x 1 + vLayer Kop Pr p R Nprev χ₀ s x 1) + (nodeVel B.xc s) 1) *
            Φ (x + B.xc s))))
      + corrCoeffN Pr p R Nprev s * ((-1) * ((ψ x * KN Kop (B.xc s) χ₀ x 1) * Φ (x + B.xc s) *
          (B.Om s x + omegaPiecesR Pr p R Nprev s x))) := by
  have hχ0 : ∀ y, y ∉ Metric.closedBall (0 : R2) ρU → χ₀ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (hχs h)
  have hpdχ0 : ∀ i y, y ∉ Metric.closedBall (0 : R2) ρU → pd i χ₀ y = 0 := by
    intro i y hy
    have hy2 : y ∉ tsupport (fderiv ℝ χ₀) := fun h ↦ hy (hχs (tsupport_fderiv_subset ℝ h))
    simp only [pd, image_eq_zero_of_notMem_tsupport hy2, zero_apply]
  have hGs : tsupport (fun y ↦ B.Om s y + omegaPiecesR Pr p R Nprev s y) ⊆
      Metric.closedBall (0 : R2) (2 * g.R₀) :=
    (tsupport_add (f := B.Om s) (g := omegaPiecesR Pr p R Nprev s)).trans (union_subset hOm hω)
  have hG0 : ∀ y, y ∉ Metric.closedBall (0 : R2) (2 * g.R₀) →
      B.Om s y + omegaPiecesR Pr p R Nprev s y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport (f := fun y ↦ B.Om s y + omegaPiecesR Pr p R Nprev s y) fun h ↦
      hy (hGs h)
  have hpdG0 : ∀ i y, y ∉ Metric.closedBall (0 : R2) (2 * g.R₀) →
      pd i (fun y ↦ B.Om s y + omegaPiecesR Pr p R Nprev s y) y = 0 := by
    intro i y hy
    have hy2 : y ∉ tsupport (fderiv ℝ (fun y ↦ B.Om s y + omegaPiecesR Pr p R Nprev s y)) :=
      fun h ↦ hy (hGs (tsupport_fderiv_subset ℝ h))
    simp only [pd, image_eq_zero_of_notMem_tsupport hy2, zero_apply]
  have hΦ' : x ∈ Metric.closedBall (0 : R2) (2 * g.R₀) → Φ (x + B.xc s) = (g.radN (B.xc s) x)⁻¹ :=
    fun hx ↦ by
    grind
  unfold corrResOm stretchFrame corrVelR velFormRing advect
  simp only [pd_const_mul _ _, PiLp.add_apply, Fin.sum_univ_two]
  by_cases hx : x ∈ Metric.closedBall (0 : R2) (2 * g.R₀)
  · by_cases hxU : x ∈ Metric.closedBall (0 : R2) ρU
    · rw [hψ1 x hx, hψU1 x hxU, hΦ' hx]
      ring
    · rw [hψ1 x hx, hΦ' hx]
      simp only [hχ0 x hxU, hpdχ0 _ x hxU, mul_zero, zero_mul, add_zero, zero_add]
      ring
  · have hxU : x ∉ Metric.closedBall (0 : R2) ρU := fun h ↦ hx (hρU h)
    simp only [hχ0 x hxU, hpdχ0 _ x hxU, hG0 x hx, hpdG0 _ x hx, mul_zero,
        zero_mul, add_zero, sub_zero]

/-- A time-independent function with `C^m` norm at most `X` has time rows `X Λ ^ i`. -/
private theorem time_rates_force_corr_ring_s_pot_8_aux_rows_fixed {a b : ℝ} (f : R2 → ℝ)
    (hf : ContDiff ℝ ∞ f) (m n : ℕ) {t : ℝ}
    {X Λ : ℝ} (hfX : Analysis.cnorm m f ≤ ENNReal.ofReal X) :
    Layer.EnvSmooth (Icc a b) (fun (_ : ℝ) x ↦ f x) ∧
    ∀ i ≤ n, Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun (_ : ℝ) ↦ f x) (Icc a b) t) ≤
      ENNReal.ofReal (X * Λ ^ i) := by
  refine ⟨(hf.comp contDiff_snd).contDiffOn, fun i _ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simpa using hfX
  · have e : (fun x ↦ iteratedDerivWithin i (fun (_ : ℝ) ↦ f x) (Icc a b) t) = fun _ ↦ 0 := by
      funext x; rw [iteratedDerivWithin_const]; simp [hpos.ne']
    rw [e, Analysis.cnorm_zero]; exact zero_le

/-- Time rows of the pattern of the vorticity corrector residual from time rows of its factors. -/
theorem time_rates_force_corr_ring_s_pot_8_aux_omRows {a b : ℝ} (hab : a < b)
    (m n : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b)
    {X Λ Tc : ℝ} (hX : 1 ≤ X) (hΛ : 1 ≤ Λ) (hTc : 0 ≤ Tc)
    (c d nv : ℝ → ℝ) (hc : ContDiffOn ℝ ∞ c (Icc a b)) (hd : ContDiffOn ℝ ∞ d (Icc a b))
    (hnv : ContDiffOn ℝ ∞ nv (Icc a b))
    (hcr : ∀ i ≤ n, |iteratedDerivWithin i c (Icc a b) t| ≤ Tc * Λ ^ i)
    (hdr : ∀ i ≤ n, |iteratedDerivWithin i d (Icc a b) t| ≤ Tc * Λ * Λ ^ i)
    (hnvr : ∀ i ≤ n, |iteratedDerivWithin i nv (Icc a b) t| ≤ X * Λ ^ i)
    (χ₀ : R2 → ℝ) (hχ : ContDiff ℝ ∞ χ₀) (hχm : Analysis.cnorm m χ₀ ≤ ENNReal.ofReal X)
    (hχm1 : Analysis.cnorm (m + 1) χ₀ ≤ ENNReal.ofReal X)
    (W U : ℝ → R2 → Fin 2 → ℝ) (hW : ∀ i, Layer.EnvSmooth (Icc a b) (fun s x ↦ W s x i))
    (hU : ∀ i, Layer.EnvSmooth (Icc a b) (fun s x ↦ U s x i))
    (hWr : ∀ i, ∀ k ≤ n, Analysis.cnorm m (fun x ↦
      iteratedDerivWithin k (fun s ↦ W s x i) (Icc a b) t) ≤ ENNReal.ofReal (X * Λ ^ k))
    (hUr : ∀ i, ∀ k ≤ n, Analysis.cnorm m (fun x ↦
      iteratedDerivWithin k (fun s ↦ U s x i) (Icc a b) t) ≤ ENNReal.ofReal (X * Λ ^ k))
    (G Q : ℝ → R2 → ℝ) (hG : Layer.EnvSmooth (Icc a b) G) (hQ : Layer.EnvSmooth (Icc a b) Q)
    (hGr : ∀ k ≤ n, Analysis.cnorm m (fun x ↦ iteratedDerivWithin k (fun s ↦ G s x) (Icc a b) t) ≤
      ENNReal.ofReal (X * Λ ^ k))
    (hGr1 : ∀ k ≤ n, Analysis.cnorm (m + 1) (fun x ↦
      iteratedDerivWithin k (fun s ↦ G s x) (Icc a b) t) ≤ ENNReal.ofReal (X * Λ ^ k))
    (hQr : ∀ k ≤ n, Analysis.cnorm m (fun x ↦ iteratedDerivWithin k (fun s ↦ Q s x) (Icc a b) t) ≤
      ENNReal.ofReal (X * Λ ^ k)) :
    let F : ℝ → R2 → ℝ := fun s x ↦
      d s * χ₀ x
      + c s * (∑ i : Fin 2, W s x i * pd i χ₀ x)
      + c s * (∑ i : Fin 2, U s x i * pd i (G s) x)
      + c s * ((-1) * (χ₀ x * ((W s x 1 + nv s) * Q s x)))
      + c s * ((-1) * (U s x 1 * Q s x * G s x))
    Layer.EnvSmooth (Icc a b) F ∧
    ∀ i ≤ n, Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc a b) t) ≤
      ENNReal.ofReal (8 * 16 ^ (n + m) * X ^ 3 * Tc * Λ * Λ ^ i) := by
  intro F
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  obtain ⟨hχE, hχr⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_fixed χ₀ hχ m n hχm
  obtain ⟨hF1E, hF1r⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_cmul hab d hd (fun _ x ↦ χ₀ x)
      hχE m n ht (by positivity : 0 ≤ Tc * Λ) hX0 hΛ hdr hχr
  have hpdχ : ∀ i : Fin 2, Layer.EnvSmooth (Icc a b) (fun (_ : ℝ) x ↦ pd i χ₀ x) ∧ ∀ k ≤ n,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin k (fun (_ : ℝ) ↦ pd i χ₀ x) (Icc a b) t) ≤
        ENNReal.ofReal (X * Λ ^ k) := by
    intro i
    obtain ⟨hE, hr⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_fixed χ₀ hχ (m + 1) n hχm1
    exact time_rates_force_corr_ring_s_pot_8_aux_rows_pd hab (fun _ x ↦ χ₀ x) hE m n ht i hX0 hΛ0 hr
  have hF2i := fun i : Fin 2 ↦
      time_rates_force_corr_ring_s_pot_8_aux_rows_mul hab (fun s x ↦ W s x i) (fun _ x ↦ pd i χ₀ x)
      (hW i) (hpdχ i).1
    m n ht hX0 hX0 hΛ (hWr i) (hpdχ i).2
  obtain ⟨hF2sE, hF2sr⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_add hab _ _ (hF2i 0).1
      (hF2i 1).1 m n ht (by positivity) (by positivity) hΛ0
    (hF2i 0).2 (hF2i 1).2
  obtain ⟨hF2E, hF2r⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_cmul hab c hc _ hF2sE m n ht
      hTc (by positivity) hΛ hcr hF2sr
  have hpdG := fun i : Fin 2 ↦
      time_rates_force_corr_ring_s_pot_8_aux_rows_pd hab G hG m n ht i hX0 hΛ0 hGr1
  have hF3i := fun i : Fin 2 ↦
      time_rates_force_corr_ring_s_pot_8_aux_rows_mul hab (fun s x ↦ U s x i)
      (fun s x ↦ pd i (G s) x) (hU i) (hpdG i).1
    m n ht hX0 hX0 hΛ (hUr i) (hpdG i).2
  obtain ⟨hF3sE, hF3sr⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_add hab _ _ (hF3i 0).1
      (hF3i 1).1 m n ht (by positivity) (by positivity) hΛ0
    (hF3i 0).2 (hF3i 1).2
  obtain ⟨hF3E, hF3r⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_cmul hab c hc _ hF3sE m n ht
      hTc (by positivity) hΛ hcr hF3sr
  have hnvE : Layer.EnvSmooth (Icc a b) (fun s (_ : R2) ↦ nv s) := by
    unfold Layer.EnvSmooth; exact hnv.comp contDiffOn_fst fun z hz ↦ (mem_prod.mp hz).1
  have hnvr' : ∀ k ≤ n, Analysis.cnorm m (fun _ : R2 ↦
      iteratedDerivWithin k (fun s ↦ nv s) (Icc a b) t) ≤
      ENNReal.ofReal (X * Λ ^ k) :=
        fun k hk ↦ (time_rates_force_corr_ring_s_pot_8_aux_cnorm_const m _).trans
            (ENNReal.ofReal_le_ofReal (hnvr k hk))
  obtain ⟨hA4E, hA4r⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_add hab (fun s x ↦ W s x 1)
      (fun s _ ↦ nv s) (hW 1) hnvE m n ht hX0 hX0 hΛ0 (hWr 1) hnvr'
  obtain ⟨hB4E, hB4r⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_mul hab _ Q hA4E hQ m n ht
      (by positivity) hX0 hΛ hA4r hQr
  obtain ⟨hC4E, hC4r⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_mul hab (fun _ x ↦ χ₀ x) _ hχE
      hB4E m n ht hX0 (by positivity) hΛ hχr hB4r
  obtain ⟨hD4E, hD4r⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_cmul hab (fun _ ↦ (-1 : ℝ))
      contDiffOn_const _ hC4E m n ht zero_le_one (by positivity) hΛ
    (fun i _ ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp
      · rw [iteratedDerivWithin_const]; simp only [hpos.ne', ↓reduceIte, abs_zero, one_mul];
            positivity) hC4r
  obtain ⟨hF4E, hF4r⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_cmul hab c hc _ hD4E m n ht hTc
      (by positivity) hΛ hcr hD4r
  obtain ⟨hA5E, hA5r⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_mul hab (fun s x ↦ U s x 1) Q
      (hU 1) hQ m n ht hX0 hX0 hΛ (hUr 1) hQr
  obtain ⟨hB5E, hB5r⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_mul hab _ G hA5E hG m n ht
      (by positivity) hX0 hΛ hA5r hGr
  obtain ⟨hD5E, hD5r⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_cmul hab (fun _ ↦ (-1 : ℝ))
      contDiffOn_const _ hB5E m n ht zero_le_one (by positivity) hΛ
    (fun i _ ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp
      · rw [iteratedDerivWithin_const]; simp only [hpos.ne', ↓reduceIte, abs_zero, one_mul];
            positivity) hB5r
  obtain ⟨hF5E, hF5r⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_cmul hab c hc _ hD5E m n ht hTc
      (by positivity) hΛ hcr hD5r
  obtain ⟨hS2E, hS2r⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_add hab _ _ hF1E hF2E m n ht
      (by positivity) (by positivity) hΛ0 hF1r hF2r
  obtain ⟨hS3E, hS3r⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_add hab _ _ hS2E hF3E m n ht
      (by positivity) (by positivity) hΛ0 hS2r hF3r
  obtain ⟨hS4E, hS4r⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_add hab _ _ hS3E hF4E m n ht
      (by positivity) (by positivity) hΛ0 hS3r hF4r
  obtain ⟨hS5E, hS5r⟩ := time_rates_force_corr_ring_s_pot_8_aux_rows_add hab _ _ hS4E hF5E m n ht
      (by positivity) (by positivity) hΛ0 hS4r hF5r
  have hFeq : F = fun s x ↦ d s * χ₀ x + c s * (W s x 0 * pd 0 χ₀ x + W s x 1 * pd 1 χ₀ x)
      + c s * (U s x 0 * pd 0 (G s) x + U s x 1 * pd 1 (G s) x)
      + c s * ((-1) * (χ₀ x * ((W s x 1 + nv s) * Q s x)))
      + c s * ((-1) * (U s x 1 * Q s x * G s x)) := by
    funext s x; simp only [F, Fin.sum_univ_two]
  refine ⟨by rw [hFeq]; exact hS5E, fun i hi ↦ ?_⟩
  have h := hS5r i hi
  rw [hFeq]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have h16 : (16 : ℝ) ^ (n + m) = (2 ^ n * 2 ^ m) ^ 4 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, show (16 : ℝ) = 2 ^ 4 by norm_num,
        ← pow_mul, ← pow_mul]; ring_nf
  rw [h16]
  have hΛi : 0 ≤ Λ ^ i := pow_nonneg hΛ0 i
  set A : ℝ := 2 ^ n * 2 ^ m
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le h2n h2m
  have hA4 : A ≤ A ^ 4 := le_self_pow₀ hA1 (by norm_num)
  have hA24 : A ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ hA1 (by norm_num)
  have hX3 : X ≤ X ^ 3 := le_self_pow₀ hX (by norm_num)
  have hX23 : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX (by norm_num)
  have hP0 : 0 ≤ A ^ 4 * X ^ 3 := by positivity
  have t1 : A * (Tc * Λ) * X ≤ A ^ 4 * X ^ 3 * Tc * Λ := by
    calc A * (Tc * Λ) * X = (A * X) * (Tc * Λ) := by ring
      _ ≤ (A ^ 4 * X ^ 3) * (Tc * Λ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hA4 hX3 hX0 (by positivity)) (by positivity)
      _ = A ^ 4 * X ^ 3 * Tc * Λ := by ring
  have t2 : A * Tc * (A * X * X + A * X * X) ≤ 2 * (A ^ 4 * X ^ 3 * Tc * Λ) := by
    have h1 : A ^ 2 * X ^ 2 ≤ A ^ 4 * X ^ 3 * Λ := by nlinarith
    calc A * Tc * (A * X * X + A * X * X) = 2 * (A ^ 2 * X ^ 2) * Tc := by ring
      _ ≤ 2 * (A ^ 4 * X ^ 3 * Λ) * Tc :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hTc
      _ = 2 * (A ^ 4 * X ^ 3 * Tc * Λ) := by ring
  have t3 : A * Tc * (A * 1 * (A * X * (A * (X + X) * X))) ≤ 2 * (A ^ 4 * X ^ 3 * Tc * Λ) := by
    have h1 : A ^ 4 * X ^ 3 ≤ A ^ 4 * X ^ 3 * Λ := le_mul_of_one_le_right hP0 hΛ
    calc A * Tc * (A * 1 * (A * X * (A * (X + X) * X))) = 2 * (A ^ 4 * X ^ 3) * Tc := by ring
      _ ≤ 2 * (A ^ 4 * X ^ 3 * Λ) * Tc :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hTc
      _ = 2 * (A ^ 4 * X ^ 3 * Tc * Λ) := by ring
  have hcoef : A * (Tc * Λ) * X + A * Tc * (A * X * X + A * X * X) +
      A * Tc * (A * X * X + A * X * X)
      + A * Tc * (A * 1 * (A * X * (A * (X + X) * X))) + A * Tc * (A * 1 * (A * (A * X * X) * X))
      ≤ 8 * A ^ 4 * X ^ 3 * Tc * Λ := by linarith
  calc _ ≤ (8 * A ^ 4 * X ^ 3 * Tc * Λ) * Λ ^ i := mul_le_mul_of_nonneg_right hcoef hΛi
    _ = 8 * A ^ 4 * X ^ 3 * Tc * Λ * Λ ^ i := by ring

/-- A `C^m` time row of the vorticity residual gives a velocity-form time row with a constant `C`.
-/
theorem time_rates_force_corr_ring_s_pot_8_aux_outer {g : RingGeom}
    {Kop : (R2 → ℝ) → R2 → R2}
    {a b : ℝ} (hab : a < b)
    (Fω : ℝ → R2 → ℝ) (hE : Layer.EnvSmooth (Icc a b) Fω)
    (hsupp : ∀ s ∈ Icc a b, tsupport (Fω s) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀))
    (m n : ℕ) {C : ℝ≥0}
    (hC : ∀ xc : R2, g.NodeOK xc → ∀ Q : R2 → ℝ, ContDiff ℝ ∞ Q → HasCompactSupport Q →
      tsupport Q ⊆ Metric.closedBall 0 (2 * g.R₀) → velCnormRing g xc m (KN Kop xc Q) ≤
        C * Analysis.cnorm m Q)
    (xc : R2) (hxc : g.NodeOK xc) {t : ℝ} (ht : t ∈ Icc a b)
    (F : ℝ → R2 → ℝ) (hFeq : ∀ s ∈ Icc a b, ∀ x, Fω s x = F s x) {Bnd : ℝ}
    (hFrow : Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s ↦ F s x) (Icc a b) t) ≤
      ENNReal.ofReal Bnd) :
    velCnormRing g xc m (velFormRing Kop xc (fun x ↦
      iteratedDerivWithin n (fun s ↦ Fω s x) (Icc a b) t)) ≤
      ENNReal.ofReal (C * Bnd) := by
  set Q : R2 → ℝ := fun x ↦ iteratedDerivWithin n (fun s ↦ Fω s x) (Icc a b) t
  have hQs : ContDiff ℝ ∞ Q := Layer.timeRows_mul_fun_aux_xsmooth hab Fω hE n t ht
  have hQsupp : tsupport Q ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) :=
    Layer.time_rates_force_corr_aux_dsupp Metric.isClosed_closedBall
      (fun s hs x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp s hs h)) n ht
  have hQc : HasCompactSupport Q :=
    IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _) hQsupp
  have hQeq : Q = fun x ↦ iteratedDerivWithin n (fun s ↦ F s x) (Icc a b) t := by
    funext x
    exact iteratedDerivWithin_congr (fun s hs ↦ hFeq s hs x) ht
  have h1 := hC xc hxc Q hQs hQc hQsupp
  unfold velFormRing
  refine h1.trans ?_
  rw [hQeq, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul' le_rfl hFrow

/-- Absorption `U ^ e1 N ^ e2 N ^ (-Kexp) ≤ N ^ (-1/4) / 4` when `U ^ e1 ≤ N ^ e0` and
`e2 + e0 + 1 ≤ Kexp`. -/
theorem time_rates_force_corr_ring_s_pot_8_aux_absorb (N U : ℝ)
    (e0 e1 e2 Kexp : ℕ) (hN : 7 ≤ N)
    (hUe : U ^ e1 ≤ N ^ e0)
    (hK : e2 + e0 + 1 ≤ Kexp) : U ^ e1 * N ^ e2 * N ^ (-(Kexp : ℝ)) ≤ N ^ (-(1 / 4 : ℝ)) / 4 := by
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have h1 : U ^ e1 * N ^ e2 * N ^ (-(Kexp : ℝ)) ≤ N ^ ((e0 : ℝ) + e2 - Kexp) := by
    rw [show (e0 : ℝ) + e2 - Kexp = (e0 : ℝ) + (e2 : ℝ) + (-(Kexp : ℝ)) by ring, Real.rpow_add hN0,
        Real.rpow_add hN0,
      Real.rpow_natCast, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUe (by positivity))
        (Real.rpow_nonneg hN0.le _)
  have h2 : N ^ ((e0 : ℝ) + e2 - Kexp) ≤ N ^ (-(1 : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have : (e2 : ℝ) + e0 + 1 ≤ Kexp := by exact_mod_cast hK
    linarith
  have h34 : (4 : ℝ) ≤ N ^ (3 / 4 : ℝ) := by
    have hpos : 0 ≤ N ^ (3 / 4 : ℝ) := Real.rpow_nonneg hN0.le _
    have h4 : (N ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = N ^ (3 : ℕ) := by cas
    have h5 : (4 : ℝ) ^ (4 : ℕ) ≤ (N ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [h4]
      have h7 : (7 : ℝ) ^ (3 : ℕ) ≤ N ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hN 3
      norm_num at h7 ⊢
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hpos h5
  have h3 : N ^ (-(1 : ℝ)) ≤ N ^ (-(1 / 4 : ℝ)) / 4 := by
    have e : N ^ (-(1 / 4 : ℝ)) = N ^ (-(1 : ℝ)) * N ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hN0]; norm_num
    rw [e, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left h34 (Real.rpow_nonneg hN0.le _)
  exact h1.trans (h2.trans h3)

/-- `|x 1| ≤ |x|`. -/
theorem time_rates_force_corr_ring_s_cyl_1_aux_abs1 (x : R2) : |x 1| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x 1
  rwa [Real.norm_eq_abs] at this

/-- Time rows of the node-frame inverse radius `Φ(x + xc(s))`: `Cq (1 + P) ^ nt L ^ k`. -/
theorem time_rates_force_corr_ring_s_cyl_1_aux_Qrows (g : RingGeom) (nt m : ℕ) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∃ Φ : R2 → ℝ,
    ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
    (∀ xc : R2, g.NodeOK xc → ∀ x ∈ Metric.closedBall (0 : R2) (2 * g.R₀),
      Φ (xc + x) = (g.radN xc x)⁻¹) ∧
    ∀ {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g} (K : Layer.S4Const) (jt : ℕ) (L : ℝ),
      B.WellFormed → BgTimeDataRing κ p B K jt L → nt ≤ jt → 1 ≤ L →
      Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Φ (x + B.xc s)) ∧
      ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ nt,
        Analysis.cnorm m (fun x ↦
          iteratedDerivWithin k (fun s ↦ Φ (x + B.xc s)) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal ((Cq * (1 + K.P) ^ nt) * L ^ k) := by
  obtain ⟨Cc, hCc0, hmc⟩ := time_rates_force_corr_ring_s_pot_8_aux_movingConst_rows nt m
  obtain ⟨Φ, hΦ, hΦc, hΦeq⟩ := time_rates_force_corr_ring_s_pot_8_aux_radInv2 g
  refine ⟨Cc * Analysis.cn (nt + m) Φ, mul_nonneg hCc0 (Analysis.cn_nonneg _ _),
      Φ, hΦ, hΦc, hΦeq, ?_⟩
  intro κ p B K jt L hwf hBT hnt hL1
  have hab := hwf.tIn_lt
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hpath : ∀ n, 1 ≤ n → n ≤ nt → ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin n B.xc (Icc B.tIn B.τ) s‖ ≤ K.P * L ^ n := by
    intro n hn1 hn s hs
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    refine (hBT.dtXc n' (by omega) s hs).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (Nat.le_succ n')) hP0
  obtain ⟨hs, hrows⟩ := hmc hab Φ hΦ hΦc B.xc hBT.smoothXc K.P L hP0 hL1 hpath
  refine ⟨hs, fun t ht k hk ↦ (hrows k hk t ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h1 : ((1 + K.P) * L) ^ k = (1 + K.P) ^ k * L ^ k := mul_pow _ _ _
  rw [h1]
  have h2 : (1 + K.P) ^ k ≤ (1 + K.P) ^ nt := pow_le_pow_right₀ (by linarith only [hP0]) hk
  have h0 : 0 ≤ Cc * Analysis.cn (nt + m) Φ := mul_nonneg hCc0 (Analysis.cn_nonneg _ _)
  calc Cc * Analysis.cn (nt + m) Φ * ((1 + K.P) ^ k * L ^ k) =
        (Cc * Analysis.cn (nt + m) Φ) * (1 + K.P) ^
        k * L ^ k := by ring
    _ ≤ (Cc * Analysis.cn (nt + m) Φ) * (1 + K.P) ^ nt * L ^ k := by gcongr

/-- The radial node velocity is smooth with time derivatives at most
`2 ^ nt P (r₀ + R₀ / 2 + P) L ^ k`. -/
theorem time_rates_force_corr_ring_s_cyl_1_aux_NVrows {g : RingGeom} {κ : ℝ}
    (p : Layer.LayerParams)
    {B : NodeBackground g}
    (K : Layer.S4Const) (jt : ℕ) (L : ℝ) (hwf : B.WellFormed) (hBT : BgTimeDataRing κ p B K jt L)
    (hL1 : 1 ≤ L) (nt : ℕ)
    (hnt : nt ≤ jt) :
    ContDiffOn ℝ ∞ (fun s ↦ (nodeVel B.xc s) 1) (Icc B.tIn B.τ) ∧
    ∀ k ≤ nt, ∀ t ∈ Icc B.tIn B.τ,
      |iteratedDerivWithin k (fun s ↦ (nodeVel B.xc s) 1) (Icc B.tIn B.τ) t| ≤
        (2 ^ nt * K.P * (g.r₀ + g.R₀ / 2 + K.P)) * L ^ k := by
  have hab := hwf.tIn_lt
  have hP1 := K.P_one
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hrc : ∀ s, B.rc s = g.r₀ + (B.xc s) 1 := fun s ↦ rfl
  have hrcs : ContDiffOn ℝ ∞ B.rc (Icc B.tIn B.τ) := by
    have e : B.rc = fun s ↦ g.r₀ + (B.xc s) 1 := funext hrc
    rw [e]
    exact contDiffOn_const.add
        ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hBT.smoothXc)
  have hx1 : ∀ s ∈ Icc B.tIn B.τ, |(B.xc s) 1| ≤ g.R₀ / 2 := fun s hs ↦
    (time_rates_force_corr_ring_s_cyl_1_aux_abs1 (B.xc s)).trans (hwf.node_ok s hs)
  have hrcpos : ∀ s ∈ Icc B.tIn B.τ, 0 < B.rc s := by
    intro s hs
    rw [hrc]
    have h1 := (abs_le.mp (hx1 s hs)).1
    have := g.R₀_le; have := g.r₀_pos
    linarith only [h1, g.R₀_le, g.r₀_pos]
  have hrcb : ∀ i ≤ nt, ∀ s ∈ Icc B.tIn B.τ, |iteratedDerivWithin i B.rc (Icc B.tIn B.τ) s| ≤
      (g.r₀ + g.R₀ / 2 + K.P) * L ^ i := by
    intro i hi s hs
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · simp only [iteratedDerivWithin_zero, pow_zero, mul_one]
      rw [hrc]
      have h1 := (abs_le.mp (hx1 s hs)).2
      have h2 := (abs_le.mp (hx1 s hs)).1
      rw [abs_le]; constructor <;> linarith only [h1, h2, g.r₀_pos, g.R₀_pos, hP0]
    · have e : iteratedDerivWithin i B.rc (Icc B.tIn B.τ) s =
          (iteratedDerivWithin i B.xc (Icc B.tIn B.τ) s) 1 := by
        have e1 : B.rc = fun s ↦ g.r₀ + (fun s' ↦ (B.xc s') 1) s := funext hrc
        rw [e1, iteratedDerivWithin_const_add hi1]
        exact (Layer.timeRows_quad_pres_aux_proj hab B.xc hBT.smoothXc i s hs 1).symm
      rw [e]
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hd := hBT.dtXc i' (by omega) s hs
      calc |(iteratedDerivWithin (i' + 1) B.xc (Icc B.tIn B.τ) s) 1| ≤
            ‖iteratedDerivWithin (i' + 1) B.xc (Icc B.tIn B.τ) s‖ :=
            time_rates_force_corr_ring_s_cyl_1_aux_abs1 _
        _ ≤ K.P * L ^ i' := hd
        _ ≤ K.P * L ^ (i' + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (Nat.le_succ _)) hP0
        _ ≤ (g.r₀ + g.R₀ / 2 + K.P) * L ^ (i' + 1) :=
            mul_le_mul_of_nonneg_right (by linarith only [g.r₀_pos, g.R₀_pos]) (pow_nonneg hL0 _)
  have hnv : ∀ s ∈ Icc B.tIn B.τ, (nodeVel B.xc s) 1 = B.mu s * B.rc s := by
    intro s hs
    have e : B.mu s = (nodeVel B.xc s) 1 / B.rc s := rfl
    rw [e, div_mul_cancel₀ _ (hrcpos s hs).ne']
  have hmus := hBT.smoothMu
  have hprod : ContDiffOn ℝ ∞ (fun s ↦ B.mu s * B.rc s) (Icc B.tIn B.τ) := hmus.mul hrcs
  refine ⟨hprod.congr (fun s hs ↦ hnv s hs), fun k hk t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr (f := fun s ↦ (nodeVel B.xc s) 1)
      (g := fun s ↦ B.mu s * B.rc s) (fun s hs ↦ hnv s hs) ht]
  have hleib := trow_O10_aux_leib1 hab B.mu B.rc hmus hrcs nt K.P (g.r₀ + g.R₀ / 2 + K.P) L hP0
    hL1 (fun i hi t ht ↦ hBT.dtMu i (hi.trans hnt) t ht) hrcb k hk t ht
  refine hleib.trans ?_
  have h2 : (2 : ℝ) ^ k ≤ 2 ^ nt := pow_le_pow_right₀ (by norm_num) hk
  have h0 : 0 ≤ K.P * (g.r₀ + g.R₀ / 2 + K.P) * L ^ k := by
    have : 0 ≤ g.r₀ + g.R₀ / 2 + K.P := by linarith only [g.r₀_pos, g.R₀_pos, hP0]
    positivity
  calc 2 ^ k * K.P * (g.r₀ + g.R₀ / 2 + K.P) * L ^ k =
        2 ^ k * (K.P * (g.r₀ + g.R₀ / 2 + K.P) * L ^ k) := by ring
    _ ≤ 2 ^ nt * (K.P * (g.r₀ + g.R₀ / 2 + K.P) * L ^ k) := mul_le_mul_of_nonneg_right h2 h0
    _ = (2 ^ nt * K.P * (g.r₀ + g.R₀ / 2 + K.P)) * L ^ k := by ring

/-- Time rows of the cutoff total velocity `ψ (U + v_layer)`. -/
theorem time_rates_force_corr_ring_s_cyl_1_aux_Wrows {g : RingGeom}
    (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
    (K : Layer.S4Const) (Nprev : ℝ)
    (χ₀ : R2 → ℝ) (hwf : B.WellFormed) (jt : ℕ) (L : ℝ)
    (hBT : BgTimeDataRing κ p B K jt L) (hL1 : 1 ≤ L)
    (m nt : ℕ) (hnt : nt ≤ jt) (hm : m ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2))
    (ψ : R2 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψS : tsupport ψ ⊆ Ring3D.halfPlane (g.r₀ / 2))
    (Cψ : ℝ) (hCψ0 : 0 ≤ Cψ) (hCψ : Analysis.cnorm m ψ ≤ ENNReal.ofReal Cψ)
    (hvs : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (g.r₀ / 2)))
    (Xv Λ : ℝ) (hXv : 0 ≤ Xv) (hLΛ : L ≤ Λ)
    (hvr : ∀ j' ≤ nt, ∀ t ∈ Icc B.tIn B.τ, ∀ i : Fin 2,
      Analysis.cnormOn (Ring3D.halfPlane (g.r₀ / 2)) m
        (fun x ↦ iteratedDerivWithin j' (fun s ↦
          vLayer Kop Pr p R Nprev χ₀ s x i) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Xv * Λ ^ j')) :
    ∀ i : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      ψ x * (B.U s x i + vLayer Kop Pr p R Nprev χ₀ s x i)) ∧
      ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ nt,
        Analysis.cnorm m (fun x ↦ iteratedDerivWithin k (fun s ↦
          ψ x * (B.U s x i + vLayer Kop Pr p R Nprev χ₀ s x i))
          (Icc B.tIn B.τ) t) ≤ ENNReal.ofReal (2 ^ m * Cψ * (K.P ^ (m + 1) + Xv) * Λ ^ k) := by
  intro i
  have hab := hwf.tIn_lt
  have hUq := uniqueDiffOn_Icc hab
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hΛ0 : 0 ≤ Λ := hL0.trans hLΛ
  have hS := Ring3D.s_cyl_4_aux_ce_open (g.r₀ / 2)
  have hsubN : ∀ xc : R2, g.NodeOK xc → Ring3D.halfPlane (g.r₀ / 2) ⊆ halfPlaneN g xc := by
    intro xc hxc x hx
    have hx' : -(g.r₀ / 2) < x 1 := hx
    have h1 : |xc 1| ≤ ‖xc‖ := by have := PiLp.norm_apply_le xc 1; rwa [Real.norm_eq_abs] at this
    have h2 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    have h4 := (abs_le.mp (h1.trans h2)).1
    change 0 < g.r₀ + (xc + x) 1
    rw [PiLp.add_apply]
    linarith [g.R₀_le, g.r₀_pos]
  have hUS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 i)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (g.r₀ / 2)) := by
    exact (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hwf.smoothU.mono (fun z hz ↦
        ⟨(mem_prod.mp hz).1, hsubN _ (hwf.node_ok z.1 (mem_prod.mp hz).1) (mem_prod.mp hz).2⟩))
  have hFS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 i + vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (g.r₀ / 2)) := hUS.add (hvs i)
  obtain ⟨hVs, hVr⟩ := time_rates_force_corr_ring_s_pot_8_aux_globalize_rows hab hS hψ
      hψc hψS m hCψ0 hCψ
    (fun s x ↦ B.U s x i + vLayer Kop Pr p R Nprev χ₀ s x i) hFS
  refine ⟨hVs, fun t ht k hk ↦ ?_⟩
  have hrow : Analysis.cnormOn (Ring3D.halfPlane (g.r₀ / 2)) m
      (fun x ↦ iteratedDerivWithin k (fun s ↦
        B.U s x i + vLayer Kop Pr p R Nprev χ₀ s x i) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal ((K.P ^ (m + 1) + Xv) * Λ ^ k) := by
    have hsplit : EqOn (fun x ↦
        iteratedDerivWithin k (fun s ↦
          B.U s x i + vLayer Kop Pr p R Nprev χ₀ s x i) (Icc B.tIn B.τ) t)
        (fun x ↦ iteratedDerivWithin k (fun s ↦ B.U s x i) (Icc B.tIn B.τ) t +
          iteratedDerivWithin k (fun s ↦ vLayer Kop Pr p R Nprev χ₀ s x i) (Icc B.tIn B.τ) t)
        (Ring3D.halfPlane (g.r₀ / 2)) := by
      intro x hx
      exact iteratedDerivWithin_fun_add ht hUq
        ((((layer_cut_jointSmooth_ring_s_unq_4_aux_sliceT _ _ hab _ _ hUS t ht x hx).1) t ht).of_le
          (by exact_mod_cast le_top))
        ((((layer_cut_jointSmooth_ring_s_unq_4_aux_sliceT _ _ hab _ _ (hvs i) t ht x hx).1) t
          ht).of_le (by exact_mod_cast le_top))
    rw [BoussinesqBlowup.Evolution.cnormOn_congr hS hsplit m, show (K.P ^ (m + 1) + Xv) * Λ ^ k =
        K.P ^ (m + 1) * Λ ^ k + Xv * Λ ^ k by ring]
    refine BoussinesqBlowup.Evolution.cnormOn_add_le hS
        (time_rates_force_good_brace_ring_s_for_3_aux_xsmoothU hab hS _ hUS k t ht)
      (time_rates_force_good_brace_ring_s_for_3_aux_xsmoothU hab hS _ (hvs i) k t ht)
        (by positivity) (by positivity) ?_ (hvr k hk t ht i)
    have hUrow : Analysis.cnormOn (Ring3D.halfPlane (g.r₀ / 2)) m
        (fun x ↦ iteratedDerivWithin k (fun s ↦ B.U s x i) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (K.P ^ (m + 1) * L ^ k) := by
      exact hBT.planar.dtUH k (hk.trans hnt) t ht i m hm
    refine hUrow.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLΛ k) (by positivity)
  have := hVr k t ht ((K.P ^ (m + 1) + Xv) * Λ ^ k) (by positivity) hrow
  refine this.trans (le_of_eq ?_); ring_nf

/-- Time rows of the cutoff bump velocity at the moving node. -/
theorem time_rates_force_corr_ring_s_rd_1_aux_Krows (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (m n : ℕ) :
    ∃ CK : ℝ, 0 ≤ CK ∧
    ∀ {κ : ℝ} {p : Layer.LayerParams} {B : NodeBackground g} (_hwf : B.WellFormed)
    {K : Layer.S4Const}
    {j : ℕ} {L : ℝ}
      (_hB : BgTimeDataRing κ p B K j L) (_hn : n ≤ j) (χ₀ : R2 → ℝ) (_hχ : IsCorrectorBumpN g χ₀)
      {ψ : R2 → ℝ} (_hψ : ContDiff ℝ ∞ ψ) (_hψc : HasCompactSupport ψ)
      (_hψS : tsupport ψ ⊆ Ring3D.halfPlane (3 * g.r₀ / 4))
      {Cψ : ℝ} (_hCψ0 : 0 ≤ Cψ) (_hCψ : Analysis.cnorm m ψ ≤ ENNReal.ofReal Cψ) (i : Fin 2),
      Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ ψ x * KN Kop (B.xc s) χ₀ x i) ∧
      ∀ t ∈ Icc B.tIn B.τ, ∀ b ≤ n, ∀ k ≤ m,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin b (fun s ↦
          ψ x * KN Kop (B.xc s) χ₀ x i) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (2 ^ m * Cψ *
            (CK * Analysis.cn (n + m) χ₀ * ((1 + 2 ^ (n + m + 2) * K.P) ^ n) ^ 2 * L ^ b)) := by
  obtain ⟨C, hC0, hC⟩ :=
    time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_KN_movingNode_cnorm_rows g Kop hK n m
  refine ⟨C, hC0, ?_⟩
  intro κ p B hwf K j L hB hn χ₀ hχ ψ hψ hψc hψS Cψ hCψ0 hCψ i
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hH : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := Ring3D.s_cyl_4_aux_ce_open _
  have hχs := hχ.smooth
  have hχsupp : tsupport χ₀ ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2) :=
    hχ.supp.trans Metric.ball_subset_closedBall
  have hχc : HasCompactSupport χ₀ :=
    (isCompact_closedBall (0 : R2) (g.R₀ / 2)).of_isClosed_subset (isClosed_tsupport _) hχsupp
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (fun (_ : ℝ) (y : R2) ↦ χ₀ y) z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) :=
    hχs.comp_contDiffOn contDiffOn_snd
  have hJ := pjw_s_pot_6_auxv_KN hwf Kop hK (fun _ y ↦ χ₀ y) hF le_rfl (fun t _ ↦ hχsupp)
  have hJi : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ KN Kop (B.xc z.1) χ₀ z.2 i)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ KN Kop (B.xc z.1) χ₀ z.2)
        (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
      hJ.mono fun z hz ↦ ⟨hz.1, halfPlane_subset_halfPlaneN (hwf.node_ok z.1 hz.1) hz.2⟩
    exact (contDiffOn_euclidean.1 h1) i
  obtain ⟨hEnv, _⟩ := time_rates_force_corr_ring_s_pot_8_aux_globalize_rows hab hH hψ
      hψc hψS m hCψ0 hCψ
    (fun s x ↦ KN Kop (B.xc s) χ₀ x i) hJi
  refine ⟨hEnv, ?_⟩
  intro t ht b hb k hk
  have hP1 : 1 ≤ K.P := K.P_one
  have hPL : K.P ≤ L := hB.planar.P_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hA0 : 0 ≤ Analysis.cn (n + m) χ₀ := Analysis.cn_nonneg _ _
  have hχfin : ∀ k', Analysis.cnorm k' χ₀ ≠ ⊤ := fun k' ↦
    (Analysis.cnorm_lt_top (hχs.of_le (by exact_mod_cast le_top)) hχc).ne
  have hrowsχ : ∀ j₁ ≤ n, ∀ k', j₁ + k' ≤ n + m → ∀ s ∈ Icc B.tIn B.τ,
      Analysis.cnorm k' (fun y ↦ iteratedDerivWithin j₁ (fun (_ : ℝ) ↦ χ₀ y) (Icc B.tIn B.τ) s)
        ≤ ENNReal.ofReal (Analysis.cn (n + m) χ₀ * L ^ j₁ * (1 : ℝ) ^ k') := by
    intro j₁ hj₁ k' hk' s _
    rcases Nat.eq_zero_or_pos j₁ with h0 | hpos
    · subst h0
      simp only [iteratedDerivWithin_zero, pow_zero, mul_one, one_pow]
      rw [Analysis.cn, ENNReal.ofReal_toReal (hχfin (n + m))]
      exact Kit.integral_iteratedDerivWithin_comm_aux_mono (by omega) χ₀
    · have hz : (fun y ↦ iteratedDerivWithin j₁ (fun (_ : ℝ) ↦ χ₀ y) (Icc B.tIn B.τ) s) =
          fun _ ↦ (0 : ℝ) := by
        funext y; rw [iteratedDerivWithin_const]; simp [hpos.ne']
      rw [hz, Analysis.cnorm_zero]
      exact bot_le
  have hpath : ∀ i', 1 ≤ i' → i' ≤ n → ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin i' B.xc (Icc B.tIn B.τ) s‖ ≤ K.P * L ^ i' := by
    intro i' hi1 hi2 s hs
    obtain ⟨i'', rfl⟩ : ∃ i'', i' = i'' + 1 := ⟨i' - 1, by omega⟩
    refine (hB.dtXc i'' (by omega) s hs).trans ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pow_nonneg hL0 _) hL1) (by linarith)
  have hrow := hC hab B.xc hB.smoothXc (fun s hs ↦ hwf.node_ok s hs) (fun _ ↦ χ₀) hF
      (fun s _ ↦ hχsupp)
    (Analysis.cn (n + m) χ₀) L 1 K.P hA0 hL0 zero_le_one (by linarith) hrowsχ
    (fun i' hi1 hi2 s hs ↦ by simpa using hpath i' hi1 hi2 s hs) b hb k (by omega) t ht i
  simp only [mul_one, one_pow] at hrow
  have hbnd0 : 0 ≤ C * Analysis.cn (n + m) χ₀ * ((1 + 2 ^ (n + m + 2) * K.P) ^ n) ^ 2 * L ^ b := by
    positivity
  have hk' : Analysis.cnorm k ψ ≤ ENNReal.ofReal Cψ :=
    (Kit.integral_iteratedDerivWithin_comm_aux_mono hk ψ).trans hCψ
  obtain ⟨-, hglobk⟩ := time_rates_force_corr_ring_s_pot_8_aux_globalize_rows hab hH hψ
      hψc hψS k hCψ0 hk'
    (fun s x ↦ KN Kop (B.xc s) χ₀ x i) hJi
  have h := hglobk b t ht _ hbnd0 hrow
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have h2k : (2 : ℝ) ^ k ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hk
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2k hCψ0) hbnd0
  linarith [this]

end Layer
end Ring
end EulerBlowup
