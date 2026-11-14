/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.SmoothODE
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Original.Layer.TimeRates.T3.PhaseRows

/-!
# Time rows of the local velocity

Defines the double phase convolution `phaseConv2`, the size of the time derivatives of a product of
two envelopes. Bounds the time derivatives of the parts of the local velocity of a packet
(`timeRows_structure`), the time version of `exists_cnormV_vParts_le`, and of the model velocity
`uMpres` of a vorticity presentation (`timeRows_uM_coef`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The double sum `∑_(i + i' ≤ n) G1 i t G2 i' t Θ ^ (n - i - i')`, the size of the `n`-th time
derivative of a product of two envelopes with rows `G1`, `G2` and a phase factor whose `k`-th time
derivative costs `Θ ^ k`. -/
@[expose] def phaseConv2 (G1 G2 : ℕ → ℝ → ℝ) (Θ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ i' ∈ Finset.range (n + 1 - i), G1 i t * G2 i' t * Θ ^ (n - i - i')

/-- For nonnegative rows and `0 ≤ Θ ≤ ρ`, the Leibniz sum
`∑_i n.choose i · phaseConv G ρ i t Θ ^ (n - i)` is at most `2 ^ n phaseConv G ρ n t`. It absorbs
the time derivatives of the phase gradient into the rows of the amplitude. -/
theorem timeRows_structure_aux_conv (G : ℕ → ℝ → ℝ) (ρ Θ t : ℝ) (n : ℕ) (hΘ : 0 ≤ Θ) (hΘρ : Θ ≤ ρ)
    (hG : ∀ i ≤ n, 0 ≤ G i t) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (phaseConv G ρ i t * Θ ^ (n - i)) ≤
      2 ^ n * phaseConv G ρ n t := by
  have hρ : 0 ≤ ρ := hΘ.trans hΘρ
  have hterm : ∀ i ∈ Finset.range (n + 1), phaseConv G ρ i t * Θ ^ (n - i) ≤ phaseConv G ρ n t := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnn : ∀ i' ∈ Finset.range (n + 1), 0 ≤ G i' t * ρ ^ (n - i') :=
      fun i' hi' ↦ mul_nonneg (hG i' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')))
        (pow_nonneg hρ _)
    unfold phaseConv
    calc (∑ i' ∈ Finset.range (i + 1), G i' t * ρ ^ (i - i')) * Θ ^ (n - i)
        ≤ (∑ i' ∈ Finset.range (i + 1), G i' t * ρ ^ (i - i')) * ρ ^ (n - i) := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΘ hΘρ _) ?_
          exact Finset.sum_nonneg fun i' hi' ↦
            mul_nonneg (hG i' ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')).trans hin))
              (pow_nonneg hρ _)
      _ = ∑ i' ∈ Finset.range (i + 1), G i' t * ρ ^ (n - i') := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i' hi' ↦ ?_
          have hi'i : i' ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ ∑ i' ∈ Finset.range (n + 1), G i' t * ρ ^ (n - i') :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i' hi' _ ↦
            hnn i' hi'
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (phaseConv G ρ i t * Θ ^ (n - i))
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * phaseConv G ρ n t :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hterm i hi) (by positivity)
    _ = 2 ^ n * phaseConv G ρ n t := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose n

/-- If every member of a family is supported in the ball of radius `ℓ'`, each time derivative of the
family is supported in the closed ball of that radius. -/
theorem timeRows_structure_aux_tsupp (F : ℝ → R2 → ℝ) {J : Set ℝ} {ℓ' : ℝ}
    (hsupp : ∀ s ∈ J, tsupport (F s) ⊆ Metric.ball (0 : R2) ℓ') (n : ℕ) {t : ℝ} (ht : t ∈ J) :
    tsupport (fun x ↦ iteratedDerivWithin n (fun s ↦ F s x) J t) ⊆
      Metric.closedBall (0 : R2) ℓ' := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  by_contra hx'
  refine hx (iteratedDerivWithin_eq_zero_of_eqOn_zero ht n fun s hs ↦ ?_)
  exact image_eq_zero_of_notMem_tsupport fun h' ↦
      hx' (Metric.ball_subset_closedBall (hsupp s hs h'))

/-- A function supported in the closed ball of radius `ℓ'` whose derivatives up to order `j` are at
most `B` on the ball of radius `2ℓ'` has them at most `B` everywhere. -/
theorem timeRows_structure_aux_glob {f : R2 → ℝ} {j : ℕ} {B ℓ' : ℝ} (hB : 0 ≤ B) (hℓ : 0 < ℓ')
    (hsupp : tsupport f ⊆ Metric.closedBall (0 : R2) ℓ')
    (h : ∀ w : List (Fin 2), w.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w f y| ≤ B) :
    ∀ w : List (Fin 2), w.length ≤ j → ∀ x, |iteratedPartialDeriv w f x| ≤ B := by
  intro w hw x
  by_cases hx : x ∈ Metric.ball (0 : R2) (2 * ℓ')
  · exact h w hw x hx
  · have hx' : x ∉ tsupport (iteratedPartialDeriv w f) := fun h' ↦
      hx (Metric.closedBall_subset_ball (by linarith)
        (hsupp ((tsupport_iteratedPartialDeriv_subset w _) h')))
    rw [image_eq_zero_of_notMem_tsupport hx', abs_zero]; exact hB

/-- The `C^j` norm of a product `f T`, where `f` is supported in the closed ball of radius `ℓ'` with
derivatives at most `A λ ^ |u|` on the ball of radius `2ℓ'` and `T` has derivatives at most
`Kt μ ^ |v|` there with `1 ≤ μ ≤ λ`, is at most `2 ^ j A Kt λ ^ j`. -/
private theorem timeRows_structure_aux_prod (j : ℕ) (f T : R2 → ℝ) (ℓ' A Kt lam μ : ℝ)
    (hf : ContDiff ℝ ∞ f) (hsupp : tsupport f ⊆ Metric.closedBall (0 : R2) ℓ') (hℓ : 0 < ℓ')
    (hT : ContDiff ℝ (⊤ : ℕ∞) T) (hA : 0 ≤ A) (hKt : 0 ≤ Kt) (hμ : 1 ≤ μ) (hμl : μ ≤ lam)
    (hfb : ∀ u : List (Fin 2), u.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv u f y| ≤ A * lam ^ u.length)
    (hTb : ∀ v : List (Fin 2), v.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v T y| ≤ Kt * μ ^ v.length) :
    Analysis.cnorm j (fun x ↦ f x * T x) ≤ ENNReal.ofReal (2 ^ j * A * Kt * lam ^ j) := by
  have hlam1 : 1 ≤ lam := hμ.trans hμl
  have hμ0 : 0 ≤ μ := by linarith
  have hfs : ∀ m : ℕ, ContDiff ℝ m f := contDiff_infty.mp hf
  have hTs : ∀ m : ℕ, ContDiff ℝ m T := contDiff_infty.mp hT
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  have hM : ∀ u v : List (Fin 2), u.length + v.length ≤ w.length →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv u f y| * |iteratedPartialDeriv v T y| ≤ A * Kt * lam ^ w.length := by
    intro u v huv y hy
    have h1 := hfb u (by omega) y hy
    have h2 := hTb v (by omega) y hy
    have h3 : μ ^ v.length ≤ lam ^ v.length := pow_le_pow_left₀ hμ0 hμl _
    have h4 : lam ^ u.length * lam ^ v.length ≤ lam ^ w.length := by
      rw [← pow_add]; exact pow_le_pow_right₀ hlam1 huv
    calc |iteratedPartialDeriv u f y| * |iteratedPartialDeriv v T y|
        ≤ (A * lam ^ u.length) * (Kt * μ ^ v.length) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ ≤ (A * lam ^ u.length) * (Kt * lam ^ v.length) := by gcongr
      _ = A * Kt * (lam ^ u.length * lam ^ v.length) := by ring
      _ ≤ A * Kt * lam ^ w.length := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hgoal : (2 : ℝ) ^ w.length * (A * Kt * lam ^ w.length) ≤ 2 ^ j * A * Kt * lam ^ j := by
    have h1 : (2 : ℝ) ^ w.length ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hw
    have h2 : lam ^ w.length ≤ lam ^ j := pow_le_pow_right₀ hlam1 hw
    calc (2 : ℝ) ^ w.length * (A * Kt * lam ^ w.length) ≤ 2 ^ j * (A * Kt * lam ^ j) := by gcongr
      _ = 2 ^ j * A * Kt * lam ^ j := by ring
  by_cases hx : x ∈ Metric.ball (0 : R2) (2 * ℓ')
  · exact (Analysis.abs_iteratedPartialDeriv_mul_le_of_prod (Metric.ball (0 : R2) (2 * ℓ')) w f T _
        (hfs _) (hTs _) hM x hx).trans hgoal
  · have hx' : x ∉ tsupport (iteratedPartialDeriv w (fun y ↦ f y * T y)) := fun h' ↦
      hx (Metric.closedBall_subset_ball (by linarith)
        (hsupp ((tsupport_iteratedPartialDeriv_subset w _).trans
        (tsupport_mul_subset_left (f := f) (g := T)) h')))
    rw [image_eq_zero_of_notMem_tsupport hx', abs_zero]
    exact le_trans (by positivity) hgoal

/-- Bounds the `C^j` norm of the `n`-th time derivative of a vector field by the bounds of its two
components. -/
private theorem timeRows_structure_aux_vec (v : ℝ → R2 → R2) (f0 f1 : ℝ → R2 → ℝ) {J : Set ℝ}
    {t : ℝ} {n : ℕ}
    (hJ : UniqueDiffOn ℝ J) (ht : t ∈ J) (h0 : ∀ s x, v s x 0 = f0 s x)
    (h1 : ∀ s x, v s x 1 = f1 s x)
    (hc0 : ∀ x, ContDiffWithinAt ℝ n (fun s ↦ f0 s x) J t)
    (hc1 : ∀ x, ContDiffWithinAt ℝ n (fun s ↦ f1 s x) J t)
    {j : ℕ} {B : ℝ≥0∞}
    (hb0 : Analysis.cnorm j (fun x ↦ iteratedDerivWithin n (fun s ↦ f0 s x) J t) ≤ B)
    (hb1 : Analysis.cnorm j (fun x ↦ iteratedDerivWithin n (fun s ↦ f1 s x) J t) ≤ B) :
    cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ v s x) J t) ≤ B := by
  have e0 : ∀ x, (fun s ↦ v s x 0) = fun s ↦ f0 s x := fun x ↦ funext fun s ↦ h0 s x
  have e1 : ∀ x, (fun s ↦ v s x 1) = fun s ↦ f1 s x := fun x ↦ funext fun s ↦ h1 s x
  have hcv : ∀ x, ContDiffWithinAt ℝ n (fun s ↦ v s x) J t := fun x ↦
    contDiffWithinAt_euclidean.2
      (Fin.forall_fin_two.2 ⟨by rw [e0 x]; exact hc0 x, by rw [e1 x]; exact hc1 x⟩)
  have c0 : (fun x ↦ iteratedDerivWithin n (fun s ↦ v s x) J t 0) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ f0 s x) J t := by
    funext x; rw [← e0 x]
    exact (timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) (hcv x) hJ ht).symm
  have c1 : (fun x ↦ iteratedDerivWithin n (fun s ↦ v s x) J t 1) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ f1 s x) J t := by
    funext x; rw [← e1 x]
    exact (timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) (hcv x) hJ ht).symm
  unfold cnormV
  rw [c0, c1]
  exact max_le hb0 hb1

/-- Time rows of `c F ∂ᵢX`, the shape of the parts `vParS` and `vParC` along the rotated phase
gradient. If `F` is supported in the ball of radius `ℓ'` and the `m`-th time derivatives of `F` have
derivatives at most `A m λ ^ |u|` on the ball of radius `2ℓ'`, the `n`-th time derivative of
`c F ∂ᵢX` is smooth in time and has `C^j` norm at most
`2 ^ j |c| (2γ + CX + Ξ₀) λ ^ j ∑_m n.choose m · A m Θ ^ (n - m)`. -/
private theorem timeRows_structure_aux_par {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ) (M : ℕ)
    (γ CX ℓ' Ξ₀ μ Θ : ℝ)
    (jm : ℕ) (hX : ∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ')
    (hXt : PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ)
    (lam : ℝ) (hμl : μ ≤ lam) (F : ℝ → R2 → ℝ) (hFs : EnvSmooth (Icc a b) F)
    (hFsupp : ∀ s ∈ Icc a b, tsupport (F s) ⊆ Metric.ball (0 : R2) ℓ') {n : ℕ} (hn : n ≤ jm) {t : ℝ}
    (ht : t ∈ Icc a b) (j : ℕ) (A : ℕ → ℝ) (hA : ∀ m ≤ n, 0 ≤ A m)
    (hFb : ∀ m ≤ n, ∀ u : List (Fin 2), u.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin m (fun s ↦ F s x) (Icc a b) t) y| ≤
          A m * lam ^ u.length)
    (c : ℝ) (i : Fin 2) :
    (∀ x, ContDiffWithinAt ℝ n (fun s ↦
          (c * F s x) * iteratedPartialDeriv [i] (X s) x) (Icc a b) t) ∧
    Analysis.cnorm j (fun x ↦ iteratedDerivWithin n (fun s ↦
          (c * F s x) * iteratedPartialDeriv [i] (X s) x) (Icc a b) t) ≤
      ENNReal.ofReal (2 ^ j * |c| * (2 * γ + CX + Ξ₀) * lam ^ j *
        ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (A m * Θ ^ (n - m))) := by
  obtain ⟨hXs, hΞ₀, hμ, hΘ, hrows⟩ := hXt
  have hph := hX t ht
  have hγ := hph.one_le_γ
  have hCX := hph.CX_pos
  have hℓ := hph.ℓ'_pos
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hlam0 : 0 ≤ lam := by linarith
  have hcF : EnvSmooth (Icc a b) (fun s x ↦ c * F s x) := contDiffOn_const.mul hFs
  have hT : EnvSmooth (Icc a b) (fun s x ↦ iteratedPartialDeriv [i] (X s) x) :=
    (Kit.iterPartial_slice_contDiffOn X a b hXs [i]).1
  have hcFx : ∀ x, ContDiffOn ℝ ∞ (fun s ↦ c * F s x) (Icc a b) := fun x ↦
    timeRows_mul_fun_aux_tslice hab _ hcF x
  have hTx : ∀ x, ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv [i] (X s) x) (Icc a b) := fun x ↦
    timeRows_mul_fun_aux_tslice hab _ hT x
  have hFx : ∀ x, ContDiffOn ℝ ∞ (fun s ↦ F s x) (Icc a b) :=
    fun x ↦ timeRows_mul_fun_aux_tslice hab _ hFs x
  refine ⟨fun x ↦ (((hcFx x).mul (hTx x)) t ht).of_le (by exact_mod_cast le_top), ?_⟩
  have hFmS : ∀ m, ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin m (fun s ↦ F s x) (Icc a b) t) :=
    fun m ↦ timeRows_mul_fun_aux_xsmooth hab F hFs m t ht
  have hTmS : ∀ m, ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin m (fun s ↦ iteratedPartialDeriv [i] (X s) x) (Icc a b) t) :=
    fun m ↦ timeRows_mul_fun_aux_xsmooth hab _ hT m t ht
  have hLeib :
      (fun x ↦ iteratedDerivWithin n (fun s ↦
        (c * F s x) * iteratedPartialDeriv [i] (X s) x) (Icc a b) t) =
      fun x ↦ ∑ m ∈ Finset.range (n + 1),
        ((n.choose m : ℝ) * c * iteratedDerivWithin m (fun s ↦ F s x) (Icc a b) t) *
          iteratedDerivWithin (n - m) (fun s ↦ iteratedPartialDeriv [i] (X s) x) (Icc a b) t := by
    funext x
    have h1 : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ c * F s x) (Icc a b) t :=
      ((hcFx x) t ht).of_le (by exact_mod_cast le_top)
    have h2 : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ iteratedPartialDeriv [i] (X s) x) (Icc a b) t :=
      ((hTx x) t ht).of_le (by exact_mod_cast le_top)
    have hmul := iteratedDerivWithin_mul ht hU h1 h2
    have hfg : (fun s ↦ (c * F s x) * iteratedPartialDeriv [i] (X s) x) =
        (fun s ↦ c * F s x) * (fun s ↦ iteratedPartialDeriv [i] (X s) x) := rfl
    rw [hfg, hmul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h3 : ContDiffWithinAt ℝ (m : ℕ) (fun s ↦ F s x) (Icc a b) t :=
      ((hFx x) t ht).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_const_mul ht hU c h3]
    ring
  have hTb : ∀ (m : ℕ), m ≤ n → ∀ v : List (Fin 2), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin m (fun s ↦ iteratedPartialDeriv [i] (X s) x) (Icc a b) t) y| ≤
        (2 * γ + CX + Ξ₀) * Θ ^ m * μ ^ v.length := by
    intro m hm v y hy
    have hcomm :
        (fun x ↦ iteratedDerivWithin m (fun s ↦ iteratedPartialDeriv [i] (X s) x) (Icc a b) t) =
        iteratedPartialDeriv [i] (fun x ↦ iteratedDerivWithin m (fun s ↦ X s x) (Icc a b) t) :=
      funext fun x ↦ timeRows_Xt_aux_comm hab [i] X hXs m t ht x
    rw [hcomm, ← Analysis.iterPartial_append]
    have hμv : 1 ≤ μ ^ v.length := one_le_pow₀ hμ
    have hΘm : 1 ≤ Θ ^ m := one_le_pow₀ hΘ
    rcases Nat.eq_zero_or_pos m with hm0 | hm1
    · subst hm0
      have e0 : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ X s x) (Icc a b) t) = X t := by rfl
      rw [e0]
      have hb := (abs_iteratedPartialDeriv_phase_le (X t) M γ CX ℓ' hph).2 (v ++ [i]) (by simp) y hy
      refine hb.trans ?_
      calc 2 * γ + CX = (2 * γ + CX) * 1 * 1 := by ring
        _ ≤ (2 * γ + CX + Ξ₀) * Θ ^ 0 * μ ^ v.length := by nlinarith
    · have hb := hrows m hm1 (hm.trans hn) t ht (v ++ [i]) y hy
      have hlen : (v ++ [i]).length - 1 = v.length := by simp
      rw [hlen] at hb
      refine hb.trans ?_
      calc Ξ₀ * μ ^ v.length * Θ ^ m = Ξ₀ * (Θ ^ m * μ ^ v.length) := by ring
        _ ≤ (2 * γ + CX + Ξ₀) * (Θ ^ m * μ ^ v.length) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (2 * γ + CX + Ξ₀) * Θ ^ m * μ ^ v.length := by ring
  have hterm : ∀ m ∈ Finset.range (n + 1),
      Analysis.cnormOn univ j (fun x ↦
        ((n.choose m : ℝ) * c * iteratedDerivWithin m (fun s ↦ F s x) (Icc a b) t) *
          iteratedDerivWithin (n - m) (fun s ↦ iteratedPartialDeriv [i] (X s) x) (Icc a b) t) ≤
        ENNReal.ofReal (2 ^ j * ((n.choose m : ℝ) * |c| * A m) *
          ((2 * γ + CX + Ξ₀) * Θ ^ (n - m)) * lam ^ j) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hAm := hA m hmn
    rw [Analysis.cnormOn_univ]
    refine timeRows_structure_aux_prod j
      (fun x ↦ (n.choose m : ℝ) * c * iteratedDerivWithin m (fun s ↦ F s x) (Icc a b) t)
      (fun x ↦ iteratedDerivWithin (n - m) (fun s ↦ iteratedPartialDeriv [i] (X s) x) (Icc a b) t)
      ℓ' ((n.choose m : ℝ) * |c| * A m) ((2 * γ + CX + Ξ₀) * Θ ^ (n - m)) lam μ
      (contDiff_const.mul (hFmS m)) ?_ hℓ (hTmS (n - m)) (by positivity)
        (by positivity) hμ hμl ?_ ?_
    · exact (tsupport_mul_subset_right (f := fun _ ↦ (n.choose m : ℝ) * c)
        (g := fun x ↦ iteratedDerivWithin m (fun s ↦ F s x) (Icc a b) t)).trans
        (timeRows_structure_aux_tsupp F hFsupp m ht)
    · intro u hu y hy
      rw [Analysis.iterPartial_const_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc (n.choose m : ℝ) * |c| *
            |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin m (fun s ↦ F s x) (Icc a b) t) y|
          ≤ (n.choose m : ℝ) * |c| * (A m * lam ^ u.length) :=
            mul_le_mul_of_nonneg_left (hFb m hmn u hu y hy) (by positivity)
        _ = (n.choose m : ℝ) * |c| * A m * lam ^ u.length := by ring
    · intro v _ y hy
      exact hTb (n - m) (Nat.sub_le n m) v y hy
  have hsm : ∀ m ∈ Finset.range (n + 1), ContDiffOn ℝ ∞
      (fun x ↦ ((n.choose m : ℝ) * c * iteratedDerivWithin m (fun s ↦ F s x) (Icc a b) t) *
          iteratedDerivWithin (n - m) (fun s ↦ iteratedPartialDeriv [i] (X s) x)
            (Icc a b) t) univ :=
    fun m _ ↦ ((contDiff_const.mul (hFmS m)).mul (hTmS (n - m))).contDiffOn
  rw [hLeib, ← Analysis.cnormOn_univ]
  have hsum := Evolution.cnormOn_sum_le isOpen_univ (Finset.range (n + 1))
    (fun m x ↦ ((n.choose m : ℝ) * c * iteratedDerivWithin m (fun s ↦ F s x) (Icc a b) t) *
        iteratedDerivWithin (n - m) (fun s ↦ iteratedPartialDeriv [i] (X s) x) (Icc a b) t)
    hsm (fun m ↦ 2 ^ j * ((n.choose m : ℝ) * |c| * A m) *
      ((2 * γ + CX + Ξ₀) * Θ ^ (n - m)) * lam ^ j)
    (fun m hm ↦ by have := hA m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)); positivity) hterm
  refine hsum.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Time rows of `c ∂ᵢF`, the shape of the parts `vPerpS` and `vPerpC` that differentiate the
amplitude. For `F` supported in the ball of radius `ℓ'` whose `n`-th time derivative has derivatives
up to order `j + 1` at most `B` on the ball of radius `2ℓ'`, the `n`-th time derivative of `c ∂ᵢF`
has `C^j` norm at most `|c| B`. -/
private theorem timeRows_structure_aux_perp {a b : ℝ} (hab : a < b) (F : ℝ → R2 → ℝ)
    (hFs : EnvSmooth (Icc a b) F)
    {ℓ' : ℝ} (hℓ : 0 < ℓ') (hFsupp : ∀ s ∈ Icc a b, tsupport (F s) ⊆ Metric.ball (0 : R2) ℓ')
    (j n : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b) {B : ℝ} (hB : 0 ≤ B)
    (hFb : ∀ w : List (Fin 2), w.length ≤ j + 1 → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ F s x) (Icc a b) t) y| ≤ B)
    (c : ℝ) (i : Fin 2) :
    (∀ x, ContDiffWithinAt ℝ n (fun s ↦ c * iteratedPartialDeriv [i] (F s) x) (Icc a b) t) ∧
    Analysis.cnorm j (fun x ↦ iteratedDerivWithin n (fun s ↦
          c * iteratedPartialDeriv [i] (F s) x) (Icc a b) t) ≤
      ENNReal.ofReal (|c| * B) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hT : EnvSmooth (Icc a b) (fun s x ↦ iteratedPartialDeriv [i] (F s) x) :=
    (Kit.iterPartial_slice_contDiffOn F a b hFs [i]).1
  have hTx : ∀ x, ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv [i] (F s) x) (Icc a b) := fun x ↦
    timeRows_mul_fun_aux_tslice hab _ hT x
  have hcT : ∀ x, ContDiffOn ℝ ∞ (fun s ↦ c * iteratedPartialDeriv [i] (F s) x) (Icc a b) := fun x ↦
    contDiffOn_const.mul (hTx x)
  refine ⟨fun x ↦ ((hcT x) t ht).of_le (by exact_mod_cast le_top), ?_⟩
  have e :
      (fun x ↦ iteratedDerivWithin n (fun s ↦ c * iteratedPartialDeriv [i] (F s) x) (Icc a b) t) =
      fun x ↦ c * iteratedPartialDeriv [i] (fun y ↦
        iteratedDerivWithin n (fun s ↦ F s y) (Icc a b) t) x := by
    funext x
    have h1 : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ iteratedPartialDeriv [i] (F s) x) (Icc a b) t :=
      ((hTx x) t ht).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_const_mul ht hU c h1, timeRows_Xt_aux_comm hab [i] F hFs n t ht x]
  rw [e]
  exact cnorm_const_mul_pd_le c i
    (timeRows_structure_aux_glob hB hℓ (timeRows_structure_aux_tsupp F hFsupp n ht) hFb)

/-- For a jointly smooth phase family with `PhaseHyp` and a jointly smooth envelope family supported
in the ball of radius `ℓ'`, the real and imaginary parts of the partial sum `parAK` and every
component of `vParS`, `vParC`, `vPerpS` and `vPerpC` are jointly smooth in time and space. -/
theorem timeRows_structure_aux_smooth {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ)
    (M : ℕ) (γ CX ℓ' : ℝ)
    (hX : ∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') (hXs : EnvSmooth (Icc a b) X)
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : ℝ → R2 → ℝ) (hg : EnvSmooth (Icc a b) g)
    (hsupp : ∀ t ∈ Icc a b, tsupport (g t) ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) :
    EnvSmooth (Icc a b) (fun s x ↦ (parAK N (phiL l (X s)) (g s) K x).re) ∧
    EnvSmooth (Icc a b) (fun s x ↦ (parAK N (phiL l (X s)) (g s) K x).im) ∧
    ∀ k : Fin 2, EnvSmooth (Icc a b) (fun s x ↦ vParS N l (X s) (g s) K x k) ∧
      EnvSmooth (Icc a b) (fun s x ↦ vParC N l (X s) (g s) K x k) ∧
      EnvSmooth (Icc a b) (fun s x ↦ vPerpS N l (X s) (g s) K x k) ∧
      EnvSmooth (Icc a b) (fun s x ↦ vPerpC N l (X s) (g s) K x k) := by
  have hA := fun k ↦ timeRows_parA_smooth hab X M γ CX ℓ' hX hXs N hN l hl g hg hsupp k
  have eR : (fun s x ↦ (parAK N (phiL l (X s)) (g s) K x).re) =
      fun s x ↦ ∑ k ∈ Finset.range (K + 1), (parA N (phiL l (X s)) (g s) k x).re := by
    funext s x; unfold parAK; exact Complex.re_sum _ _
  have eI : (fun s x ↦ (parAK N (phiL l (X s)) (g s) K x).im) =
      fun s x ↦ ∑ k ∈ Finset.range (K + 1), (parA N (phiL l (X s)) (g s) k x).im := by
    funext s x; unfold parAK; exact Complex.im_sum _ _
  have hR : EnvSmooth (Icc a b) (fun s x ↦ (parAK N (phiL l (X s)) (g s) K x).re) := by
    rw [eR]; exact ContDiffOn.sum fun k _ ↦ (hA k).1
  have hI : EnvSmooth (Icc a b) (fun s x ↦ (parAK N (phiL l (X s)) (g s) K x).im) := by
    rw [eI]; exact ContDiffOn.sum fun k _ ↦ (hA k).2.1
  have hP : ∀ ψ : ℝ → R2 → ℝ, EnvSmooth (Icc a b) ψ →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ perpGrad (ψ z.1) z.2) (Icc a b ×ˢ univ) := by
    intro ψ hψ
    have h0 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd 0 (ψ z.1) z.2) (Icc a b ×ˢ univ) :=
      (Kit.iterPartial_slice_contDiffOn ψ a b hψ [0]).1
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd 1 (ψ z.1) z.2) (Icc a b ×ˢ univ) :=
      (Kit.iterPartial_slice_contDiffOn ψ a b hψ [1]).1
    unfold perpGrad
    exact (h1.neg.smul contDiffOn_const).add (h0.smul contDiffOn_const)
  have hRz : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (parAK N (phiL l (X z.1)) (g z.1) K z.2).re)
      (Icc a b ×ˢ univ) := hR
  have hIz : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (parAK N (phiL l (X z.1)) (g z.1) K z.2).im)
      (Icc a b ×ˢ univ) := hI
  refine ⟨hR, hI, fun k ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      ((-(N * l * (parAK N (phiL l (X z.1)) (g z.1) K z.2).re)) • perpGrad (X z.1) z.2) k)
        (Icc a b ×ˢ univ)
    exact contDiffOn_euclidean.1 ((contDiffOn_const.mul hRz).neg.smul (hP X hXs)) k
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      ((-(N * l * (parAK N (phiL l (X z.1)) (g z.1) K z.2).im)) • perpGrad (X z.1) z.2) k)
        (Icc a b ×ˢ univ)
    exact contDiffOn_euclidean.1 ((contDiffOn_const.mul hIz).neg.smul (hP X hXs)) k
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      (-perpGrad (fun y ↦ (parAK N (phiL l (X z.1)) (g z.1) K y).im) z.2) k) (Icc a b ×ˢ univ)
    exact contDiffOn_euclidean.1 (hP _ hI).neg k
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      (perpGrad (fun y ↦ (parAK N (phiL l (X z.1)) (g z.1) K y).re) z.2) k) (Icc a b ×ˢ univ)
    exact contDiffOn_euclidean.1 (hP _ hR) k

/-- The components of `-(N l A) ∇^⊥ψ`, `-∇^⊥A` and `∇^⊥A` written with the partial derivatives `∂₀`,
`∂₁`. -/
private theorem timeRows_structure_aux_comps (N : ℝ) (l : ℕ) (A ψ : R2 → ℝ) (x : R2) :
    ((-(N * l * A x)) • perpGrad ψ x) 0 = (N * l * A x) * iteratedPartialDeriv [1] ψ x ∧
    ((-(N * l * A x)) • perpGrad ψ x) 1 = (-(N * l) * A x) * iteratedPartialDeriv [0] ψ x ∧
    (-perpGrad A x) 0 = (1 : ℝ) * iteratedPartialDeriv [1] A x ∧
    (-perpGrad A x) 1 = (-1 : ℝ) * iteratedPartialDeriv [0] A x ∧
    (perpGrad A x) 0 = (-1 : ℝ) * iteratedPartialDeriv [1] A x ∧
    (perpGrad A x) 1 = (1 : ℝ) * iteratedPartialDeriv [0] A x := by
  have hpd : ∀ (i : Fin 2) (f : R2 → ℝ), pd i f x = iteratedPartialDeriv [i] f x := fun _ _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold perpGrad; simp [e, hpd])

/-- The arithmetic of `timeRows_structure` for the parts along the rotated phase gradient. With
`|c| = N l` and amplitude rows `(K + 1) C₁ (γ + CX + Ξ₀) ^ e₁ phaseConv G (μ Θ) m t / (N l)²`, the
bound of `timeRows_structure_aux_par` is at most
`2 ^ (imax + jm + 2) (imax + 1)² C₁ (γ + CX + Ξ₀) ^ (e₁ + 1) phaseConv G (μ Θ) n t / (N l) λ ^ j`.
-/
private theorem timeRows_structure_aux_parR {imax jm j n K e₁ : ℕ} (hj : j ≤ imax) (hn : n ≤ jm)
    (hK : K ≤ imax)
    {C₁ γ CX Ξ₀ N l lam μ Θ : ℝ} (G : ℕ → ℝ → ℝ) (t : ℝ) (hC₁ : 0 ≤ C₁) (hγ : 1 ≤ γ) (hCX : 0 < CX)
    (hΞ₀ : 1 ≤ Ξ₀) (hNl : 0 < N * l) (hlam : 0 ≤ lam) (hμ : 1 ≤ μ) (hΘ : 1 ≤ Θ)
    (hG : ∀ i ≤ n, 0 ≤ G i t)
    {c : ℝ} (hc : |c| = N * l) :
    2 ^ j * |c| * (2 * γ + CX + Ξ₀) * lam ^ j *
        ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) *
          ((K + 1) * (C₁ * (γ + CX + Ξ₀) ^ e₁ *
            (phaseConv G (μ * Θ) m t / (N * l) ^ 2)) * Θ ^ (n - m)) ≤
      2 ^ (imax + jm + 2) * (imax + 1) ^ 2 * C₁ * (γ + CX + Ξ₀) ^ (e₁ + 1) *
        (phaseConv G (μ * Θ) n t / (N * l) * lam ^ j) := by
  have hΘ0 : 0 ≤ Θ := by linarith
  have hμΘ : 0 ≤ μ * Θ := mul_nonneg (by linarith) hΘ0
  have hΘρ : Θ ≤ μ * Θ := le_mul_of_one_le_left hΘ0 hμ
  have hPn : 0 ≤ phaseConv G (μ * Θ) n t := by
    unfold phaseConv
    exact Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hG i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (pow_nonneg hμΘ _)
  have hKI : (K : ℝ) + 1 ≤ (imax + 1) ^ 2 := by
    have h1 : (K : ℝ) + 1 ≤ imax + 1 := by exact_mod_cast (by omega : K + 1 ≤ imax + 1)
    nlinarith
  have hcore : 0 ≤ C₁ * (phaseConv G (μ * Θ) n t / (N * l) * lam ^ j) := by positivity
  have h2pow : (2 : ℝ) ^ j * 2 ^ n * (K + 1) * 2 ≤ 2 ^ (imax + jm + 2) * (imax + 1) ^ 2 := by
    have h2j : (2 : ℝ) ^ j ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hj
    have h2n : (2 : ℝ) ^ n ≤ 2 ^ jm := pow_le_pow_right₀ (by norm_num) hn
    have h3 : (2 : ℝ) ^ j * 2 ^ n * (K + 1) ≤ 2 ^ imax * 2 ^ jm * (imax + 1) ^ 2 :=
      mul_le_mul (mul_le_mul h2j h2n (by positivity) (by positivity)) hKI (by positivity)
        (by positivity)
    have h4 : (0 : ℝ) ≤ 2 ^ j * 2 ^ n * (K + 1) := by positivity
    calc (2 : ℝ) ^ j * 2 ^ n * (K + 1) * 2 ≤ 2 ^ imax * 2 ^ jm * (imax + 1) ^ 2 * 4 := by nlinarith
      _ = 2 ^ (imax + jm + 2) * (imax + 1) ^ 2 := by ring
  rw [hc]
  have hS : ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) *
        ((K + 1) * (C₁ * (γ + CX + Ξ₀) ^ e₁ *
          (phaseConv G (μ * Θ) m t / (N * l) ^ 2)) * Θ ^ (n - m)) =
      ((K + 1) * C₁ * (γ + CX + Ξ₀) ^ e₁ / (N * l) ^ 2) *
        ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (phaseConv G (μ * Θ) m t * Θ ^ (n - m)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hconv := timeRows_structure_aux_conv G (μ * Θ) Θ t n hΘ0 hΘρ hG
  rw [hS]
  calc 2 ^ j * (N * l) * (2 * γ + CX + Ξ₀) * lam ^ j *
        (((K + 1) * C₁ * (γ + CX + Ξ₀) ^ e₁ / (N * l) ^ 2) *
        ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (phaseConv G (μ * Θ) m t * Θ ^ (n - m)))
      ≤ 2 ^ j * (N * l) * (2 * γ + CX + Ξ₀) * lam ^ j *
        (((K + 1) * C₁ * (γ + CX + Ξ₀) ^ e₁ / (N * l) ^ 2) *
        (2 ^ n * phaseConv G (μ * Θ) n t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hconv (by positivity)) (by positivity)
    _ = (2 ^ j * 2 ^ n * (K + 1) * 2) * (((2 * γ + CX + Ξ₀) / 2) * (γ + CX + Ξ₀) ^ e₁) *
          (C₁ * (phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) := by grind
    _ ≤ (2 ^ (imax + jm + 2) * (imax + 1) ^ 2) * ((γ + CX + Ξ₀) * (γ + CX + Ξ₀) ^ e₁) *
          (C₁ * (phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) :=
        mul_le_mul (mul_le_mul h2pow (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (by positivity) (by positivity)) le_rfl hcore (by positivity)
    _ = 2 ^ (imax + jm + 2) * (imax + 1) ^ 2 * C₁ * (γ + CX + Ξ₀) ^ (e₁ + 1) *
          (phaseConv G (μ * Θ) n t / (N * l) * lam ^ j) := by ring

/-- The arithmetic of `timeRows_structure` for the parts that differentiate the amplitude: the bound
`|c| (K + 1) C₁ B ^ e₁ Pn / Nl² λ ^ (j + 1)` with `|c| = 1` is at most
`2 ^ (imax + jm + 2) (imax + 1)² C₁ B ^ (e₁ + 1) Pn / Nl (λ / Nl) λ ^ j`, the same constant as for
the parts along the rotated phase gradient. -/
private theorem timeRows_structure_aux_perpR {imax jm j K e₁ : ℕ} (hK : K ≤ imax)
    {C₁ B Nl lam Pn : ℝ} (hC₁ : 0 ≤ C₁)
    (hB : 1 ≤ B) (hNl : 0 < Nl) (hlam : 0 ≤ lam) (hPn : 0 ≤ Pn) {c : ℝ} (hc : |c| = 1) :
    |c| * ((K + 1) * (C₁ * B ^ e₁ * (Pn / Nl ^ 2 * lam ^ (j + 1)))) ≤
      2 ^ (imax + jm + 2) * (imax + 1) ^ 2 * C₁ * B ^ (e₁ + 1) *
        (Pn / Nl * (lam / Nl) * lam ^ j) := by
  rw [hc, one_mul]
  have e1 : (K + 1) * (C₁ * B ^ e₁ * (Pn / Nl ^ 2 * lam ^ (j + 1))) =
      (K + 1) * B ^ e₁ * (C₁ * (Pn / Nl * (lam / Nl) * lam ^ j)) := by ring
  have e2 : 2 ^ (imax + jm + 2) * (imax + 1) ^ 2 * C₁ * B ^ (e₁ + 1) *
      (Pn / Nl * (lam / Nl) * lam ^ j) =
      (2 ^ (imax + jm + 2) * (imax + 1) ^ 2) * (B * B ^ e₁) *
        (C₁ * (Pn / Nl * (lam / Nl) * lam ^ j)) := by ring
  rw [e1, e2]
  have hA' : (K : ℝ) + 1 ≤ 2 ^ (imax + jm + 2) * (imax + 1) ^ 2 := by
    have h1 : (1 : ℝ) ≤ 2 ^ (imax + jm + 2) := one_le_pow₀ (by norm_num)
    have h2 : (K : ℝ) + 1 ≤ imax + 1 := by exact_mod_cast (by omega : K + 1 ≤ imax + 1)
    nlinarith
  have hBe : B ^ e₁ ≤ B * B ^ e₁ := le_mul_of_one_le_left (by positivity) hB
  exact mul_le_mul (mul_le_mul hA' hBe (by positivity) (by positivity)) le_rfl (by positivity)
      (by positivity)

/-- Time rows of the parts of the local velocity, the time version of `exists_cnormV_vParts_le`.
For a phase family with `PhaseHyp` and phase time rows `Ξ₀, μ, Θ`, and an envelope family with time
rows `G` and `μ ≤ λ`, the `n`-th time derivatives of `vParS` and `vParC` are at most
`C (γ + CX + Ξ₀) ^ e phaseConv G (μ Θ) n t / (N l) λ ^ j` in `C^j`, and those of `vPerpS` and
`vPerpC` carry the extra factor `λ / (N l)`, for `n ≤ jm` and `j + 2K + 2 ≤ imax`. The constants
depend only on `jm` and `imax`. -/
theorem timeRows_structure : ∀ jm imax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam →
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ j K : ℕ, j + 2 * K + 2 ≤ imax →
        cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ vParS N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀) ^ e * (phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) ∧
        cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ vParC N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀) ^ e * (phaseConv G (μ * Θ) n t / (N * l) * lam ^ j)) ∧
        cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ vPerpS N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀) ^ e *
            (phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)) ∧
        cnormV j (fun x ↦ iteratedDerivWithin n (fun s ↦ vPerpC N l (X s) (g s) K x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀) ^ e *
            (phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ j)) := by
  intro jm imax
  obtain ⟨C₁, hC₁, e₁, hak⟩ := timeRows_parA jm imax
  refine ⟨2 ^ (imax + jm + 2) * (imax + 1) ^ 2 * C₁, by positivity, e₁ + 1, ?_⟩
  intro a b hab X M γ CX ℓ' Ξ₀ μ Θ hX hXt N hN l hl g G lam hE hμl n hn t ht j K hjK
  have hph := hX t ht
  have hγ := hph.one_le_γ
  have hCX := hph.CX_pos
  have hℓ := hph.ℓ'_pos
  have hXs := hXt.1
  have hΞ₀ := hXt.2.1
  have hμ := hXt.2.2.1
  have hΘ := hXt.2.2.2.1
  have hB1 : 1 ≤ γ + CX + Ξ₀ := by linarith
  have hNl : 0 < N * l := by positivity
  have hμΘ : 0 ≤ μ * Θ := mul_nonneg (by linarith) (by linarith)
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hE0 : ∀ s ∈ Icc a b, EnvHyp (g s) ℓ' (G 0 s) lam (N * l) imax := by
    intro s hs
    have h := hE.2 0 (Nat.zero_le _) s hs
    simpa only [iteratedDerivWithin_zero] using h
  have hEt := hE.2 n hn t ht
  have hlam1 := hEt.one_le_lam
  have hlam0 : 0 ≤ lam := by linarith
  have hq0 : 0 ≤ lam / (N * l) := div_nonneg hlam0 hNl.le
  have hq1 : lam / (N * l) ≤ 1 := (div_le_one hNl).2 hEt.lam_le
  have hG0 : ∀ m ≤ jm, 0 ≤ G m t := fun m hm ↦ (hE.2 m hm t ht).G0_nonneg
  have hP0 : ∀ m ≤ jm, 0 ≤ phaseConv G (μ * Θ) m t := by
    intro m hm; unfold phaseConv
    exact Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hG0 i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hm)) (pow_nonneg hμΘ _)
  have hPn := hP0 n hn
  have hgsupp : ∀ s ∈ Icc a b, tsupport (g s) ⊆ Metric.ball (0 : R2) ℓ' :=
    fun s hs ↦ (hE0 s hs).supp
  have hA := fun k ↦ timeRows_parA_smooth hab X M γ CX ℓ' hX hXs N hN l hl g hE.1 hgsupp k
  obtain ⟨hRs, hIs, -⟩ := timeRows_structure_aux_smooth hab X M γ CX ℓ' hX hXs N hN l hl
      g hE.1 hgsupp K
  have hAK := fun s (hs : s ∈ Icc a b) ↦
    contDiff_parAK_re_im (X s) M γ CX ℓ' (hX s hs) N hN l hl (g s) (hE0 s hs).smooth
      (hE0 s hs).supp K
  have hRsupp : ∀ s ∈ Icc a b,
      tsupport (fun x ↦ (parAK N (phiL l (X s)) (g s) K x).re) ⊆ Metric.ball (0 : R2) ℓ' :=
    fun s hs ↦ (hAK s hs).2.2.1.trans (hE0 s hs).supp
  have hIsupp : ∀ s ∈ Icc a b,
      tsupport (fun x ↦ (parAK N (phiL l (X s)) (g s) K x).im) ⊆ Metric.ball (0 : R2) ℓ' :=
    fun s hs ↦ (hAK s hs).2.2.2.1.trans (hE0 s hs).supp
  have hakS := hak hab X M γ CX ℓ' Ξ₀ μ Θ hX hXt N hN l hl g G lam hE hμl
  have hpt : ∀ m ≤ jm, ∀ j' : ℕ, j' + 2 * K ≤ imax → ∀ w : List (Fin 2), w.length ≤ j' →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w
          (fun x ↦ iteratedDerivWithin m (fun s ↦
            (parAK N (phiL l (X s)) (g s) K x).re) (Icc a b) t) y| ≤
          (K + 1) * (C₁ * (γ + CX + Ξ₀) ^ e₁ * (phaseConv G (μ * Θ) m t / (N * l) ^ 2 * lam ^ j')) ∧
      |iteratedPartialDeriv w
          (fun x ↦ iteratedDerivWithin m (fun s ↦
            (parAK N (phiL l (X s)) (g s) K x).im) (Icc a b) t) y| ≤
          (K + 1) * (C₁ * (γ + CX + Ξ₀) ^ e₁ *
            (phaseConv G (μ * Θ) m t / (N * l) ^ 2 * lam ^ j')) := by
    intro m hm j' hj' w hw y hy
    have hslR : ∀ k x, ContDiffWithinAt ℝ m (fun s ↦
        (parA N (phiL l (X s)) (g s) k x).re) (Icc a b) t :=
      fun k x ↦ ((timeRows_mul_fun_aux_tslice hab _ (hA k).1 x) t ht).of_le
        (by exact_mod_cast le_top)
    have hslI : ∀ k x, ContDiffWithinAt ℝ m (fun s ↦
        (parA N (phiL l (X s)) (g s) k x).im) (Icc a b) t :=
      fun k x ↦ ((timeRows_mul_fun_aux_tslice hab _ (hA k).2.1 x) t ht).of_le
        (by exact_mod_cast le_top)
    have eR :
        (fun x ↦ iteratedDerivWithin m (fun s ↦
          (parAK N (phiL l (X s)) (g s) K x).re) (Icc a b) t) =
        fun x ↦ ∑ k ∈ Finset.range (K + 1),
          iteratedDerivWithin m (fun s ↦ (parA N (phiL l (X s)) (g s) k x).re) (Icc a b) t := by
      funext x
      have e1 : (fun s ↦ (parAK N (phiL l (X s)) (g s) K x).re) =
          fun s ↦ ∑ k ∈ Finset.range (K + 1), (parA N (phiL l (X s)) (g s) k x).re := by
        funext s; unfold parAK; exact Complex.re_sum _ _
      rw [e1]
      exact iteratedDerivWithin_fun_sum (f := fun k s ↦ (parA N (phiL l (X s)) (g s) k x).re) ht hU
        (fun k _ ↦ hslR k x)
    have eI :
        (fun x ↦ iteratedDerivWithin m (fun s ↦
          (parAK N (phiL l (X s)) (g s) K x).im) (Icc a b) t) =
        fun x ↦ ∑ k ∈ Finset.range (K + 1),
          iteratedDerivWithin m (fun s ↦ (parA N (phiL l (X s)) (g s) k x).im) (Icc a b) t := by
      funext x
      have e1 : (fun s ↦ (parAK N (phiL l (X s)) (g s) K x).im) =
          fun s ↦ ∑ k ∈ Finset.range (K + 1), (parA N (phiL l (X s)) (g s) k x).im := by
        funext s; unfold parAK; exact Complex.im_sum _ _
      rw [e1]
      exact iteratedDerivWithin_fun_sum (f := fun k s ↦ (parA N (phiL l (X s)) (g s) k x).im) ht hU
        (fun k _ ↦ hslI k x)
    have hxR : ∀ k, ContDiff ℝ (⊤ : ℕ∞)
        (fun x ↦ iteratedDerivWithin m (fun s ↦
          (parA N (phiL l (X s)) (g s) k x).re) (Icc a b) t) :=
      fun k ↦ timeRows_mul_fun_aux_xsmooth hab _ (hA k).1 m t ht
    have hxI : ∀ k, ContDiff ℝ (⊤ : ℕ∞)
        (fun x ↦ iteratedDerivWithin m (fun s ↦
          (parA N (phiL l (X s)) (g s) k x).im) (Icc a b) t) :=
      fun k ↦ timeRows_mul_fun_aux_xsmooth hab _ (hA k).2.1 m t ht
    have hk : ∀ k ∈ Finset.range (K + 1),
        |iteratedPartialDeriv w
            (fun x ↦ iteratedDerivWithin m (fun s ↦
              (parA N (phiL l (X s)) (g s) k x).re) (Icc a b) t) y| ≤
            C₁ * (γ + CX + Ξ₀) ^ e₁ * (phaseConv G (μ * Θ) m t / (N * l) ^ 2 * lam ^ j') ∧
        |iteratedPartialDeriv w
            (fun x ↦ iteratedDerivWithin m (fun s ↦
              (parA N (phiL l (X s)) (g s) k x).im) (Icc a b) t) y| ≤
            C₁ * (γ + CX + Ξ₀) ^ e₁ * (phaseConv G (μ * Θ) m t / (N * l) ^ 2 * lam ^ j') := by
      intro k hk
      have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      obtain ⟨h1, h2⟩ := hakS m hm t ht j' k (by omega)
      have hP := hP0 m hm
      have hb0 : 0 ≤ C₁ * (γ + CX + Ξ₀) ^ e₁ *
          (phaseConv G (μ * Θ) m t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j') := by positivity
      have hmono : C₁ * (γ + CX + Ξ₀) ^ e₁ *
            (phaseConv G (μ * Θ) m t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j') ≤
          C₁ * (γ + CX + Ξ₀) ^ e₁ * (phaseConv G (μ * Θ) m t / (N * l) ^ 2 * lam ^ j') := by
        have hqk : (lam / (N * l)) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
        have h3 : phaseConv G (μ * Θ) m t / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j' ≤
            phaseConv G (μ * Θ) m t / (N * l) ^ 2 * 1 * lam ^ j' :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqk (by positivity)) (by positivity)
        rw [mul_one] at h3
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      exact ⟨(Evolution.abs_iterPartial_le_of_cnormOn hb0 h1 w hw y hy).trans hmono,
        (Evolution.abs_iterPartial_le_of_cnormOn hb0 h2 w hw y hy).trans hmono⟩
    constructor
    · rw [eR, Analysis.iterPartial_finset_sum _ _ (fun k _ ↦ hxR k) w]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range (K + 1), |iteratedPartialDeriv w
              (fun x ↦ iteratedDerivWithin m (fun s ↦
                (parA N (phiL l (X s)) (g s) k x).re) (Icc a b) t) y|
          ≤ ∑ _ ∈ Finset.range (K + 1),
              C₁ * (γ + CX + Ξ₀) ^ e₁ * (phaseConv G (μ * Θ) m t / (N * l) ^ 2 * lam ^ j') :=
            Finset.sum_le_sum fun k hk' ↦ (hk k hk').1
        _ = (K + 1) * (C₁ * (γ + CX + Ξ₀) ^ e₁ *
            (phaseConv G (μ * Θ) m t / (N * l) ^ 2 * lam ^ j')) := by
            norm_num
    · rw [eI, Analysis.iterPartial_finset_sum _ _ (fun k _ ↦ hxI k) w]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range (K + 1), |iteratedPartialDeriv w
              (fun x ↦ iteratedDerivWithin m (fun s ↦
                (parA N (phiL l (X s)) (g s) k x).im) (Icc a b) t) y|
          ≤ ∑ _ ∈ Finset.range (K + 1),
              C₁ * (γ + CX + Ξ₀) ^ e₁ * (phaseConv G (μ * Θ) m t / (N * l) ^ 2 * lam ^ j') :=
            Finset.sum_le_sum fun k hk' ↦ (hk k hk').2
        _ = (K + 1) * (C₁ * (γ + CX + Ξ₀) ^ e₁ *
            (phaseConv G (μ * Θ) m t / (N * l) ^ 2 * lam ^ j')) := by
            norm_num
  have hApos : ∀ m ≤ n, 0 ≤
      (K + 1) * (C₁ * (γ + CX + Ξ₀) ^ e₁ * (phaseConv G (μ * Θ) m t / (N * l) ^ 2)) :=
    fun m hm ↦ by have := hP0 m (hm.trans hn); positivity
  have hFbR : ∀ m ≤ n, ∀ u : List (Fin 2), u.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv u
          (fun x ↦ iteratedDerivWithin m (fun s ↦
            (parAK N (phiL l (X s)) (g s) K x).re) (Icc a b) t) y| ≤
        (K + 1) * (C₁ * (γ + CX + Ξ₀) ^ e₁ * (phaseConv G (μ * Θ) m t / (N * l) ^ 2)) *
          lam ^ u.length :=
    fun m hm u hu y hy ↦ (hpt m (hm.trans hn) u.length (by omega) u le_rfl y hy).1.trans
          (le_of_eq (by ring))
  have hFbI : ∀ m ≤ n, ∀ u : List (Fin 2), u.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv u
          (fun x ↦ iteratedDerivWithin m (fun s ↦
            (parAK N (phiL l (X s)) (g s) K x).im) (Icc a b) t) y| ≤
        (K + 1) * (C₁ * (γ + CX + Ξ₀) ^ e₁ * (phaseConv G (μ * Θ) m t / (N * l) ^ 2)) *
          lam ^ u.length :=
    fun m hm u hu y hy ↦ (hpt m (hm.trans hn) u.length (by omega) u le_rfl y hy).2.trans
          (le_of_eq (by ring))
  have hparR := fun (c : ℝ) (i : Fin 2) ↦
      timeRows_structure_aux_par hab X M γ CX ℓ' Ξ₀ μ Θ jm hX hXt lam hμl
    _ hRs hRsupp hn ht j _ hApos hFbR c i
  have hparI := fun (c : ℝ) (i : Fin 2) ↦
      timeRows_structure_aux_par hab X M γ CX ℓ' Ξ₀ μ Θ jm hX hXt lam hμl
    _ hIs hIsupp hn ht j _ hApos hFbI c i
  have hperpB : 0 ≤ (K + 1) * (C₁ * (γ + CX + Ξ₀) ^ e₁ *
      (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * lam ^ (j + 1))) := by positivity
  have hperpR := fun (c : ℝ) (i : Fin 2) ↦
      timeRows_structure_aux_perp hab _ hRs hℓ hRsupp j n ht hperpB
    (fun w hw y hy ↦ (hpt n hn (j + 1) (by omega) w hw y hy).1) c i
  have hperpI := fun (c : ℝ) (i : Fin 2) ↦
      timeRows_structure_aux_perp hab _ hIs hℓ hIsupp j n ht hperpB
    (fun w hw y hy ↦ (hpt n hn (j + 1) (by omega) w hw y hy).2) c i
  have hNla : |N * l| = N * l := abs_of_pos hNl
  have hNla' : |(-(N * l))| = N * l := by rw [abs_neg, hNla]
  have h1a : |(1 : ℝ)| = 1 := abs_one
  have h1a' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have hpar := fun (c : ℝ) (hc : |c| = N * l) ↦ timeRows_structure_aux_parR (e₁ := e₁)
      (by omega : j ≤ imax) hn
    (by omega : K ≤ imax) G t hC₁ hγ hCX hΞ₀ hNl hlam0 hμ hΘ (fun i hi ↦ hG0 i (hi.trans hn)) hc
  have hperp := fun (c : ℝ) (hc : |c| = 1) ↦ timeRows_structure_aux_perpR (jm := jm)
      (j := j) (e₁ := e₁)
    (by omega : K ≤ imax) hC₁ hB1 hNl hlam0 hPn hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine timeRows_structure_aux_vec _
      (fun s x ↦ (N * l * (parAK N (phiL l (X s)) (g s) K x).re) * iteratedPartialDeriv [1] (X s) x)
      (fun s x ↦ (-(N * l) * (parAK N (phiL l (X s)) (g s) K x).re) *
        iteratedPartialDeriv [0] (X s) x)
      hU ht ?_ ?_ (hparR (N * l) 1).1 (hparR (-(N * l)) 0).1
      ((hparR (N * l) 1).2.trans (ENNReal.ofReal_le_ofReal (hpar _ hNla)))
      ((hparR (-(N * l)) 0).2.trans (ENNReal.ofReal_le_ofReal (hpar _ hNla')))
    · intro s x; unfold vParS
      exact (timeRows_structure_aux_comps N l (fun y ↦
          (parAK N (phiL l (X s)) (g s) K y).re) (X s) x).1
    · intro s x; unfold vParS
      exact (timeRows_structure_aux_comps N l (fun y ↦
          (parAK N (phiL l (X s)) (g s) K y).re) (X s) x).2.1
  · refine timeRows_structure_aux_vec _
      (fun s x ↦ (N * l * (parAK N (phiL l (X s)) (g s) K x).im) * iteratedPartialDeriv [1] (X s) x)
      (fun s x ↦ (-(N * l) * (parAK N (phiL l (X s)) (g s) K x).im) *
        iteratedPartialDeriv [0] (X s) x)
      hU ht ?_ ?_ (hparI (N * l) 1).1 (hparI (-(N * l)) 0).1
      ((hparI (N * l) 1).2.trans (ENNReal.ofReal_le_ofReal (hpar _ hNla)))
      ((hparI (-(N * l)) 0).2.trans (ENNReal.ofReal_le_ofReal (hpar _ hNla')))
    · intro s x; unfold vParC
      exact (timeRows_structure_aux_comps N l (fun y ↦
          (parAK N (phiL l (X s)) (g s) K y).im) (X s) x).1
    · intro s x; unfold vParC
      exact (timeRows_structure_aux_comps N l (fun y ↦
          (parAK N (phiL l (X s)) (g s) K y).im) (X s) x).2.1
  · refine timeRows_structure_aux_vec _
      (fun s x ↦ (1 : ℝ) * iteratedPartialDeriv [1] (fun y ↦
        (parAK N (phiL l (X s)) (g s) K y).im) x)
      (fun s x ↦ (-1 : ℝ) * iteratedPartialDeriv [0] (fun y ↦
        (parAK N (phiL l (X s)) (g s) K y).im) x)
      hU ht ?_ ?_ (hperpI 1 1).1 (hperpI (-1) 0).1
      ((hperpI 1 1).2.trans (ENNReal.ofReal_le_ofReal (hperp _ h1a)))
      ((hperpI (-1) 0).2.trans (ENNReal.ofReal_le_ofReal (hperp _ h1a')))
    · intro s x; unfold vPerpS
      exact (timeRows_structure_aux_comps N l (fun y ↦
          (parAK N (phiL l (X s)) (g s) K y).im) (X s) x).2.2.1
    · intro s x; unfold vPerpS
      exact (timeRows_structure_aux_comps N l (fun y ↦
          (parAK N (phiL l (X s)) (g s) K y).im) (X s) x).2.2.2.1
  · refine timeRows_structure_aux_vec _
      (fun s x ↦ (-1 : ℝ) * iteratedPartialDeriv [1] (fun y ↦
        (parAK N (phiL l (X s)) (g s) K y).re) x)
      (fun s x ↦ (1 : ℝ) * iteratedPartialDeriv [0] (fun y ↦
        (parAK N (phiL l (X s)) (g s) K y).re) x)
      hU ht ?_ ?_ (hperpR (-1) 1).1 (hperpR 1 0).1
      ((hperpR (-1) 1).2.trans (ENNReal.ofReal_le_ofReal (hperp _ h1a')))
      ((hperpR 1 0).2.trans (ENNReal.ofReal_le_ofReal (hperp _ h1a)))
    · intro s x; unfold vPerpC
      exact (timeRows_structure_aux_comps N l (fun y ↦
          (parAK N (phiL l (X s)) (g s) K y).re) (X s) x).2.2.2.2.1
    · intro s x; unfold vPerpC
      exact (timeRows_structure_aux_comps N l (fun y ↦
          (parAK N (phiL l (X s)) (g s) K y).re) (X s) x).2.2.2.2.2

/-- A bound on the `C^i` norm of the `n`-th time derivative of a vector field bounds that of each
component. -/
theorem timeRows_uM_coef_aux_pick (v : ℝ → R2 → R2) {J : Set ℝ} {t : ℝ} {n : ℕ}
    (hJ : UniqueDiffOn ℝ J)
    (ht : t ∈ J) (hc : ∀ x (k : Fin 2), ContDiffWithinAt ℝ n (fun s ↦ v s x k) J t)
    {i : ℕ} {B : ℝ≥0∞}
    (hb : cnormV i (fun x ↦ iteratedDerivWithin n (fun s ↦ v s x) J t) ≤ B) (k : Fin 2) :
    Analysis.cnorm i (fun x ↦ iteratedDerivWithin n (fun s ↦ v s x k) J t) ≤ B := by
  have hcv : ∀ x, ContDiffWithinAt ℝ n (fun s ↦ v s x) J t :=
    fun x ↦ contDiffWithinAt_euclidean.2 (hc x)
  have e : (fun x ↦ iteratedDerivWithin n (fun s ↦ v s x k) J t) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ v s x) J t k := by
    funext x; exact timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k) (hcv x) hJ ht
  rw [e]
  unfold cnormV at hb
  fin_cases k
  · exact (le_max_left _ _).trans hb
  · exact (le_max_right _ _).trans hb

/-- Time rows of the model velocity of a vorticity presentation. If the two slot coefficients of
harmonic `l` of `P` have envelope time rows `G` with `μ ≤ λ`, every coefficient of harmonic `l` of
every component of `uMpres M X N P` has `n`-th time derivative at most
`C (γ + CX + Ξ₀) ^ e phaseConv G (μ Θ) n t / (N l) λ ^ i` in `C^i`, for `i + 2M + 2 ≤ imax`. -/
theorem timeRows_uM_coef : ∀ jm imax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (P : Analysis.Pres) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      (∀ q : Fin 2, EnvTimeRows (Icc a b) (P.g l q) ℓ' G lam (N * l) jm imax) → μ ≤ lam →
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ i : ℕ, i + 2 * M + 2 ≤ imax → ∀ (m s : Fin 2),
        Analysis.cnorm i (fun x ↦ iteratedDerivWithin n (fun s' ↦
          (uMpres M X N P m).g l s s' x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀) ^ e *
            (phaseConv G (μ * Θ) n t / (N * l) * lam ^ i)) := by
  intro jm imax
  obtain ⟨C, hC, ee, hst⟩ := timeRows_structure jm imax
  refine ⟨4 * C, by positivity, ee, ?_⟩
  intro a b hab X M γ CX ℓ' Ξ₀ μ Θ hX hXt N hN l hl P G lam hE hμl n hn t ht i hi m s
  have hph := hX t ht
  have hγ := hph.one_le_γ
  have hCX := hph.CX_pos
  have hXs := hXt.1
  have hΞ₀ := hXt.2.1
  have hμ := hXt.2.2.1
  have hΘ := hXt.2.2.2.1
  have hNl : 0 < N * l := by positivity
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hE0 : ∀ (q : Fin 2), ∀ s' ∈ Icc a b, EnvHyp (P.g l q s') ℓ' (G 0 s') lam (N * l) imax := by
    intro q s' hs'
    have h := (hE q).2 0 (Nat.zero_le _) s' hs'
    simpa only [iteratedDerivWithin_zero] using h
  have hEt := (hE 0).2 n hn t ht
  have hlam1 := hEt.one_le_lam
  have hlamle := hEt.lam_le
  have hG0 : ∀ k ≤ jm, 0 ≤ G k t := fun k hk ↦ ((hE 0).2 k hk t ht).G0_nonneg
  have hμΘ : 0 ≤ μ * Θ := mul_nonneg (by linarith) (by linarith)
  have hPn : 0 ≤ phaseConv G (μ * Θ) n t := by
    unfold phaseConv
    exact Finset.sum_nonneg fun k hk ↦
      mul_nonneg (hG0 k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hn)) (pow_nonneg hμΘ _)
  set Bd : ℝ := C * (γ + CX + Ξ₀) ^ ee * (phaseConv G (μ * Θ) n t / (N * l) * lam ^ i) with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  have hB2 : C * (γ + CX + Ξ₀) ^ ee *
      (phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ i) ≤ Bd := by
    have h1 : lam / (N * l) ≤ 1 := (div_le_one hNl).mpr hlamle
    have h2 : phaseConv G (μ * Θ) n t / (N * l) * (lam / (N * l)) * lam ^ i ≤
        phaseConv G (μ * Θ) n t / (N * l) * 1 * lam ^ i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
    calc _ ≤ C * (γ + CX + Ξ₀) ^ ee * (phaseConv G (μ * Θ) n t / (N * l) * 1 * lam ^ i) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Bd := by rw [mul_one]
  have hsm := fun q ↦ timeRows_structure_aux_smooth hab X M γ CX ℓ' hX hXs N hN l hl
      (P.g l q) (hE q).1
    (fun s' hs' ↦ (hE0 q s' hs').supp) M
  have hcw : ∀ (F : ℝ → R2 → ℝ), EnvSmooth (Icc a b) F →
      ∀ x, ContDiffWithinAt ℝ n (fun s' ↦ F s' x) (Icc a b) t :=
    fun F hF x ↦ ((timeRows_mul_fun_aux_tslice hab F hF x) t ht).of_le (by exact_mod_cast le_top)
  have hxs : ∀ (F : ℝ → R2 → ℝ), EnvSmooth (Icc a b) F →
      ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin n (fun s' ↦ F s' x) (Icc a b) t) :=
    fun F hF ↦ timeRows_mul_fun_aux_xsmooth hab F hF n t ht
  have hvb : ∀ (q : Fin 2) (k : Fin 2),
      Analysis.cnorm i (fun x ↦ iteratedDerivWithin n (fun s' ↦
        vParS N l (X s') (P.g l q s') M x k) (Icc a b) t) ≤
        ENNReal.ofReal Bd ∧
      Analysis.cnorm i (fun x ↦ iteratedDerivWithin n (fun s' ↦
        vParC N l (X s') (P.g l q s') M x k) (Icc a b) t) ≤
        ENNReal.ofReal Bd ∧
      Analysis.cnorm i (fun x ↦ iteratedDerivWithin n (fun s' ↦
        vPerpS N l (X s') (P.g l q s') M x k) (Icc a b) t) ≤
        ENNReal.ofReal Bd ∧
      Analysis.cnorm i (fun x ↦ iteratedDerivWithin n (fun s' ↦
        vPerpC N l (X s') (P.g l q s') M x k) (Icc a b) t) ≤
        ENNReal.ofReal Bd := by
    intro q k
    obtain ⟨h1, h2, h3, h4⟩ :=
      hst hab X M γ CX ℓ' Ξ₀ μ Θ hX hXt N hN l hl (P.g l q) G lam (hE q) hμl n hn t ht i M hi
    have hcomp := (hsm q).2.2
    exact ⟨timeRows_uM_coef_aux_pick (fun s' x ↦ vParS N l (X s') (P.g l q s') M x) hU ht
        (fun x k' ↦ hcw _ (hcomp k').1 x) h1 k,
      timeRows_uM_coef_aux_pick (fun s' x ↦ vParC N l (X s') (P.g l q s') M x) hU ht
        (fun x k' ↦ hcw _ (hcomp k').2.1 x) h2 k,
      timeRows_uM_coef_aux_pick (fun s' x ↦ vPerpS N l (X s') (P.g l q s') M x) hU ht
        (fun x k' ↦ hcw _ (hcomp k').2.2.1 x) (h3.trans (ENNReal.ofReal_le_ofReal hB2)) k,
      timeRows_uM_coef_aux_pick (fun s' x ↦ vPerpC N l (X s') (P.g l q s') M x) hU ht
        (fun x k' ↦ hcw _ (hcomp k').2.2.2 x) (h4.trans (ENNReal.ofReal_le_ofReal hB2)) k⟩
  have hpk : ∀ (q : Fin 2), ∀ s' ∈ Icc a b, ∀ (k : Fin 2) (x : R2),
      (uMpacket M N (phiL l (X s')) (P.g l q s') k x).1 =
        vParS N l (X s') (P.g l q s') M x k + vPerpS N l (X s') (P.g l q s') M x k ∧
      (uMpacket M N (phiL l (X s')) (P.g l q s') k x).2 =
        vParC N l (X s') (P.g l q s') M x k + vPerpC N l (X s') (P.g l q s') M x k :=
    fun q s' hs' ↦ (uMpacket_eq_vParts (X s') M γ CX ℓ' (hX s' hs') N hN l hl (P.g l q s')
      (hE0 q s' hs').smooth (hE0 q s' hs').supp).2
  have hfin : (4 : ℝ) * C * (γ + CX + Ξ₀) ^ ee * (phaseConv G (μ * Θ) n t / (N * l) * lam ^ i) =
      Bd + Bd + (Bd + Bd) := by rw [hBd]; ring
  rw [hfin]
  have cPS := fun q ↦ hcw _ ((hsm q).2.2 m).1
  have cPC := fun q ↦ hcw _ ((hsm q).2.2 m).2.1
  have cQS := fun q ↦ hcw _ ((hsm q).2.2 m).2.2.1
  have cQC := fun q ↦ hcw _ ((hsm q).2.2 m).2.2.2
  have xPS := fun q ↦ hxs _ ((hsm q).2.2 m).1
  have xPC := fun q ↦ hxs _ ((hsm q).2.2 m).2.1
  have xQS := fun q ↦ hxs _ ((hsm q).2.2 m).2.2.1
  have xQC := fun q ↦ hxs _ ((hsm q).2.2 m).2.2.2
  obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  · have e : ∀ x, EqOn (fun s' ↦ (uMpres M X N P m).g l 0 s' x)
        (fun s' ↦ (vParS N l (X s') (P.g l 0 s') M x m + vPerpS N l (X s') (P.g l 0 s') M x m) +
          (-(vParC N l (X s') (P.g l 1 s') M x m) + -(vPerpC N l (X s') (P.g l 1 s') M x m)))
            (Icc a b) := by
      intro x s' hs'
      change (∑ q : Fin 2, requad q (uMpacket M N (phiL l (X s')) (P.g l q s') m x).1
        (uMpacket M N (phiL l (X s')) (P.g l q s') m x).2 0) = _
      rw [Fin.sum_univ_two]
      simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [(hpk 0 s' hs' m x).1, (hpk 1 s' hs' m x).2]
      ring
    have e2 :
        (fun x ↦ iteratedDerivWithin n (fun s' ↦
          (uMpres M X N P m).g l 0 s' x) (Icc a b) t) = fun x ↦
        (iteratedDerivWithin n (fun s' ↦ vParS N l (X s') (P.g l 0 s') M x m) (Icc a b) t +
          iteratedDerivWithin n (fun s' ↦ vPerpS N l (X s') (P.g l 0 s') M x m) (Icc a b) t) +
        (-iteratedDerivWithin n (fun s' ↦ vParC N l (X s') (P.g l 1 s') M x m) (Icc a b) t +
          -iteratedDerivWithin n (fun s' ↦ vPerpC N l (X s') (P.g l 1 s') M x m) (Icc a b) t) := by
      funext x
      rw [iteratedDerivWithin_congr (e x) ht,
        iteratedDerivWithin_fun_add ht hU ((cPS 0 x).add (cQS 0 x))
          ((cPC 1 x).neg.add (cQC 1 x).neg),
        iteratedDerivWithin_fun_add ht hU (cPS 0 x) (cQS 0 x),
        iteratedDerivWithin_fun_add ht hU (cPC 1 x).neg (cQC 1 x).neg,
        iteratedDerivWithin_fun_neg, iteratedDerivWithin_fun_neg]
    rw [e2]
    exact cnorm_add_le_ofReal ((xPS 0).add (xQS 0)) ((xPC 1).neg.add (xQC 1).neg)
      (by positivity) (by positivity)
      (cnorm_add_le_ofReal (xPS 0) (xQS 0) hBd0 hBd0 (hvb 0 m).1 (hvb 0 m).2.2.1)
      (cnorm_add_le_ofReal (xPC 1).neg (xQC 1).neg hBd0 hBd0
        (cnorm_neg_le hBd0 (hvb 1 m).2.1)
          (cnorm_neg_le hBd0 (hvb 1 m).2.2.2))
  · have e : ∀ x, EqOn (fun s' ↦ (uMpres M X N P m).g l 1 s' x)
        (fun s' ↦ (vParC N l (X s') (P.g l 0 s') M x m + vPerpC N l (X s') (P.g l 0 s') M x m) +
          (vParS N l (X s') (P.g l 1 s') M x m + vPerpS N l (X s') (P.g l 1 s') M x m))
            (Icc a b) := by
      intro x s' hs'
      change (∑ q : Fin 2, requad q (uMpacket M N (phiL l (X s')) (P.g l q s') m x).1
        (uMpacket M N (phiL l (X s')) (P.g l q s') m x).2 1) = _
      rw [Fin.sum_univ_two]
      simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [(hpk 0 s' hs' m x).2, (hpk 1 s' hs' m x).1]
    have e2 :
        (fun x ↦ iteratedDerivWithin n (fun s' ↦
          (uMpres M X N P m).g l 1 s' x) (Icc a b) t) = fun x ↦
        (iteratedDerivWithin n (fun s' ↦ vParC N l (X s') (P.g l 0 s') M x m) (Icc a b) t +
          iteratedDerivWithin n (fun s' ↦ vPerpC N l (X s') (P.g l 0 s') M x m) (Icc a b) t) +
        (iteratedDerivWithin n (fun s' ↦ vParS N l (X s') (P.g l 1 s') M x m) (Icc a b) t +
          iteratedDerivWithin n (fun s' ↦ vPerpS N l (X s') (P.g l 1 s') M x m) (Icc a b) t) := by
      funext x
      rw [iteratedDerivWithin_congr (e x) ht,
        iteratedDerivWithin_fun_add ht hU ((cPC 0 x).add (cQC 0 x)) ((cPS 1 x).add (cQS 1 x)),
        iteratedDerivWithin_fun_add ht hU (cPC 0 x) (cQC 0 x),
        iteratedDerivWithin_fun_add ht hU (cPS 1 x) (cQS 1 x)]
    rw [e2]
    exact cnorm_add_le_ofReal ((xPC 0).add (xQC 0)) ((xPS 1).add (xQS 1))
      (by positivity) (by positivity)
      (cnorm_add_le_ofReal (xPC 0) (xQC 0) hBd0 hBd0 (hvb 0 m).2.1 (hvb 0 m).2.2.2)
      (cnorm_add_le_ofReal (xPS 1) (xQS 1) hBd0 hBd0 (hvb 1 m).1 (hvb 1 m).2.2.1)

/-- For a smooth curve in the plane, the `n`-th derivative within `[a, b]` of a component is the
component of the `n`-th derivative. -/
theorem timeRows_quad_pres_aux_proj {a b : ℝ} (hab : a < b) (F : ℝ → R2)
    (hF : ContDiffOn ℝ ∞ F (Icc a b))
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (k : Fin 2) :
    (iteratedDerivWithin n F (Icc a b) t) k =
      iteratedDerivWithin n (fun s ↦ F s k) (Icc a b) t := by
  have hfn : ContDiffWithinAt ℝ (n : ℕ) F (Icc a b) t := (hF t ht).of_le (by exact_mod_cast le_top)
  have h1 : iteratedDerivWithin n (fun s ↦ (EuclideanSpace.proj k : R2 →L[ℝ] ℝ) (F s)) (Icc a b) t =
      (EuclideanSpace.proj k : R2 →L[ℝ] ℝ) (iteratedDerivWithin n F (Icc a b) t) := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      show (fun s ↦ (EuclideanSpace.proj k : R2 →L[ℝ] ℝ) (F s)) =
        (EuclideanSpace.proj k : R2 →L[ℝ] ℝ) ∘ F from rfl,
      ContinuousLinearMap.iteratedFDerivWithin_comp_left _ hfn (uniqueDiffOn_Icc hab) ht le_rfl]
    rfl
  exact h1.symm

/-- A Leibniz sum `∑_i n.choose i · f i g i` whose products lie in `[0, K]` is at most
`2 ^ n (n + 1) K`. -/
theorem timeRows_quad_pres_aux_chooseSum (n : ℕ) (f g : ℕ → ℝ) (K : ℝ)
    (hf : ∀ i ≤ n, 0 ≤ f i * g i ∧ f i * g i ≤ K) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * f i * g i ≤ 2 ^ n * ((n : ℝ) + 1) * K := by
  have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * f i * g i ≤ 2 ^ n * K := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc : (n.choose i : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n i
    obtain ⟨h0, h1⟩ := hf i hi'
    rw [mul_assoc]
    exact mul_le_mul hc h1 h0 (by positivity)
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * f i * g i ≤
        ∑ i ∈ Finset.range (n + 1), 2 ^ n * K :=
        Finset.sum_le_sum hterm
    _ = 2 ^ n * ((n : ℝ) + 1) * K := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end Layer
end BoussinesqBlowup
