/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.ParamLinearOp
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod

public import EulerBlowup.Ring3D.Cyl.Identities

/-!
# Norms of lifts and lifted forces

`cnorm_lift` bounds the `C^k` norms of the scalar, azimuthal and swirl lifts of a smooth field
supported in the disc of radius `R₀ < r₀` by one constant for each order, through chain rule and
Leibniz bounds on the solid torus. `smoothForce_lift` shows that lifts of smooth forces supported
in that disc are smooth forces in space. The calculus kits for `R^3`, the frame and the definition
of the lifts are in `EulerBlowup.Ring3D.Cyl.Calculus`, the exact identities of the lift in
`EulerBlowup.Ring3D.Cyl.Identities`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring3D

open PDE

/-- For a smooth planar `G` of finite `C^k` norm, its derivatives of order `n ≤ k` are at most
`2^k ‖G‖_{C^k}`. -/
private theorem s_cyl_6_aux_cn1 (G : R2 → ℝ) (hG : ContDiff ℝ ∞ G) (k n : ℕ) (hn : n ≤ k)
    (hfin : cnorm k G ≠ ⊤) (y : R2) :
    ‖iteratedFDeriv ℝ n G y‖ ≤ 2 ^ k * (cnorm k G).toReal := by
  have h1 := (BoussinesqBlowup.iteratedFDeriv_iterPartial G hG y).2 n
  have : Nonempty {w : List (Fin 2) // w.length = n} := ⟨⟨List.replicate n 0, by simp⟩⟩
  have h2 : (⨆ w : {w : List (Fin 2) // w.length = n}, |iteratedPartialDeriv w.val G y|) ≤
      (cnorm k G).toReal := by
    apply ciSup_le
    intro w
    have h3 : (‖iteratedPartialDeriv w.val G y‖₊ : ℝ≥0∞) ≤ cnorm k G := by
      unfold cnorm Analysis.cnormOn
      exact le_iSup_of_le w.val (le_iSup_of_le (w.property.trans_le hn)
          (le_iSup_of_le y (le_iSup_of_le (mem_univ _) le_rfl)))
    have h4 := ENNReal.toReal_mono hfin h3
    simpa using h4
  calc ‖iteratedFDeriv ℝ n G y‖ ≤ 2 ^ n * ⨆ w : {w : List (Fin 2) // w.length = n},
        |iteratedPartialDeriv w.val G y| := h1
    _ ≤ 2 ^ k * (cnorm k G).toReal :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hn) h2 (Real.iSup_nonneg fun w ↦ abs_nonneg _)
        (by positivity)

/-- A function smooth off the axis has bounded derivatives up to order `k` on each compact set off
the axis. -/
private theorem s_cyl_6_aux_cn2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : R3 → F)
    (hf : ContDiffOn ℝ ∞ f offAxis) (K : Set R3) (hK : IsCompact K) (hKO : K ⊆ offAxis) (k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i, i ≤ k → ∀ x ∈ K, ‖iteratedFDerivWithin ℝ i f offAxis x‖ ≤ D := by
  have hU : UniqueDiffOn ℝ offAxis := cylR_contDiffOn.1.uniqueDiffOn
  have hb : ∀ i : ℕ, ∃ B : ℝ, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ i f offAxis x‖ ≤ B := fun i ↦
    hK.exists_bound_of_continuousOn
      ((hf.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top) hU).mono hKO)
  choose B hB using hb
  refine ⟨1 + ∑ i ∈ Finset.range (k + 1), |B i|, by cas, fun i hi x hx ↦ ?_⟩
  have h1 : |B i| ≤ ∑ i ∈ Finset.range (k + 1), |B i| :=
    Finset.single_le_sum (f := fun i ↦ |B i|) (fun i _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  linarith [hB i x hx, le_abs_self (B i)]

/-- A bound on all partial derivatives up to order `j` everywhere bounds `cnorm3 j`. -/
private theorem s_cyl_6_aux_cn3 {j : ℕ} {g : R3 → ℝ} {r : ℝ≥0∞}
    (h : ∀ w : List (Fin 3), w.length ≤ j → ∀ x, (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞) ≤ r) :
    cnorm3 j g ≤ r := by
  unfold cnorm3 Analysis.cnormOn
  exact iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun x ↦ iSup_le fun _ ↦ h w hw x

/-- `|a| ≤ B` gives `‖a‖₊ ≤ ofReal B`. -/
private theorem s_cyl_6_aux_cn4 (a : ℝ) (B : ℝ) (h : |a| ≤ B) :
    (‖a‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal B := by
  have : (‖a‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖a‖ := (ofReal_norm a).symm
  rw [this, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal h

/-- The support of a component lies in the support of the field. -/
private theorem s_cyl_6_aux_cn6 (v : R3 → R3) (j : Fin 3) : tsupport (fun x ↦ v x j) ⊆
    tsupport v := by
  refine closure_mono fun x hx ↦ ?_
  simp only [Function.mem_support, ne_eq] at hx ⊢
  intro h
  exact hx (by rw [h]; rfl)

/-- Chain rule bound for the scalar lift: on the solid torus its derivatives up to order `k` are
bounded by `k! 2^k D^k ‖G‖_{C^k}`, with `D` a bound on the derivatives of `merid`. -/
private theorem s_cyl_6_aux_cn7 (r₀ z₀ R₀ : ℝ) (k : ℕ) (G : R2 → ℝ) (hG : ContDiff ℝ ∞ G)
    (hfin : cnorm k G ≠ ⊤) (hTO : solidTorus r₀ z₀ R₀ ⊆ offAxis) (Dm : ℝ) (hDm1 : 1 ≤ Dm)
    (hDm : ∀ i, i ≤ k → ∀ x ∈ solidTorus r₀ z₀ R₀,
      ‖iteratedFDerivWithin ℝ i (merid r₀ z₀) offAxis x‖ ≤ Dm)
    (n : ℕ) (hn : n ≤ k) (x : R3) (hx : x ∈ solidTorus r₀ z₀ R₀) :
    ‖iteratedFDerivWithin ℝ n (liftFun r₀ z₀ G) offAxis x‖ ≤
      (k.factorial : ℝ) * 2 ^ k * Dm ^ k * (cnorm k G).toReal := by
  have hU : UniqueDiffOn ℝ offAxis := cylR_contDiffOn.1.uniqueDiffOn
  have hmer : ContDiffOn ℝ ∞ (merid r₀ z₀) offAxis := (frame_contDiffOn r₀ z₀).2.2
  have key : ‖iteratedFDerivWithin ℝ n (G ∘ merid r₀ z₀) offAxis x‖
      ≤ (n.factorial : ℝ) * (2 ^ k * (cnorm k G).toReal) * Dm ^ n :=
    norm_iteratedFDerivWithin_comp_le (g := G) (f := merid r₀ z₀) (t := univ) hG.contDiffOn hmer
      (by exact_mod_cast le_top) uniqueDiffOn_univ hU (mapsTo_univ _ _) (hTO hx)
      (fun i hi ↦ by
        rw [iteratedFDerivWithin_univ]
        exact s_cyl_6_aux_cn1 G hG k i (hi.trans hn) hfin _)
      (fun i hi1 hi2 ↦ (hDm i (hi2.trans hn) x hx).trans (le_self_pow₀ hDm1 (by omega)))
  have hcomp : G ∘ merid r₀ z₀ = liftFun r₀ z₀ G := rfl
  rw [hcomp] at key
  calc ‖iteratedFDerivWithin ℝ n (liftFun r₀ z₀ G) offAxis x‖
      ≤ (n.factorial : ℝ) * (2 ^ k * (cnorm k G).toReal) * Dm ^ n := key
    _ ≤ (k.factorial : ℝ) * (2 ^ k * (cnorm k G).toReal) * Dm ^ k := by
      gcongr
    _ = (k.factorial : ℝ) * 2 ^ k * Dm ^ k * (cnorm k G).toReal := by ring

/-- Leibniz bound off the axis: derivatives of `f φ` up to order `k` are at most `2^k A E` when
those of `f` and `φ` are at most `A` and `E`. -/
private theorem s_cyl_6_aux_cn8 (k : ℕ) (f φ : R3 → ℝ) (hf : ContDiffOn ℝ ∞ f offAxis)
    (hφ : ContDiffOn ℝ ∞ φ offAxis)
    (x : R3) (hx : x ∈ offAxis) (A E : ℝ) (hA0 : 0 ≤ A) (hE0 : 0 ≤ E)
    (hA : ∀ i, i ≤ k → ‖iteratedFDerivWithin ℝ i f offAxis x‖ ≤ A)
    (hE : ∀ i, i ≤ k → ‖iteratedFDerivWithin ℝ i φ offAxis x‖ ≤ E) (n : ℕ) (hn : n ≤ k) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦ f y * φ y) offAxis x‖ ≤ 2 ^ k * A * E := by
  have hU : UniqueDiffOn ℝ offAxis := cylR_contDiffOn.1.uniqueDiffOn
  have h1 := norm_iteratedFDerivWithin_mul_le hf hφ hU hx (n := n) (by exact_mod_cast le_top)
  have h2 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f offAxis x‖ *
        ‖iteratedFDerivWithin ℝ (n - i) φ offAxis x‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * E := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hA i (hi'.trans hn)) (Nat.cast_nonneg _))
      (hE (n - i) ((Nat.sub_le n i).trans hn)) (norm_nonneg _) (by positivity)
  have h3 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * E = 2 ^ n * A * E := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 2
    exact_mod_cast Nat.sum_range_choose n
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ = 2 ^ n * A * E := h3
    _ ≤ 2 ^ k * A * E := by gcongr; norm_num

/-- A smooth function supported in the solid torus with derivatives up to order `k` bounded by `B`
there has `cnorm3 k ≤ B`. -/
private theorem s_cyl_6_aux_cn5 (r₀ z₀ R₀ : ℝ) (k : ℕ) (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ solidTorus r₀ z₀ R₀) (B : ℝ)
    (hB : ∀ n, n ≤ k → ∀ x ∈ solidTorus r₀ z₀ R₀, ‖iteratedFDeriv ℝ n g x‖ ≤ B) :
    cnorm3 k g ≤ ENNReal.ofReal B := by
  refine s_cyl_6_aux_cn3 fun w hw x ↦ ?_
  by_cases hx : x ∈ solidTorus r₀ z₀ R₀
  · refine s_cyl_6_aux_cn4 _ _ ?_
    exact ((calc3_kit.2.2.2.1 g hg w x).trans (hB w.length hw x hx))
  · have hx' : x ∉ tsupport g := fun h ↦ hx (hsupp h)
    have hz : iteratedPartialDeriv w g x = 0 :=
      cnorm3_kit.2.2.2.1 w g (tsupport g)ᶜ (isClosed_tsupport g).isOpen_compl
        (fun y hy ↦ image_eq_zero_of_notMem_tsupport hy) x hx'
    simp [hz]

/-- For each order `k`, one constant bounds the `C^k` norms of the scalar, azimuthal and swirl lifts
of every smooth `G` supported in the disc of radius `R₀ < r₀` by the `C^k` norm of `G`. -/
theorem cnorm_lift (r₀ z₀ R₀ : ℝ) (hR : R₀ < r₀) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ G : R2 → ℝ, IsSmoothSupportedIn (closedBall (0 : R2) R₀) G →
      cnorm3 k (liftFun r₀ z₀ G) ≤ C * cnorm k G ∧
      (∀ j : Fin 3, cnorm3 k (fun x ↦ liftAzim r₀ z₀ G x j) ≤ C * cnorm k G) ∧
      (∀ j : Fin 3, cnorm3 k (fun x ↦ liftSwirl r₀ z₀ G x j) ≤ C * cnorm k G) := by
  classical
  obtain ⟨hO, hcyl⟩ := cylR_contDiffOn
  obtain ⟨-, hePhi, hmer⟩ := frame_contDiffOn r₀ z₀
  have hls0 := lift_support r₀ z₀ R₀ hR 0 (by intro y hy; simp [tsupport] at hy)
  have hTO : solidTorus r₀ z₀ R₀ ⊆ offAxis := hls0.2.2.2.2.1
  have hTc : IsCompact (solidTorus r₀ z₀ R₀) := hls0.2.2.2.2.2.1
  obtain ⟨Dm, hDm1, hDm⟩ := s_cyl_6_aux_cn2 (merid r₀ z₀) hmer _ hTc hTO k
  have hφ : ∀ j : Fin 3, ContDiffOn ℝ ∞ (fun y : R3 ↦ ePhi y j) offAxis := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).contDiff.comp_contDiffOn hePhi
  have hψ : ∀ j : Fin 3, ContDiffOn ℝ ∞ (fun y : R3 ↦ ePhi y j / cylR y) offAxis := fun j ↦
    (hφ j).div hcyl fun y hy ↦ ne_of_gt hy
  have hEx : ∀ j : Fin 3, ∃ E : ℝ, 1 ≤ E ∧ ∀ i, i ≤ k → ∀ x ∈ solidTorus r₀ z₀ R₀,
      ‖iteratedFDerivWithin ℝ i (fun y : R3 ↦ ePhi y j) offAxis x‖ ≤ E ∧
      ‖iteratedFDerivWithin ℝ i (fun y : R3 ↦ ePhi y j / cylR y) offAxis x‖ ≤ E := by
    intro j
    obtain ⟨E1, hE1, h1⟩ := s_cyl_6_aux_cn2 _ (hφ j) _ hTc hTO k
    obtain ⟨E2, hE2, h2⟩ := s_cyl_6_aux_cn2 _ (hψ j) _ hTc hTO k
    exact ⟨E1 + E2, by linarith, fun i hi x hx ↦
      ⟨(h1 i hi x hx).trans (by linarith), (h2 i hi x hx).trans (by linarith)⟩⟩
  choose E hE1 hE using hEx
  set Et : ℝ := ∑ j : Fin 3, E j
  have hEj : ∀ j : Fin 3, E j ≤ Et := fun j ↦
    Finset.single_le_sum (f := E) (fun i _ ↦ zero_le_one.trans (hE1 i)) (Finset.mem_univ j)
  have hEt1 : 1 ≤ Et := (hE1 0).trans (hEj 0)
  set c : ℝ := (k.factorial : ℝ) * 4 ^ k * Dm ^ k * Et with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c.toNNReal, fun G hG ↦ ?_⟩
  obtain ⟨hGs, hGc, hGt⟩ := hG
  have hCc : ((c.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal c := rfl
  by_cases hfin : cnorm k G = ⊤
  · have htop : (c.toNNReal : ℝ≥0∞) * cnorm k G = ⊤ := by
      rw [hfin, ENNReal.mul_top]
      rw [hCc]; exact (ENNReal.ofReal_pos.2 hc0).ne'
    rw [htop]
    exact ⟨le_top, fun _ ↦ le_top, fun _ ↦ le_top⟩
  set M : ℝ := (cnorm k G).toReal with hM
  have hRHS : (c.toNNReal : ℝ≥0∞) * cnorm k G = ENNReal.ofReal (c * M) := by
    rw [ENNReal.ofReal_mul hc0.le, hCc, hM, ENNReal.ofReal_toReal hfin]
  rw [hRHS]
  obtain ⟨hF, -, hA, -, hS, -⟩ := lift_contDiff r₀ z₀ R₀ hR G ⟨hGs, hGc, hGt⟩
  have hls := lift_support r₀ z₀ R₀ hR G hGt
  set A : ℝ := (k.factorial : ℝ) * 2 ^ k * Dm ^ k * M with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hjetF : ∀ i, i ≤ k → ∀ x ∈ solidTorus r₀ z₀ R₀,
      ‖iteratedFDerivWithin ℝ i (liftFun r₀ z₀ G) offAxis x‖ ≤ A :=
    fun i hi x hx ↦ s_cyl_6_aux_cn7 r₀ z₀ R₀ k G hGs hfin hTO Dm hDm1 hDm i hi x hx
  have hAc : A ≤ c * M := by
    rw [hAdef, hc]
    have h24 : (2 : ℝ) ^ k ≤ 4 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have : (k.factorial : ℝ) * 2 ^ k * Dm ^ k * M * 1 ≤
        (k.factorial : ℝ) * 4 ^ k * Dm ^ k * M * Et := by
      gcongr
    linarith
  have hprod : ∀ (φ : R3 → ℝ), ContDiffOn ℝ ∞ φ offAxis →
      (∀ i, i ≤ k → ∀ x ∈ solidTorus r₀ z₀ R₀, ‖iteratedFDerivWithin ℝ i φ offAxis x‖ ≤ Et) →
      ∀ n, n ≤ k → ∀ x ∈ solidTorus r₀ z₀ R₀,
        ‖iteratedFDerivWithin ℝ n (fun y ↦ liftFun r₀ z₀ G y * φ y) offAxis x‖ ≤ c * M := by
    intro φ hφc hφE n hn x hx
    have := s_cyl_6_aux_cn8 k (liftFun r₀ z₀ G) φ hF.contDiffOn hφc x (hTO hx) A Et
        hA0 (by linarith)
      (fun i hi ↦ hjetF i hi x hx) (fun i hi ↦ hφE i hi x hx) n hn
    calc _ ≤ 2 ^ k * A * Et := this
      _ = c * M := by
        rw [hAdef, hc, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]; ring
  refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · refine s_cyl_6_aux_cn5 r₀ z₀ R₀ k _ hF hls.2.1 (c * M) fun n hn x hx ↦ ?_
    rw [← iteratedFDerivWithin_of_isOpen n hO (hTO hx)]
    exact (hjetF n hn x hx).trans hAc
  · have hfun : (fun x ↦ liftAzim r₀ z₀ G x j) = fun y ↦ liftFun r₀ z₀ G y * ePhi y j := by rfl
    refine s_cyl_6_aux_cn5 r₀ z₀ R₀ k (fun x ↦ liftAzim r₀ z₀ G x j)
      (by exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).contDiff.comp hA)
      ((s_cyl_6_aux_cn6 _ j).trans hls.2.2.1) (c * M) fun n hn x hx ↦ ?_
    rw [← iteratedFDerivWithin_of_isOpen n hO (hTO hx), hfun]
    exact hprod _ (hφ j) (fun i hi y hy ↦ ((hE j i hi y hy).1).trans (hEj j)) n hn x hx
  · have hfun : (fun x ↦ liftSwirl r₀ z₀ G x j) = fun y ↦
        liftFun r₀ z₀ G y * (ePhi y j / cylR y) := by
      funext y; simp [liftSwirl, liftFun]; ring
    refine s_cyl_6_aux_cn5 r₀ z₀ R₀ k (fun x ↦ liftSwirl r₀ z₀ G x j)
      (by exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).contDiff.comp hS)
      ((s_cyl_6_aux_cn6 _ j).trans hls.2.2.2.1) (c * M) fun n hn x hx ↦ ?_
    rw [← iteratedFDerivWithin_of_isOpen n hO (hTO hx), hfun]
    exact hprod _ (hψ j) (fun i hi y hy ↦ ((hE j i hi y hy).2).trans (hEj j)) n hn x hx

/-- Before time `τ`, iterated derivatives within `[0, T) × R^3` and within `[0, τ] × R^3` agree. -/
private theorem s_cyl_8_aux_slab (Tst τ : ℝ) (hτ : τ < Tst) (G : ℝ × R3 → ℝ) (n : ℕ) (z : ℝ × R3)
    (hz : z.1 < τ) :
    iteratedFDerivWithin ℝ n G (Ico 0 Tst ×ˢ univ) z =
      iteratedFDerivWithin ℝ n G (Icc 0 τ ×ˢ univ) z := by
  apply iteratedFDerivWithin_congr_set
  have hopen : Iio τ ×ˢ (univ : Set R3) ∈ 𝓝 z :=
    (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩
  filter_upwards [hopen] with w hw
  have hw1 : w.1 < τ := hw.1
  constructor
  · intro h; exact ⟨⟨h.1.1, hw1.le⟩, mem_univ _⟩
  · intro h; exact ⟨⟨h.1.1, lt_trans hw1 hτ⟩, mem_univ _⟩

/-- The negative of a smooth force is a smooth force. -/
private theorem s_cyl_8_aux_neg (T : ℝ) (f : ℝ × R3 → ℝ) (hf : SmoothForce T f) :
    SmoothForce T (fun z ↦ -f z) := by
  refine ⟨hf.smooth.neg, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hf.support
    exact ⟨R, fun t ht x hx ↦ by rw [hR t ht x hx, neg_zero]⟩
  · intro k
    obtain ⟨M, hM⟩ := hf.bounded k
    refine ⟨M, fun z hz ↦ ?_⟩
    have hU : UniqueDiffOn ℝ (Ico 0 T ×ˢ (univ : Set R3)) :=
      (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
    rw [show (fun z ↦ -f z) = -f from rfl, iteratedFDerivWithin_neg_apply hU hz, norm_neg]
    exact hM z hz

/-- Each iterated time derivative of a smooth force supported in the disc of radius `R₀` is smooth
and supported in that disc at each time. -/
private theorem s_cyl_8_aux_data (T R₀ τ : ℝ) (hτ0 : 0 < τ) (hτ : τ < T) (F : ℝ × R2 → ℝ)
    (hF : SmoothForce T F)
    (hsupp : ∀ t ∈ Ico 0 T, tsupport (fun y ↦ F (t, y)) ⊆ closedBall (0 : R2) R₀) (j : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 τ) :
    IsSmoothSupportedIn (closedBall (0 : R2) R₀)
      (fun y ↦ iteratedDerivWithin j (fun s ↦ F (s, y)) (Icc 0 τ) t) := by
  obtain ⟨hloc, -⟩ := smoothForce_mixed_bounds T F hF
  have hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (fun s y ↦ F (s, y)) z.1 z.2) (Icc 0 τ ×ˢ univ) :=
    hloc τ hτ0 hτ
  have hsm : ContDiff ℝ ∞ (fun y ↦ iteratedDerivWithin j (fun s ↦ F (s, y)) (Icc 0 τ) t) :=
    Kit.paramLinearOp_contDiffOn_aux_slice 0 τ (fun t y ↦
      iteratedDerivWithin j (fun s ↦ F (s, y)) (Icc 0 τ) t)
      (Kit.contDiffOn_iteratedDerivWithin_slab hτ0 (G := fun s y ↦ F (s, y)) hG j) t ht
  have hvan : ∀ y : R2, R₀ < ‖y‖ → iteratedDerivWithin j (fun s ↦ F (s, y)) (Icc 0 τ) t = 0 := by
    intro y hy
    refine iteratedDerivWithin_eq_zero_of_eqOn_zero (φ := fun s ↦ F (s, y)) ht j (fun s hs ↦ ?_)
    refine image_eq_zero_of_notMem_tsupport (f := fun y' ↦ F (s, y')) (fun hmem ↦ ?_)
    have h := hsupp s ⟨hs.1, lt_of_le_of_lt hs.2 hτ⟩ hmem
    rw [Metric.mem_closedBall, dist_zero_right] at h
    linarith
  have hts : tsupport (fun y ↦ iteratedDerivWithin j (fun s ↦ F (s, y)) (Icc 0 τ) t) ⊆
      closedBall (0 : R2) R₀ := by
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    exact hy (hvan y (not_le.mp h))
  refine ⟨hsm, ?_, hts⟩
  exact HasCompactSupport.intro (isCompact_closedBall (0 : R2) R₀) (fun y hy ↦ hvan y (by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hy))

/-- A linear map `Λ` from planar sources to functions on `R^3` that preserves bounded support, maps
the force to a jointly smooth function, is bounded in `C^k` and commutes with time derivatives sends
a smooth force to a smooth force. -/
private theorem s_cyl_8_aux_main (T R₀ Rb : ℝ) (F : ℝ × R2 → ℝ) (hF : SmoothForce T F)
    (hsupp : ∀ t ∈ Ico 0 T, tsupport (fun y ↦ F (t, y)) ⊆ closedBall (0 : R2) R₀)
    (Λ : (R2 → ℝ) → R3 → ℝ)
    (hzero : ∀ G : R2 → ℝ, tsupport G ⊆ closedBall (0 : R2) R₀ → ∀ x : R3, Rb < ‖x‖ → Λ G x = 0)
    (hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ Λ (fun y ↦ F (z.1, y)) z.2) (Ico 0 T ×ˢ univ))
    (hbd : ∀ k : ℕ, ∃ C : ℝ≥0, ∀ G : R2 → ℝ, IsSmoothSupportedIn (closedBall (0 : R2) R₀) G →
      cnorm3 k (Λ G) ≤ C * cnorm k G)
    (hcomm : ∀ (G : ℝ → R2 → ℝ) (j : ℕ) (a b t : ℝ) (x : R3),
      iteratedDerivWithin j (fun s ↦ Λ (G s) x) (Icc a b) t =
        Λ (fun y ↦ iteratedDerivWithin j (fun s ↦ G s y) (Icc a b) t) x) :
    SmoothForce T (fun z : ℝ × R3 ↦ Λ (fun y ↦ F (z.1, y)) z.2) := by
  obtain ⟨-, hmix⟩ := smoothForce_mixed_bounds T F hF
  choose MF _ hMF using hmix
  choose C hC using hbd
  refine ⟨hsm, ⟨Rb, fun t ht x hx ↦ hzero _ (hsupp t ht) x hx⟩,
    fun n ↦ ⟨4 ^ n * ∑ j ∈ Finset.range (n + 1), |(C (n - j) : ℝ) * MF j (n - j)|, ?_⟩⟩
  intro z hz
  obtain ⟨τ, hτ0, hτ, hzτ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ < T ∧ z.1 < τ :=
    ⟨(z.1 + T) / 2, by linarith [hz.1.1, hz.1.2], by linarith [hz.1.2], by linarith [hz.1.2]⟩
  have hM : ∀ (j k : ℕ), ∀ t ∈ Icc 0 τ,
      cnorm3 k (fun x ↦ iteratedDerivWithin j (fun s ↦
        (fun t x ↦ Λ (fun y ↦ F (t, y)) x) s x) (Icc 0 τ) t)
        ≤ ENNReal.ofReal ((fun j k ↦ (C k : ℝ) * MF j k) j k) := by
    intro j k t ht
    have e :
        (fun x ↦ iteratedDerivWithin j (fun s ↦
          (fun t x ↦ Λ (fun y ↦ F (t, y)) x) s x) (Icc 0 τ) t) =
        Λ (fun y ↦ iteratedDerivWithin j (fun s ↦ F (s, y)) (Icc 0 τ) t) := by cas
    rw [e, ENNReal.ofReal_mul (C k).coe_nonneg, ENNReal.ofReal_coe_nnreal]
    refine (hC k _ (s_cyl_8_aux_data T R₀ τ hτ0 hτ F hF hsupp j t ht)).trans ?_
    gcongr
    rw [BoussinesqBlowup.cnorm_eq_cm24]
    exact hMF j k τ hτ0 hτ t ht
  have hsub : Icc 0 τ ×ˢ (univ : Set R3) ⊆ Ico 0 T ×ˢ univ :=
    prod_mono (fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hτ⟩) subset_rfl
  rw [s_cyl_8_aux_slab T τ hτ _ n z hzτ]
  exact norm_iteratedFDerivWithin_le_of_mixed3 0 τ hτ0 (fun t x ↦ Λ (fun y ↦ F (t, y)) x)
    (hsm.mono hsub) (fun j k ↦ (C k : ℝ) * MF j k) hM n z ⟨⟨hz.1.1, hzτ.le⟩, mem_univ _⟩

/-- Lifts of smooth forces supported in the disc of radius `R₀ < r₀` are smooth forces: the scalar
lift, each component of the swirl lift and each component of the poloidal lift. -/
theorem smoothForce_lift (r₀ z₀ R₀ T : ℝ) (hR : R₀ < r₀)
    (F F' : ℝ × R2 → ℝ) (hF : SmoothForce T F) (hF' : SmoothForce T F')
    (hsupp : ∀ t ∈ Ico 0 T, tsupport (fun y ↦ F (t, y)) ⊆ closedBall (0 : R2) R₀)
    (hsupp' : ∀ t ∈ Ico 0 T, tsupport (fun y ↦ F' (t, y)) ⊆ closedBall (0 : R2) R₀) :
    SmoothForce T (fun z : ℝ × R3 ↦ liftFun r₀ z₀ (fun y ↦ F (z.1, y)) z.2) ∧
    (∀ j : Fin 3, SmoothForce T (fun z : ℝ × R3 ↦ liftSwirl r₀ z₀ (fun y ↦ F (z.1, y)) z.2 j)) ∧
    (∀ j : Fin 3, SmoothForce T (fun z : ℝ × R3 ↦
        liftPol r₀ z₀ (fun y ↦ (F (z.1, y)) • e 0 + (F' (z.1, y)) • e 1) z.2 j)) := by
  have hball := fun G (hG : tsupport G ⊆ closedBall (0 : R2) R₀) ↦ lift_support r₀ z₀ R₀ hR G hG
  have hout : ∀ G : R2 → ℝ, tsupport G ⊆ closedBall (0 : R2) R₀ →
      ∀ x : R3, |z₀| + r₀ + 2 * R₀ < ‖x‖ →
      liftFun r₀ z₀ G x = 0 ∧ liftAzim r₀ z₀ G x = 0 ∧ liftSwirl r₀ z₀ G x = 0 := by
    intro G hG x hx
    obtain ⟨-, h1, h2, h3, -, -, hB⟩ := hball G hG
    have hxB : x ∉ closedBall (0 : R3) (|z₀| + r₀ + 2 * R₀) := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact hx
    exact ⟨image_eq_zero_of_notMem_tsupport (fun h ↦ hxB (hB (h1 h))),
      image_eq_zero_of_notMem_tsupport (fun h ↦ hxB (hB (h2 h))),
      image_eq_zero_of_notMem_tsupport (fun h ↦ hxB (hB (h3 h)))⟩
  have hgen : ∀ (Φ : ℝ × R2 → ℝ), SmoothForce T Φ →
      (∀ t ∈ Ico 0 T, tsupport (fun y ↦ Φ (t, y)) ⊆ closedBall (0 : R2) R₀) →
      SmoothForce T (fun z : ℝ × R3 ↦ liftFun r₀ z₀ (fun y ↦ Φ (z.1, y)) z.2) ∧
      (∀ j : Fin 3, SmoothForce T (fun z : ℝ × R3 ↦ liftAzim r₀ z₀ (fun y ↦ Φ (z.1, y)) z.2 j)) ∧
      (∀ j : Fin 3, SmoothForce T (fun z : ℝ × R3 ↦
        liftSwirl r₀ z₀ (fun y ↦ Φ (z.1, y)) z.2 j)) := by
    intro Φ hΦ hΦs
    obtain ⟨hLfun, hLazim, hLswirl⟩ :=
      lift_contDiffOn_param r₀ z₀ R₀ T hR (fun t y ↦ Φ (t, y)) hΦ.smooth hΦs
    refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · refine s_cyl_8_aux_main T R₀ (|z₀| + r₀ + 2 * R₀) Φ hΦ hΦs (fun G x ↦ liftFun r₀ z₀ G x)
        (fun G hG x hx ↦ (hout G hG x hx).1) hLfun (fun k ↦ ?_) (fun G j a b t x ↦ ?_)
      · obtain ⟨C, hC⟩ := cnorm_lift r₀ z₀ R₀ hR k
        exact ⟨C, fun G hG ↦ (hC G hG).1⟩
      · rfl
    · refine s_cyl_8_aux_main T R₀ (|z₀| + r₀ + 2 * R₀) Φ hΦ hΦs (fun G x ↦ liftAzim r₀ z₀ G x j)
        (fun G hG x hx ↦ ?_) (contDiffOn_euclidean.mp hLazim j) (fun k ↦ ?_) (fun G j' a b t x ↦ ?_)
      · rw [(hout G hG x hx).2.1]; rfl
      · obtain ⟨C, hC⟩ := cnorm_lift r₀ z₀ R₀ hR k
        exact ⟨C, fun G hG ↦ (hC G hG).2.1 j⟩
      · simp only [liftAzim, PiLp.smul_apply, smul_eq_mul, iteratedDerivWithin_mul_const_field]
    · refine s_cyl_8_aux_main T R₀ (|z₀| + r₀ + 2 * R₀) Φ hΦ hΦs (fun G x ↦ liftSwirl r₀ z₀ G x j)
        (fun G hG x hx ↦ ?_) (contDiffOn_euclidean.mp hLswirl j) (fun k ↦ ?_)
          (fun G j' a b t x ↦ ?_)
      · rw [(hout G hG x hx).2.2]; rfl
      · obtain ⟨C, hC⟩ := cnorm_lift r₀ z₀ R₀ hR k
        exact ⟨C, fun G hG ↦ (hC G hG).2.2 j⟩
      · simp only [liftSwirl, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv,
            iteratedDerivWithin_mul_const_field]
  obtain ⟨hF1, -, hF3⟩ := hgen F hF hsupp
  obtain ⟨_, hF'2, -⟩ := hgen F' hF' hsupp'
  have hp0 : (fun z : ℝ × R3 ↦
      liftPol r₀ z₀ (fun y ↦ (F (z.1, y)) • e 0 + (F' (z.1, y)) • e 1) z.2 0) =
      fun z : ℝ × R3 ↦ liftAzim r₀ z₀ (fun y ↦ F' (z.1, y)) z.2 1 := by
    funext z
    simp only [liftPol, liftAzim, eR, eZ, ePhi, e3, e, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul]
    simp
  have hp1 : (fun z : ℝ × R3 ↦
      liftPol r₀ z₀ (fun y ↦ (F (z.1, y)) • e 0 + (F' (z.1, y)) • e 1) z.2 1) =
      fun z : ℝ × R3 ↦ -(liftAzim r₀ z₀ (fun y ↦ F' (z.1, y)) z.2 0) := by
    funext z
    simp only [liftPol, liftAzim, eR, eZ, ePhi, e3, e, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul]
    simp
  have hp2 : (fun z : ℝ × R3 ↦
      liftPol r₀ z₀ (fun y ↦ (F (z.1, y)) • e 0 + (F' (z.1, y)) • e 1) z.2 2) =
      fun z : ℝ × R3 ↦ liftFun r₀ z₀ (fun y ↦ F (z.1, y)) z.2 := by
    funext z
    simp only [liftPol, liftFun, eR, eZ, e3, e, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul]
    simp
  refine ⟨hF1, hF3, fun j ↦ ?_⟩
  fin_cases j
  · change SmoothForce T (fun z : ℝ × R3 ↦
        liftPol r₀ z₀ (fun y ↦ (F (z.1, y)) • e 0 + (F' (z.1, y)) • e 1) z.2 0)
    rw [hp0]; exact hF'2 1
  · change SmoothForce T (fun z : ℝ × R3 ↦
        liftPol r₀ z₀ (fun y ↦ (F (z.1, y)) • e 0 + (F' (z.1, y)) • e 1) z.2 1)
    rw [hp1]; exact s_cyl_8_aux_neg T _ (hF'2 0)
  · change SmoothForce T (fun z : ℝ × R3 ↦
        liftPol r₀ z₀ (fun y ↦ (F (z.1, y)) • e 0 + (F' (z.1, y)) • e 1) z.2 2)
    rw [hp2]; exact hF1

end Ring3D
end EulerBlowup
