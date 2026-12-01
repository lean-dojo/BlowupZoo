/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Construction.NaturalLiftStage
import AffineCore.Cascade.Construction.LevelDataAllOrders
import AffineCore.Cascade.Statement.Hypotheses

/-!
# Natural coordinate data at every order

The framework's `XData D n` carries the frequency, the direction, the covector, the inverse flow map
and the strain matrix `Emat` of a layer with derivative bounds up to order `n`. `xdata_allOrders`
builds it at any order `n` from smooth hatted flow maps that agree with the readout on the window,
using that the readout quantities have bounded derivatives of every order.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.AllOrdersXDataAux

open AffineCore AffineCore.Framework.Cascade AffineCore.CascadeClasses
open AffineCore.Construction.Cascade.LevelDataAllOrders
    AffineCore.Construction.Cascade.NaturalLiftStage
open AffineCore.Construction.Cascade.NaturalLiftBound

/-- The envelope `max_(b ≤ n) max 1 (K b)`, at least 1 and above every `K b` with `b ≤ n`. -/
def xenv (K : ℕ → ℝ) (n : ℕ) : ℝ := (Finset.range (n + 1)).sup' (by simp) (fun b ↦ max 1 (K b))

/-- The envelope `xenv` is at least 1. -/
private theorem one_le_xenv (K : ℕ → ℝ) (n : ℕ) : 1 ≤ xenv K n :=
  le_trans (le_max_left 1 (K 0))
    (Finset.le_sup' (fun b ↦ max 1 (K b)) (Finset.mem_range.2 (by omega)))

/-- `K b ≤ xenv K n` for `b ≤ n`. -/
private theorem le_xenv (K : ℕ → ℝ) {b n : ℕ} (h : b ≤ n) : K b ≤ xenv K n :=
  le_trans (le_max_right 1 (K b))
    (Finset.le_sup' (fun b ↦ max 1 (K b)) (Finset.mem_range.2 (by omega)))

/-- A matrix function that agrees on the window with one of all order bounds has, for any size
`S > 0` and order `n`, derivative bounds `B piL^b S` for `b ≤ n` with some `B ≥ 1`. -/
private theorem bounds_at_order {D : Frame} {X f : ℝ → Mat2} (hf : AllOrderBounds D.I f)
    (hXf : EqOn X f D.I) {S : ℝ}
    (hS : 0 < S) (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ b ≤ n, ∀ t ∈ D.I, ‖iteratedDerivWithin b X D.I t‖ ≤ B * D.piL ^ b * S := by
  obtain ⟨C, hC⟩ := piControlled_of_allOrders (t₁ := D.tin) (T := D.Tstar) hf hS D.piL_pos
  refine ⟨xenv C n, one_le_xenv C n, fun b hb t ht ↦ ?_⟩
  have h := (piControlled_congr (fun τ hτ ↦ (hXf hτ).symm) (hC n)).2 b hb t ht
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_xenv C hb) (pow_nonneg D.piL_pos.le b)) hS.le)

/-- For every order `n`, natural coordinate data `XData D n` with the given frequency and direction,
the covector and inverse built from `Minv`, and the strain matrix built from `M`, `Minv` and the
strain below, when `M`, `Minv` and `Dbelow` are smooth on `(0, T*)` and the readout's versions are
smooth and bounded with all derivatives on the window. -/
theorem xdata_allOrders (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (D : Frame)
    (htin : D.tin = S.tIn m) (hT : D.Tstar = S.Tstar) (hcdom : D.cdom = Ioo 0 S.Tstar)
    (M Minv : ℝ → Mat2) (hMs : ContDiffOn ℝ ∞ M (Ioo 0 S.Tstar))
    (hMis : ContDiffOn ℝ ∞ Minv (Ioo 0 S.Tstar))
    (hDs : ContDiffOn ℝ ∞ (S.Dbelow P N1 k m) (Ioo 0 S.Tstar))
    (hpin : ∀ t ∈ S.Iwin m, M t = S.M m t ∧ Minv t = S.Minv m t)
    (aoM : Cascade.SmoothBoundedOn S m (S.M m)) (aoMi : Cascade.SmoothBoundedOn S m (S.Minv m))
    (aoD : Cascade.SmoothBoundedOn S m (S.Dbelow P N1 k m)) (Ncar : ℝ) (p : R2) (n : ℕ) :
    ∃ X : XData D n, X.N = Ncar ∧ X.p = p ∧ X.zeta = zetaF Minv p ∧ X.Minv = minvF Minv ∧
      X.Emat = ematF M Minv (S.Dbelow P N1 k m) := by
  have hI : D.I = S.Iwin m := by change Ico D.tin D.Tstar = Ico (S.tIn m) S.Tstar; rw [htin, hT]
  have hMs' : ContDiffOn ℝ ∞ M D.cdom := by rw [hcdom]; exact hMs
  have hMis' : ContDiffOn ℝ ∞ Minv D.cdom := by rw [hcdom]; exact hMis
  have hDs' : ContDiffOn ℝ ∞ (S.Dbelow P N1 k m) D.cdom := by rw [hcdom]; exact hDs
  have aoM' : AllOrderBounds D.I (S.M m) := by rw [hI]; exact allOrderBounds_of_smoothBoundedOn aoM
  have aoMi' : AllOrderBounds D.I (S.Minv m) := by
    rw [hI]; exact allOrderBounds_of_smoothBoundedOn aoMi
  have aoD' : AllOrderBounds D.I (S.Dbelow P N1 k m) := by
    rw [hI]; exact allOrderBounds_of_smoothBoundedOn aoD
  have hpinM : EqOn M (S.M m) D.I := fun t ht ↦ (hpin t (hI ▸ ht)).1
  have hpinMi : EqOn Minv (S.Minv m) D.I := fun t ht ↦ (hpin t (hI ▸ ht)).2
  obtain ⟨BM, hBM1, hbM⟩ := bounds_at_order aoM' hpinM one_pos n
  obtain ⟨BMi, hBMi1, hbMi⟩ := bounds_at_order aoMi' hpinMi one_pos n
  obtain ⟨BD, hBD1, hbD⟩ := bounds_at_order aoD' (fun _ _ ↦ rfl) one_pos n
  have hBMi0 : 0 ≤ BMi := zero_le_one.trans hBMi1
  have hMent : ∀ kk i : Fin 2, TMem D (fun _ ↦ 1) BMi n (minvF Minv kk i) := by
    intro kk i
    exact tmem_clm_of_bounds D ((EuclideanSpace.proj kk : R2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ R2 (BoussinesqBlowup.e i))) (norm_entry_le_one kk i) hMis'
      (fun b hb t ht ↦ by simpa using hbMi b hb t ht)
  have hz : ∀ i : Fin 2, TMem D (fun _ ↦ 1) ((|p 0| + |p 1|) * BMi) n (zetaF Minv p i) := by
    intro i
    have h := ((hMent 0 i).const_mul (p 0)).add ((hMent 1 i).const_mul (p 1))
    have hfun : (fun t ↦ p 0 * minvF Minv 0 i t + p 1 * minvF Minv 1 i t) = zetaF Minv p i := by
      funext t
      simp only [minvF, zetaF, TwoScale.covec, Mat2.transpose, Mat2.adjoint_coord]
    rw [hfun] at h
    refine h.mono (fun _ _ ↦ zero_le_one) (le_of_eq (by ring)) le_rfl
  have hE : ∀ kk l : Fin 2, TMem D (fun _ ↦ 1) (3 ^ n * (BMi * BD * BM)) n
      (ematF M Minv (S.Dbelow P N1 k m) kk l) := by
    intro kk l
    have hEs : ContDiffOn ℝ ∞ (fun t ↦ Minv t ∘L S.Dbelow P N1 k m t ∘L M t) D.cdom :=
      hMis'.clm_comp (hDs'.clm_comp hMs')
    exact tmem_clm_of_bounds D ((EuclideanSpace.proj kk : R2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ R2 (BoussinesqBlowup.e l))) (norm_entry_le_one kk l) hEs
      (fun b hb t ht ↦ by
        have hU := uniqueDiffOn_Ico D.tin D.Tstar
        have hsub : D.I ⊆ D.cdom := D.I_subset_cdom
        have h3 := comp3_bound hU (hMis'.mono hsub) (hDs'.mono hsub) (hMs'.mono hsub) ht
          (fun i hi ↦ hbMi i (hi.trans hb) t ht) (fun i hi ↦ hbD i (hi.trans hb) t ht)
          (fun i hi ↦ hbM i (hi.trans hb) t ht)
        refine h3.trans ?_
        have h3b : (3 : ℝ) ^ b ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hb
        have hP0 : 0 ≤ D.piL ^ b := pow_nonneg D.piL_pos.le b
        calc (3 : ℝ) ^ b * (BMi * BD * BM) * D.piL ^ b * (1 * 1 * 1)
            = (3 : ℝ) ^ b * (BMi * BD * BM) * D.piL ^ b := by ring
          _ ≤ 3 ^ n * (BMi * BD * BM) * D.piL ^ b := by gcongr)
  refine ⟨mkX D n Ncar p M Minv (S.Dbelow P N1 k m)
    (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hBMi0) hBMi0 (by positivity) hz
    hMent hE, rfl, rfl, rfl, rfl, rfl⟩

end AffineCore.Construction.Cascade.AllOrdersXDataAux
