/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Coefficients
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

public import AffineCore.Cascade.Construction.NaturalLiftBound
public import AffineCore.Cascade.Statement.Hypotheses
public import AffineCore.Cascade.Construction.UniversalOfAux

/-!
# Lemma 5.8 (b) at a stage

We apply the lift bound of `NaturalLiftBound` to layer `m` (`stage`). The time class bounds that it
needs on `N ζ`, the entries of `Minv` and those of `Minv D M` come from the gauge control in the
cascade hypotheses, through the Leibniz bounds for products of two and three matrix functions
(`comp_bound`, `comp3_bound`) and `tmem_clm_of_bounds`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.NaturalLiftStage

open AffineCore.CascadeClasses

/-- Gauge control only depends on the function on `[t₁, T)`. -/
theorem piControlled_congr {C : ℕ → ℝ} {n : ℕ} {t₁ T S P : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} (hfg : EqOn f g (Ico t₁ T))
    (h : Ladders.IsPiControlled C n t₁ T f S P) : Ladders.IsPiControlled C n t₁ T g S P := by
  refine ⟨h.1.congr (fun t ht ↦ (hfg ht).symm), fun k hk t ht ↦ ?_⟩
  rw [← iteratedDerivWithin_congr hfg ht]
  exact h.2 k hk t ht

/-- Leibniz bound for the derivatives of a product `A ∘ B` of smooth matrix functions. -/
private theorem norm_iteratedDerivWithin_comp_le {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {A B : ℝ → (R2 →L[ℝ] R2)} (hA : ContDiffOn ℝ ∞ A s) (hB : ContDiffOn ℝ ∞ B s) {t : ℝ}
    (ht : t ∈ s) (b : ℕ) :
    ‖iteratedDerivWithin b (fun τ ↦ A τ ∘L B τ) s t‖
      ≤ ∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) * ‖iteratedDerivWithin i A s t‖
          * ‖iteratedDerivWithin (b - i) B s t‖ := by
  have h :=
    (ContinuousLinearMap.compL ℝ R2 R2
      R2).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one (N := ∞) hA hB hs ht (n := b)
      (by exact_mod_cast le_top) (ContinuousLinearMap.norm_compL_le _ _ _ _)
  simp only [ContinuousLinearMap.compL_apply] at h
  simpa only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] using h

/-- If the derivatives of `A` and `B` of order `i ≤ b` are at most `CA P^i SA` and `CB P^i SB`, the
`b`-th derivative of `A ∘ B` is at most `2^b CA CB P^b SA SB`. -/
private theorem comp_bound {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {A B : ℝ → (R2 →L[ℝ] R2)}
    (hA : ContDiffOn ℝ ∞ A s) (hB : ContDiffOn ℝ ∞ B s) {t : ℝ} (ht : t ∈ s) {P SA SB CA CB : ℝ}
    {b : ℕ} (h1 : ∀ i ≤ b, ‖iteratedDerivWithin i A s t‖ ≤ CA * P ^ i * SA)
    (h2 : ∀ j ≤ b, ‖iteratedDerivWithin j B s t‖ ≤ CB * P ^ j * SB) :
    ‖iteratedDerivWithin b (fun τ ↦ A τ ∘L B τ) s t‖ ≤ 2 ^ b * (CA * CB) * P ^ b * (SA * SB) := by
  refine (norm_iteratedDerivWithin_comp_le hs hA hB ht b).trans ?_
  have hterm : ∀ i ∈ Finset.range (b + 1),
      (b.choose i : ℝ) * ‖iteratedDerivWithin i A s t‖ * ‖iteratedDerivWithin (b - i) B s t‖
        ≤ (b.choose i : ℝ) * (CA * CB * P ^ b * (SA * SB)) := by
    intro i hi
    have hib : i ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e1 := h1 i hib
    have e2 := h2 (b - i) (Nat.sub_le b i)
    have hpow : P ^ i * P ^ (b - i) = P ^ b := by rw [← pow_add]; congr 1; omega
    calc (b.choose i : ℝ) * ‖iteratedDerivWithin i A s t‖ * ‖iteratedDerivWithin (b - i) B s t‖
        ≤ (b.choose i : ℝ) * (CA * P ^ i * SA) * (CB * P ^ (b - i) * SB) :=
          mul_le_mul (mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _)) e2 (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans e1))
      _ = (b.choose i : ℝ) * (CA * CB * (P ^ i * P ^ (b - i)) * (SA * SB)) := by ring
      _ = (b.choose i : ℝ) * (CA * CB * P ^ b * (SA * SB)) := by rw [hpow]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) = 2 ^ b := by
    have := Nat.sum_range_choose b
    exact_mod_cast this
  rw [hsum]
  ring_nf
  rfl

/-- The same for three factors, with `3^b CA CB CC P^b SA SB SC`. -/
theorem comp3_bound {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {A B C : ℝ → (R2 →L[ℝ] R2)}
    (hA : ContDiffOn ℝ ∞ A s) (hB : ContDiffOn ℝ ∞ B s) (hC : ContDiffOn ℝ ∞ C s) {t : ℝ}
    (ht : t ∈ s) {P SA SB SC CA CB CC : ℝ} {b : ℕ}
    (h1 : ∀ i ≤ b, ‖iteratedDerivWithin i A s t‖ ≤ CA * P ^ i * SA)
    (h2 : ∀ i ≤ b, ‖iteratedDerivWithin i B s t‖ ≤ CB * P ^ i * SB)
    (h3 : ∀ i ≤ b, ‖iteratedDerivWithin i C s t‖ ≤ CC * P ^ i * SC) :
    ‖iteratedDerivWithin b (fun τ ↦ A τ ∘L B τ ∘L C τ) s t‖
      ≤ 3 ^ b * (CA * CB * CC) * P ^ b * (SA * SB * SC) := by
  have hBC : ContDiffOn ℝ ∞ (fun τ ↦ B τ ∘L C τ) s := hB.clm_comp hC
  refine (norm_iteratedDerivWithin_comp_le hs hA hBC ht b).trans ?_
  have hin : ∀ j ≤ b, ‖iteratedDerivWithin j (fun τ ↦ B τ ∘L C τ) s t‖
      ≤ 2 ^ j * (CB * CC) * P ^ j * (SB * SC) := fun j hj ↦
    comp_bound hs hB hC ht (fun i hi ↦ h2 i (hi.trans hj)) (fun i hi ↦ h3 i (hi.trans hj))
  have hterm : ∀ i ∈ Finset.range (b + 1),
      (b.choose i : ℝ) * ‖iteratedDerivWithin i A s t‖
          * ‖iteratedDerivWithin (b - i) (fun τ ↦ B τ ∘L C τ) s t‖
        ≤ ((1 : ℝ) ^ i * 2 ^ (b - i) * (b.choose i : ℝ))
            * (CA * CB * CC * P ^ b * (SA * SB * SC)) := by
    intro i hi
    have hib : i ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e1 := h1 i hib
    have e2 := hin (b - i) (Nat.sub_le b i)
    have hpow : P ^ i * P ^ (b - i) = P ^ b := by rw [← pow_add]; congr 1; omega
    calc (b.choose i : ℝ) * ‖iteratedDerivWithin i A s t‖
          * ‖iteratedDerivWithin (b - i) (fun τ ↦ B τ ∘L C τ) s t‖
        ≤ (b.choose i : ℝ) * (CA * P ^ i * SA)
            * (2 ^ (b - i) * (CB * CC) * P ^ (b - i) * (SB * SC)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _)) e2 (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans e1))
      _ = (1 ^ i * 2 ^ (b - i) * (b.choose i : ℝ))
            * (CA * CB * CC * (P ^ i * P ^ (b - i)) * (SA * SB * SC)) := by ring
      _ = _ := by rw [hpow]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← add_pow]
  have h3 : ((1 : ℝ) + 2) ^ b = 3 ^ b := by norm_num
  rw [h3]
  exact le_of_eq (by ring)

/-- A smooth function with derivative bounds `B piL^b` on the window, read through a linear form of
norm at most 1, lies in the time class with amplitude `B`. -/
theorem tmem_clm_of_bounds (D : Frame) {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ℝ → E} (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) {B : ℝ} (hs : ContDiffOn ℝ ∞ X D.cdom)
    (hb : ∀ b ≤ n, ∀ t ∈ D.I, ‖iteratedDerivWithin b X D.I t‖ ≤ B * D.piL ^ b) :
    TMem D (fun _ ↦ 1) B n (fun t ↦ L (X t)) := by
  refine TMem.ofDerivBounds (L.contDiff.comp_contDiffOn hs) (fun b hbn t ht ↦ ?_)
  have hLX : ContDiffOn ℝ ∞ (fun t ↦ L (X t)) D.cdom := L.contDiff.comp_contDiffOn hs
  have hct : ContDiffAt ℝ (b : ℕ) (fun t ↦ L (X t)) t :=
    (hLX.contDiffAt (D.isOpen_cdom.mem_nhds (D.I_subset_cdom ht))).of_le (by exact_mod_cast le_top)
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico D.tin D.Tstar) hct ht,
    ← Real.norm_eq_abs]
  have hXt : ContDiffWithinAt ℝ ∞ X D.I t :=
    (hs.contDiffAt (D.isOpen_cdom.mem_nhds (D.I_subset_cdom ht))).contDiffWithinAt
  have h1 := L.norm_iteratedFDerivWithin_comp_left hXt (uniqueDiffOn_Ico D.tin D.Tstar) ht
    (n := b) (by exact_mod_cast le_top)
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at h1
  calc ‖iteratedDerivWithin b (fun t ↦ L (X t)) (Ico D.tin D.Tstar) t‖
      ≤ ‖L‖ * ‖iteratedDerivWithin b X (Ico D.tin D.Tstar) t‖ := h1
    _ ≤ 1 * (B * D.piL ^ b) := mul_le_mul hL (hb b hbn t ht) (norm_nonneg _) zero_le_one
    _ = B * D.piL ^ b := by ring

/-- Reading a matrix entry is a linear form of norm at most 1. -/
theorem norm_entry_le_one (k l : Fin 2) :
    ‖(EuclideanSpace.proj k : R2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ R2 (BoussinesqBlowup.e l))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun A ↦ ?_)
  have h1 : |(A (BoussinesqBlowup.e l)) k| ≤ ‖A (BoussinesqBlowup.e l)‖ :=
    BoussinesqBlowup.abs_apply_le_norm _ k
  have h2 : ‖A (BoussinesqBlowup.e l)‖ ≤ ‖A‖ * ‖BoussinesqBlowup.e l‖ := A.le_opNorm _
  have h3 : ‖BoussinesqBlowup.e l‖ = 1 := by simp [BoussinesqBlowup.e]
  simpa [h3] using h1.trans h2

open AffineCore.Cascade in
/-- Lemma 5.8 (b) at stage `m`: under the base cascade hypotheses and the scales of layer `m`, for
hatted flow maps on `(0, T*)` that agree with the readout on the window, every `G` in the class
`YMem` of the layer with amplitude `A` and order `n ≤ rstar` has a lift with space-time `C^n` norm
on the window at most `(𝔛_n N_m Π_m²)^n A`, and `(𝔛_n Π_m²)^n A` when `G` does not depend on `s`. -/
theorem stage (W : StageWindows) (Lc : CascadeLetters) (P : DesignParams) (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ)
    (Kmaster : ℕ → ℝ) (M Minv : ℝ → Mat2) (Sc : CascadeClasses.Scales)
    (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    (hSc : IsLayerScales P N1 S m Sc)
    (hMs : ContDiffOn ℝ ∞ M (Ioo 0 S.Tstar)) (hMis : ContDiffOn ℝ ∞ Minv (Ioo 0 S.Tstar))
    (hinv : ∀ t ∈ Ioo 0 S.Tstar, TwoScale.IsTwoSidedInv (M t) (Minv t))
    (hder : ∀ t ∈ Ioo 0 S.Tstar, HasDerivAt Minv (-(Minv t ∘L S.Dbelow P N1 k m t)) t)
    (hpin : ∀ t ∈ S.Iwin m, M t = S.M m t ∧ Minv t = S.Minv m t)
    (n : ℕ) (Aamp : ℝ) (G : CascadeClasses.P3 → ℝ) (hn : n ≤ rStar k m) (hA : 0 ≤ Aamp)
    (hG : CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) Aamp n G) :
    Planar.cnormST (S.Iwin m) n
        (fun t x ↦ CascadeClasses.natural (N P N1 m) (fun τ ↦
          TwoScale.covec (Minv τ) (S.p m)) Minv G
          (t, x))
      ≤ ENNReal.ofReal
          ((NaturalLiftBound.frakXc (Cbar Cb n) n * N P N1 m * gaugePi P N1 m ^ 2) ^ n * Aamp) ∧
    (CascadeClasses.SIndep G →
      Planar.cnormST (S.Iwin m) n
          (fun t x ↦ CascadeClasses.natural (N P N1 m) (fun τ ↦
            TwoScale.covec (Minv τ) (S.p m)) Minv G
            (t, x))
        ≤ ENNReal.ofReal ((NaturalLiftBound.frakXc (Cbar Cb n) n * gaugePi P N1 m ^ 2) ^
          n * Aamp)) := by
  obtain ⟨⟨hH0p, -, hH2, -, -, -⟩, -, -, hsec⟩ := hbase
  obtain ⟨hpcM, hpcMinv, -, hKP, hK2P, -⟩ := hH2.1
  have hpcD := hH2.2.1
  obtain ⟨-, hPiN, hQ, -, -, ⟨_, htinT, -⟩, -, -, hN1, _, hlN⟩ := hH0p
  obtain ⟨⟨ht0, htin, hT, hell, hpi, -⟩, -, -, -, -⟩ := hSc
  set D := Sc.toFrame
  have hI : D.I = S.Iwin m := by
    change Ico D.tin D.Tstar = Ico (S.tIn m) S.Tstar; rw [htin, hT]
  have hcdom : D.cdom = Ioo 0 S.Tstar := by
    change Ioo D.t0 D.Tstar = Ioo 0 S.Tstar; rw [ht0, hT]
  have hIfw : D.I = S.Iwin m := by rw [ hI]
  have hPfw : D.piL = gaugePi P N1 m := by rw [ hpi]
  have hNpos : 0 < N P N1 m := zero_lt_one.trans hN1
  have hPpos : 0 < gaugePi P N1 m := by rw [← hpi]; exact D.piL_pos
  have hK0 : 0 ≤ K := by
    have htinI : S.tIn m ∈ S.Iwin m := ⟨le_rfl, htinT⟩
    exact (norm_nonneg _).trans (hH2.1.2.2.1 _ htinI).1
  have htinI : S.tIn m ∈ S.Iwin m := ⟨le_rfl, htinT⟩
  have hp1 : ‖S.p m‖ = 1 := (hsec _ htinI).2.2.2.1
  have hpk : ∀ j : Fin 2, |S.p m j| ≤ 1 :=
    fun j ↦ (BoussinesqBlowup.abs_apply_le_norm (S.p m) j).trans hp1.le
  have hPN : gaugePi P N1 m ≤ N P N1 m := by
    refine hPiN.trans ?_
    have hq : (5 : ℝ) / (Q P m : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < Q P m by omega))]
      exact_mod_cast (show 5 ≤ Q P m by omega)
    calc N P N1 m ^ ((5 : ℝ) / (Q P m : ℝ)) ≤ N P N1 m ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1.le hq
      _ = N P N1 m := Real.rpow_one _
  set Cn := Cbar Cb n
  have hCn1 : 1 ≤ Cn := le_max_left _ _
  have hCn0 : 0 ≤ Cn := zero_le_one.trans hCn1
  have hCb : ∀ b ≤ n, Cb b ≤ Cn := fun b hb ↦ AffineCore.Cascade.le_Cbar Cb hb
  have hbMinv : ∀ b ≤ n, ∀ t ∈ D.I,
      ‖iteratedDerivWithin b Minv D.I t‖ ≤ Cn * D.piL ^ b * K := by
    rw [hIfw, hPfw]; intro b hb t ht
    rw [iteratedDerivWithin_congr (fun τ hτ ↦ (hpin τ hτ).2) ht]
    exact (hpcMinv.2 b (hb.trans hn) t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hCb b hb) (pow_nonneg hPpos.le b)) hK0)
  have hbM : ∀ b ≤ n, ∀ t ∈ D.I,
      ‖iteratedDerivWithin b M D.I t‖ ≤ Cn * D.piL ^ b * K := by
    rw [hIfw, hPfw]; intro b hb t ht
    rw [iteratedDerivWithin_congr (fun τ hτ ↦ (hpin τ hτ).1) ht]
    exact (hpcM.2 b (hb.trans hn) t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hCb b hb) (pow_nonneg hPpos.le b)) hK0)
  have hbD : ∀ b ≤ n, ∀ t ∈ D.I, ‖iteratedDerivWithin b (S.Dbelow P N1 k m) D.I t‖
      ≤ Cn * D.piL ^ b * gaugePi P N1 m := by
    rw [hIfw, hPfw]; intro b hb t ht
    exact (hpcD.2 b (hb.trans hn) t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hCb b hb) (pow_nonneg hPpos.le b)) hPpos.le)
  have hMis' : ContDiffOn ℝ ∞ Minv D.cdom := by
    rw [ hcdom]; exact hMis
  have hMs' : ContDiffOn ℝ ∞ M D.cdom := by
    rw [ hcdom]; exact hMs
  have hinvD : ∀ t ∈ D.cdom, TwoScale.IsTwoSidedInv (M t) (Minv t) := by grind
  have hderD : ∀ t ∈ D.cdom, HasDerivAt Minv (-(Minv t ∘L S.Dbelow P N1 k m t)) t := by
    rw [hcdom]; exact hder
  have hDsm : ContDiffOn ℝ ∞ (S.Dbelow P N1 k m) (Ioo 0 S.Tstar) := by
    have hd : ContDiffOn ℝ ∞ (deriv Minv) (Ioo 0 S.Tstar) :=
      hMis.deriv_of_isOpen isOpen_Ioo le_rfl
    refine ((hMs.clm_comp hd).neg).congr (fun t ht ↦ ?_)
    rw [(hder t ht).deriv, ContinuousLinearMap.comp_neg, neg_neg, ← ContinuousLinearMap.comp_assoc,
      (hinv t ht).2, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  have hDs' : ContDiffOn ℝ ∞ (S.Dbelow P N1 k m) D.cdom := by
    rw [ hcdom]; exact hDsm
  have hMent : ∀ kk i : Fin 2,
      TMem D (fun _ ↦ 1) (Cn * K) n (fun t ↦ (Minv t (BoussinesqBlowup.e i)) kk) := by
    intro kk i
    have h := tmem_clm_of_bounds D ((EuclideanSpace.proj kk : R2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ R2 (BoussinesqBlowup.e i))) (norm_entry_le_one kk i) hMis'
      (fun b hb t ht ↦ by
        have := hbMinv b hb t ht
        calc ‖iteratedDerivWithin b Minv D.I t‖ ≤ Cn * D.piL ^ b * K := this
          _ = Cn * K * D.piL ^ b := by ring)
    simpa using h
  have hM' : ∀ kk i : Fin 2,
      TMem D (fun _ ↦ 1) (Cn * D.piL) n (fun t ↦ (Minv t (BoussinesqBlowup.e i)) kk) :=
    fun kk i ↦ (hMent kk i).mono (fun _ _ ↦ zero_le_one)
      (by rw [hPfw]; exact mul_le_mul_of_nonneg_left hKP hCn0) le_rfl
  have hz' : ∀ i : Fin 2, TMem D (fun _ ↦ 1) (2 * Cn * N P N1 m * D.piL) n
      (fun t ↦ N P N1 m * (TwoScale.covec (Minv t) (S.p m)) i) := by
    intro i
    have h := (((hMent 0 i).const_mul (S.p m 0)).add ((hMent 1 i).const_mul (S.p m 1))).const_mul
      (N P N1 m)
    have hfun : (fun t ↦ N P N1 m * (S.p m 0 * (Minv t (BoussinesqBlowup.e i)) 0
        + S.p m 1 * (Minv t (BoussinesqBlowup.e i)) 1))
        = fun t ↦ N P N1 m * (TwoScale.covec (Minv t) (S.p m)) i := by
      funext t
      simp only [TwoScale.covec, Mat2.transpose, Mat2.adjoint_coord]
    rw [hfun] at h
    refine h.mono (fun _ _ ↦ zero_le_one) ?_ le_rfl
    rw [abs_of_pos hNpos, hPfw]
    have h0 := hpk 0; have h1 := hpk 1
    have : |S.p m 0| * (Cn * K) + |S.p m 1| * (Cn * K) ≤ 2 * Cn * gaugePi P N1 m := by
      nlinarith [mul_nonneg hCn0 hK0, mul_le_mul_of_nonneg_left hKP hCn0]
    nlinarith
  have hE' : ∀ kk l : Fin 2, TMem D (fun _ ↦ 1) (3 ^ n * Cn ^ 3 * D.piL ^ 2) n
      (fun t ↦ ((Minv t ∘L S.Dbelow P N1 k m t ∘L M t) (BoussinesqBlowup.e l)) kk) := by
    intro kk l
    have hEs : ContDiffOn ℝ ∞ (fun t ↦ Minv t ∘L S.Dbelow P N1 k m t ∘L M t) D.cdom :=
      hMis'.clm_comp (hDs'.clm_comp hMs')
    have h := tmem_clm_of_bounds D ((EuclideanSpace.proj kk : R2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ R2 (BoussinesqBlowup.e l))) (norm_entry_le_one kk l) hEs
      (fun b hb t ht ↦ by
        have hU := uniqueDiffOn_Ico D.tin D.Tstar
        have hsub : D.I ⊆ D.cdom := D.I_subset_cdom
        have h3 := comp3_bound hU (hMis'.mono hsub) (hDs'.mono hsub) (hMs'.mono hsub) ht
          (fun i hi ↦ hbMinv i (hi.trans hb) t ht) (fun i hi ↦ hbD i (hi.trans hb) t ht)
          (fun i hi ↦ hbM i (hi.trans hb) t ht)
        refine h3.trans ?_
        have h3b : (3 : ℝ) ^ b ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hb
        have hKPK : K * gaugePi P N1 m * K ≤ D.piL ^ 2 := by
          rw [hPfw]; nlinarith
        have hP0 : 0 ≤ D.piL := D.piL_pos.le
        calc (3 : ℝ) ^ b * (Cn * Cn * Cn) * D.piL ^ b * (K * gaugePi P N1 m * K)
            ≤ 3 ^ n * (Cn * Cn * Cn) * D.piL ^ b * D.piL ^ 2 := by
              gcongr
          _ = 3 ^ n * Cn ^ 3 * D.piL ^ 2 * D.piL ^ b := by ring)
    simpa using h
  have ht0' : 0 ≤ D.t0 := by rw [ht0]
  have hPN' : D.piL ≤ N P N1 m := by rw [hpi]; exact hPN
  have hlN' : D.ell * N P N1 m + 1 ≤ N P N1 m := by rw [hell]; exact hlN
  have key := NaturalLiftBound.bound_st D (N P N1 m) (S.p m) M Minv
      (S.Dbelow P N1 k m) n Cn ht0' hPN'
    hlN' hCn1 hp1 hinvD hderD (fun i ↦ (hz' i)) (fun kk i ↦ (hM' kk i))
    (fun kk l ↦ (hE' kk l)) Aamp G hA hG
  rw [hI, hpi] at key
  exact key

end AffineCore.Construction.Cascade.NaturalLiftStage
