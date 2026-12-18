/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.TangentCone.Prod
import BoussinesqBlowup.Analysis.CNorm.SumProd
import EulerBlowup.Layer.Recipe.NodeColumn.Skeleton
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import EulerBlowup.Layer.TimeRates.PresRows

public import EulerBlowup.Layer.TimeRates.Sources
import CAS.CEGA
import BoussinesqBlowup.Layer.TimeRates.Force.RXBrace.Brace

/-!
# Time rows of the model velocity of a piece

Helpers for `time_rates_force_good_brace_ring` on the model velocity of a piece. The model velocity
of a piece is the realization of a presentation built from its `sin` and `cos` velocity
coefficients (`time_rates_force_good_brace_ring_s_pot_2_auxU_vMf_real`). It is jointly smooth,
supported in the ball of radius `γ* ℓ`, and its time derivatives have polylogarithmic `C^k` bounds
(`time_rates_force_good_brace_ring_s_pot_2_auxU_vMfRows`). The background vorticity is jointly
smooth on the half-plane `r > 0`, which contains the closed disc of radius `2 R₀` about an
admissible node.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

variable {g : RingGeom}

/-- The four packet velocity parts and the explicit packet velocity of the zero envelope vanish. -/
private theorem time_rates_force_good_brace_ring_s_pot_2_auxU_v_zero (rg : RingGeom)
    (xc : R2) (N : ℝ)
    (l : ℕ) (X : R2 → ℝ) (K : ℕ) (ϑ : ℝ) (x : R2) :
    (vParSRing rg xc N l X (fun _ ↦ 0) K x = 0 ∧ vParCRing rg xc N l X (fun _ ↦ 0) K x = 0 ∧
      vPerpSRing rg xc N l X (fun _ ↦ 0) K x = 0 ∧ vPerpCRing rg xc N l X (fun _ ↦ 0) K x = 0) ∧
      vKRing rg xc N (Layer.phiL l X) ϑ (fun _ ↦ 0) K x = 0 := by
  have hA := node_column_ring_s_cyl_1_aux_ARing_zero rg xc N (Layer.phiL l X) K
  have hpd : ∀ i, pd i (fun _ : R2 ↦ (0 : ℝ)) x = 0 := fun i ↦ by simp [pd]
  have hpg : perpGrad (fun _ : R2 ↦ (0 : ℝ)) x = 0 := by simp [perpGrad, hpd]
  have h1 : vParSRing rg xc N l X (fun _ ↦ 0) K x = 0 := by simp [vParSRing, hA]
  have h2 : vParCRing rg xc N l X (fun _ ↦ 0) K x = 0 := by simp [vParCRing, hA]
  have h3 : vPerpSRing rg xc N l X (fun _ ↦ 0) K x = 0 := by
    unfold vPerpSRing; rw [hA]; simp only [Complex.zero_im]; rw [hpg, smul_zero]
  have h4 : vPerpCRing rg xc N l X (fun _ ↦ 0) K x = 0 := by
    unfold vPerpCRing; rw [hA]; simp only [Complex.zero_re]; rw [hpg, smul_zero, neg_zero]
  refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
  have hPsi : PsiK_ring rg xc N (Layer.phiL l X) ϑ (fun _ ↦ 0) K = fun _ ↦ 0 := by
    funext y; simp [PsiK_ring, hA]
  unfold vKRing; rw [hPsi, hpg, smul_zero, neg_zero]

/-- The model velocity of a piece is the realization of a presentation built from its `sin` and
`cos` velocity coefficients. -/
private theorem time_rates_force_good_brace_ring_s_pot_2_auxU_vMf_real {κ : ℝ} {M : ℕ}
    {rg : RingGeom}
    {B : NodeBackground rg} (R : NodeRecipeKin κ M B)
    (N : ℝ) (hN : 1 ≤ N) (P : Layer.Pres2) (m : Fin 2) (s : ℝ) (hxc : rg.NodeOK (B.xc s))
    {γ CX ℓ' : ℝ} (hph : PhaseRegimeRing rg (R.X s) M γ CX ℓ')
    (h0 : ∀ q : Fin 2, P.om.g 0 q s = fun _ ↦ 0)
    (hg : ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2, ContDiff ℝ ∞ (P.om.g l q s) ∧ tsupport (P.om.g l q s) ⊆
      Metric.ball (0 : R2) ℓ') :
    ∀ x, Def46r.vMf B R N P s x m =
      Layer.Pres2.realTh R.X N
          ⟨⟨P.om.L, fun l q t y ↦ vParSRing rg (B.xc t) N l (R.X t) (P.om.g l q t) M y m +
              vPerpSRing rg (B.xc t) N l (R.X t) (P.om.g l q t) M y m⟩,
           ⟨P.om.L, fun l q t y ↦ vParCRing rg (B.xc t) N l (R.X t) (P.om.g l q t) M y m +
              vPerpCRing rg (B.xc t) N l (R.X t) (P.om.g l q t) M y m⟩⟩ s x +
        Layer.Pres2.realOm R.X N
          ⟨⟨P.om.L, fun l q t y ↦ vParSRing rg (B.xc t) N l (R.X t) (P.om.g l q t) M y m +
              vPerpSRing rg (B.xc t) N l (R.X t) (P.om.g l q t) M y m⟩,
           ⟨P.om.L, fun l q t y ↦ vParCRing rg (B.xc t) N l (R.X t) (P.om.g l q t) M y m +
              vPerpCRing rg (B.xc t) N l (R.X t) (P.om.g l q t) M y m⟩⟩ s x := by
  intro x
  unfold Def46r.vMf Def46r.vMfun Layer.Pres2.realTh Layer.Pres2.realOm
  simp only
  rw [R2.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [R2.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl
    rw [h0 q]
    obtain ⟨⟨h1, h2, h3, h4⟩, hK⟩ :=
      time_rates_force_good_brace_ring_s_pot_2_auxU_v_zero rg (B.xc s) N 0 (R.X s) M
          (Analysis.slotPhase q) x
    have : (fun y : R2 ↦ ((0 : ℕ) : ℝ) * R.X s y) = Layer.phiL 0 (R.X s) := rfl
    rw [this, hK, h1, h2, h3, h4]
    simp
  · obtain ⟨hgs, hgsupp⟩ := hg l hl q
    have hid := vK_ring_eq_sin_add_cos rg (B.xc s) hxc (R.X s) M γ CX ℓ' hph N hN l hl
      (P.om.g l q s) hgs hgsupp M (Analysis.slotPhase q) x
    have : (fun y : R2 ↦ (l : ℝ) * R.X s y) = Layer.phiL l (R.X s) := rfl
    rw [this, hid]
    have hph' : Layer.phaseΦ N l (R.X s) (Analysis.slotPhase q) x =
        Layer.Pres2.phase R.X N l q s x := by
      simp only [Layer.phaseΦ, Layer.phiL, Layer.Pres2.phase]; ring
    rw [hph']
    simp only [vSRing, vCRing, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- Iterated time derivatives of a smooth vector curve act componentwise. -/
private theorem time_rates_force_good_brace_ring_s_pot_2_auxU_idw_apply {J : Set ℝ}
    (hU : UniqueDiffOn ℝ J)
    {v : ℝ → R2} (hv : ContDiffOn ℝ ∞ v J)
    (n : ℕ) {t : ℝ} (ht : t ∈ J) (m : Fin 2) :
    (iteratedDerivWithin n v J t) m = iteratedDerivWithin n (fun s ↦ v s m) J t := by
  have hcomp : (fun s ↦ v s m) = (EuclideanSpace.proj m : R2 →L[ℝ] ℝ) ∘ v := by rfl
  rw [hcomp, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedDerivWithin_eq_iteratedFDerivWithin,
    ContinuousLinearMap.iteratedFDerivWithin_comp_left _ (hv t ht) hU ht
      (i := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))]
  simp [ContinuousLinearMap.compContinuousMultilinearMap_coe]

/-- The number of pieces counted in either form of the brace argument is at most `jp`. -/
private theorem time_rates_force_good_brace_ring_s_pot_2_auxU_cnt_le {Pr : Layer.Profiles}
    {p : Layer.LayerParams}
    {κ : ℝ} {rg : RingGeom} {B : NodeBackground rg}
    {R : NodeRecipeKin κ p.M B} {Nprev : ℝ} {jp cnt : ℕ} {P : Layer.Pres2} (hjp : 1 ≤ jp)
    (hP : cnt = 1 ∧ P = pieceFam Pr p R Nprev jp jp ∨ cnt ≤ jp ∧
      P = sumTo (pieceFam Pr p R Nprev jp) cnt) :
    cnt ≤ jp := by omega

/-- Pulling the constant factor `ν c0 l` out of a `phaseConv` sum and dividing by `N l`. -/
private theorem time_rates_force_good_brace_ring_s_pot_2_auxU_pc (ν N l ρ c0 : ℝ) (hl : l ≠ 0)
    (c : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    Layer.phaseConv (fun i t ↦ ν * (c0 * c i t) * l) ρ n t / (N * l) =
      ν * c0 / N * ∑ i ∈ Finset.range (n + 1), c i t * ρ ^ (n - i) := by
  have hll : l / l = 1 := div_self hl
  unfold Layer.phaseConv
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ν * (c0 * c i t) * l * ρ ^ (n - i) / (N * l) =
        ν * c0 / N * (c i t * ρ ^ (n - i)) * (l / l) := by ring
    _ = ν * c0 / N * (c i t * ρ ^ (n - i)) := by rw [hll, mul_one]

/-- Arithmetic majorizing the model velocity time-row bound by a constant times
`(Lst A₂ λ) ^ n λ ^ m'`. -/
private theorem time_rates_force_good_brace_ring_s_pot_2_auxU_maj (n m0β ev efs m' : ℕ) (c : ℕ → ℝ)
    (Cv1 Bph ν N cnt Mβ SCv c5 Φ Kc Lst A₂ lam ρ : ℝ)
    (hN : 0 < N) (hν0 : 0 ≤ ν) (hνN : ν / N ≤ Φ) (hΦ1 : 1 ≤ Φ) (hc51 : 1 ≤ c5)
    (hBph0 : 0 ≤ Bph) (hBphle : Bph ≤ 4 * c5 * Φ) (hCv0 : 0 ≤ Cv1) (hCvle : Cv1 ≤ SCv)
    (hSCv : 0 ≤ SCv)
    (hcnt0 : 0 ≤ cnt) (hcnt : cnt ≤ Mβ) (hev : ev ≤ efs) (hn : n ≤ m0β + 1) (hKc : 0 ≤ Kc)
    (hLst : 1 ≤ Lst) (hA₂ : 1 ≤ A₂) (hlam : 1 ≤ lam) (hρ0 : 0 ≤ ρ) (hρA : ρ ≤ Lst * A₂)
    (hcb : ∀ i ≤ n, c i ≤ Kc * Lst ^ i * lam ^ i) (hc0 : ∀ i ≤ n, 0 ≤ c i) :
    Cv1 * Bph ^ ev * ((ν * cnt / N * ∑ i ∈ Finset.range (n + 1), c i * ρ ^ (n - i)) * lam ^ m') ≤
      ((Mβ + 1) * SCv * (4 * c5 * Φ) ^ efs * Φ * ((m0β : ℝ) + 2) * Kc) * (Lst * (1 * A₂ * lam)) ^
        n * lam ^ m' := by
  have hLst0 : 0 ≤ Lst := by linarith
  have hmix := Layer.time_rates_force_good_brace_aux_mix n c Kc Lst Lst 1 A₂ lam ρ hKc hLst
      le_rfl hA₂ hlam hLst0
    (by rw [mul_one]) hρ0 hρA hcb
  have h4 : 1 ≤ 4 * c5 * Φ := one_le_mul_of_one_le_of_one_le (by linarith) hΦ1
  have hc1 : Cv1 * cnt ≤ (Mβ + 1) * SCv := by
    calc Cv1 * cnt ≤ SCv * (Mβ + 1) := mul_le_mul hCvle (by linarith) hcnt0 hSCv
      _ = _ := mul_comm _ _
  have hc2 : Bph ^ ev ≤ (4 * c5 * Φ) ^ efs :=
    (pow_le_pow_left₀ hBph0 hBphle _).trans (pow_le_pow_right₀ h4 hev)
  have hMS : 0 ≤ (Mβ + 1) * SCv := by nlinarith
  have hpre : Cv1 * Bph ^ ev * (ν * cnt / N) ≤ (Mβ + 1) * SCv * (4 * c5 * Φ) ^ efs * Φ := by
    calc Cv1 * Bph ^ ev * (ν * cnt / N) = (Cv1 * cnt) * Bph ^ ev * (ν / N) := by ring
      _ ≤ (Mβ + 1) * SCv * (4 * c5 * Φ) ^ efs * Φ :=
          mul_le_mul (mul_le_mul hc1 hc2 (pow_nonneg hBph0 _) hMS) hνN (div_nonneg hν0 hN.le)
            (by positivity)
  have hn2 : (n : ℝ) + 1 ≤ (m0β : ℝ) + 2 := by
    have : (n : ℝ) ≤ (m0β : ℝ) + 1 := by exact_mod_cast hn
    linarith only [this]
  have hX0 : 0 ≤ (Mβ + 1) * SCv * (4 * c5 * Φ) ^ efs * Φ := by
    have : 0 ≤ c5 := (by linarith); positivity
  have hR0 : 0 ≤ (Lst * (1 * A₂ * lam)) ^ n := by positivity
  have hlm0 : 0 ≤ lam ^ m' := by positivity
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range (n + 1), c i * ρ ^ (n - i) :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hc0 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (pow_nonneg hρ0 _)
  calc Cv1 * Bph ^ ev * ((ν * cnt / N * ∑ i ∈ Finset.range (n + 1), c i * ρ ^ (n - i)) * lam ^ m')
      = (Cv1 * Bph ^ ev * (ν * cnt / N)) * (∑ i ∈ Finset.range (n + 1), c i * ρ ^ (n - i)) *
        lam ^ m' := by ring
    _ ≤ ((Mβ + 1) * SCv * (4 * c5 * Φ) ^ efs * Φ) *
        (((n : ℝ) + 1) * Kc * (Lst * (1 * A₂ * lam)) ^ n) * lam ^ m' :=
        mul_le_mul_of_nonneg_right (mul_le_mul hpre hmix hsum0 hX0) hlm0
    _ = ((n : ℝ) + 1) * (((Mβ + 1) * SCv * (4 * c5 * Φ) ^ efs * Φ) * Kc *
        (Lst * (1 * A₂ * lam)) ^ n * lam ^ m') := by ring
    _ ≤ ((m0β : ℝ) + 2) * (((Mβ + 1) * SCv * (4 * c5 * Φ) ^ efs * Φ) * Kc *
        (Lst * (1 * A₂ * lam)) ^ n * lam ^ m') :=
        mul_le_mul_of_nonneg_right hn2 (mul_nonneg (mul_nonneg (mul_nonneg hX0 hKc) hR0) hlm0)
    _ = ((Mβ + 1) * SCv * (4 * c5 * Φ) ^ efs * Φ * ((m0β : ℝ) + 2) * Kc) * (Lst * (1 * A₂ * lam)) ^
        n * lam ^ m' := by ring

/-- A vector time-row bound gives the same bound for each component. -/
private theorem time_rates_force_good_brace_ring_s_pot_2_auxU_compRow {a b : ℝ} (hab : a < b)
    (F : ℝ → R2 → R2)
    (hF : ∀ k : Fin 2, Layer.EnvSmooth (Icc a b) (fun s x ↦ F s x k))
    (n m' : ℕ) {s : ℝ} (hs : s ∈ Icc a b) (m : Fin 2) {X Y : ℝ}
    (hrow : Layer.cnormV m' (fun x ↦ iteratedDerivWithin n (fun s' ↦ F s' x) (Icc a b) s) ≤
      ENNReal.ofReal X) (hXY : X ≤ Y) :
    Analysis.cnorm m' (fun x ↦ iteratedDerivWithin n (fun s' ↦ F s' x m) (Icc a b) s) ≤
      ENNReal.ofReal Y := by
  have hU := uniqueDiffOn_Icc hab
  have hcomp : ∀ x, ContDiffOn ℝ ∞ (fun s' ↦ F s' x) (Icc a b) := fun x ↦ by
    rw [contDiffOn_euclidean]; intro k; exact Layer.timeRows_mul_fun_aux_tslice hab _ (hF k) x
  have e : (fun x ↦ iteratedDerivWithin n (fun s' ↦ F s' x m) (Icc a b) s) =
      fun x ↦ (iteratedDerivWithin n (fun s' ↦ F s' x) (Icc a b) s) m := by
    funext x;
        exact (time_rates_force_good_brace_ring_s_pot_2_auxU_idw_apply hU (hcomp x) n hs m).symm
  have hle : Analysis.cnorm m' (fun x ↦ (iteratedDerivWithin n (fun s' ↦ F s' x) (Icc a b) s) m) ≤
      Layer.cnormV m' (fun x ↦ iteratedDerivWithin n (fun s' ↦ F s' x) (Icc a b) s) := by
    unfold Layer.cnormV
    fin_cases m
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [e]; exact hle.trans (hrow.trans (ENNReal.ofReal_le_ofReal hXY))

/-- Two vector time-row bounds give a bound for each component of the sum. -/
private theorem time_rates_force_good_brace_ring_s_pot_2_auxU_compRow2 {a b : ℝ} (hab : a < b)
    (F1 F2 : ℝ → R2 → R2)
    (hF1 : ∀ k : Fin 2, Layer.EnvSmooth (Icc a b) (fun s x ↦ F1 s x k))
    (hF2 : ∀ k : Fin 2, Layer.EnvSmooth (Icc a b) (fun s x ↦ F2 s x k))
    (n m' : ℕ) {s : ℝ} (hs : s ∈ Icc a b) (m : Fin 2) {X1 X2 Y : ℝ} (hX1 : 0 ≤ X1) (hX2 : 0 ≤ X2)
    (hrow1 : Layer.cnormV m' (fun x ↦ iteratedDerivWithin n (fun s' ↦ F1 s' x) (Icc a b) s) ≤
      ENNReal.ofReal X1)
    (hrow2 : Layer.cnormV m' (fun x ↦ iteratedDerivWithin n (fun s' ↦ F2 s' x) (Icc a b) s) ≤
      ENNReal.ofReal X2)
    (hXY : X1 + X2 ≤ Y) :
    Analysis.cnorm m' (fun x ↦ iteratedDerivWithin n (fun s' ↦ F1 s' x m + F2 s' x m) (Icc a b) s) ≤
      ENNReal.ofReal Y := by
  have hU := uniqueDiffOn_Icc hab
  have h1 := time_rates_force_good_brace_ring_s_pot_2_auxU_compRow hab F1 hF1 n m' hs m hrow1 le_rfl
  have h2 := time_rates_force_good_brace_ring_s_pot_2_auxU_compRow hab F2 hF2 n m' hs m hrow2 le_rfl
  have e : (fun x ↦ iteratedDerivWithin n (fun s' ↦ F1 s' x m + F2 s' x m) (Icc a b) s) =
      fun x ↦ iteratedDerivWithin n (fun s' ↦ F1 s' x m) (Icc a b) s +
        iteratedDerivWithin n (fun s' ↦ F2 s' x m) (Icc a b) s := by
    funext x
    exact iteratedDerivWithin_fun_add hs hU
      (((Layer.timeRows_mul_fun_aux_tslice hab _ (hF1 m) x) s hs).of_le (by exact_mod_cast le_top))
      (((Layer.timeRows_mul_fun_aux_tslice hab _ (hF2 m) x) s hs).of_le (by exact_mod_cast le_top))
  rw [e]
  have c1 : ContDiff ℝ m' (fun x ↦ iteratedDerivWithin n (fun s' ↦ F1 s' x m) (Icc a b) s) :=
    (Layer.timeRows_mul_fun_aux_xsmooth hab _ (hF1 m) n s hs).of_le (by exact_mod_cast le_top)
  have c2 : ContDiff ℝ m' (fun x ↦ iteratedDerivWithin n (fun s' ↦ F2 s' x m) (Icc a b) s) :=
    (Layer.timeRows_mul_fun_aux_xsmooth hab _ (hF2 m) n s hs).of_le (by exact_mod_cast le_top)
  refine (Analysis.cnorm_add_le c1 c2).trans ?_
  calc _ ≤ ENNReal.ofReal X1 + ENNReal.ofReal X2 := add_le_add h1 h2
    _ = ENNReal.ofReal (X1 + X2) := (ENNReal.ofReal_add hX1 hX2).symm
    _ ≤ ENNReal.ofReal Y := ENNReal.ofReal_le_ofReal hXY

/-- Final arithmetic of the model velocity time rows, ending in
`POLY Lg ^ (...) Lst ^ j' N ^ (β + k + j')`. -/
private theorem time_rates_force_good_brace_ring_s_pot_2_auxU_fin {k j' m0β efs E : ℕ}
    {N Lg L Lst Φ D Crp0 Crps cP QL γ g2 P Z K₃ rG W A₂ Cfs c5 Cωs es β POLY : ℝ}
    (hN : 1 ≤ N) (hLg : 1 ≤ Lg) (hΦ : Φ = Lg ^ D) (hD : 0 ≤ D) (hL1 : 1 ≤ L) (hLst : L ≤ Lst)
    (hCrp0 : 0 ≤ Crp0) (hCrp : Crp0 ≤ Crps) (hcP : 1 ≤ cP) (hQL0 : 0 ≤ QL) (hQL : QL ≤ cP)
    (hγ0 : 0 ≤ γ) (hγΦ : γ ≤ Φ) (hg20 : 0 ≤ g2) (hg2Φ : g2 ≤ Φ) (hP2 : P ^ 2 ≤ L)
    (hk : k ≤ m0β) (hj : j' ≤ m0β + 1) (hCfs : 0 ≤ Cfs) (hc5 : 1 ≤ c5) (hCωs : 0 ≤ Cωs)
    (hes0 : 0 ≤ es)
    (hes : es ≤ 2 * N ^ β)
    (hZ : Z = Cfs * (4 * c5 * Φ) ^ efs * Φ * ((m0β : ℝ) + 2) * (Cωs * Lg ^ Cωs * es))
    (hK₃ : K₃ = 4 * cP * 1 * rG) (hrG1 : 1 ≤ rG) (hW : W = 1 * A₂ * N ^ (2 * β))
    (hA₂ : A₂ = 2 * rG * Φ)
    (hlam1 : 1 ≤ N ^ (2 * β))
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2) (hE : E = m0β + efs + 1 + 4 * (m0β + 1))
    (hPOLY : POLY = Crps * cP * (2 * cP) ^ m0β * ((m0β : ℝ) + 2) ^ 2 * Cfs * (4 * c5) ^
      efs * Cωs * 2 *
      (K₃ * K₃) ^ (m0β + 1)) :
    Crp0 * QL * (N * QL * (g2 + 1)) ^ k *
        ∑ a ∈ Finset.range (j' + 1), (N ^ (1 - 2 * β) * QL * γ * (g2 + 1) * (L + P ^ 2)) ^ a *
          (Z * (Lst * W) ^ (j' - a)) ≤
      POLY * Lg ^ (D * E + Cωs) * Lst ^ j' * N ^ (β + k + j') := by
  have hΦ1 : 1 ≤ Φ := by rw [hΦ]; exact Real.one_le_rpow hLg hD
  have hΦpos : 0 < Φ := by linarith
  have hLst1 : 1 ≤ Lst := hL1.trans hLst
  have hrGpos : 0 < rG := by linarith
  have hK₃1 : 1 ≤ K₃ := by
    rw [hK₃]
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ 4 * cP * 1 * rG := by gcongr; linarith only [hcP, hrG1]
  have hZ0 : 0 ≤ Z := by rw [hZ]; have : 0 ≤ c5 := (by linarith); positivity
  have hg2 : g2 + 1 ≤ 2 * Φ := by linarith
  have hT0 : 0 ≤ N ^ (1 - 2 * β) * QL * γ * (g2 + 1) * (L + P ^ 2) := by positivity
  have hT : N ^ (1 - 2 * β) * QL * γ * (g2 + 1) * (L + P ^ 2) ≤
      Lst * N ^ (1 - 2 * β) * (K₃ * Φ ^ 2) := by
    have hLP2 : L + P ^ 2 ≤ 2 * Lst := by linarith
    calc N ^ (1 - 2 * β) * QL * γ * (g2 + 1) * (L + P ^ 2)
        ≤ N ^ (1 - 2 * β) * cP * Φ * (2 * Φ) * (2 * Lst) := by gcongr
      _ = Lst * N ^ (1 - 2 * β) * ((4 * cP) * Φ ^ 2) := by ring
      _ ≤ Lst * N ^ (1 - 2 * β) * (K₃ * Φ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hK₃]
          calc 4 * cP = 4 * cP * 1 * 1 := by ring
            _ ≤ 4 * cP * 1 * rG := by gcongr
  have hA₂1 : 1 ≤ A₂ := by rw [hA₂]; exact one_le_mul_of_one_le_of_one_le (by linarith) hΦ1
  have hW1 : 1 ≤ W := by
    rw [hW]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le le_rfl hA₂1) hlam1
  have hWN : W ≤ K₃ * Φ ^ 2 * N ^ (2 * β) := by
    rw [hW, hA₂]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [hK₃]
    have h1 : (2 : ℝ) ≤ 4 * cP := by linarith
    have h2 : Φ ≤ Φ ^ 2 := le_self_pow₀ hΦ1 (by norm_num)
    calc 1 * (2 * rG * Φ) = 2 * rG * Φ := by ring
      _ ≤ (4 * cP) * rG * Φ ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 hrGpos.le) h2 hΦpos.le (by positivity)
      _ = 4 * cP * 1 * rG * Φ ^ 2 := by ring
  have hmix2 := Layer.time_rates_force_good_brace_aux_mix2 j' Z _ Lst W (K₃ * Φ ^ 2) N
      β hZ0 hLst1 hW1
    (one_le_mul_of_one_le_of_one_le hK₃1 (one_le_pow₀ hΦ1)) hN hβ0 hβ hT0 hT hWN
  have hS0 : 0 ≤ ∑ a ∈ Finset.range (j' + 1),
      (N ^ (1 - 2 * β) * QL * γ * (g2 + 1) * (L + P ^ 2)) ^ a * (Z * (Lst * W) ^ (j' - a)) :=
    Finset.sum_nonneg fun a _ ↦ by positivity
  exact Layer.time_rates_force_good_brace_aux_uMarith (k := k) (j' := j') (m0β := m0β)
      (efs := efs) (E := E)
    hN hLg hΦ hD hLst1 hCrp0 hCrp hcP hQL0 hQL hg20 hg2 hk hj hCfs hc5 hCωs hes0 hes hZ hK₃1 rfl
      hS0 hmix2 hE hPOLY

/-- The model velocity of a piece or of a sum of pieces is jointly smooth and supported in the ball
of radius `γ* ℓ`. -/
private theorem time_rates_force_good_brace_ring_s_pot_2_auxU_vMfA (g : RingGeom)
    (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → j ≤ p.m0 →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (jp : ℕ), 1 ≤ jp → jp ≤ p.M → ∀ (cnt : ℕ) (P : Layer.Pres2),
        (cnt = 1 ∧ P = pieceFam Pr p R Nprev jp jp ∨ cnt ≤ jp ∧
          P = sumTo (pieceFam Pr p R Nprev jp) cnt) →
      ∀ m : Fin 2,
        Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Def46r.vMf B R p.N P s x m) ∧
        (∀ t ∈ Icc B.tIn B.τ, tsupport (fun x ↦ Def46r.vMf B R p.N P t x m) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell)) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨m0β, _⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, _⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨m0', _⟩ : ∃ n : ℕ, n = m0β + 2 := ⟨_, rfl⟩
  obtain ⟨imax, _⟩ : ∃ n : ℕ, n = m0' + 2 * Mβ + 2 := ⟨_, rfl⟩
  obtain ⟨Cω, _, N₁, hkit⟩ := rpk_s_for_2_aux_kit g Pr β Cg hCg imax
  choose Cv _ ev hV using fun jm ↦ timeRows_vring g jm imax
  obtain ⟨cφ, hcφ1, N₂, hPF⟩ := timeRows_phaseFactors_ring g β Cg
  obtain ⟨Crp, _, _, N₄, _⟩ := timeRows_realPacket_ring g β Cg
  obtain ⟨N₇, hN₇⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by linarith)
  obtain ⟨Cfs, _⟩ : ∃ x : ℝ, x = ((Mβ : ℝ) + 1) * (2 * ∑ jm ∈ Finset.range (m0β + 2), Cv jm) :=
    ⟨_, rfl⟩
  obtain ⟨efs, _⟩ : ∃ n : ℕ, n = ∑ jm ∈ Finset.range (m0β + 2), ev jm := ⟨_, rfl⟩
  obtain ⟨Cωs, _⟩ : ∃ x : ℝ, x = ∑ n ∈ Finset.range (m0β + 2), Cω n := ⟨_, rfl⟩
  obtain ⟨D, _⟩ : ∃ x : ℝ, x = 3 * |Cg| + 1 := ⟨_, rfl⟩
  obtain ⟨cP, _⟩ : ∃ x : ℝ, x = 2 ^ Mβ + 1 := ⟨_, rfl⟩
  obtain ⟨rG, _⟩ : ∃ x : ℝ, x = Layer.rowG cφ (m0β + 1) := ⟨_, rfl⟩
  obtain ⟨K₃, _⟩ : ∃ x : ℝ, x = 4 * cP * 1 * rG := ⟨_, rfl⟩
  obtain ⟨c5, _⟩ : ∃ x : ℝ, x = 5 / 4 * cφ := ⟨_, rfl⟩
  obtain ⟨E, _⟩ : ∃ n : ℕ, n = m0' + efs + 1 + 4 * (m0' + 1) := ⟨_, rfl⟩
  obtain ⟨POLY, _⟩ : ∃ x : ℝ, x = Crp (2 * m0' + 1) * cP * (2 * cP) ^ m0' *
      ((m0' : ℝ) + 2) ^ 2 * Cfs *
      (4 * c5) ^ efs * Cωs * 2 * (K₃ * K₃) ^ (m0' + 1) := ⟨_, rfl⟩
  obtain ⟨_, _⟩ : ∃ x : ℝ, x = 2 * POLY + (D * E + Cωs) + 1 := ⟨_, rfl⟩
  refine ⟨max (max (max N₁ N₂) N₄) N₇, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j L hBT hNL _ bbar hbbar0 hB jp hjp hjpM cnt P hP m
  have hpN1 : N₁ ≤ p.N :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hpN
  have hpN2 : N₂ ≤ p.N :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hpN
  have hpN7 : N₇ ≤ p.N := (le_max_right _ _).trans hpN
  have hG := hH.gauge
  have hwf := hH.wf
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hN1 : 1 ≤ p.N :=
    le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith only [this]) hG.N_ge
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 < K.P := lt_of_lt_of_le one_pos hP1
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  set Lg := Real.log p.N
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 := Xt_le_gauge_ring g Cg p R K Nprev hH
  set Lst := L + bbar * B.sigma κ
  obtain ⟨_, _, hkitP⟩ := hkit p hpβ hpN1 R K Nprev hH hA j L hBT hNL bbar hbbar0 hB
  obtain ⟨hP0, _, hETR, hPsm, hPsupp, -, -, -⟩ := hkitP jp hjp hjpM cnt P hP
  have hph : ∀ s ∈ Icc B.tIn B.τ,
      PhaseRegimeRing g (R.X s) p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    fun s hs ↦ hH.phase s hs
  have hptr := hPF p hpβ hpN2 R K Nprev hH hA j L hBT _ hMX hL1
  have hXj : Layer.EnvSmooth (Icc B.tIn B.τ) R.X := hptr.1
  have hgaugelam : p.gauge Cg ≤ p.N ^ (2 * p.β) := by
    have h1 := hN₇ p.N hpN7
    rw [one_mul, ← hpβ] at h1
    exact h1
  have hmulam : K.P ≤ p.N ^ (2 * p.β) := hG.P.trans hgaugelam
  have hr0lam : g.r₀⁻¹ ≤ p.N ^ (2 * p.β) := hH.r0_gauge.2.trans hgaugelam
  set Θ := Layer.rowG cφ (j + 1) * (L + K.P ^ 2)
  obtain ⟨-, _, -, hΘ1, -⟩ := hptr
  have hxc : ∀ t ∈ Icc B.tIn B.τ, g.NodeOK (B.xc t) := hwf.node_ok
  have hxcs : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ) := hBT.smoothXc
  have hΘL : L ≤ Θ := by
    have h1 : 1 ≤ Layer.rowG cφ (j + 1) := one_le_pow₀ hcφ1
    have h2 : L ≤ L + K.P ^ 2 := le_add_of_nonneg_right (by positivity)
    calc L = 1 * L := (one_mul _).symm
      _ ≤ Layer.rowG cφ (j + 1) * (L + K.P ^ 2) := mul_le_mul h1 h2 hL0 (by linarith)
  have hΘP : K.P ≤ Θ := by
    have : K.P ≤ K.P ^ 2 := le_self_pow₀ hP1 two_ne_zero
    have : K.P ≤ L := this.trans hBT.planar.P2_le
    exact this.trans hΘL
  have hxcr : ∀ n, 1 ≤ n → n ≤ j + 1 → ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin n B.xc (Icc B.tIn B.τ) t‖ ≤ 1 * Θ ^ n := by
    intro n hn1 hnj t ht
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h := hBT.dtXc n' (by omega) t ht
    refine h.trans ?_
    rw [one_mul, pow_succ]
    have hLn : L ^ n' ≤ Θ ^ n' := pow_le_pow_left₀ hL0 hΘL _
    calc K.P * L ^ n' ≤ Θ * Θ ^ n' := mul_le_mul hΘP hLn (by positivity) (by linarith)
      _ = Θ ^ n' * Θ := mul_comm _ _
  have hVl : ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2), _ := fun l hl q ↦
    hV (j + 1) hab B.xc hxc hxcs R.X p.M p.gammaStar K.CX (p.gammaStar * p.ell) _ K.P Θ 1 hph
      (hPF p hpβ hpN2 R K Nprev hH hA j L hBT _ hMX hL1) le_rfl hxcr p.N hN1 l hl (P.om.g l q) _ _
      (hETR l hl q).2 hmulam hr0lam
  set Q : Layer.Pres2 :=
    ⟨⟨P.om.L, fun l q t y ↦ vParSRing g (B.xc t) p.N l (R.X t) (P.om.g l q t) p.M y m +
      vPerpSRing g (B.xc t) p.N l (R.X t) (P.om.g l q t) p.M y m⟩,
    ⟨P.om.L, fun l q t y ↦ vParCRing g (B.xc t) p.N l (R.X t) (P.om.g l q t) p.M y m +
      vPerpCRing g (B.xc t) p.N l (R.X t) (P.om.g l q t) p.M y m⟩⟩
  have hQ0 : ∀ (q : Fin 2) (s : ℝ), Q.th.g 0 q s = (fun _ ↦ 0) ∧ Q.om.g 0 q s = (fun _ ↦ 0) := by
    intro q s
    have h0 := (hP0 q s).2
    constructor
    · funext y
      change vParSRing g (B.xc s) p.N 0 (R.X s) (P.om.g 0 q s) p.M y m +
          vPerpSRing g (B.xc s) p.N 0 (R.X s) (P.om.g 0 q s) p.M y m = 0
      obtain ⟨⟨e1, -, e3, -⟩, -⟩ :=
        time_rates_force_good_brace_ring_s_pot_2_auxU_v_zero g (B.xc s) p.N 0 (R.X s) p.M 0 y
      rw [h0, e1, e3]; simp
    · funext y
      change vParCRing g (B.xc s) p.N 0 (R.X s) (P.om.g 0 q s) p.M y m +
          vPerpCRing g (B.xc s) p.N 0 (R.X s) (P.om.g 0 q s) p.M y m = 0
      obtain ⟨⟨-, e2, -, e4⟩, -⟩ :=
        time_rates_force_good_brace_ring_s_pot_2_auxU_v_zero g (B.xc s) p.N 0 (R.X s) p.M 0 y
      rw [h0, e2, e4]; simp
  have hQs : ∀ (l : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) (Q.th.g l q) ∧
      Layer.EnvSmooth (Icc B.tIn B.τ) (Q.om.g l q) := by
    intro l q
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have e1 : (fun z : ℝ × R2 ↦ Q.th.g 0 q z.1 z.2) = fun _ ↦ 0 := by funext z; rw [(hQ0 q z.1).1]
      have e2 : (fun z : ℝ × R2 ↦ Q.om.g 0 q z.1 z.2) = fun _ ↦ 0 := by funext z; rw [(hQ0 q z.1).2]
      exact ⟨by unfold Layer.EnvSmooth; rw [e1]; exact contDiffOn_const,
          by unfold Layer.EnvSmooth; rw [e2]; exact contDiffOn_const⟩
    · obtain ⟨h1, h2, h3, h4, -⟩ := (hVl l hl q).1 p.M m
      exact ⟨h1.add h3, h2.add h4⟩
  have hQsupp : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B.tIn B.τ,
      tsupport (Q.th.g l q t) ⊆ Metric.ball 0 (p.gammaStar * p.ell) ∧ tsupport (Q.om.g l q t) ⊆
        Metric.ball 0 (p.gammaStar * p.ell) := by
    intro l q t ht
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [(hQ0 q t).1, (hQ0 q t).2]
      simp
    · obtain ⟨-, -, -, -, hs⟩ := (hVl l hl q).1 p.M m
      obtain ⟨h1, h2⟩ := hs t ht
      have eS : Q.th.g l q t = fun x ↦ vSRing g (B.xc t) p.N l (R.X t) (P.om.g l q t) p.M x m := by
        rfl
      have eC : Q.om.g l q t = fun x ↦ vCRing g (B.xc t) p.N l (R.X t) (P.om.g l q t) p.M x m := by
        rfl
      rw [eS, eC]
      exact ⟨h1.trans (hPsupp l q t ht).2, h2.trans (hPsupp l q t ht).2⟩
  have hreal : ∀ s ∈ Icc B.tIn B.τ, ∀ x, Def46r.vMf B R p.N P s x m =
      Layer.Pres2.realTh R.X p.N Q s x + Layer.Pres2.realOm R.X p.N Q s x := by
    intro s hs x
    exact time_rates_force_good_brace_ring_s_pot_2_auxU_vMf_real R p.N hN1 P m s (hxc s hs)
        (hph s hs) (fun q ↦ (hP0 q s).2)
      (fun l _ q ↦ ⟨Layer.timeRows_recip_aux_slice hab _ (hPsm l q).2 s hs, (hPsupp l q s hs).2⟩) x
  have htrig : ∀ (l : ℕ) (q : Fin 2),
      Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Real.sin (Layer.Pres2.phase R.X p.N l q s x)) ∧
      Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Real.cos (Layer.Pres2.phase R.X p.N l q s x)) := by
    intro l q
    have hphj : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Layer.Pres2.phase R.X p.N l q s x) := by
      unfold Layer.Pres2.phase
      exact (hXj.const_smul (p.N * (l : ℝ))).add contDiffOn_const
    exact ⟨Real.contDiff_sin.comp_contDiffOn hphj, Real.contDiff_cos.comp_contDiffOn hphj⟩
  have hRTs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Layer.Pres2.realTh R.X p.N Q s x) := by
    unfold Layer.Pres2.realTh
    exact ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦ (hQs l q).1.mul (htrig l q).1
  have hROs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Layer.Pres2.realOm R.X p.N Q s x) := by
    unfold Layer.Pres2.realOm
    exact ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦ (hQs l q).2.mul (htrig l q).2
  have hUs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Def46r.vMf B R p.N P s x m) :=
    (hRTs.add hROs).congr fun z hz ↦ hreal z.1 (mem_prod.1 hz).1 z.2
  have hUsupp : ∀ t ∈ Icc B.tIn B.τ, tsupport (fun x ↦ Def46r.vMf B R p.N P t x m) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    intro t ht
    have hKc : IsClosed (⋃ l ∈ Finset.range (P.om.L + 1),
        (tsupport (P.om.g l 0 t) ∪ tsupport (P.om.g l 1 t))) :=
      Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun l _ ↦
        (isClosed_tsupport _).union (isClosed_tsupport _)
    have hKsub : (⋃ l ∈ Finset.range (P.om.L + 1),
        (tsupport (P.om.g l 0 t) ∪ tsupport (P.om.g l 1 t))) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
      Set.iUnion₂_subset fun l _ ↦ union_subset (hPsupp l 0 t ht).2 (hPsupp l 1 t ht).2
    refine (closure_minimal (fun x hx ↦ ?_) hKc).trans hKsub
    by_contra hxK
    apply hx
    change Def46r.vMf B R p.N P t x m = 0
    rw [hreal t ht x]
    unfold Layer.Pres2.realTh Layer.Pres2.realOm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hx0 : x ∉ tsupport (P.om.g l q t) := by
      intro h; apply hxK; refine Set.mem_biUnion hl ?_
      fin_cases q
      · exact Or.inl h
      · exact Or.inr h
    rcases Nat.eq_zero_or_pos l with rfl | hl1
    · have e1 : Q.th.g 0 q t x = 0 := by rw [(hQ0 q t).1]
      have e2 : Q.om.g 0 q t x = 0 := by rw [(hQ0 q t).2]
      rw [show (Q.th.g 0 q t x) = 0 from e1, show Q.om.g 0 q t x = 0 from e2]; ring
    · obtain ⟨_, _⟩ := hQsupp l q t ht
      have e1 : Q.th.g l q t x = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h ↦ hx0 ?_
        obtain ⟨-, -, -, -, hs⟩ := (hVl l hl1 q).1 p.M m
        have eS : Q.th.g l q t = fun x ↦
            vSRing g (B.xc t) p.N l (R.X t) (P.om.g l q t) p.M x m := by
          rfl
        rw [eS] at h
        exact (hs t ht).1 h
      have e2 : Q.om.g l q t x = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h ↦ hx0 ?_
        obtain ⟨-, -, -, -, hs⟩ := (hVl l hl1 q).1 p.M m
        have eC : Q.om.g l q t = fun x ↦
            vCRing g (B.xc t) p.N l (R.X t) (P.om.g l q t) p.M x m := by
          rfl
        rw [eC] at h
        exact (hs t ht).2 h
      rw [e1, e2]; ring
  exact ⟨hUs, hUsupp⟩

/-- Time rows of the model velocity: its `j'`-th time derivative has `C^k` norm at most
`Cu (log N) ^ Cu (L + b σ) ^ j' N ^ (β + k + j')`. -/
private theorem time_rates_force_good_brace_ring_s_pot_2_auxU_vMfB (g : RingGeom)
    (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr Cu : ℝ, 1 ≤ Cu ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → j ≤ p.m0 →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (jp : ℕ), 1 ≤ jp → jp ≤ p.M → ∀ (cnt : ℕ) (P : Layer.Pres2),
        (cnt = 1 ∧ P = pieceFam Pr p R Nprev jp jp ∨ cnt ≤ jp ∧
          P = sumTo (pieceFam Pr p R Nprev jp) cnt) →
      ∀ m : Fin 2,
        ∀ j' ≤ j + 1, ∀ k ≤ p.m0 + 2, ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
            Def46r.vMf B R p.N P s x m) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (Cu * Real.log p.N ^ Cu * (L + bbar * B.sigma κ) ^ j' *
              p.N ^ (p.β + k + j')) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 1, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨m0β, hm0β⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨m0', hm0'⟩ : ∃ n : ℕ, n = m0β + 2 := ⟨_, rfl⟩
  obtain ⟨imax, himax⟩ : ∃ n : ℕ, n = m0' + 2 * Mβ + 2 := ⟨_, rfl⟩
  obtain ⟨Cω, hCω0, N₁, hkit⟩ := rpk_s_for_2_aux_kit g Pr β Cg hCg imax
  choose Cv hCv0 ev hV using fun jm ↦ timeRows_vring g jm imax
  obtain ⟨cφ, hcφ1, N₂, hPF⟩ := timeRows_phaseFactors_ring g β Cg
  obtain ⟨Crp, hCrp1, hCrpm, N₄, hRPk⟩ := timeRows_realPacket_ring g β Cg
  obtain ⟨N₇, hN₇⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by linarith)
  obtain ⟨Cfs, hCfs⟩ : ∃ x : ℝ, x = ((Mβ : ℝ) + 1) * (2 * ∑ jm ∈ Finset.range (m0β + 2), Cv jm) :=
    ⟨_, rfl⟩
  obtain ⟨efs, hefs⟩ : ∃ n : ℕ, n = ∑ jm ∈ Finset.range (m0β + 2), ev jm := ⟨_, rfl⟩
  obtain ⟨Cωs, hCωs⟩ : ∃ x : ℝ, x = ∑ n ∈ Finset.range (m0β + 2), Cω n := ⟨_, rfl⟩
  have hCvs0 : 0 ≤ ∑ jm ∈ Finset.range (m0β + 2), Cv jm := Finset.sum_nonneg fun jm _ ↦ hCv0 jm
  have hCfs0 : 0 ≤ Cfs := by rw [hCfs]; positivity
  have hCωs0 : 0 ≤ Cωs := by rw [hCωs]; exact Finset.sum_nonneg fun n _ ↦ hCω0 n
  have hCvle : ∀ jm ≤ m0β + 1, Cv jm ≤ ∑ jm ∈ Finset.range (m0β + 2), Cv jm := fun jm hjm ↦
    Finset.single_le_sum (f := Cv) (fun i _ ↦ hCv0 i) (Finset.mem_range.mpr (by omega))
  have hefle : ∀ jm ≤ m0β + 1, ev jm ≤ efs := fun jm hjm ↦ by
    rw [hefs]; exact Finset.single_le_sum (f := ev) (fun i _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
  have hCωle : ∀ n ≤ m0β + 1, Cω n ≤ Cωs := fun n hn ↦ by
    rw [hCωs]; exact Finset.single_le_sum (f := Cω) (fun i _ ↦ hCω0 i)
        (Finset.mem_range.mpr (by omega))
  obtain ⟨D, hD⟩ : ∃ x : ℝ, x = 3 * |Cg| + 1 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; have := abs_nonneg Cg; linarith
  obtain ⟨cP, hcP⟩ : ∃ x : ℝ, x = 2 ^ Mβ + 1 := ⟨_, rfl⟩
  have hcP1 : 1 ≤ cP := by rw [hcP]; have : (0 : ℝ) ≤ 2 ^ Mβ := (by positivity); linarith
  obtain ⟨rG, hrG⟩ : ∃ x : ℝ, x = Layer.rowG cφ (m0β + 1) := ⟨_, rfl⟩
  have hrG1 : 1 ≤ rG := by rw [hrG]; exact one_le_pow₀ hcφ1
  have hrGpos : 0 < rG := lt_of_lt_of_le one_pos hrG1
  obtain ⟨K₃, hK₃⟩ : ∃ x : ℝ, x = 4 * cP * 1 * rG := ⟨_, rfl⟩
  have hK₃1 : 1 ≤ K₃ := by nlinarith
  obtain ⟨c5, hc5⟩ : ∃ x : ℝ, x = 5 / 4 * cφ := ⟨_, rfl⟩
  have hc51 : 1 ≤ c5 := by rw [hc5]; linarith
  obtain ⟨E, hE⟩ : ∃ n : ℕ, n = m0' + efs + 1 + 4 * (m0' + 1) := ⟨_, rfl⟩
  obtain ⟨POLY, hPOLY⟩ : ∃ x : ℝ, x = Crp (2 * m0' + 1) * cP * (2 * cP) ^ m0' *
      ((m0' : ℝ) + 2) ^ 2 * Cfs *
      (4 * c5) ^ efs * Cωs * 2 * (K₃ * K₃) ^ (m0' + 1) := ⟨_, rfl⟩
  have hPOLY0 : 0 ≤ POLY := by
    rw [hPOLY]; have := hCrp1 (2 * m0' + 1); have : 0 ≤ c5 := by linarith
    positivity
  obtain ⟨Cu, hCu⟩ : ∃ x : ℝ, x = 2 * POLY + (D * E + Cωs) + 1 := ⟨_, rfl⟩
  have hCu1 : 1 ≤ Cu := by rw [hCu]; have : 0 ≤ D * E + Cωs := (by positivity); linarith
  refine ⟨max (max (max (max N₁ N₂) N₄) N₇) 32, Cu, hCu1, ?_⟩
  intro p hpβ hpN' κ B R K Nprev hH hA j L hBT hNL hjm0 bbar hbbar0 hB jp hjp hjpM cnt P hP m
      j' hj' k hk t ht
  have hpN : max (max (max N₁ N₂) N₄) N₇ ≤ p.N := (le_max_left _ _).trans hpN'
  have hpN8 : (32 : ℝ) ≤ p.N := (le_max_right _ _).trans hpN'
  have hpN1 : N₁ ≤ p.N :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hpN
  have hpN2 : N₂ ≤ p.N :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hpN
  have hpN4 : N₄ ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hpN7 : N₇ ≤ p.N := (le_max_right _ _).trans hpN
  have hm0p : p.m0 = m0β := by rw [hm0β]; change Nat.floor (1 / (8 * p.β)) - 10 = _; rw [hpβ]
  have hMp : p.M = Mβ := by rw [hMβ]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  have hG := hH.gauge
  have hwf := hH.wf
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hgpos : 0 < p.gauge Cg := by
    unfold Layer.LayerParams.gauge; exact Real.rpow_pos_of_pos (by linarith) _
  have hN1 : 1 ≤ p.N :=
    le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith only [this]) hG.N_ge
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 < K.P := lt_of_lt_of_le one_pos hP1
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  set Lg := Real.log p.N with hLg
  have hlog0 : 0 < Lg := lt_of_lt_of_le one_pos hlog
  have hgauge : p.gauge Cg = Lg ^ Cg := rfl
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 := Xt_le_gauge_ring g Cg p R K Nprev hH
  have hMX0 : 0 ≤ p.gauge Cg ^ 2 := by positivity
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  set Lst := L + bbar * B.sigma κ with hLst
  have hLst1 : 1 ≤ Lst := le_add_of_le_of_nonneg hL1 (mul_nonneg hbbar0 hσ0)
  obtain ⟨hlam1, hlamN, hkitP⟩ := hkit p hpβ hpN1 R K Nprev hH hA j L hBT hNL bbar hbbar0 hB
  obtain ⟨hP0, hPL, hETR, hPsm, hPsupp, -, -, -⟩ := hkitP jp hjp hjpM cnt P hP
  have hcnt : cnt ≤ jp := time_rates_force_good_brace_ring_s_pot_2_auxU_cnt_le hjp hP
  have hcntM : (cnt : ℝ) ≤ Mβ := by rw [← hMp]; exact_mod_cast hcnt.trans hjpM
  have hph : ∀ s ∈ Icc B.tIn B.τ,
      PhaseRegimeRing g (R.X s) p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    fun s hs ↦ hH.phase s hs
  have hptr := hPF p hpβ hpN2 R K Nprev hH hA j L hBT _ hMX hL1
  have hXj : Layer.EnvSmooth (Icc B.tIn B.τ) R.X := hptr.1
  have hgaugelam : p.gauge Cg ≤ p.N ^ (2 * p.β) := by
    have h1 := hN₇ p.N hpN7
    rw [one_mul, ← hpβ] at h1
    exact h1
  have hmulam : K.P ≤ p.N ^ (2 * p.β) := hG.P.trans hgaugelam
  have hr0lam : g.r₀⁻¹ ≤ p.N ^ (2 * p.β) := hH.r0_gauge.2.trans hgaugelam
  have hjm : j + 1 ≤ m0β + 1 := by omega
  set Θ := Layer.rowG cφ (j + 1) * (L + K.P ^ 2) with hΘdef
  obtain ⟨-, _, -, hΘ1, -⟩ := hptr
  have hxc : ∀ t ∈ Icc B.tIn B.τ, g.NodeOK (B.xc t) := hwf.node_ok
  have hxcs : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ) := hBT.smoothXc
  have hΘL : L ≤ Θ := by
    have h1 : 1 ≤ Layer.rowG cφ (j + 1) := one_le_pow₀ hcφ1
    have h2 : L ≤ L + K.P ^ 2 := le_add_of_nonneg_right (by positivity)
    calc L = 1 * L := (one_mul _).symm
      _ ≤ Layer.rowG cφ (j + 1) * (L + K.P ^ 2) := mul_le_mul h1 h2 hL0 (by linarith)
  have hΘP : K.P ≤ Θ := by
    have : K.P ≤ K.P ^ 2 := le_self_pow₀ hP1 two_ne_zero
    have : K.P ≤ L := this.trans hBT.planar.P2_le
    exact this.trans hΘL
  have hxcr : ∀ n, 1 ≤ n → n ≤ j + 1 → ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin n B.xc (Icc B.tIn B.τ) t‖ ≤ 1 * Θ ^ n := by
    intro n hn1 hnj t ht
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h := hBT.dtXc n' (by omega) t ht
    refine h.trans ?_
    rw [one_mul, pow_succ]
    have hLn : L ^ n' ≤ Θ ^ n' := pow_le_pow_left₀ hL0 hΘL _
    calc K.P * L ^ n' ≤ Θ * Θ ^ n' := mul_le_mul hΘP hLn (by positivity) (by linarith)
      _ = Θ ^ n' * Θ := mul_comm _ _
  have hVl : ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2), _ := fun l hl q ↦
    hV (j + 1) hab B.xc hxc hxcs R.X p.M p.gammaStar K.CX (p.gammaStar * p.ell) _ K.P Θ 1 hph
      (hPF p hpβ hpN2 R K Nprev hH hA j L hBT _ hMX hL1) le_rfl hxcr p.N hN1 l hl (P.om.g l q) _ _
      (hETR l hl q).2 hmulam hr0lam
  set Q : Layer.Pres2 :=
    ⟨⟨P.om.L, fun l q t y ↦ vParSRing g (B.xc t) p.N l (R.X t) (P.om.g l q t) p.M y m +
      vPerpSRing g (B.xc t) p.N l (R.X t) (P.om.g l q t) p.M y m⟩,
    ⟨P.om.L, fun l q t y ↦ vParCRing g (B.xc t) p.N l (R.X t) (P.om.g l q t) p.M y m +
      vPerpCRing g (B.xc t) p.N l (R.X t) (P.om.g l q t) p.M y m⟩⟩ with hQdef
  have hQ0 : ∀ (q : Fin 2) (s : ℝ), Q.th.g 0 q s = (fun _ ↦ 0) ∧ Q.om.g 0 q s = (fun _ ↦ 0) := by
    intro q s
    have h0 := (hP0 q s).2
    constructor
    · funext y
      change vParSRing g (B.xc s) p.N 0 (R.X s) (P.om.g 0 q s) p.M y m +
          vPerpSRing g (B.xc s) p.N 0 (R.X s) (P.om.g 0 q s) p.M y m = 0
      obtain ⟨⟨e1, -, e3, -⟩, -⟩ :=
        time_rates_force_good_brace_ring_s_pot_2_auxU_v_zero g (B.xc s) p.N 0 (R.X s) p.M 0 y
      rw [h0, e1, e3]; simp
    · funext y
      change vParCRing g (B.xc s) p.N 0 (R.X s) (P.om.g 0 q s) p.M y m +
          vPerpCRing g (B.xc s) p.N 0 (R.X s) (P.om.g 0 q s) p.M y m = 0
      obtain ⟨⟨-, e2, -, e4⟩, -⟩ :=
        time_rates_force_good_brace_ring_s_pot_2_auxU_v_zero g (B.xc s) p.N 0 (R.X s) p.M 0 y
      rw [h0, e2, e4]; simp
  have hQs : ∀ (l : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) (Q.th.g l q) ∧
      Layer.EnvSmooth (Icc B.tIn B.τ) (Q.om.g l q) := by
    intro l q
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have e1 : (fun z : ℝ × R2 ↦ Q.th.g 0 q z.1 z.2) = fun _ ↦ 0 := by funext z; rw [(hQ0 q z.1).1]
      have e2 : (fun z : ℝ × R2 ↦ Q.om.g 0 q z.1 z.2) = fun _ ↦ 0 := by funext z; rw [(hQ0 q z.1).2]
      exact ⟨by unfold Layer.EnvSmooth; rw [e1]; exact contDiffOn_const,
          by unfold Layer.EnvSmooth; rw [e2]; exact contDiffOn_const⟩
    · obtain ⟨h1, h2, h3, h4, -⟩ := (hVl l hl q).1 p.M m
      exact ⟨h1.add h3, h2.add h4⟩
  have hQsupp : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B.tIn B.τ,
      tsupport (Q.th.g l q t) ⊆ Metric.ball 0 (p.gammaStar * p.ell) ∧ tsupport (Q.om.g l q t) ⊆
        Metric.ball 0 (p.gammaStar * p.ell) := by
    intro l q t ht
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [(hQ0 q t).1, (hQ0 q t).2]
      simp
    · obtain ⟨-, -, -, -, hs⟩ := (hVl l hl q).1 p.M m
      obtain ⟨h1, h2⟩ := hs t ht
      have eS : Q.th.g l q t = fun x ↦ vSRing g (B.xc t) p.N l (R.X t) (P.om.g l q t) p.M x m := by
        rfl
      have eC : Q.om.g l q t = fun x ↦ vCRing g (B.xc t) p.N l (R.X t) (P.om.g l q t) p.M x m := by
        rfl
      rw [eS, eC]
      exact ⟨h1.trans (hPsupp l q t ht).2, h2.trans (hPsupp l q t ht).2⟩
  have hreal : ∀ s ∈ Icc B.tIn B.τ, ∀ x, Def46r.vMf B R p.N P s x m =
      Layer.Pres2.realTh R.X p.N Q s x + Layer.Pres2.realOm R.X p.N Q s x := by
    intro s hs x
    exact time_rates_force_good_brace_ring_s_pot_2_auxU_vMf_real R p.N hN1 P m s (hxc s hs)
        (hph s hs) (fun q ↦ (hP0 q s).2)
      (fun l _ q ↦ ⟨Layer.timeRows_recip_aux_slice hab _ (hPsm l q).2 s hs, (hPsupp l q s hs).2⟩) x
  have htrig : ∀ (l : ℕ) (q : Fin 2),
      Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Real.sin (Layer.Pres2.phase R.X p.N l q s x)) ∧
      Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Real.cos (Layer.Pres2.phase R.X p.N l q s x)) := by
    intro l q
    have hphj : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Layer.Pres2.phase R.X p.N l q s x) := by
      unfold Layer.Pres2.phase
      exact (hXj.const_smul (p.N * (l : ℝ))).add contDiffOn_const
    exact ⟨Real.contDiff_sin.comp_contDiffOn hphj, Real.contDiff_cos.comp_contDiffOn hphj⟩
  have hRTs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Layer.Pres2.realTh R.X p.N Q s x) := by
    unfold Layer.Pres2.realTh
    exact ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦ (hQs l q).1.mul (htrig l q).1
  have hROs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Layer.Pres2.realOm R.X p.N Q s x) := by
    unfold Layer.Pres2.realOm
    exact ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦ (hQs l q).2.mul (htrig l q).2
  obtain ⟨Φ, hΦ⟩ : ∃ x : ℝ, x = Lg ^ D := ⟨_, rfl⟩
  have hLgle : ∀ c c' : ℝ, c ≤ c' → Lg ^ c ≤ Lg ^ c' :=
    fun c c' h ↦ Real.rpow_le_rpow_of_exponent_le hlog h
  have hΦ1 : 1 ≤ Φ := by rw [hΦ]; exact Real.one_le_rpow hlog hD0
  have hΦpos : 0 < Φ := lt_of_lt_of_le one_pos hΦ1
  have habsCg : |Cg| ≤ D := by rw [hD]; linarith only [abs_nonneg Cg]
  have hgΦ : p.gauge Cg ≤ Φ := by rw [hgauge, hΦ]; exact hLgle _ _ ((le_abs_self Cg).trans habsCg)
  have hg2Φ : p.gauge Cg ^ 2 ≤ Φ := by
    rw [hgauge, hΦ, ← Real.rpow_natCast (Lg ^ Cg) 2, ← Real.rpow_mul hlog0.le]
    refine hLgle _ _ ?_
    rw [hD]; push_cast; linarith only [le_abs_self Cg, abs_nonneg Cg]
  obtain ⟨hν0, hνle⟩ := Layer.piece_size_om_aux_nu p B.toBackground K Nprev Cg hG
  have hνN : B.nu κ p.N / p.N ≤ Φ := by
    rw [div_le_iff₀ hNpos]
    calc B.nu κ p.N ≤ p.N * p.gauge Cg := hνle
      _ ≤ Φ * p.N := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hgΦ hNpos.le
  obtain ⟨A₂, hA₂⟩ : ∃ x : ℝ, x = 2 * rG * Φ := ⟨_, rfl⟩
  have hA₂1 : 1 ≤ A₂ := by
    rw [hA₂]; exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hrG1) hΦ1
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = K.P * Θ := ⟨_, rfl⟩
  have hrGj : Layer.rowG cφ (j + 1) ≤ rG := by
    rw [hrG]; exact pow_le_pow_right₀ hcφ1 (Nat.pow_le_pow_left (by omega) 2)
  have hρ0 : 0 ≤ ρ := by rw [hρ, hΘdef]; positivity
  have hρA : ρ ≤ Lst * A₂ := by
    rw [hρ, hA₂, hΘdef]
    have hLP : L + K.P ^ 2 ≤ 2 * Lst := by
      have := hBT.planar.P2_le
      have : L ≤ Lst := le_add_of_nonneg_right (mul_nonneg hbbar0 hσ0)
      linarith
    calc K.P * (Layer.rowG cφ (j + 1) * (L + K.P ^ 2)) ≤ Φ * (rG * (2 * Lst)) :=
          mul_le_mul ((hG.P).trans hgΦ) (mul_le_mul hrGj hLP (by positivity) hrGpos.le)
            (by positivity) hΦpos.le
      _ = Lst * (2 * rG * Φ) := by ring
  have hes : ∀ s ∈ Icc B.tIn B.τ, 0 ≤ max (envScale p R 1 s) 0 ∧ max (envScale p R 1 s) 0 ≤
      2 * p.N ^ p.β := by
    intro s hs
    refine ⟨le_max_right _ _, max_le ?_ (by positivity)⟩
    obtain ⟨_, hgle⟩ := hA s hs
    have h1 : envScale p R 1 s = R.growth s * p.thetaSeed := by simp [envScale]
    rw [h1]
    have hθp : 0 ≤ p.thetaPark := p.thetaPark_pos.le
    have hgle16 : R.growth s * p.thetaSeed ≤ 64 * p.thetaPark := hgle.trans (by linarith only [hθp])
    refine hgle16.trans ?_
    have hsplit : p.thetaPark = p.N ^ p.β * (p.N)⁻¹ := by
      change p.N ^ (-1 + p.β) = _
      rw [show (-1 + p.β) = p.β + (-1 : ℝ) from by ring, Real.rpow_add hNpos, Real.rpow_neg_one]
    rw [hsplit]
    have hb0 : 0 ≤ p.N ^ p.β := Real.rpow_nonneg hNpos.le _
    have hinv : 64 * (p.N)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, mul_one_div, div_le_iff₀ hNpos]; linarith only [hpN8]
    calc 64 * (p.N ^ p.β * (p.N)⁻¹) = p.N ^ p.β * (64 * (p.N)⁻¹) := by ring
      _ ≤ p.N ^ p.β * 2 := mul_le_mul_of_nonneg_left hinv hb0
      _ = 2 * p.N ^ p.β := by ring
  obtain ⟨Bph, hBph⟩ : ∃ x : ℝ, x = p.gammaStar + K.CX + cφ * (1 + |p.gauge Cg ^ 2|) + 1 := ⟨_, rfl⟩
  have hγ1 := (hph B.tIn (left_mem_Icc.2 hab.le)).one_le_γ
  have hγpos : 0 < p.gammaStar := lt_of_lt_of_le one_pos hγ1
  have hCXpos := (hph B.tIn (left_mem_Icc.2 hab.le)).CX_pos
  have hcφ0 : 0 < cφ := lt_of_lt_of_le one_pos hcφ1
  have hBph0 : 0 ≤ Bph := by linarith
  have hBphle : Bph ≤ 4 * c5 * Φ := by
    rw [hBph, abs_of_nonneg hMX0, hc5]
    have h1 : p.gammaStar ≤ Φ := hG.gammaStar.trans hgΦ
    have h2 : K.CX ≤ Φ := hG.CX.trans hgΦ
    have h3 : cφ * (1 + p.gauge Cg ^ 2) ≤ cφ * (2 * Φ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hΦ1, hg2Φ]) hcφ0.le
    have h5 : Φ ≤ cφ * Φ := le_mul_of_one_le_left hΦpos.le hcφ1
    linarith only [h1, h2, h3, h5, hΦ1]
  obtain ⟨W, hW⟩ : ∃ x : ℝ, x = 1 * A₂ * p.N ^ (2 * p.β) := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by
    rw [hW]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le le_rfl hA₂1) hlam1
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z : ℝ → ℝ, Z = fun s ↦ Cfs * (4 * c5 * Φ) ^ efs * Φ * ((m0' : ℝ) + 2) *
      (Cωs * Lg ^ Cωs * max (envScale p R 1 s) 0) := ⟨_, rfl⟩
  have hZ₁0 : ∀ s, 0 ≤ Z₁ s := fun s ↦ by
    rw [hZ₁]
    have : 0 ≤ max (envScale p R 1 s) 0 := le_max_right _ _
    have : 0 ≤ c5 := by linarith
    positivity
  have hlam : ∀ a : ℕ, 0 < Layer.lamPow p a := Layer.lamPow_pos p
  have hcoefQ : ∀ (l : ℕ), 1 ≤ l → ∀ n ≤ j + 1, ∀ m' ≤ m0', ∀ s ∈ Icc B.tIn B.τ, ∀ (q : Fin 2),
      Analysis.cnorm m' (fun x ↦
        iteratedDerivWithin n (fun s' ↦ Q.th.g l q s' x) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (Z₁ s * (Lst * W) ^ n * (p.N ^ (2 * p.β)) ^ m') ∧
      Analysis.cnorm m' (fun x ↦
        iteratedDerivWithin n (fun s' ↦ Q.om.g l q s' x) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (Z₁ s * (Lst * W) ^ n * (p.N ^ (2 * p.β)) ^ m') := by
    intro l hl n hn m' hm' s hs q
    obtain ⟨hsm, hrows⟩ := hVl l hl q
    obtain ⟨hrPS, hrPC, hrQS, hrQC⟩ := hrows n hn s hs m' p.M (by rw [hMp, himax, hm0']; omega)
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hG0l : ∀ i t', 0 ≤ B.nu κ p.N *
        ((cnt : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
        max (envScale p R 1 t') 0 * Layer.lamPow p i)) * l := by
      intro i t'
      have := hCω0 i; have := (hlam i).le; have : 0 ≤ max (envScale p R 1 t') 0 := le_max_right _ _
      positivity
    have hpc0 : 0 ≤ Layer.phaseConv (fun i t ↦
        B.nu κ p.N * ((cnt : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
          max (envScale p R 1 t) 0 * Layer.lamPow p i)) * l) (K.P * Θ) n s / (p.N * l) := by
      refine div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hG0l i s) (pow_nonneg ?_ _))
          (by positivity)
      rw [hΘdef]; positivity
    have hb0 : 0 ≤ p.gammaStar + K.CX + cφ * (1 + |p.gauge Cg ^ 2|) + 1 := by positivity
    have hX1_0 : 0 ≤ Cv (j + 1) *
        (p.gammaStar + K.CX + cφ * (1 + |p.gauge Cg ^ 2|) + 1) ^ ev (j + 1) *
        (Layer.phaseConv (fun i t ↦ B.nu κ p.N *
          ((cnt : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
          max (envScale p R 1 t) 0 * Layer.lamPow p i)) * l) (K.P * Θ) n s / (p.N * l) * (p.N ^ (2 *
            p.β)) ^ m') := by
      have := hCv0 (j + 1); positivity
    have hfrac : p.N ^ (2 * p.β) / (p.N * l) ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc p.N ^ (2 * p.β) ≤ p.N := hlamN
        _ = p.N * 1 := (mul_one _).symm
        _ ≤ p.N * l := mul_le_mul_of_nonneg_left hl1 hNpos.le
    have hX2le : Cv (j + 1) * (p.gammaStar + K.CX + cφ * (1 + |p.gauge Cg ^ 2|) + 1) ^ ev (j + 1) *
        (Layer.phaseConv (fun i t ↦ B.nu κ p.N *
          ((cnt : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
          max (envScale p R 1 t) 0 * Layer.lamPow p i)) * l) (K.P * Θ) n s / (p.N * l) * (p.N ^ (2 *
            p.β) / (p.N * l)) *
          (p.N ^ (2 * p.β)) ^ m') ≤
        Cv (j + 1) * (p.gammaStar + K.CX + cφ * (1 + |p.gauge Cg ^ 2|) + 1) ^ ev (j + 1) *
        (Layer.phaseConv (fun i t ↦ B.nu κ p.N *
          ((cnt : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
          max (envScale p R 1 t) 0 * Layer.lamPow p i)) * l) (K.P * Θ) n s / (p.N * l) * (p.N ^ (2 *
            p.β)) ^ m') := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hCv0 _) (pow_nonneg hb0 _))
      calc _ ≤ Layer.phaseConv (fun i t ↦
          B.nu κ p.N * ((cnt : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
            max (envScale p R 1 t) 0 * Layer.lamPow p i)) * l) (K.P * Θ) n s / (p.N *
              l) * 1 * (p.N ^
              (2 * p.β)) ^ m' := by
            gcongr
        _ = _ := by rw [mul_one]
    have hmaj :
        2 * (Cv (j + 1) * (p.gammaStar + K.CX + cφ * (1 + |p.gauge Cg ^ 2|) + 1) ^ ev (j + 1) *
        (Layer.phaseConv (fun i t ↦ B.nu κ p.N *
          ((cnt : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
          max (envScale p R 1 t) 0 * Layer.lamPow p i)) * l) (K.P * Θ) n s / (p.N * l) * (p.N ^
            (2 * p.β)) ^ m')) ≤
        Z₁ s * (Lst * W) ^ n * (p.N ^ (2 * p.β)) ^ m' := by
      rw [time_rates_force_good_brace_ring_s_pot_2_auxU_pc _ _ _ _ _ hl0.ne', ← hρ, ← hBph]
      obtain ⟨_, -⟩ := hes s hs
      simp only [hZ₁]
      rw [hW, hCfs]
      have hre :
          2 * (Cv (j + 1) * Bph ^ ev (j + 1) *
            ((B.nu κ p.N * cnt / p.N * ∑ i ∈ Finset.range (n + 1),
          Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 s) 0 *
            Layer.lamPow p i * ρ ^ (n - i)) *
            (p.N ^ (2 * p.β)) ^ m')) =
          (2 * Cv (j + 1)) * Bph ^ ev (j + 1) *
            ((B.nu κ p.N * cnt / p.N * ∑ i ∈ Finset.range (n + 1),
          Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 s) 0 *
            Layer.lamPow p i * ρ ^ (n - i)) *
            (p.N ^ (2 * p.β)) ^ m') := by ring
      rw [hre]
      refine time_rates_force_good_brace_ring_s_pot_2_auxU_maj n m0' (ev (j + 1)) efs m' _
          (2 * Cv (j + 1)) Bph (B.nu κ p.N) p.N cnt Mβ _ c5 Φ
        (Cωs * Lg ^ Cωs * max (envScale p R 1 s) 0) Lst A₂ (p.N ^ (2 * p.β)) ρ hNpos hν0 hνN hΦ1
          hc51 hBph0 hBphle
        (by have := hCv0 (j + 1); positivity) (by linarith [hCvle _ hjm]) (by positivity)
          (Nat.cast_nonneg _) hcntM (hefle _ hjm)
        ((hn.trans hjm).trans (by rw [hm0']; omega)) (by positivity) hLst1 hA₂1 hlam1 hρ0 hρA ?_ ?_
      · intro i' hi'
        have hi'm : i' ≤ m0β + 1 := hi'.trans (hn.trans hjm)
        have hlp : Layer.lamPow p i' = (p.N ^ (2 * p.β)) ^ i' := by
          unfold Layer.lamPow; rw [← Real.rpow_natCast (p.N ^ (2 * p.β)) i',
              ← Real.rpow_mul hNpos.le]
        rw [hlp, ← hLg]
        have h1 : Cω i' * Lg ^ Cω i' ≤ Cωs * Lg ^ Cωs :=
          mul_le_mul (hCωle i' hi'm) (hLgle _ _ (hCωle i' hi'm)) (Real.rpow_nonneg hlog0.le _) hCωs0
        have : 0 ≤ (L + bbar * B.sigma κ) ^ i' * max (envScale p R 1 s) 0 * (p.N ^ (2 * p.β)) ^
            i' := by positivity
        calc Cω i' * Lg ^ Cω i' * (L + bbar * B.sigma κ) ^ i' * max (envScale p R 1 s) 0 *
              (p.N ^ (2 * p.β)) ^ i'
            = (Cω i' * Lg ^ Cω i') * ((L + bbar * B.sigma κ) ^ i' * max (envScale p R 1 s) 0 *
              (p.N ^ (2 * p.β)) ^ i') := by ring
          _ ≤ (Cωs * Lg ^ Cωs) * ((L + bbar * B.sigma κ) ^ i' * max (envScale p R 1 s) 0 *
              (p.N ^ (2 * p.β)) ^ i') :=
              mul_le_mul_of_nonneg_right h1 this
          _ = _ := by ring
      · intro i' _
        have := hCω0 i'; have := (hlam i').le; positivity
    have hX2_0 : 0 ≤ Cv (j + 1) *
        (p.gammaStar + K.CX + cφ * (1 + |p.gauge Cg ^ 2|) + 1) ^ ev (j + 1) *
        (Layer.phaseConv (fun i t ↦ B.nu κ p.N *
          ((cnt : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
          max (envScale p R 1 t) 0 * Layer.lamPow p i)) * l) (K.P * Θ) n s / (p.N * l) * (p.N ^ (2 *
            p.β) / (p.N * l)) *
          (p.N ^ (2 * p.β)) ^ m') := by
      have := hCv0 (j + 1); positivity
    have hsumle := (add_le_add le_rfl hX2le).trans ((two_mul _).symm.le.trans hmaj)
    exact ⟨time_rates_force_good_brace_ring_s_pot_2_auxU_compRow2 hab _ _ (fun k ↦ (hsm p.M k).1)
        (fun k ↦ (hsm p.M k).2.2.1) n m' hs m hX1_0
        hX2_0 hrPS hrQS hsumle,
      time_rates_force_good_brace_ring_s_pot_2_auxU_compRow2 hab _ _ (fun k ↦ (hsm p.M k).2.1)
        (fun k ↦ (hsm p.M k).2.2.2.1) n m' hs m hX1_0
        hX2_0 hrPC hrQC hsumle⟩
  have hrowsQ : ∀ n ≤ j + 1, ∀ m' ≤ m0', ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
      (l ≤ Q.th.L → Analysis.cnorm m' (fun x ↦
        iteratedDerivWithin n (fun s' ↦ Q.th.g l q s' x) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (Z₁ s * (Lst * W) ^ n * (p.N ^ (2 * p.β)) ^ m')) ∧
      (l ≤ Q.om.L → Analysis.cnorm m' (fun x ↦
        iteratedDerivWithin n (fun s' ↦ Q.om.g l q s' x) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (Z₁ s * (Lst * W) ^ n * (p.N ^ (2 * p.β)) ^ m')) := by
    intro n hn m' hm' s hs l q
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have zr : ∀ (F : ℝ → R2 → ℝ), (∀ s', F s' = fun _ ↦ 0) →
          Analysis.cnorm m' (fun x ↦ iteratedDerivWithin n (fun s' ↦ F s' x) (Icc B.tIn B.τ) s) ≤
            ENNReal.ofReal (Z₁ s * (Lst * W) ^ n * (p.N ^ (2 * p.β)) ^ m') := by
        intro F hF
        have e : (fun x ↦ iteratedDerivWithin n (fun s' ↦ F s' x) (Icc B.tIn B.τ) s) =
            fun _ ↦ 0 := by
          cas
        rw [e]
        refine Analysis.cnorm_le_of_forall_le fun w _ x ↦ ?_
        rw [Analysis.iterPartial_zero w, abs_zero]
        have := hZ₁0 s; positivity
      exact ⟨fun _ ↦ zr _ fun s' ↦ (hQ0 q s').1, fun _ ↦ zr _ fun s' ↦ (hQ0 q s').2⟩
    · obtain ⟨h1, h2⟩ := hcoefQ l hl n hn m' hm' s hs q
      exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
  have hkm : k ≤ m0' := by rw [hm0']; have := hm0p; omega
  obtain ⟨hRawT, hRawO⟩ := hRPk p hpβ hpN4 R K Nprev hH hA j L hBT _ hMX Q m0' (p.N ^ (2 * p.β))
    (fun n s ↦ Z₁ s * (Lst * W) ^ n) (fun n s ↦ Z₁ s * (Lst * W) ^ n) hlam1 hlamN
    (fun n s ↦ by have := hZ₁0 s; positivity) (fun n s ↦ by have := hZ₁0 s; positivity)
    hQs hrowsQ hQsupp j' hj' k hkm t ht
  have hslT : ∀ x, ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ Layer.Pres2.realTh R.X p.N Q s x)
      (Icc B.tIn B.τ) t := fun x ↦
    ((Layer.timeRows_mul_fun_aux_tslice hab _ hRTs x) t ht).of_le (by exact_mod_cast le_top)
  have hslO : ∀ x, ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ Layer.Pres2.realOm R.X p.N Q s x)
      (Icc B.tIn B.τ) t := fun x ↦
    ((Layer.timeRows_mul_fun_aux_tslice hab _ hROs x) t ht).of_le (by exact_mod_cast le_top)
  have hfun :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ Def46r.vMf B R p.N P s x m) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦ Layer.Pres2.realTh R.X p.N Q s x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin j' (fun s ↦ Layer.Pres2.realOm R.X p.N Q s x) (Icc B.tIn B.τ) t := by
    funext x
    rw [iteratedDerivWithin_congr (fun s hs ↦ hreal s hs x) ht]
    exact iteratedDerivWithin_fun_add ht hU (hslT x) (hslO x)
  rw [hfun]
  have hcT : ContDiff ℝ k (fun x ↦
      iteratedDerivWithin j' (fun s ↦ Layer.Pres2.realTh R.X p.N Q s x) (Icc B.tIn B.τ) t) :=
    (Layer.timeRows_mul_fun_aux_xsmooth hab _ hRTs j' t ht).of_le (by exact_mod_cast le_top)
  have hcO : ContDiff ℝ k (fun x ↦
      iteratedDerivWithin j' (fun s ↦ Layer.Pres2.realOm R.X p.N Q s x) (Icc B.tIn B.τ) t) :=
    (Layer.timeRows_mul_fun_aux_xsmooth hab _ hROs j' t ht).of_le (by exact_mod_cast le_top)
  refine (Analysis.cnorm_add_le hcT hcO).trans ?_
  have hQL : ((P.om.L : ℝ) + 1) ≤ cP := by
    rw [hcP]
    have h1 : (P.om.L : ℝ) ≤ 2 ^ jp := by exact_mod_cast hPL.2
    have h2 : (2 : ℝ) ^ jp ≤ 2 ^ Mβ := pow_le_pow_right₀ (by norm_num) (hMp ▸ hjpM)
    linarith only [h1, h2]
  obtain ⟨hest0, hest⟩ := hes t ht
  have hβhalf : p.β ≤ 1 / 2 := by linarith only [p.β_le]
  have hfinv := time_rates_force_good_brace_ring_s_pot_2_auxU_fin (k := k) (j' := j') (m0β := m0')
      (efs := efs) (E := E) (P := K.P) (QL := (P.om.L : ℝ) + 1) (Z := Z₁ t)
    hN1 hlog hΦ hD0 hL1 (le_add_of_nonneg_right (mul_nonneg hbbar0 hσ0))
      (zero_le_one.trans (hCrp1 _))
    (hCrpm (j' + k) (2 * m0' + 1) (by rw [hm0'] at hkm ⊢; omega)) hcP1 (by positivity) hQL hγpos.le
      (hG.gammaStar.trans hgΦ) hMX0 hg2Φ
    hBT.planar.P2_le hkm ((hj'.trans hjm).trans (by rw [hm0']; omega)) hCfs0 hc51 hCωs0 hest0 hest
      (by simp only [hZ₁]) hK₃ hrG1 hW hA₂ hlam1
    p.β_pos.le hβhalf hE hPOLY
  have hboth := ENNReal.ofReal_le_ofReal hfinv
  have hsum := add_le_add (hRawT.trans hboth) (hRawO.trans hboth)
  refine hsum.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpoly : 2 * (POLY * Lg ^ (D * E + Cωs)) ≤ Cu * Lg ^ Cu := by
    rw [hCu]
    have hDE : (0 : ℝ) ≤ D * E + Cωs := by positivity
    calc 2 * (POLY * Lg ^ (D * E + Cωs)) = (2 * POLY) * Lg ^ (D * E + Cωs) := by ring
      _ ≤ (2 * POLY + (D * E + Cωs) + 1) * Lg ^ (2 * POLY + (D * E + Cωs) + 1) :=
          mul_le_mul (by linarith only [hDE]) (hLgle _ _ (by linarith only [hPOLY0]))
            (Real.rpow_nonneg hlog0.le _)
            (by linarith only [hDE, hPOLY0])
  have : 0 ≤ Lst ^ j' * p.N ^ (p.β + k + j') := by positivity
  calc POLY * Lg ^ (D * ↑E + Cωs) * Lst ^ j' * p.N ^ (p.β + ↑k + ↑j') +
        POLY * Lg ^ (D * ↑E + Cωs) * Lst ^ j' * p.N ^ (p.β + ↑k + ↑j')
      = 2 * (POLY * Lg ^ (D * ↑E + Cωs)) * (Lst ^ j' * p.N ^ (p.β + ↑k + ↑j')) := by ring
    _ ≤ (Cu * Lg ^ Cu) * (Lst ^ j' * p.N ^ (p.β + ↑k + ↑j')) :=
      mul_le_mul_of_nonneg_right hpoly this
    _ = Cu * Real.log p.N ^ Cu * (L + bbar * B.sigma κ) ^ j' * p.N ^ (p.β + ↑k + ↑j') := by
      rw [hLg, hLst]; ring

/-- Smoothness, support and time rows of the model velocity together. -/
theorem time_rates_force_good_brace_ring_s_pot_2_auxU_vMfRows (g : RingGeom) (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr Cu : ℝ, 1 ≤ Cu ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → j ≤ p.m0 →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (jp : ℕ), 1 ≤ jp → jp ≤ p.M → ∀ (cnt : ℕ) (P : Layer.Pres2),
        (cnt = 1 ∧ P = pieceFam Pr p R Nprev jp jp ∨ cnt ≤ jp ∧
          P = sumTo (pieceFam Pr p R Nprev jp) cnt) →
      ∀ m : Fin 2,
        Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Def46r.vMf B R p.N P s x m) ∧
        (∀ t ∈ Icc B.tIn B.τ, tsupport (fun x ↦ Def46r.vMf B R p.N P t x m) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell)) ∧
        ∀ j' ≤ j + 1, ∀ k ≤ p.m0 + 2, ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
            Def46r.vMf B R p.N P s x m) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (Cu * Real.log p.N ^ Cu * (L + bbar * B.sigma κ) ^ j' *
              p.N ^ (p.β + k + j')) := by
  obtain ⟨NA, hA'⟩ := time_rates_force_good_brace_ring_s_pot_2_auxU_vMfA g Pr β Cg hCg
  obtain ⟨NB, Cu, hCu, hB'⟩ := time_rates_force_good_brace_ring_s_pot_2_auxU_vMfB g Pr β Cg hCg
  refine ⟨max NA NB, Cu, hCu, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j L hBT hNL hjm0 bbar hbbar0 hB jp hjp hjpM cnt P hP m
  obtain ⟨h1, h2⟩ := hA' p hpβ ((le_max_left _ _).trans hpN) R K Nprev hH hA j L hBT hNL hjm0 bbar
      hbbar0 hB jp hjp hjpM cnt P hP m
  exact ⟨h1, h2, hB' p hpβ ((le_max_right _ _).trans hpN) R K Nprev hH hA j L hBT hNL hjm0 bbar
      hbbar0 hB jp hjp hjpM cnt P hP m⟩

/-- For an admissible node the closed disc of radius `2 R₀` lies in the half-plane `r > 0` of
offsets. -/
theorem time_rates_force_good_brace_ring_s_asm_5_aux_closedBall_sub_halfPlaneN {g : RingGeom}
    {xc : R2} (hxc : g.NodeOK xc) :
    Metric.closedBall (0 : R2) (2 * g.R₀) ⊆ halfPlaneN g xc := by
  intro x hx
  change 0 < g.radN xc x
  unfold RingGeom.radN RingGeom.rad Ring3D.rr
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have h1 : |xc 1| ≤ ‖xc‖ := by have := PiLp.norm_apply_le xc 1; rwa [Real.norm_eq_abs] at this
  have h2 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at this
  have h3 : ‖xc‖ ≤ g.R₀ / 2 := hxc
  have h4 := g.R₀_le
  have h5 := g.r₀_pos
  have h6 := neg_abs_le (xc 1)
  have h7 := neg_abs_le (x 1)
  rw [PiLp.add_apply]
  linarith

/-- A field jointly smooth on the region `r > 0` and supported in the disc of radius `2 R₀` at each
time is jointly smooth on the plane. -/
theorem time_rates_force_good_brace_ring_s_asm_5_aux_envSmooth_of_halfPlane {g : RingGeom}
    {B : NodeBackground g} (f : ℝ → R2 → ℝ)
    (hxc : ContinuousOn B.xc (Icc B.tIn B.τ)) (hok : ∀ t ∈ Icc B.tIn B.τ, g.NodeOK (B.xc t))
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2)
      {z | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)})
    (hsupp : ∀ t ∈ Icc B.tIn B.τ, tsupport (f t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀)) :
    Layer.EnvSmooth (Icc B.tIn B.τ) f := by
  intro z hz
  obtain ⟨ht, -⟩ := mem_prod.1 hz
  by_cases hx : z.2 ∈ Metric.closedBall (0 : R2) (2 * g.R₀)
  · have hzD : z ∈ {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
      ⟨ht, time_rates_force_good_brace_ring_s_asm_5_aux_closedBall_sub_halfPlaneN (hok z.1 ht) hx⟩
    have hrad : Continuous (fun x : R2 ↦ g.rad x) := by
      unfold RingGeom.rad Ring3D.rr
      exact continuous_const.add (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
    have hcont : ContinuousWithinAt (fun w : ℝ × R2 ↦ g.radN (B.xc w.1) w.2)
        (Icc B.tIn B.τ ×ˢ (univ : Set R2)) z := by
      unfold RingGeom.radN
      have h1 : ContinuousWithinAt (fun w : ℝ × R2 ↦ B.xc w.1)
          (Icc B.tIn B.τ ×ˢ (univ : Set R2)) z :=
        (hxc z.1 ht).comp continuous_fst.continuousWithinAt (fun w hw ↦ (mem_prod.1 hw).1)
      exact hrad.continuousAt.comp_continuousWithinAt (h1.add continuous_snd.continuousWithinAt)
    have hpre := hcont.preimage_mem_nhdsWithin (Ioi_mem_nhds hzD.2)
    have hDn : {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∈
        𝓝[Icc B.tIn B.τ ×ˢ (univ : Set R2)] z :=
      Filter.mem_of_superset (Filter.inter_mem hpre self_mem_nhdsWithin)
        (fun w hw ↦ ⟨(mem_prod.1 hw.2).1, hw.1⟩)
    exact (hf z hzD).mono_of_mem_nhdsWithin hDn
  · have hO : (univ : Set ℝ) ×ˢ (Metric.closedBall (0 : R2) (2 * g.R₀))ᶜ ∈ 𝓝 z :=
      (isOpen_univ.prod Metric.isClosed_closedBall.isOpen_compl).mem_nhds ⟨trivial, hx⟩
    have hzero :
        ∀ w ∈ Icc B.tIn B.τ ×ˢ (univ : Set R2) ∩
        (univ : Set ℝ) ×ˢ (Metric.closedBall (0 : R2) (2 * g.R₀))ᶜ,
        (fun w : ℝ × R2 ↦ f w.1 w.2) w = (fun _ ↦ (0 : ℝ)) w := fun w hw ↦
      image_eq_zero_of_notMem_tsupport (fun h ↦
        (mem_prod.1 hw.2).2 (hsupp w.1 (mem_prod.1 hw.1).1 h))
    have h0 : ContDiffWithinAt ℝ ∞ (fun _ : ℝ × R2 ↦ (0 : ℝ)) (Icc B.tIn B.τ ×ˢ (univ : Set R2))
        z := contDiffWithinAt_const
    refine h0.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin _ hO) hzero) ?_
    exact hzero z ⟨hz, ⟨trivial, hx⟩⟩

/-- The background vorticity is jointly smooth on the region `r > 0`, being the curl of the velocity
there. -/
theorem time_rates_force_good_brace_ring_s_asm_5_aux_Om_halfPlane {g : RingGeom}
    {B : NodeBackground g} (hab : B.tIn < B.τ)
    (hxc : ContinuousOn B.xc (Icc B.tIn B.τ))
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      {z | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)})
    (hOm : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ halfPlaneN g (B.xc t), B.Om t x = curl2 (B.U t) x) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Om z.1 z.2)
      {z | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
  set D := {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}
  have hrad : Continuous (fun x : R2 ↦ g.rad x) := by
    unfold RingGeom.rad Ring3D.rr
    exact continuous_const.add (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hHopen : ∀ xc : R2, IsOpen (halfPlaneN g xc) := fun xc ↦ by
    unfold halfPlaneN RingGeom.radN
    exact isOpen_lt continuous_const (hrad.comp (continuous_const.add continuous_id))
  have hDn : ∀ z ∈ D, D ∈ 𝓝[Icc B.tIn B.τ ×ˢ (univ : Set R2)] z := by
    intro z hz
    have hcont : ContinuousWithinAt (fun w : ℝ × R2 ↦ g.radN (B.xc w.1) w.2)
        (Icc B.tIn B.τ ×ˢ (univ : Set R2)) z := by
      unfold RingGeom.radN
      have h1 : ContinuousWithinAt (fun w : ℝ × R2 ↦ B.xc w.1)
          (Icc B.tIn B.τ ×ˢ (univ : Set R2)) z :=
        (hxc z.1 hz.1).comp continuous_fst.continuousWithinAt (fun w hw ↦ (mem_prod.1 hw).1)
      exact hrad.continuousAt.comp_continuousWithinAt (h1.add continuous_snd.continuousWithinAt)
    have hpre := hcont.preimage_mem_nhdsWithin (Ioi_mem_nhds hz.2)
    exact Filter.mem_of_superset (Filter.inter_mem hpre self_mem_nhdsWithin) (fun w hw ↦
        ⟨(mem_prod.1 hw.2).1, hw.1⟩)
  have hDsub : D ⊆ Icc B.tIn B.τ ×ˢ (univ : Set R2) := fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hUD : UniqueDiffOn ℝ D := by
    intro z hz
    have h1 : UniqueDiffWithinAt ℝ (Icc B.tIn B.τ ×ˢ (univ : Set R2)) z :=
      ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ) z (hDsub hz)
    have h2 := h1.inter' (hDn z hz)
    rwa [inter_eq_right.2 hDsub] at h2
  have hUc : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 c) D := fun c ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) c).contDiff.comp_contDiffOn
      ((EuclideanSpace.equiv (Fin 2) ℝ).contDiff.comp_contDiffOn hU)
  have hG : ∀ c : Fin 2, ContDiffOn ℝ ∞
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ B.U z.1 z.2 c) D) D := fun c ↦
    (hUc c).fderivWithin hUD (by simp)
  have hGv : ∀ (c i : Fin 2),
      ContDiffOn ℝ ∞ (fun z ↦
        fderivWithin ℝ (fun z : ℝ × R2 ↦ B.U z.1 z.2 c) D z ((0 : ℝ), e i)) D :=
    fun c i ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), e i)).contDiff.comp_contDiffOn (hG c)
  have hpd : ∀ (c i : Fin 2), ∀ z ∈ D, pd i (fun y ↦ B.U z.1 y c) z.2 =
      fderivWithin ℝ (fun z : ℝ × R2 ↦ B.U z.1 z.2 c) D z ((0 : ℝ), e i) := by
    intro c i z hz
    have hdiff : DifferentiableWithinAt ℝ (fun z : ℝ × R2 ↦ B.U z.1 z.2 c) D z :=
      (hUc c).differentiableOn (by simp) z hz
    have hF := hdiff.hasFDerivWithinAt
    have hι : HasFDerivAt (fun y : R2 ↦ ((z.1, y) : ℝ × R2)) (ContinuousLinearMap.inr ℝ ℝ R2) z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have hmaps : MapsTo (fun y : R2 ↦ ((z.1, y) : ℝ × R2)) (halfPlaneN g (B.xc z.1)) D :=
      fun y hy ↦ ⟨hz.1, hy⟩
    have hcomp := hF.comp z.2 hι.hasFDerivWithinAt hmaps
    have hat : HasFDerivAt (fun y : R2 ↦ B.U z.1 y c)
        ((fderivWithin ℝ (fun z : ℝ × R2 ↦ B.U z.1 z.2 c) D z).comp
          (ContinuousLinearMap.inr ℝ ℝ R2)) z.2 :=
      hcomp.hasFDerivAt ((hHopen _).mem_nhds hz.2)
    unfold pd
    rw [hat.fderiv]
    simp
  have hcurl : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      fderivWithin ℝ (fun z : ℝ × R2 ↦ B.U z.1 z.2 1) D z ((0 : ℝ), e 0) -
        fderivWithin ℝ (fun z : ℝ × R2 ↦ B.U z.1 z.2 0) D z ((0 : ℝ), e 1)) D := (hGv 1
          0).sub (hGv 0 1)
  refine hcurl.congr fun z hz ↦ ?_
  change B.Om z.1 z.2 = _
  rw [hOm z.1 hz.1 z.2 hz.2]
  unfold curl2
  rw [hpd 1 0 z hz, hpd 0 1 z hz]

end Layer
end Ring
end EulerBlowup
