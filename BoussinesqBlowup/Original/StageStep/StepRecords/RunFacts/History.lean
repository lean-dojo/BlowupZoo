/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.HistoryDict
import BoussinesqBlowup.Original.Layer.Regularity.KinematicsLip
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.StepRecords.LayerRecords
import CAS.CEGA

/-!
# The half region and the history of a partial run

Defines the half region `RegionHalf` of the state space of the tower in which the stepping
estimates hold. From the data and the times of a partial run, the history built from it is
continuous with odd phase blocks (`stepFacts_suppliers_aux_cont_of_times`,
`stepFacts_suppliers_aux_histOdd_of_data_of_times`) and satisfies `HistOK`, and the frame built
from the tower carries its pins (`stepFacts_suppliers_aux_frame_pins_of_times`). Bounds on the
growth, the cross level and the child tilt along the run survive on small balls around the history,
by Lipschitz bounds of the readings in the state (`stepFacts_suppliers_aux_growth_of_data`,
`stepFacts_suppliers_aux_level_of_data_of_times`,
`stepFacts_suppliers_aux_reads_of_data_of_times`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- The half region of the tower state space: every entry at most half the size the region of the
tower equation allows, with invertible matrices and half the margin on the phase gradients. A ball
around a state of the half region lies in the full region. -/
@[expose] def RegionHalf (F : Evolution.Tower.Frame) (R c : ℝ) (r₀ : Fin (F.k + 1) → ℝ) :
    Set (Evolution.Tower.E F) :=
  {z | |z.1| ≤ R / 2 ∧ |z.2.1| ≤ R / 2 ∧ ∀ i : Fin (F.k + 1),
    ‖(z.2.2 i).1‖ ≤ R / 2 ∧ IsUnit (z.2.2 i).2.1 ∧ ‖(z.2.2 i).2.1‖ ≤ Evolution.Tower.γL F r₀ i / 2 ∧
    ‖Ring.inverse (z.2.2 i).2.1‖ ≤ Evolution.Tower.γL F r₀ i / 2 ∧
    IsUnit (z.2.2 i).2.2 ∧ ‖(z.2.2 i).2.2‖ ≤ R / 2 ∧ ‖Ring.inverse (z.2.2 i).2.2‖ ≤ R / 2 ∧
    (i.val + 1 ≤ F.k → ∀ x ∈ ball (0 : R2) (r₀ i), 2 * c ≤
      gradSq (Analysis.Poly.eval (z.2.2 i).1) x) ∧
    2 * c ≤ ‖Analysis.Poly.linVec (z.2.2 i).1‖}

/-- The parking times of a tower at stage `k` increase up to `k`. -/
theorem stepFacts_suppliers_aux_t_mono {κ : ℝ} {Pr : Profiles} {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k) :
    ∀ i j : ℕ, i ≤ j → j ≤ k → T.t i ≤ T.t j := by
  intro i j hij hjk
  rcases eq_or_lt_of_le hij with h | h
  · rw [h]
  · exact (hSR.t_mono (show i ∈ {i | i ≤ k} from le_trans hij hjk) (show j ∈
        {i | i ≤ k} from hjk) h).le

/-- The Taylor polynomial of an odd `C^M` function is odd. -/
theorem stepFacts_suppliers_aux_odd_jet (M : ℕ) {g : R2 → ℝ} (hg : ContDiff ℝ M g)
    (ho : Analysis.IsOdd g) :
    Analysis.IsOdd (Analysis.Poly.eval (Analysis.jet M g)) := by
  rw [Analysis.D3_1_eval_jet]
  exact Analysis.D3_1_odd M g hg ho

/-- Every phase block of the history built from a partial run is an odd polynomial, given odd smooth
phases in the tower. -/
theorem stepFacts_suppliers_aux_histOdd_of_data_of_times {κ : ℝ} {Pr : Profiles}
    {T T' : TowerData κ Pr} {k : ℕ}
    (htm : ∀ i j : ℕ, i ≤ j → j ≤ k → T.t i ≤ T.t j)
    (βnext Te t₁ : ℝ) (htk : T.t k ≤ t₁)
    (hodd : ∀ i : Fin (k + 1), ∀ t ∈ Icc (T.tIn (i.val + 1)) t₁,
      Analysis.IsOdd (T'.X (i.val + 1) t) ∧ ∀ n : ℕ, ContDiff ℝ n (T'.X (i.val + 1) t)) :
    ∀ s ∈ Icc 0 t₁, ∀ i : Fin (k + 1),
      Analysis.IsOdd (Analysis.Poly.eval
        ((Evolution.Tower.historyOf T T' k βnext Te s).2.2 i).1) := by
  intro s hs i
  have htin : T.tIn (i.val + 1) ≤ t₁ := by
    unfold TowerData.tIn
    exact (htm _ _ (by have := i.2; omega) le_rfl).trans htk
  have hmem : max s (T.tIn (i.val + 1)) ∈ Icc (T.tIn (i.val + 1)) t₁ :=
    ⟨le_max_right _ _, max_le hs.2 htin⟩
  obtain ⟨ho, hc⟩ := hodd i _ hmem
  change Analysis.IsOdd (Analysis.Poly.eval
      (Analysis.jet (Evolution.Tower.Pnorm T k βnext (i.val + 1)).M
    (T'.X (i.val + 1) (max s (T.tIn (i.val + 1))))))
  exact stepFacts_suppliers_aux_odd_jet _ (hc _) ho

/-- Taking the jet of the evaluation of a polynomial is continuous in the polynomial. -/
private theorem stepFacts_suppliers_aux_jetEval_cont (M l : ℕ) :
    Continuous (fun G : Analysis.Poly l ↦ Analysis.jet M (Analysis.Poly.eval G)) := by
  refine continuous_pi fun ij ↦ ?_
  have hfun : (fun G : Analysis.Poly l ↦ Analysis.jet M (Analysis.Poly.eval G) ij) = fun G ↦
      G.coeff ij.1.1 ij.1.2 := by
    funext G; exact Analysis.D3_2_equiv_aux3 G _ _
  rw [hfun]
  by_cases h : ij.1.1.val + ij.1.2.val ≤ l
  · have hfun2 : (fun G : Analysis.Poly l ↦ G.coeff ij.1.1 ij.1.2) = fun G ↦
        G ⟨(⟨ij.1.1, by omega⟩, ⟨ij.1.2, by omega⟩), h⟩ := by
      funext G; rw [Analysis.Poly.coeff, dite_eq_left h]
    rw [hfun2]; exact continuous_apply _
  · have hfun2 : (fun G : Analysis.Poly l ↦ G.coeff ij.1.1 ij.1.2) = fun _ ↦ 0 := by
      funext G; rw [Analysis.Poly.coeff, dite_eq_right h]
    rw [hfun2]; exact continuous_const

/-- The history built from a partial run is continuous on `[0, t₁]`. -/
theorem stepFacts_suppliers_aux_cont_of_times {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (k : ℕ) (c : ControlMember flatScheme)
    (βnext t₁ Te : ℝ) (hrun : IsPartialRun T T' k c βnext t₁)
    (ht0 : T.t 0 = 0) (htm : ∀ i j : ℕ, i ≤ j → j ≤ k → T.t i ≤ T.t j) :
    ContinuousOn (Evolution.Tower.historyOf T T' k βnext Te) (Icc 0 t₁) := by
  obtain ⟨hA, -, -, htk, -, -, -, -, -, hψ, -, hkc, -, hkin⟩ := hrun
  have hmonoT : ∀ i j, i ≤ j → j ≤ k → T.t i ≤ T.t j := htm
  have h0 : 0 ≤ T.t k := by rw [← ht0]; exact hmonoT 0 k (Nat.zero_le _) le_rfl
  have hψc : ContinuousOn T'.ψ (Icc 0 t₁) := hψ.continuousOn
  have hΩ : ContinuousOn T'.Om0 (Icc 0 t₁) := by
    have hfun : T'.Om0 = fun t' ↦ κ * T'.base.A0 * ∫ τ in (0 : ℝ)..t', Real.sin (T'.ψ τ) := rfl
    rw [hfun]
    have hint : IntegrableOn (fun τ ↦ Real.sin (T'.ψ τ)) (uIcc 0 t₁) volume := by
      rw [uIcc_of_le (h0.trans htk)]
      exact (Real.continuous_sin.comp_continuousOn hψc).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
    rw [uIcc_of_le (h0.trans htk)] at hprim
    exact continuousOn_const.mul hprim
  have hlayer : ∀ i : Fin (k + 1),
      ContinuousOn (fun s ↦ (Evolution.Tower.historyOf T T' k βnext Te s).2.2 i) (Icc 0 t₁) := by
    intro i
    set m : ℕ := i.val + 1
    have hm1 : 1 ≤ m := by omega
    have hmk : m ≤ k + 1 := by have := i.isLt; omega
    have htIn' : T'.tIn m = T.tIn m := by
      change T'.t (m - 1) = T.t (m - 1); exact (hA.times (m - 1) (by omega)).1
    have htIn_le : T.tIn m ≤ t₁ := (hmonoT (m - 1) k (by omega) le_rfl).trans htk
    have hmax : ContinuousOn (fun s ↦ max s (T.tIn m)) (Icc 0 t₁) :=
      (continuous_id.max continuous_const).continuousOn
    have hmaps : MapsTo (fun s ↦ max s (T.tIn m)) (Icc 0 t₁) (Icc (T'.tIn m) t₁) := fun s hs ↦
      ⟨htIn' ▸ le_max_right _ _, max_le hs.2 htIn_le⟩
    obtain ⟨R, hR, -⟩ := hkin m hm1 hmk
    have hXt : ContinuousOn R.Xt (Icc (T'.tIn m) t₁) :=
      fun t ht ↦ (R.phase.solves t ht).continuousWithinAt
    have hXeq : ∀ t ∈ Icc (T'.tIn m) t₁, T'.X m t = Analysis.Poly.eval (R.Xt t) := fun t ht ↦ by
      funext x; exact (hR.X_eq t ht x).symm
    have hjet : ContinuousOn (fun s ↦
        Analysis.jet (Evolution.Tower.Pnorm T k βnext m).M (T'.X m (max s (T.tIn m))))
          (Icc 0 t₁) := by
      have h1 : ContinuousOn (fun s ↦
          Analysis.jet (Evolution.Tower.Pnorm T k βnext m).M
            (Analysis.Poly.eval (R.Xt (max s (T.tIn m)))))
          (Icc 0 t₁) :=
        (stepFacts_suppliers_aux_jetEval_cont _ _).comp_continuousOn (hXt.comp hmax hmaps)
      exact h1.congr fun s hs ↦ by simp only [hXeq _ (hmaps hs)]
    obtain ⟨hΦj, hRj, -⟩ := hkc m hm1 hmk
    have hpair : ContinuousOn (fun s ↦ (max s (T.tIn m), T'.tIn m)) (Icc 0 t₁) :=
      hmax.prodMk continuousOn_const
    have hpmaps : MapsTo (fun s ↦ (max s (T.tIn m), T'.tIn m)) (Icc 0 t₁)
        (Icc (T'.tIn m) t₁ ×ˢ Icc (T'.tIn m) t₁) :=
      fun s hs ↦ ⟨hmaps hs, ⟨le_rfl, htIn' ▸ htIn_le⟩⟩
    have hΦ : ContinuousOn (fun s ↦ T'.Phi m (max s (T.tIn m)) (T.tIn m)) (Icc 0 t₁) := by
      have := hΦj.comp hpair hpmaps; rw [htIn'] at this; exact this
    have hRh : ContinuousOn (fun s ↦ T'.Rhat m (max s (T.tIn m)) (T.tIn m)) (Icc 0 t₁) := by
      have := hRj.comp hpair hpmaps; rw [htIn'] at this; exact this
    exact hjet.prodMk (hΦ.prodMk hRh)
  exact hψc.prodMk (hΩ.prodMk (continuousOn_pi.2 hlayer))

/-- The growth read off a tower state is `1`-Lipschitz in the state. -/
private theorem stepFacts_suppliers_aux_growth_lip (F : Evolution.Tower.Frame) (hk : F.k ≠ 0)
    (z z' : Evolution.Tower.E F) :
    |Evolution.Tower.growthOf F z - Evolution.Tower.growthOf F z'| ≤ ‖z - z'‖ := by
  unfold Evolution.Tower.growthOf
  rw [dite_eq_right hk, dite_eq_right hk]
  set i : Fin (F.k + 1) := ⟨F.k - 1, by omega⟩
  have h1 : ‖(z.2.2 i).2.2 - (z'.2.2 i).2.2‖ ≤ ‖z - z'‖ := by
    calc ‖(z.2.2 i).2.2 - (z'.2.2 i).2.2‖ = ‖((z - z').2.2 i).2.2‖ := by rfl
      _ ≤ ‖((z - z').2.2 i).2‖ := norm_snd_le _
      _ ≤ ‖(z - z').2.2 i‖ := norm_snd_le _
      _ ≤ ‖(z - z').2.2‖ := norm_le_pi_norm _ i
      _ ≤ ‖(z - z').2‖ := norm_snd_le _
      _ ≤ ‖z - z'‖ := norm_snd_le _
  have h2 : |((z.2.2 i).2.2 (e 0)) 0 - ((z'.2.2 i).2.2 (e 0)) 0| ≤
      ‖(z.2.2 i).2.2 - (z'.2.2 i).2.2‖ := by
    have hv : ((z.2.2 i).2.2 (e 0)) 0 - ((z'.2.2 i).2.2 (e 0)) 0 =
        (((z.2.2 i).2.2 - (z'.2.2 i).2.2) (e 0)) 0 := by
      rfl
    rw [hv]
    have he : ‖(e 0 : R2)‖ = 1 := by simp [e]
    calc |(((z.2.2 i).2.2 - (z'.2.2 i).2.2) (e 0)) 0| =
          ‖(((z.2.2 i).2.2 - (z'.2.2 i).2.2) (e 0)) 0‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖((z.2.2 i).2.2 - (z'.2.2 i).2.2) (e 0)‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖(z.2.2 i).2.2 - (z'.2.2 i).2.2‖ * ‖(e 0 : R2)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖(z.2.2 i).2.2 - (z'.2.2 i).2.2‖ := by rw [he, mul_one]
  exact h2.trans h1

/-- A tower that agrees with `T` up to stage `k` has the parent's time, parameters, frequency, entry
time and flat value, and all parking times up to `k`. -/
theorem stepFacts_suppliers_aux_agree {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (hA : T.AgreesUpTo T' k) (hSR : T.StateRed k) :
    T'.t k = T.t k ∧ T'.P k = T.P k ∧ T'.N k = T.N k ∧ T'.tIn k = T.tIn k ∧ T'.Aflat k = T.Aflat k ∧
      (∀ m, m ≤ k → T'.t m = T.t m) := by
  have hk0 : k ≠ 0 := by omega
  have ht : ∀ m, m ≤ k → T'.t m = T.t m := fun m hm ↦ (hA.times m hm).1
  have hP : T'.P k = T.P k := (hA.params k le_rfl).1
  have hN : T'.N k = T.N k := by simp [TowerData.N, hk0, hP]
  have htIn : T'.tIn k = T.tIn k := ht (k - 1) (Nat.sub_le k 1)
  have htIn_le : T.tIn k ≤ T.t k := (hSR.t_mono.le_iff_le (by simp) (by simp)).2 (Nat.sub_le k 1)
  have hNp : T'.N (k - 1) = T.N (k - 1) := by
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
    · simp [TowerData.N, h0, hA.base]
    · simp [TowerData.N, hpos.ne', (hA.params (k - 1) (Nat.sub_le k 1)).1]
  have hX : T'.X k (T.t k) = T.X k (T.t k) := (hA.fields k le_rfl (T.t k) le_rfl).2.2.2
  have hxiN : T'.xiN k (T.t k) = T.xiN k (T.t k) := by simp [TowerData.xiN, hk0, hX]
  have hRhat : T'.Rhat k (T.t k) (T.tIn k) = T.Rhat k (T.t k) (T.tIn k) :=
    (hA.kin k le_rfl (T.tIn k) htIn_le (T.t k) le_rfl).2
  have hgrowth : T'.growth k (T.t k) = T.growth k (T.t k) := by
    change T'.Rhat k (T.t k) (T'.tIn k) (e 0) 0 = T.Rhat k (T.t k) (T.tIn k) (e 0) 0
    rw [htIn, hRhat]
  have hramp : T'.ramp k (T.t k) = T.ramp k (T.t k) := by
    change Pr.wb (T'.N (k - 1) * (T.t k - T'.tIn k)) = Pr.wb (T.N (k - 1) * (T.t k - T.tIn k))
    rw [hNp, htIn]
  have hΘ : T'.Theta k (T.t k) = T.Theta k (T.t k) := by
    simp [TowerData.Theta, hk0, hP, hgrowth, hramp]
  have hAflat : T'.Aflat k = T.Aflat k := by
    change T'.Agrad k (T'.t k) = T.Agrad k (T.t k)
    rw [ht k le_rfl]
    change |T'.Theta k (T.t k)| * ‖T'.N k • T'.xiN k (T.t k)‖ =
        |T.Theta k (T.t k)| * ‖T.N k • T.xiN k (T.t k)‖
    rw [hΘ, hN, hxiN]
  exact ⟨ht k le_rfl, hP, hN, htIn, hAflat, ht⟩

/-- A lower bound `g` on the parent's growth along the run keeps the growth positive on every ball
of radius at most `g / 2` around the history. -/
theorem stepFacts_suppliers_aux_growth_of_data {κ : ℝ} {Pr : Profiles}
    (T T' : TowerData κ Pr) (k : ℕ)
    (βnext t₁ : ℝ) (hA : T.AgreesUpTo T' k) (hSR : T.StateRed k) {g : ℝ}
    (hg : ∀ s ∈ Icc (T.t k) t₁, g ≤ T'.growth k s) :
    ∀ r, 0 < r → r ≤ g / 2 → ∀ Te, ∀ s ∈ Icc (T.t k) t₁,
      ∀ z ∈ closedBall (Evolution.Tower.historyOf T T' k βnext Te s) r, 0 <
        Evolution.Tower.growthOf (Evolution.Tower.frameOf T k βnext Te) z := by
  intro r hr hrg Te s hs z hz
  by_cases hk : k = 0
  · subst hk
    unfold Evolution.Tower.growthOf
    rw [dite_eq_left (show (Evolution.Tower.frameOf T 0 βnext Te).k = 0 from rfl)]
    exact one_pos
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
  have hkF : (Evolution.Tower.frameOf T k βnext Te).k ≠ 0 := hk
  have hlip := stepFacts_suppliers_aux_growth_lip (Evolution.Tower.frameOf T k βnext Te) hkF z
      (Evolution.Tower.historyOf T T' k βnext Te s)
  have htIn : T'.tIn k = T.tIn k := (stepFacts_suppliers_aux_agree T T' k hk1 hA hSR).2.2.2.1
  have htIn_le : T.tIn k ≤ s :=
    ((hSR.t_mono.le_iff_le (by simp) (by simp)).2 (Nat.sub_le k 1)).trans hs.1
  have hread : Evolution.Tower.growthOf (Evolution.Tower.frameOf T k βnext Te)
      (Evolution.Tower.historyOf T T' k βnext Te s) = T'.growth k s := by
    unfold Evolution.Tower.growthOf
    rw [dite_eq_right hkF]
    change (T'.Rhat (k - 1 + 1) (max s (T.tIn (k - 1 + 1))) (T.tIn (k - 1 + 1)) (e 0)) 0 =
        T'.Rhat k s (T'.tIn k) (e 0) 0
    rw [Nat.sub_add_cancel hk1, max_eq_left htIn_le, htIn]
  rw [hread] at hlip
  have hzr : ‖z - Evolution.Tower.historyOf T T' k βnext Te s‖ ≤ r := by
    rwa [mem_closedBall, dist_eq_norm] at hz
  have := hg s hs
  have habs := (abs_sub_lt_iff.1 (lt_of_le_of_lt (hlip.trans hzr) (by linarith : r < g))).2
  linarith [(abs_le.1 (hlip.trans hzr)).1]

/-- If `|⟨v, u⟩| ≤ K ⟨v^⊥, u⟩` with positive cross component, then
`⟨v^⊥, u⟩ ≥ ‖v‖ ‖u‖ / sqrt (1 + K^2)`. -/
theorem stepFacts_suppliers_aux_level_geom (v u : R2) (K : ℝ) (hpos : 0 < inner ℝ (perp v) u)
    (hb : |inner ℝ v u| ≤ K * inner ℝ (perp v) u) :
    ‖v‖ * ‖u‖ / Real.sqrt (1 + K ^ 2) ≤ inner ℝ (perp v) u := by
  set a := inner ℝ v u with ha
  set b := inner ℝ (perp v) u with hb'
  have hid : a ^ 2 + b ^ 2 = ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
    have h1 : a = v 0 * u 0 + v 1 * u 1 := by
      rw [ha]; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
    have h2 : b = -(v 1) * u 0 + v 0 * u 1 := by
      rw [hb']
      simp [perp, e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
    have hv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.norm_eq_abs,
          Real.norm_eq_abs,
        sq_abs, sq_abs]
    have hu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.norm_eq_abs,
          Real.norm_eq_abs,
        sq_abs, sq_abs]
    rw [h1, h2, hv, hu]; ring
  have hsq : 0 < Real.sqrt (1 + K ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_iff₀ hsq]
  have hab : a ^ 2 ≤ K ^ 2 * b ^ 2 := by
    have := abs_le.1 hb
    nlinarith [abs_nonneg a, sq_abs a]
  have h3 : ‖v‖ ^ 2 * ‖u‖ ^ 2 ≤ (b * Real.sqrt (1 + K ^ 2)) ^ 2 := by cas
  have h4 : 0 ≤ b * Real.sqrt (1 + K ^ 2) := mul_nonneg hpos.le hsq.le
  nlinarith [sq_nonneg (‖v‖ * ‖u‖ - b * Real.sqrt (1 + K ^ 2)), norm_nonneg v, norm_nonneg u,
    mul_nonneg (norm_nonneg v) (norm_nonneg u)]

/-- The child and parent wave vectors read off a tower state are `2`-Lipschitz in the state. -/
private theorem stepFacts_suppliers_aux_reads_lip (F : Evolution.Tower.Frame)
    (z z' : Evolution.Tower.E F) :
    ‖Evolution.Tower.childXi F z - Evolution.Tower.childXi F z'‖ ≤ 2 * ‖z - z'‖ ∧
      ‖Evolution.Tower.parentXi F z - Evolution.Tower.parentXi F z'‖ ≤ 2 * ‖z - z'‖ := by
  have hcomp : ∀ i : Fin (F.k + 1), ‖(z.2.2 i).1 - (z'.2.2 i).1‖ ≤ ‖z - z'‖ := fun i ↦
    calc ‖(z.2.2 i).1 - (z'.2.2 i).1‖ = ‖((z - z').2.2 i).1‖ := rfl
      _ ≤ ‖(z - z').2.2 i‖ := norm_fst_le _
      _ ≤ ‖(z - z').2.2‖ := norm_le_pi_norm _ i
      _ ≤ ‖(z - z').2‖ := norm_snd_le _
      _ ≤ ‖z - z'‖ := norm_snd_le _
  have hlin : ∀ i : Fin (F.k + 1), ‖Analysis.Poly.linVec (z.2.2 i).1 -
      Analysis.Poly.linVec (z'.2.2 i).1‖ ≤
      2 * ‖z - z'‖ :=
    fun i ↦ (Evolution.linVec_sub_le _ _).1.trans (by linarith [hcomp i])
  refine ⟨hlin _, ?_⟩
  unfold Evolution.Tower.parentXi
  split
  · have h1 : |z.1 - z'.1| ≤ ‖z - z'‖ := by
      calc |z.1 - z'.1| = ‖(z - z').1‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖z - z'‖ := norm_fst_le _
    have h2 : ‖frameE2 z.1 - frameE2 z'.1‖ ≤ |Real.sin z.1 - Real.sin z'.1| + |Real.cos z.1 -
        Real.cos z'.1| := by
      have hv : frameE2 z.1 - frameE2 z'.1 =
          (-(Real.sin z.1 - Real.sin z'.1)) • e 0 + (Real.cos z.1 - Real.cos z'.1) • e 1 := by
        simp only [frameE2, sub_smul, neg_smul, neg_sub]; abel
      rw [hv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
      simp [e]
    have hs := Real.abs_sin_sub_sin_le z.1 z'.1
    have hc := Real.abs_cos_sub_cos_le z.1 z'.1
    linarith
  · exact hlin _

/-- A bound on the cross level `⟨ξ_{k+1}^⊥, ξ_k⟩` along the run survives on small balls around the
history. -/
theorem stepFacts_suppliers_aux_level_of_data_of_times {κ : ℝ} {Pr : Profiles}
    (T T' : TowerData κ Pr) (k : ℕ)
    (βnext t₁ : ℝ) (htm : ∀ i j : ℕ, i ≤ j → j ≤ k → T.t i ≤ T.t j)
    {K cC cP BC BP : ℝ}
    (hcP : 0 < cP) (hBC : 0 ≤ BC) (hBP : 0 ≤ BP)
    (hlev : ∀ s ∈ Icc (T.t k) t₁, 0 < inner ℝ (perp (T'.xiN (k + 1) s)) (T'.xiN k s))
    (hrel : ∀ s ∈ Icc (T.t k) t₁, |inner ℝ (T'.xiN (k + 1) s) (T'.xiN k s)| ≤
      K * inner ℝ (perp (T'.xiN (k + 1) s)) (T'.xiN k s))
    (hnC : ∀ s ∈ Icc (T.t k) t₁, cC ≤ ‖T'.xiN (k + 1) s‖ ∧ ‖T'.xiN (k + 1) s‖ ≤ BC)
    (hnP : ∀ s ∈ Icc (T.t k) t₁, cP ≤ ‖T'.xiN k s‖ ∧ ‖T'.xiN k s‖ ≤ BP) :
    ∀ ℓ, 0 < ℓ → ℓ ≤ cC * cP / Real.sqrt (1 + K ^ 2) / 2 →
      ∀ r, 0 < r → r ≤ 1 → r ≤ cC * cP / Real.sqrt (1 + K ^ 2) / (8 * (BC + BP + 2)) →
        ∀ Te, ∀ s ∈ Icc (T.t k) t₁,
          ∀ z ∈ closedBall (Evolution.Tower.historyOf T T' k βnext Te s) r,
          ℓ ≤ Evolution.Tower.level (Evolution.Tower.frameOf T k βnext Te) z := by
  intro ℓ hℓ hℓle r hr hr1 hrle Te s hs z hz
  have htIn1 : T.tIn (k + 1) ≤ s := by simpa [TowerData.tIn] using hs.1
  have htIn0 : T.tIn k ≤ s := (htm (k - 1) k (Nat.sub_le k 1) le_rfl).trans hs.1
  obtain ⟨hcX, hpX, hlvl, -⟩ := Evolution.Tower.historyOf_reads T T' k βnext Te s htIn1 htIn0
  set m₀ : ℝ := cC * cP / Real.sqrt (1 + K ^ 2) with hm₀
  have hsq : 0 < Real.sqrt (1 + K ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hfloor : m₀ ≤ Evolution.Tower.level (Evolution.Tower.frameOf T k βnext Te)
      (Evolution.Tower.historyOf T T' k βnext Te s) := by
    rw [hlvl]
    refine le_trans ?_ (stepFacts_suppliers_aux_level_geom _ _ K (hlev s hs) (hrel s hs))
    rw [hm₀]
    exact div_le_div_of_nonneg_right
        (mul_le_mul (hnC s hs).1 (hnP s hs).1 hcP.le (norm_nonneg _)) hsq.le
  obtain ⟨hlc, hlp⟩ := stepFacts_suppliers_aux_reads_lip (Evolution.Tower.frameOf T k βnext Te) z
      (Evolution.Tower.historyOf T T' k βnext Te s)
  have hzr : ‖z - Evolution.Tower.historyOf T T' k βnext Te s‖ ≤ r := by
    rwa [mem_closedBall, dist_eq_norm] at hz
  have hdiff : |Evolution.Tower.level (Evolution.Tower.frameOf T k βnext Te) z -
      Evolution.Tower.level (Evolution.Tower.frameOf T k βnext Te)
        (Evolution.Tower.historyOf T T' k βnext Te s)| ≤
      2 * r * (BP + 2 * r) + BC * (2 * r) := by
    have hsplit : Evolution.Tower.level (Evolution.Tower.frameOf T k βnext Te) z -
        Evolution.Tower.level (Evolution.Tower.frameOf T k βnext Te)
          (Evolution.Tower.historyOf T T' k βnext Te s) =
        inner ℝ (perp (Evolution.Tower.childXi (Evolution.Tower.frameOf T k βnext Te) z) -
          perp (Evolution.Tower.childXi (Evolution.Tower.frameOf T k βnext Te)
            (Evolution.Tower.historyOf T T' k βnext Te s)))
          (Evolution.Tower.parentXi (Evolution.Tower.frameOf T k βnext Te) z) +
          inner ℝ
            (perp (Evolution.Tower.childXi (Evolution.Tower.frameOf T k βnext Te)
              (Evolution.Tower.historyOf T T' k βnext Te s)))
            (Evolution.Tower.parentXi (Evolution.Tower.frameOf T k βnext Te) z -
              Evolution.Tower.parentXi (Evolution.Tower.frameOf T k βnext Te)
              (Evolution.Tower.historyOf T T' k βnext Te s)) := by
      simp only [Evolution.Tower.level, inner_sub_left, inner_sub_right]; ring
    rw [hsplit]
    have hperp : ∀ v w : R2, perp v - perp w = perp (v - w) := fun v w ↦ by
      ext i; fin_cases i <;> simp [perp, e]; ring
    have hpn : ∀ v : R2, ‖perp v‖ = ‖v‖ := fun v ↦ by
      have h0 : perp v 0 = -v 1 := by simp [perp, e]
      have h1 : perp v 1 = v 0 := by simp [perp, e]
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two, h0,
          h1, norm_neg, add_comm]
    have hpz : ‖Evolution.Tower.parentXi (Evolution.Tower.frameOf T k βnext Te) z‖ ≤
        BP + 2 * r := by
      have := norm_le_insert' (Evolution.Tower.parentXi (Evolution.Tower.frameOf T k βnext Te) z)
          (Evolution.Tower.parentXi (Evolution.Tower.frameOf T k βnext Te)
            (Evolution.Tower.historyOf T T' k βnext Te s))
      have hb : ‖Evolution.Tower.parentXi (Evolution.Tower.frameOf T k βnext Te)
          (Evolution.Tower.historyOf T T' k βnext Te s)‖ ≤ BP := by
        cas
      linarith [hb, hlp, hzr]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hperp, hpn]
      exact mul_le_mul (hlc.trans (by linarith)) hpz (norm_nonneg _) (by positivity)
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hpn, hcX]
      exact mul_le_mul (hnC s hs).2 (hlp.trans (by linarith)) (norm_nonneg _) hBC
  have hloss : 2 * r * (BP + 2 * r) + BC * (2 * r) ≤ m₀ / 2 := by
    have h1 : 2 * r * (BP + 2 * r) + BC * (2 * r) ≤ 2 * r * (BC + BP + 2) := by nlinarith
    have h2 : r * (8 * (BC + BP + 2)) ≤ m₀ := by
      rw [hm₀]; rwa [le_div_iff₀ (by positivity)] at hrle
    linarith
  have := (abs_sub_le_iff.1 hdiff).2
  linarith

/-- The perpendicular is linear and preserves norms. -/
theorem stepFacts_suppliers_aux_perp_facts : (∀ v w : R2, perp v - perp w = perp (v - w)) ∧
    ∀ v : R2, ‖perp v‖ = ‖v‖ := by
  constructor
  · intro v w; ext i; fin_cases i <;> simp [perp, e]; ring
  · intro v
    have h0 : perp v 0 = -v 1 := by simp [perp, e]
    have h1 : perp v 1 = v 0 := by simp [perp, e]
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two, h0,
        h1, norm_neg, add_comm]

/-- A perturbation bound for a quotient `N / D` with denominators at least `ℓ`. -/
theorem stepFacts_suppliers_aux_quot {N N' D D' ℓ δ B : ℝ} (hℓ : 0 < ℓ) (hD : ℓ ≤ D) (hD' : ℓ ≤ D')
    (hN : |N - N'| ≤ δ) (hDD : |D - D'| ≤ δ) (hB : |N'| ≤ B) (hB0 : 0 ≤ B)
    (h1 : δ ≤ ℓ / 8) (h2 : B * δ ≤ ℓ ^ 2 / 8) : |N / D - N' / D'| ≤ 1 / 4 := by
  have hD0 : 0 < D := hℓ.trans_le hD
  have hD0' : 0 < D' := hℓ.trans_le hD'
  have hrepr : N / D - N' / D' = ((N - N') * D' + N' * (D' - D)) / (D * D') := by field_simp; ring
  rw [hrepr, abs_div, abs_of_pos (mul_pos hD0 hD0'), div_le_iff₀ (mul_pos hD0 hD0')]
  have hnum : |(N - N') * D' + N' * (D' - D)| ≤ δ * D' + B * δ := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hD0']; exact mul_le_mul_of_nonneg_right hN hD0'.le
    · rw [abs_mul, abs_sub_comm]; exact mul_le_mul hB hDD (abs_nonneg _) hB0
  have k1 : δ * D' ≤ ℓ / 8 * D' := mul_le_mul_of_nonneg_right h1 hD0'.le
  have k2 : B * δ ≤ ℓ / 8 * D' := h2.trans (by nlinarith)
  have k3 : ℓ * D' ≤ D * D' := mul_le_mul_of_nonneg_right hD hD0'.le
  linarith

/-- If the child tilt of a state `h` lies in `[3/4, 7]`, it lies in `[1/2, 8]` at every state close
to `h`. -/
private theorem stepFacts_suppliers_aux_reads_core (F : Evolution.Tower.Frame)
    (h z : Evolution.Tower.E F)
    {ψ₀ ℓ r BC BP : ℝ} (hℓ : 0 < ℓ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hBC : 0 ≤ BC) (hBP : 0 ≤ BP) (hψ : 0 < ψ₀ ∧ ψ₀ ≤ 1)
    (hbC : ‖Evolution.Tower.childXi F h‖ ≤ BC) (hbP : ‖Evolution.Tower.parentXi F h‖ ≤ BP)
    (hDz : ℓ ≤ Evolution.Tower.level F z) (hDh : ℓ ≤ Evolution.Tower.level F h) (hzr : ‖z - h‖ ≤ r)
    (hC : 3 / 4 ≤ Evolution.Tower.Cof F ψ₀ h ∧ Evolution.Tower.Cof F ψ₀ h ≤ 7)
    (hδ1 : 2 * r * (BC + BP + 2) ≤ ℓ / 8) (hδ2 : BC * BP * (2 * r * (BC + BP + 2)) ≤ ℓ ^ 2 / 8) :
    1 / 2 ≤ Evolution.Tower.Cof F ψ₀ z ∧ Evolution.Tower.Cof F ψ₀ z ≤ 8 := by
  obtain ⟨hperp, hpn⟩ := stepFacts_suppliers_aux_perp_facts
  obtain ⟨hlc, hlp⟩ := stepFacts_suppliers_aux_reads_lip F z h
  have hpz : ‖Evolution.Tower.parentXi F z‖ ≤ BP + 2 * r := by
    have := norm_sub_norm_le (Evolution.Tower.parentXi F z) (Evolution.Tower.parentXi F h); linarith
  set δ : ℝ := 2 * r * (BC + BP + 2) with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hmove : ‖Evolution.Tower.childXi F z - Evolution.Tower.childXi F h‖ *
      ‖Evolution.Tower.parentXi F z‖ +
      ‖Evolution.Tower.childXi F h‖ * ‖Evolution.Tower.parentXi F z -
        Evolution.Tower.parentXi F h‖ ≤ δ := by
    have e1 : ‖Evolution.Tower.childXi F z - Evolution.Tower.childXi F h‖ *
        ‖Evolution.Tower.parentXi F z‖ ≤
        (2 * r) * (BP + 2 * r) :=
      mul_le_mul (hlc.trans (by linarith)) hpz (norm_nonneg _) (by positivity)
    have e2 : ‖Evolution.Tower.childXi F h‖ * ‖Evolution.Tower.parentXi F z -
        Evolution.Tower.parentXi F h‖ ≤
        BC * (2 * r) :=
      mul_le_mul hbC (hlp.trans (by linarith)) (norm_nonneg _) hBC
    rw [hδ]; nlinarith [e1, e2, hr, hr1]
  have hN : |inner ℝ (Evolution.Tower.childXi F z) (Evolution.Tower.parentXi F z) -
      inner ℝ (Evolution.Tower.childXi F h) (Evolution.Tower.parentXi F h)| ≤ δ :=
    (abs_inner_sub_inner_le _ _ _ _).trans hmove
  have hD : |Evolution.Tower.level F z - Evolution.Tower.level F h| ≤ δ := by
    unfold Evolution.Tower.level
    refine (abs_inner_sub_inner_le _ _ _ _).trans ?_
    rw [hperp, hpn, hpn]; exact hmove
  have hNh : |inner ℝ (Evolution.Tower.childXi F h) (Evolution.Tower.parentXi F h)| ≤ BC * BP :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hbC hbP (norm_nonneg _) hBC)
  have hq := stepFacts_suppliers_aux_quot hℓ hDz hDh hN hD hNh (by positivity) hδ1 hδ2
  unfold Evolution.Tower.Cof at hC ⊢
  rw [mul_div_assoc] at hC ⊢
  have hψq : |ψ₀ * (inner ℝ (Evolution.Tower.childXi F z) (Evolution.Tower.parentXi F z) /
      Evolution.Tower.level F z) -
      ψ₀ * (inner ℝ (Evolution.Tower.childXi F h) (Evolution.Tower.parentXi F h) /
        Evolution.Tower.level F h)| ≤ 1 / 4 := by
    rw [← mul_sub, abs_mul, abs_of_pos hψ.1]
    calc ψ₀ * _ ≤ 1 * (1 / 4) := mul_le_mul hψ.2 hq (abs_nonneg _) zero_le_one
      _ = 1 / 4 := one_mul _
  obtain ⟨q1, q2⟩ := abs_sub_le_iff.1 hψq
  constructor <;> linarith [hC.1, hC.2]

/-- After the crossing, the child tilt lies in `[1/2, 8]` on small balls around the history. -/
theorem stepFacts_suppliers_aux_reads_of_data_of_times {κ : ℝ} {Pr : Profiles}
    (T T' : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (htm : ∀ i j : ℕ, i ≤ j → j ≤ k → T.t i ≤ T.t j) (S : Set ℝ) (hS : S ⊆ Ici (T.t k))
    {ℓ r BC BP : ℝ} (hℓ : 0 < ℓ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hBC : 0 ≤ BC) (hBP : 0 ≤ BP)
    (hψ : 0 < T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ 1)
    (hnC : ∀ s ∈ S, ‖T'.xiN (k + 1) s‖ ≤ BC) (hnP : ∀ s ∈ S, ‖T'.xiN k s‖ ≤ BP)
    (hC : ∀ s ∈ S, 3 / 4 ≤ T'.childC k s ∧ T'.childC k s ≤ 7) (Te : ℝ)
    (hlev : ∀ s ∈ S, ∀ z ∈ closedBall (Evolution.Tower.historyOf T T' k βnext Te s) r,
      ℓ ≤ Evolution.Tower.level (Evolution.Tower.frameOf T k βnext Te) z)
    (hδ1 : 2 * r * (BC + BP + 2) ≤ ℓ / 8) (hδ2 : BC * BP * (2 * r * (BC + BP + 2)) ≤ ℓ ^ 2 / 8) :
    ∀ s ∈ S, ∀ z ∈ closedBall (Evolution.Tower.historyOf T T' k βnext Te s) r,
      1 / 2 ≤ Evolution.Tower.Cof (Evolution.Tower.frameOf T k βnext Te) (T'.psi0 (k + 1)) z ∧
        Evolution.Tower.Cof (Evolution.Tower.frameOf T k βnext Te) (T'.psi0 (k + 1)) z ≤ 8 := by
  intro s hs z hz
  have hsk : T.t k ≤ s := hS hs
  have htIn1 : T.tIn (k + 1) ≤ s := by simpa [TowerData.tIn] using hsk
  have htIn0 : T.tIn k ≤ s := (htm (k - 1) k (Nat.sub_le k 1) le_rfl).trans hsk
  obtain ⟨hcX, hpX, -, hCof⟩ := Evolution.Tower.historyOf_reads T T' k βnext Te s htIn1 htIn0
  refine stepFacts_suppliers_aux_reads_core _ _ z hℓ hr hr1 hBC hBP hψ (by rw [hcX]; exact hnC s hs)
    (by rw [hpX]; exact hnP s hs) (hlev s hs z hz) (hlev s hs _ (mem_closedBall_self hr.le))
    (by rwa [mem_closedBall, dist_eq_norm] at hz) (by rw [hCof]; exact hC s hs) hδ1 hδ2

/-- For `0 < x ≤ 1/100`, `x / tan x ≥ 3/4`. -/
theorem stepFacts_suppliers_aux_tan (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    3 / 4 ≤ x / Real.tan x := by
  have hxpi : x < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have htan : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two hx hxpi
  have hcos : 3 / 4 ≤ Real.cos x := by have := Real.one_sub_sq_div_two_le_cos (x := x); nlinarith
  have hcos0 : 0 < Real.cos x := by linarith
  have hsin : Real.sin x ≤ x := Real.sin_le hx.le
  rw [le_div_iff₀ htan, Real.tan_eq_sin_div_cos, mul_div_assoc', div_le_iff₀ hcos0]
  nlinarith

/-- The frame of a tower at stage `k` carries the parent's parameters. -/
private theorem stepFacts_suppliers_aux_Pk {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    (βnext Te : ℝ) :
    (Evolution.Tower.frameOf T k βnext Te).P (Evolution.Tower.frameOf T k βnext Te).k = T.P k := by
  change Evolution.Tower.Pnorm T k βnext k = T.P k
  simp [Evolution.Tower.Pnorm]

/-- Bounds on the parent's gradient size along the run give two sided bounds on the tilt
`θ (κ A)^(-1/3)` computed from any state near the history. -/
theorem stepFacts_suppliers_aux_psiAtSwitch_of_data {κ : ℝ} {Pr : Profiles}
    (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (βnext t₁ : ℝ) (hA : T.AgreesUpTo T' k) (hSR : T.StateRed k)
    {θ aLo aHi Gmax BP : ℝ} (hθ : 0 ≤ θ)
    (haLo : 0 < aLo) (haLH : aLo ≤ aHi) (hG : 0 ≤ Gmax)
    (hpath : ∀ s ∈ Icc (T.t k) t₁, T'.ramp k s = 1 ∧ 0 ≤ T'.growth k s ∧ T'.growth k s ≤ Gmax ∧
      ‖T'.xiN k s‖ ≤ BP ∧
      aLo ≤ κ * T'.Agrad k s ∧ κ * T'.Agrad k s ≤ aHi) :
    ∀ r, 0 < r → r ≤ 1 → κ * ((T.P k).thetaSeed * T.N k * (r * (BP + 2) + Gmax * (2 * r))) ≤
      aLo / 10 →
      ∀ Te, ∀ s ∈ Icc (T.t k) t₁, ∀ z ∈ closedBall (Evolution.Tower.historyOf T T' k βnext Te s) r,
        θ * (2 * aHi) ^ (-(1 / 3 : ℝ)) ≤
          θ * (κ * Evolution.Tower.AgradOf (Evolution.Tower.frameOf T k βnext Te) z) ^
            (-(1 / 3 : ℝ)) ∧
        θ * (κ * Evolution.Tower.AgradOf (Evolution.Tower.frameOf T k βnext Te) z) ^
          (-(1 / 3 : ℝ)) ≤
          θ * (0.9 * aLo) ^ (-(1 / 3 : ℝ)) := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  intro r hr hr1 hsmall Te s hs z hz
  have hk0 : k ≠ 0 := by omega
  obtain ⟨ht', hP', hN', htIn', -, -⟩ := stepFacts_suppliers_aux_agree T T' k hk hA hSR
  obtain ⟨hramp, hg0, hgG, hxB, haL, haH⟩ := hpath s hs
  have htIn0 : T.tIn k ≤ s :=
    ((hSR.t_mono.le_iff_le (by simp) (by simp)).2 (Nat.sub_le k 1)).trans hs.1
  have htIn1 : T.tIn (k + 1) ≤ s := by simpa [TowerData.tIn] using hs.1
  obtain ⟨-, hpX, -, -⟩ := Evolution.Tower.historyOf_reads T T' k βnext Te s htIn1 htIn0
  have hPk := stepFacts_suppliers_aux_Pk T k βnext Te
  have hkF : (Evolution.Tower.frameOf T k βnext Te).k ≠ 0 := hk0
  have hgrowth_h : Evolution.Tower.growthOf (Evolution.Tower.frameOf T k βnext Te)
      (Evolution.Tower.historyOf T T' k βnext Te s) = T'.growth k s := by
    unfold Evolution.Tower.growthOf
    rw [dite_eq_right hkF]
    change (T'.Rhat (k - 1 + 1) (max s (T.tIn (k - 1 + 1))) (T.tIn (k - 1 + 1)) (e 0)) 0 =
        T'.Rhat k s (T'.tIn k) (e 0) 0
    rw [Nat.sub_add_cancel hk, max_eq_left htIn0, htIn']
  have hseed : 0 < (T.P k).thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hNpos : 0 < T.N k := by
    unfold TowerData.N; split
    · exact T.base.N0_pos
    · exact Real.exp_pos _
  have hAof : ∀ w : Evolution.Tower.E (Evolution.Tower.frameOf T k βnext Te),
      Evolution.Tower.AgradOf (Evolution.Tower.frameOf T k βnext Te) w =
      (T.P k).thetaSeed * |Evolution.Tower.growthOf (Evolution.Tower.frameOf T k βnext Te) w| *
        (T.N k * ‖Evolution.Tower.parentXi (Evolution.Tower.frameOf T k βnext Te) w‖) := by
    intro w
    have hNk : T.N k = (T.P k).N := by simp [TowerData.N, hk0]
    unfold Evolution.Tower.AgradOf
    rw [ite_eq_right hkF]
    have hNn : 0 ≤ (T.P k).N := (Real.exp_pos _).le
    rw [hPk, hNk, norm_smul, Real.norm_of_nonneg hNn, TowerData.sgnAmp, abs_mul, abs_mul,
        abs_neg, abs_one,
      one_mul, abs_of_pos hseed]
  have hApath : T'.Agrad k s = (T.P k).thetaSeed * T'.growth k s * (T.N k * ‖T'.xiN k s‖) := by
    change |T'.Theta k s| * ‖T'.N k • T'.xiN k s‖ = _
    have hΘ : T'.Theta k s = TowerData.sgnAmp *
        (T'.ramp k s * (T'.P k).thetaSeed * T'.growth k s) := by
      simp [TowerData.Theta, hk0]
    rw [hΘ, hramp, hP', hN', norm_smul, Real.norm_of_nonneg hNpos.le, TowerData.sgnAmp, one_mul,
        abs_mul, abs_neg,
      abs_one, one_mul, abs_of_nonneg (mul_nonneg hseed.le hg0)]
  have hAh : Evolution.Tower.AgradOf (Evolution.Tower.frameOf T k βnext Te)
      (Evolution.Tower.historyOf T T' k βnext Te s) =
      T'.Agrad k s := by
    cas
  have hglip := stepFacts_suppliers_aux_growth_lip (Evolution.Tower.frameOf T k βnext Te) hkF z
      (Evolution.Tower.historyOf T T' k βnext Te s)
  obtain ⟨-, hplip⟩ := stepFacts_suppliers_aux_reads_lip (Evolution.Tower.frameOf T k βnext Te) z
      (Evolution.Tower.historyOf T T' k βnext Te s)
  have hzr : ‖z - Evolution.Tower.historyOf T T' k βnext Te s‖ ≤ r := by
    rwa [mem_closedBall, dist_eq_norm] at hz
  rw [hgrowth_h] at hglip
  rw [hpX] at hplip
  have hpz : ‖Evolution.Tower.parentXi (Evolution.Tower.frameOf T k βnext Te) z‖ ≤ BP + 2 * r := by
    have :=
      norm_sub_norm_le (Evolution.Tower.parentXi (Evolution.Tower.frameOf T k βnext Te) z)
          (T'.xiN k s)
    linarith
  have hdg : |(|Evolution.Tower.growthOf (Evolution.Tower.frameOf T k βnext Te) z| -
      T'.growth k s)| ≤ r := by
    have :=
      abs_abs_sub_abs_le_abs_sub (Evolution.Tower.growthOf (Evolution.Tower.frameOf T k βnext Te) z)
        (T'.growth k s)
    rw [abs_of_nonneg hg0] at this
    exact this.trans (hglip.trans hzr)
  have hdp : |‖Evolution.Tower.parentXi (Evolution.Tower.frameOf T k βnext Te) z‖ -
      ‖T'.xiN k s‖| ≤ 2 * r :=
    (abs_norm_sub_norm_le _ _).trans (hplip.trans (by linarith))
  have hdiff : |Evolution.Tower.AgradOf (Evolution.Tower.frameOf T k βnext Te) z - T'.Agrad k s| ≤
      (T.P k).thetaSeed * T.N k * (r * (BP + 2) + Gmax * (2 * r)) := by
    rw [hAof, hApath]
    have hrepr : (T.P k).thetaSeed * |Evolution.Tower.growthOf
        (Evolution.Tower.frameOf T k βnext Te) z| *
        (T.N k * ‖Evolution.Tower.parentXi (Evolution.Tower.frameOf T k βnext Te) z‖) -
        (T.P k).thetaSeed * T'.growth k s * (T.N k * ‖T'.xiN k s‖) =
        (T.P k).thetaSeed * T.N k *
          ((|Evolution.Tower.growthOf (Evolution.Tower.frameOf T k βnext Te) z| - T'.growth k s) *
          ‖Evolution.Tower.parentXi (Evolution.Tower.frameOf T k βnext Te) z‖ +
          T'.growth k s *
            (‖Evolution.Tower.parentXi (Evolution.Tower.frameOf T k βnext Te) z‖ -
              ‖T'.xiN k s‖)) := by ring
    rw [hrepr, abs_mul, abs_of_pos (mul_pos hseed hNpos)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hseed hNpos).le
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      calc |(|Evolution.Tower.growthOf (Evolution.Tower.frameOf T k βnext Te) z| - T'.growth k s)| *
            ‖Evolution.Tower.parentXi (Evolution.Tower.frameOf T k βnext Te) z‖
          ≤ r * (BP + 2 * r) := mul_le_mul hdg hpz (norm_nonneg _) hr.le
        _ ≤ r * (BP + 2) := by nlinarith
    · rw [abs_mul, abs_of_nonneg hg0]
      exact mul_le_mul hgG hdp (abs_nonneg _) hG
  have hε : κ * |Evolution.Tower.AgradOf (Evolution.Tower.frameOf T k βnext Te) z -
      T'.Agrad k s| ≤ aLo / 10 :=
    (mul_le_mul_of_nonneg_left hdiff hκ.le).trans hsmall
  have hlo : 0.9 * aLo ≤ κ * Evolution.Tower.AgradOf (Evolution.Tower.frameOf T k βnext Te) z := by
    have : κ * (T'.Agrad k s - Evolution.Tower.AgradOf (Evolution.Tower.frameOf T k βnext Te) z) ≤
        aLo / 10 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ.le) hε
      rw [abs_sub_comm]; exact le_abs_self _
    nlinarith
  have hhi : κ * Evolution.Tower.AgradOf (Evolution.Tower.frameOf T k βnext Te) z ≤ 2 * aHi := by
    have : κ * (Evolution.Tower.AgradOf (Evolution.Tower.frameOf T k βnext Te) z - T'.Agrad k s) ≤
        aLo / 10 :=
      le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hκ.le) hε
    nlinarith
  have hpos : 0 < κ * Evolution.Tower.AgradOf (Evolution.Tower.frameOf T k βnext Te) z := by
    linarith
  have hanti : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ^ (-(1 / 3 : ℝ)) ≤ a ^ (-(1 / 3 : ℝ)) := fun ha hab ↦
    Real.rpow_le_rpow_of_nonpos ha hab (by norm_num)
  exact ⟨mul_le_mul_of_nonneg_left (hanti hpos hhi) hθ,
      mul_le_mul_of_nonneg_left (hanti (by linarith) hlo) hθ⟩

/-- The frame built from `T` has the base, parameters, entry times and frame angles of the run, with
increasing entry times starting at `0`. -/
private theorem stepFacts_suppliers_aux_frame_pins_of_times {κ : ℝ} {Pr : Profiles}
    (T T' : TowerData κ Pr)
    (k : ℕ) (βnext Te : ℝ)
    (hA : T.AgreesUpTo T' k) (ht0 : T.t 0 = 0) (htm : ∀ i j : ℕ, i ≤ j → j ≤ k → T.t i ≤ T.t j) :
    ((Evolution.Tower.frameOf T k βnext Te).base = T'.base) ∧
    (∀ m, 1 ≤ m → m ≤ k → (Evolution.Tower.frameOf T k βnext Te).P m = T'.P m) ∧
    (∀ m, m ≤ k + 1 → (Evolution.Tower.frameOf T k βnext Te).tIn m =
      T'.tIn m ∧ T'.tIn m = T.tIn m) ∧
    (∀ m, 1 ≤ m → m ≤ k + 1 → (Evolution.Tower.frameOf T k βnext Te).frame m = T'.frameAt m) ∧
    (∀ j n : ℕ, j ≤ n → (Evolution.Tower.frameOf T k βnext Te).tIn j ≤
      (Evolution.Tower.frameOf T k βnext Te).tIn n) ∧
    (Evolution.Tower.frameOf T k βnext Te).tIn 1 = 0 := by
  have hmonoT : ∀ i j, i ≤ j → j ≤ k → T.t i ≤ T.t j := htm
  have htIn' : ∀ m, m ≤ k + 1 → T'.tIn m = T.tIn m := fun m hm ↦ (hA.times (m - 1) (by omega)).1
  have hFt : ∀ m, (Evolution.Tower.frameOf T k βnext Te).tIn m = T.tIn (min m (k + 1)) :=
    fun m ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change T.base = T'.base; exact hA.base.symm
  · intro m _ hmk
    change Evolution.Tower.Pnorm T k βnext m = T'.P m
    simp [Evolution.Tower.Pnorm, hmk, (hA.params m hmk).1]
  · intro m hm
    rw [hFt, min_eq_left hm]; exact ⟨(htIn' m hm).symm, htIn' m hm⟩
  · intro m _ hm
    change T.frameAt (min m (k + 1)) = T'.frameAt m
    rw [min_eq_left hm]
    unfold TowerData.frameAt
    split
    · simp
    · have hX : T'.X (m - 1) (T'.tIn m) = T.X (m - 1) (T.tIn m) := by
        rw [htIn' m hm]
        exact (hA.fields (m - 1) (by omega) (T.tIn m) (hmonoT (m - 1) k (by omega) le_rfl)).2.2.2
      rw [hX]
  · intro j n hjn
    rw [hFt, hFt]
    change T.t (min j (k + 1) - 1) ≤ T.t (min n (k + 1) - 1)
    exact hmonoT _ _ (by omega) (by omega)
  · rw [hFt]; change T.t (min 1 (k + 1) - 1) = 0; simp [ht0]

/-- The history of a partial run satisfies `HistOK`: every layer has entered and every flat value
lies in `[1, R]`. -/
theorem stepFacts_suppliers_aux_histOK_of_data_of_times {κ : ℝ} {Pr : Profiles}
    (T T' : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (βnext t₁ Te : ℝ) (hrun : IsPartialRun T T' k c βnext t₁)
    (hB' : T'.BaseOK)
    (ht0 : T.t 0 = 0) (htm : ∀ i j : ℕ, i ≤ j → j ≤ k → T.t i ≤ T.t j) (htk : T.t k ≤ t₁)
    (hsm : ∀ i, i ≤ k → ∀ s ∈ Icc (T'.tIn i) t₁, 0 ≤ s → ContDiff ℝ ∞ (T'.uL i s) ∧
      ContDiff ℝ ∞ (T'.omL i s))
    {R : ℝ} (hA4 : ∀ n, 1 ≤ n → n ≤ k + 1 → 1 ≤ (T'.bg n t₁).Aflat ∧ (T'.bg n t₁).Aflat ≤ R) :
    Evolution.Tower.HistOK (Evolution.Tower.frameOf T k βnext Te) κ Pr
      (Evolution.Tower.historyOf T T' k βnext Te) t₁ R := by
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, hkc, -, hkin⟩ := id hrun
  obtain ⟨hbase, hPm, htIn, hfr, hmono, h10⟩ :=
    stepFacts_suppliers_aux_frame_pins_of_times T T' k βnext Te hA ht0 htm
  have hmonoT : ∀ i j, i ≤ j → j ≤ k → T.t i ≤ T.t j := htm
  have hiK : ∀ i : Fin ((Evolution.Tower.frameOf T k βnext Te).k + 1), i.val + 1 ≤
      k + 1 := fun i ↦ by
    have := i.isLt; change i.val < k + 1 at this; omega
  have hle : ∀ m, m ≤ k + 1 → (Evolution.Tower.frameOf T k βnext Te).tIn m ≤ t₁ := by
    intro m hm
    rw [(htIn m hm).1, (htIn m hm).2]
    exact (hmonoT (m - 1) k (by omega) le_rfl).trans htk
  have hF := Evolution.Tower.history_fields_of_runSmooth
      (Evolution.Tower.frameOf T k βnext Te) κ Pr T' t₁
    (Evolution.Tower.historyOf T T' k βnext Te) hB' hbase hPm (fun m _ hm ↦ (htIn m hm).1)
      hfr (by rw [h10])
    hmono hle (fun s _ ↦ rfl) (fun s _ ↦ rfl)
    (fun i s _ ↦ by
      change Analysis.jet (Evolution.Tower.Pnorm T k βnext (i.val + 1)).M
          (T'.X (i.val + 1) (max s (T.tIn (i.val + 1)))) = _
      rw [← (htIn (i.val + 1) (hiK i)).2, ← (htIn (i.val + 1) (hiK i)).1]; rfl)
    (fun i s _ ↦ by
      change T'.Phi (i.val + 1) (max s (T.tIn (i.val + 1))) (T.tIn (i.val + 1)) = _
      rw [← (htIn (i.val + 1) (hiK i)).2, ← (htIn (i.val + 1) (hiK i)).1])
    (fun i s _ ↦ by
      change T'.Rhat (i.val + 1) (max s (T.tIn (i.val + 1))) (T.tIn (i.val + 1)) = _
      rw [← (htIn (i.val + 1) (hiK i)).2, ← (htIn (i.val + 1) (hiK i)).1])
    (fun m hm1 hm ↦ hkin m hm1 (by show m ≤ k + 1; exact Nat.le_succ_of_le hm))
    (fun m hm1 hm ↦ (hkc m hm1 (by show m ≤ k + 1; exact Nat.le_succ_of_le hm)).2.2)
    (fun i hi s hs hs0 ↦ by
      rw [(htIn i (by show i ≤ k + 1; exact Nat.le_succ_of_le hi)).1] at hs
      exact hsm i hi s hs hs0)
  refine ⟨hle, fun n hn1 hn ↦ ?_⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hTh :=
    ((hF n' hn).1 ((Evolution.Tower.frameOf T k βnext Te).tIn (n' + 1)) ⟨le_rfl, hle _ hn⟩).1
  have heq :
      (Evolution.Tower.bg0 (Evolution.Tower.frameOf T k βnext Te) κ Pr
        (Evolution.Tower.historyOf T T' k βnext Te) (n' + 1)).Aflat =
      (T'.bg (n' + 1) t₁).Aflat := by
    have h1 :
        (Evolution.Tower.bg0 (Evolution.Tower.frameOf T k βnext Te) κ Pr
          (Evolution.Tower.historyOf T T' k βnext Te) (n' + 1)).tIn =
        (Evolution.Tower.frameOf T k βnext Te).tIn (n' + 1) := rfl
    have h2 : (T'.bg (n' + 1) t₁).Th (T'.tIn (n' + 1)) = T'.Thlt (n' + 1) (T'.tIn (n' + 1)) := by
      change T'.Thlt (n' + 1) (min (T'.tIn (n' + 1)) t₁) = _
      rw [min_eq_left (by rw [← (htIn _ hn).1]; exact hle _ hn)]
    unfold Background.Aflat Background.G
    rw [h1, hTh, (htIn _ hn).1]
    change _ = ‖pd 0 ((T'.bg (n' + 1) t₁).Th (T'.tIn (n' + 1))) 0 • e 0 +
        pd 1 ((T'.bg (n' + 1) t₁).Th (T'.tIn (n' + 1))) 0 • e 1‖
    rw [h2]
  rw [heq]
  exact hA4 _ hn1 hn

end Tower
end BoussinesqBlowup
