/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegPieces

public import BoussinesqBlowup.Original.StageStep.StepRecords.LayerRecords.Kinematics

/-!
# Uniform bounds for the step facts

Agreement up to stage `k` fixes the scheduled tilts up to `k + 1`
(`stepFacts_suppliers_aux_psi0Sched_pin`), and along a partial run with its records the stirrer
angle stays below its scheduled bound and the base vorticity below `3.3 sigmaFlat 0`
(`stepFacts_suppliers_aux_steer_sizes`). `stepFacts_suppliers_aux_hKU_a` bounds the jets of the
child's background velocity at the origin by a constant `KU` uniform over all towers whose layers
are realised from recipes with regularity data. The kinematic records of a layer and the bounds on
the child are in `BoussinesqBlowup.StageStep.StepRecords.LayerRecords.Kinematics`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Tower
open Layer PDE

/-- Agreement up to stage `k` fixes the scheduled tilts up to `k + 1`. -/
private theorem stepFacts_suppliers_aux_psi0Sched_pin {κ : ℝ} {Pr : Profiles}
    (T T' : TowerData κ Pr) (k : ℕ)
    (hA : T.AgreesUpTo T' k) (hSR : T.StateRed k) : ∀ j, j ≤ k + 1 →
    T'.psi0Sched j = T.psi0Sched j := by
  intro j hj
  have hAf : ∀ n ≤ k, T'.Aflat n = T.Aflat n := fun n hn ↦
    (stepFacts_suppliers_aux_agree_all T T' k hA hSR (fun _ ↦ 0) n hn).2.2.2.1
  have hfrak : ∀ n ≤ k, T'.frakA n = T.frakA n := fun n hn ↦ by
    unfold TowerData.frakA; rw [hAf n hn]
  have hrho : ∀ n ≤ k, T'.rho n = T.rho n := fun n hn ↦ by
    unfold TowerData.rho; rw [hAf n hn, hAf (n - 1) (by omega)]
  have hst := (Schedule.steerR_congr T.frakA T'.frakA T.rho T'.rho k hfrak hrho j hj).1
  unfold TowerData.psi0Sched TowerData.steerSched
  rw [hst, hfrak (j - 1) (by omega)]

/-- Along a partial run with its records, the stirrer angle stays below its scheduled bound and the
base vorticity below `3.3 sigmaFlat 0`. -/
theorem stepFacts_suppliers_aux_steer_sizes {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T T' : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁) (hSR : T.StateRed k)
    (hrec : ∀ s ∈ Icc (T.t k) t₁, StageRecords Cg Cε T T' k s) :
    ∀ u ∈ Icc (T.t k) t₁, |T'.ψ u| ≤ 1 / 4 + ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T.psi0Sched j ∧
      |T'.Om0 u| ≤ 3.3 * T.sigmaFlat 0 := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  intro u hu
  obtain ⟨hA, -⟩ := id hrun
  have hag := stepFacts_suppliers_aux_agree_all T T' k hA hSR Cε
  have hmonoT : ∀ a b, a ≤ b → b ≤ k → T.t a ≤ T.t b := fun a b hab hbk ↦
    (hSR.t_mono.le_iff_le (by simpa using hab.trans hbk) (by simpa using hbk)).2 hab
  obtain ⟨hcond, -⟩ := hrec u hu
  constructor
  · have h := hcond.2.2.2.2.2 u ⟨hu.1, le_rfl⟩
    have hpin : ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.psi0Sched j = ∑ j ∈ Finset.Icc 1 (k + 1),
        2 * T.psi0Sched j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [stepFacts_suppliers_aux_psi0Sched_pin T T' k hA hSR j (Finset.mem_Icc.1 hj).2]
    rw [← hpin]; exact h
  · obtain ⟨-, -, -, _, hσi, -⟩ := hag 0 (Nat.zero_le _)
    have hflat : 0 < T.Aflat 0 := hSR.Aflat_pos 0 (Nat.zero_le _)
    have htIn0 : T'.tIn 0 ≤ u := by
      change T'.t (0 - 1) ≤ u; rw [show (0 : ℕ) - 1 = 0 from rfl, (hag 0 (Nat.zero_le _)).1]
      exact (hmonoT 0 k (Nat.zero_le _) le_rfl).trans hu.1
    have ht1 : T'.t 1 ≤ u := by rw [(hag 1 hk).1]; exact (hmonoT 1 k hk le_rfl).trans hu.1
    have hclock : T'.clock 0 u ∈ Icc (2.12 : ℝ) 2.467 := by
      rcases Nat.lt_or_ge 1 k with h2 | h1
      · exact (hcond.1 0 (by omega)).clock u ⟨htIn0, le_rfl⟩ ht1
      · exact (hcond.2.1 0 (by omega)).clock u ⟨htIn0, le_rfl⟩ ht1
    have hA0 : ∀ v, T'.Agrad 0 v = T'.Aflat 0 := fun v ↦ by
      change |T'.Theta 0 v| * ‖T'.N 0 • T'.xiN 0 v‖ =
          |T'.Theta 0 (T'.t 0)| * ‖T'.N 0 • T'.xiN 0 (T'.t 0)‖
      have hn : ∀ w, ‖T'.xiN 0 w‖ = 1 := fun w ↦ by
        have : T'.xiN 0 w = frameE2 (T'.ψ w) := by simp [TowerData.xiN]
        rw [this, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have hc : frameE2 (T'.ψ w) 0 = -Real.sin (T'.ψ w) ∧ frameE2 (T'.ψ w) 1 =
            Real.cos (T'.ψ w) := by
          constructor <;> simp [frameE2, e]
        rw [hc.1, hc.2, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
            Real.sin_sq_add_cos_sq, Real.sqrt_one]
      simp [TowerData.Theta, norm_smul, hn]
    have hS2 : T'.sigmaS2 0 = T.sigmaFlat 0 := by unfold TowerData.sigmaS2; rw [hA0, ← hσi]; rfl
    have hpos' : 0 < T.sigmaFlat 0 := Real.sqrt_pos.2 (mul_pos hκ hflat)
    have hcl : T'.clock 0 u = T'.Om0 u / T.sigmaFlat 0 := by
      unfold TowerData.clock; rw [hS2]; simp [TowerData.Omega]
    rw [hcl] at hclock
    obtain ⟨h1, h2⟩ := hclock
    rw [le_div_iff₀ hpos'] at h1
    rw [div_le_iff₀ hpos'] at h2
    rw [abs_le]; constructor <;> nlinarith

/-- A uniform bound `KU` on the jets of the child's background velocity at the origin, over all
towers whose layers are realised from recipes with regularity data. -/
private theorem stepFacts_suppliers_aux_hKU_core {κ : ℝ} {Pr : Profiles}
    (P : ℕ → LayerParams)
    (N : ℕ → ℝ) (N0 W Tera : ℝ) (Rc : ℕ → ℝ) (k n : ℕ) :
    ∃ KU : ℝ, 0 ≤ KU ∧ ∀ (T' : TowerData κ Pr) (t₁ t : ℝ),
      T'.BaseOK → (∀ i, i ≤ k → T'.P i = P i) → (∀ i, i ≤ k → T'.N i = N i) → T'.base.N0 = N0 →
      0 ≤ t → t ≤ t₁ → |deriv T'.ψ t| ≤ 1 → |T'.Om0 t| ≤ W →
      (∀ i, 1 ≤ i → i ≤ k → T'.tIn i ≤ t ∧
        ∃ (R R₁ : RecipeKin κ (T'.P i).M (T'.bg i t₁)), T'.IsKinOn i t₁ R ∧ T'.IsKinOn i t₁ R₁ ∧
          t₁ - T'.tIn i ≤ Tera ∧
          (∀ t' ∈ Icc (T'.tIn i) t₁, ∀ x, T'.uL i t' x =
            Layer.uLayer Pr (T'.P i) R₁ (T'.N (i - 1)) t' x) ∧
          Evolution.RegData Pr (T'.P i) κ (T'.bg i t₁) R.kd t₁ (Rc i) (T'.P i).gammaStar (1 / 8)
            (kinr0 (T'.P i))) →
      ∀ (q : Fin 2) (a b : ℕ), a + b ≤ n →
        |Analysis.mixedPartial a b (fun x ↦ (T'.bg (k + 1) t₁).U t x q) 0| ≤ KU := by
  have hreg : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Background) (D : Evolution.KinData (P i).M) (τ : ℝ),
      τ - B.tIn ≤ Tera →
      Evolution.RegData Pr (P i) κ B D τ (Rc i) (P i).gammaStar (1 / 8) (kinr0 (P i)) →
        ∀ q : Fin 2, Evolution.SmoothFam (Icc B.tIn τ) univ (fun t x ↦
          Evolution.Raw.uLayer Pr (P i) B κ D (N (i - 1)) t x q) ∧
          ∀ t ∈ Icc B.tIn τ, Analysis.cnorm n (fun x ↦
            Evolution.Raw.uLayer Pr (P i) B κ D (N (i - 1)) t x q) ≤
            ENNReal.ofReal C := by
    intro i
    obtain ⟨C, L', hC, -, h1, -⟩ :=
      Evolution.reg_uLayer Pr (P i) κ (N (i - 1)) Tera (Rc i) (P i).gammaStar (1 / 8)
        (kinr0 (P i)) n
    exact ⟨C, hC, h1⟩
  choose C hC0 hC using hreg
  have hA : Continuous fun p : ℝ × ℝ ↦ -(p.2 / N0 ^ 2) := (continuous_snd.div_const _).neg
  obtain ⟨bB, hbB0, hbB⟩ :=
    Evolution.Tower.tower_layers_reg_aux_baseBound Pr N0
      (fun p : ℝ × ℝ ↦ -(p.2 / N0 ^ 2)) hA Real.cos
    Real.contDiff_cos (max Real.pi W) (n + 1)
  obtain ⟨hHs, hHj, -⟩ := Evolution.Tower.tower_field_aux_H Pr
  refine ⟨1 + (k + 1) * bB + ∑ i ∈ Finset.range (k + 1), C i,
    by have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.range (k + 1)) ↦ hC0 i); positivity, ?_⟩
  intro T' t₁ t hB hPi hNi hN0 ht0 htt₁ hψd hW hlay q a b hab
  have hrot : ∀ a' : ℝ, ContDiff ℝ ∞ (rot a') := fun a' ↦ by
    have h0 : ContDiff ℝ ∞ fun x : R2 ↦ x 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
    have h1 : ContDiff ℝ ∞ fun x : R2 ↦ x 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
    unfold rot
    exact (((contDiff_const.mul h0).sub (contDiff_const.mul h1)).smul contDiff_const).add
      (((contDiff_const.mul h0).add (contDiff_const.mul h1)).smul contDiff_const)
  have hΨ : ContDiff ℝ ∞ (T'.basePsi t) := by
    unfold Tower.TowerData.basePsi
    exact (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id).cos).mul
        (Pr.hχ.smooth.comp (hrot _))
  set w : List (Fin 2) := List.replicate a (0 : Fin 2) ++ List.replicate b (1 : Fin 2) with hw
  have hwlen : w.length = a + b := by simp [hw]
  have hmP : ∀ f : R2 → ℝ, Analysis.mixedPartial a b f = iteratedPartialDeriv w f := fun f ↦ rfl
  have hperp : ∀ (f : R2 → ℝ) (x : R2), (perpGrad f x 0 = (-1) * iteratedPartialDeriv [1] f x) ∧
      (perpGrad f x 1 = iteratedPartialDeriv [0] f x) := by
    intro f x
    unfold perpGrad
    constructor <;> simp [e, iteratedPartialDeriv_word, PDE.partialDeriv, pd]
  have hbase : ∀ q' : Fin 2, ContDiff ℝ ∞ (fun x ↦ perpGrad (T'.basePsi t) x q') ∧
      |Analysis.mixedPartial a b (fun x ↦ perpGrad (T'.basePsi t) x q') 0| ≤ bB := by
    set ψ' : ℝ := toIcoMod Real.two_pi_pos (-Real.pi) (T'.ψ t)
    have hmem : ψ' ∈ Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := toIcoMod_mem_Ico _ _ _
    obtain ⟨m, hm⟩ : ∃ m : ℤ, T'.ψ t = ψ' + m * (2 * Real.pi) := by
      refine ⟨toIcoDiv Real.two_pi_pos (-Real.pi) (T'.ψ t), ?_⟩
      have := self_sub_toIcoDiv_zsmul Real.two_pi_pos (-Real.pi) (T'.ψ t)
      rw [zsmul_eq_mul] at this; linarith
    have hsin : Real.sin (T'.ψ t) = Real.sin ψ' := by rw [hm, Real.sin_add_int_mul_two_pi]
    have hcos : Real.cos (T'.ψ t) = Real.cos ψ' := by rw [hm, Real.cos_add_int_mul_two_pi]
    have hsin' : Real.sin (-T'.ψ t) = Real.sin (-ψ') := by rw [Real.sin_neg, Real.sin_neg, hsin]
    have hcos' : Real.cos (-T'.ψ t) = Real.cos (-ψ') := by rw [Real.cos_neg, Real.cos_neg, hcos]
    have hfr : frameE2 (T'.ψ t) = frameE2 ψ' := by unfold frameE2; rw [hsin, hcos]
    have hro : ∀ x, rot (-T'.ψ t) x = rot (-ψ') x := fun x ↦ by unfold rot; rw [hsin', hcos']
    have hfun : T'.basePsi t = fun x ↦ -(T'.Om0 t / N0 ^ 2) *
        Real.cos (inner ℝ (N0 • frameE2 ψ') x) * Pr.χ0 (rot (-ψ') x) := by
      funext x
      unfold Tower.TowerData.basePsi
      have hxi : T'.xi 0 t = N0 • frameE2 ψ' := by
        unfold Tower.TowerData.xi Tower.TowerData.N Tower.TowerData.xiN
        simp only [ite_true, hN0, hfr]
      rw [hxi, hro x, hN0]
    have hp : (ψ', T'.Om0 t) ∈ Icc (-max Real.pi W) (max Real.pi W) ×ˢ Icc (-max Real.pi W)
        (max Real.pi W) := by
      grind
    have hcn : Analysis.cnormOn univ (n + 1) (T'.basePsi t) ≤ ENNReal.ofReal bB := by
      rw [Analysis.cnormOn_univ, hfun]; simpa using hbB _ hp
    intro q'
    fin_cases q'
    · change ContDiff ℝ ∞ (fun x ↦ perpGrad (T'.basePsi t) x 0) ∧
        |Analysis.mixedPartial a b (fun x ↦ perpGrad (T'.basePsi t) x 0) 0| ≤ bB
      have hf : (fun x ↦ perpGrad (T'.basePsi t) x 0) = fun x ↦
          (-1) * iteratedPartialDeriv [1] (T'.basePsi t) x :=
        funext fun x ↦ (hperp _ x).1
      rw [hf]
      refine ⟨contDiff_const.mul (contDiff_top_iteratedPartialDeriv hΨ [1]), ?_⟩
      rw [hmP, Analysis.iterPartial_const_mul, ← Analysis.iterPartial_append]
      change |(-1) * iteratedPartialDeriv (w ++ [1]) (T'.basePsi t) 0| ≤ bB
      rw [abs_mul, abs_neg, abs_one, one_mul]
      exact Evolution.abs_iterPartial_le_of_cnormOn hbB0 hcn (w ++ [1])
          (by simp [hwlen]; omega) 0 (mem_univ _)
    · change ContDiff ℝ ∞ (fun x ↦ perpGrad (T'.basePsi t) x 1) ∧
        |Analysis.mixedPartial a b (fun x ↦ perpGrad (T'.basePsi t) x 1) 0| ≤ bB
      have hf : (fun x ↦ perpGrad (T'.basePsi t) x 1) = fun x ↦
          iteratedPartialDeriv [0] (T'.basePsi t) x :=
        funext fun x ↦ (hperp _ x).2
      rw [hf]
      refine ⟨contDiff_top_iteratedPartialDeriv hΨ [0], ?_⟩
      rw [hmP, ← Analysis.iterPartial_append]
      exact Evolution.abs_iterPartial_le_of_cnormOn hbB0 hcn (w ++ [0])
          (by simp [hwlen]; omega) 0 (mem_univ _)
  have hlayer : ∀ i ∈ Finset.range (k + 1), ContDiff ℝ ∞ (fun x ↦ T'.uL i t x q) ∧
      |Analysis.mixedPartial a b (fun x ↦ T'.uL i t x q) 0| ≤ bB + C i := by
    intro i hi
    have hik : i ≤ k := by have := Finset.mem_range.1 hi; omega
    rcases Nat.eq_zero_or_pos i with hi0 | hi1
    · subst hi0
      have hf : (fun x ↦ T'.uL 0 t x q) = fun x ↦ perpGrad (T'.basePsi t) x q :=
        funext fun x ↦ by rw [hB.u0 t ht0 x]
      rw [hf]
      exact ⟨(hbase q).1, (hbase q).2.trans (le_add_of_nonneg_right (hC0 0))⟩
    · obtain ⟨hti, R, R₁, hR, hR₁, hera, hlink, hRD⟩ := hlay i hi1 hik
      have htI : t ∈ Icc (T'.tIn i) t₁ := ⟨hti, htt₁⟩
      have hf : (fun x ↦ T'.uL i t x q) = fun x ↦
          Evolution.Raw.uLayer Pr (T'.P i) (T'.bg i t₁) κ R.kd (T'.N (i - 1)) t x q := by
        funext x
        rw [hlink t htI x,
            (layer_congr_of_isKinOn T' i t₁ (T'.N (i - 1)) R₁ R hR₁ hR t htI x).2.2.1,
              Evolution.uLayer_kd]
      rw [hf]
      have hgoal : ∀ D : Evolution.KinData (T'.P i).M,
          Evolution.RegData Pr (T'.P i) κ (T'.bg i t₁) D t₁ (Rc i) (T'.P i).gammaStar (1 / 8)
            (kinr0 (T'.P i)) →
            ContDiff ℝ ∞ (fun x ↦ Evolution.Raw.uLayer Pr (T'.P i) (T'.bg i t₁) κ D
              (T'.N (i - 1)) t x q) ∧
              Analysis.cnorm n (fun x ↦ Evolution.Raw.uLayer Pr (T'.P i) (T'.bg i t₁) κ D
                (T'.N (i - 1)) t x q) ≤
                ENNReal.ofReal (C i) := by
        rw [hNi (i - 1) (by omega), hPi i hik]
        intro D hD
        have hera' : t₁ - (T'.bg i t₁).tIn ≤ Tera := hera
        obtain ⟨hfam, hcn⟩ := hC i (T'.bg i t₁) D t₁ hera' hD q
        exact ⟨contDiffOn_univ.1 (hfam.smooth t htI), hcn t htI⟩
      obtain ⟨hsm, hcn⟩ := hgoal R.kd hRD
      refine ⟨hsm, le_trans ?_ (le_add_of_nonneg_left hbB0)⟩
      rw [hmP]
      exact Evolution.abs_iterPartial_le_of_cnormOn (hC0 i)
          (by rw [Analysis.cnormOn_univ]; exact hcn) w
          (by omega) 0 (mem_univ _)
  have hproj : ∀ (s : Finset ℕ) (v : ℕ → R2), (∑ i ∈ s, v i) q = ∑ i ∈ s, v i q := by norm_num
  have hcomp : (fun x ↦ (T'.bg (k + 1) t₁).U t x q) =
      fun x ↦ deriv T'.ψ t * perpGrad Pr.H x q + ∑ i ∈ Finset.range (k + 1), T'.uL i t x q := by
    funext x
    change (T'.uSt (min t t₁) x + ∑ i ∈ Finset.range (k + 1), T'.uL i (min t t₁) x) q = _
    rw [min_eq_left htt₁, PiLp.add_apply, hproj]
    unfold Tower.TowerData.uSt
    rw [PiLp.smul_apply, smul_eq_mul]
  have hsum_sm : ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ Finset.range (k + 1), T'.uL i t x q) :=
    ContDiff.sum fun i hi ↦ (hlayer i hi).1
  rw [hcomp, Evolution.Tower.tower_field_aux_jet_add (hHs q) hsum_sm (deriv T'.ψ t) a b,
    Analysis.mixedPartial_finset_sum (Finset.range (k + 1)) (fun i x ↦ T'.uL i t x q)
      (fun i hi ↦ (hlayer i hi).1) a b 0]
  have h1 : |deriv T'.ψ t * Analysis.mixedPartial a b (fun x ↦ perpGrad Pr.H x q) 0| ≤ 1 := by
    rw [abs_mul]
    calc |deriv T'.ψ t| * |Analysis.mixedPartial a b (fun x ↦ perpGrad Pr.H x q) 0| ≤ 1 * 1 :=
          mul_le_mul hψd (hHj q a b) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have h2 : |∑ i ∈ Finset.range (k + 1), Analysis.mixedPartial a b (fun x ↦ T'.uL i t x q) 0| ≤
      (k + 1) * bB + ∑ i ∈ Finset.range (k + 1), C i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i hi ↦ (hlayer i hi).2).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact le_rfl
  exact (abs_add_le _ _).trans (by linarith)

/-- The jets up to the child's degree of the child's background velocity at the origin are bounded
by a constant `KU` uniform over all partial runs of length at most `Tlen`. -/
theorem stepFacts_suppliers_aux_hKU_a {κ : ℝ} {Pr : Profiles}
    (Cg Cε : ℝ → ℝ) (T : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k) (βnext Tlen : ℝ) (hSR : T.StateRed k)
    (hthr : ∀ m, 1 ≤ m → m ≤ k → AbsExplicit (T.P m).β (Cg (T.P m).β) (T.P m).N) :
    ∃ KU : ℝ, 0 ≤ KU ∧ ∀ (c : ControlMember flatScheme) (T' : TowerData κ Pr) (t₁ : ℝ), T.t k < t₁ →
      IsPartialRun T T' k c βnext t₁ → T'.BaseOK →
      (∀ s ∈ Icc (T.t k) t₁, StageRecords Cg Cε T T' k s) →
      t₁ - T.t k ≤ Tlen →
      ∀ t ∈ Icc (T.t k) t₁, ∀ (q : Fin 2) (a b : ℕ), a + b ≤ (T'.P (k + 1)).M →
        |Analysis.mixedPartial a b (fun x ↦ (T'.bg (k + 1) t₁).U t x q) 0| ≤ KU := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  obtain ⟨KU, hKU0, hKU⟩ := stepFacts_suppliers_aux_hKU_core (κ := κ)
      (Pr := Pr) T.P T.N T.base.N0 (3.3 * T.sigmaFlat 0)
    (T.t k + Tlen) (fun i ↦ max (kinR (T.P i) (Cg (T.P i).β))
      ((T.P i).gauge (Cg (T.P i).β) ^ ((T.P i).M + 2))) k
    (Evolution.Tower.pNorm βnext).M
  refine ⟨KU, hKU0, ?_⟩
  intro c T' t₁ htk hrun hB' hrec hlen t ht q a b hab
  obtain ⟨hA, hβ, -, -, -, -, -, -, -, -, -, -, -, hkin⟩ := id hrun
  have hag := stepFacts_suppliers_aux_agree_all T T' k hA hSR Cε
  have hmonoT : ∀ a b, a ≤ b → b ≤ k → T.t a ≤ T.t b := fun a b hab hbk ↦
    (hSR.t_mono.le_iff_le (by simpa using hab.trans hbk) (by simpa using hbk)).2 hab
  have ht0 : 0 ≤ t := by
    have h := hmonoT 0 k (Nat.zero_le _) le_rfl; rw [hSR.t_zero] at h; exact h.trans ht.1
  obtain ⟨hcond, hdrive, -, -, -⟩ := hrec t ht
  obtain ⟨-, -, hpde₁, -, -⟩ := hrec t₁ ⟨htk.le, le_rfl⟩
  have hψdot : |deriv T'.ψ t| ≤ 1 := (hdrive.2.2.2.2.2.2.2.2 t ⟨ht.1, le_rfl⟩).trans (by norm_num)
  have hM : (T'.P (k + 1)).M = (Evolution.Tower.pNorm βnext).M := by
    have hb : 0 < βnext ∧ βnext ≤ 1 / 80 := by
      rw [← hβ]; exact ⟨(T'.P (k + 1)).β_pos, (T'.P (k + 1)).β_le⟩
    have hpb : (Evolution.Tower.pNorm βnext).β = (T'.P (k + 1)).β := by
      unfold Evolution.Tower.pNorm; rw [dite_eq_left hb, hβ]
    unfold LayerParams.M; rw [hpb]
  rw [hM] at hab
  obtain ⟨ht0', _, _, _, hσ0', -⟩ := hag 0 (Nat.zero_le _)
  have hflat : 0 < T.Aflat 0 := hSR.Aflat_pos 0 (Nat.zero_le _)
  have htIn0 : T'.tIn 0 ≤ t := by
    change T'.t (0 - 1) ≤ t; rw [show (0 : ℕ) - 1 = 0 from rfl, ht0', hSR.t_zero]; exact ht0
  have hΩ : |T'.Om0 t| ≤ 3.3 * T.sigmaFlat 0 := by
    have hclock : T'.clock 0 t ∈ Icc (2.12 : ℝ) 2.467 := by
      have ht1 : T'.t 1 ≤ t := by rw [(hag 1 hk).1]; exact (hmonoT 1 k hk le_rfl).trans ht.1
      rcases Nat.lt_or_ge 1 k with h2 | h1
      · exact (hcond.1 0 (by omega)).clock t ⟨htIn0, le_rfl⟩ ht1
      · exact (hcond.2.1 0 (by omega)).clock t ⟨htIn0, le_rfl⟩ ht1
    have hAg : ∀ u, T'.Agrad 0 u = T'.Aflat 0 := fun u ↦ by
      change |T'.Theta 0 u| * ‖T'.N 0 • T'.xiN 0 u‖ =
          |T'.Theta 0 (T'.t 0)| * ‖T'.N 0 • T'.xiN 0 (T'.t 0)‖
      have hn : ∀ v, ‖T'.xiN 0 v‖ = 1 := fun v ↦ by
        have : T'.xiN 0 v = frameE2 (T'.ψ v) := by simp [TowerData.xiN]
        rw [this, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have hc : frameE2 (T'.ψ v) 0 = -Real.sin (T'.ψ v) ∧ frameE2 (T'.ψ v) 1 =
            Real.cos (T'.ψ v) := by
          constructor <;> simp [frameE2, e]
        rw [hc.1, hc.2, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
            Real.sin_sq_add_cos_sq, Real.sqrt_one]
      simp [TowerData.Theta, norm_smul, hn]
    have hS2 : T'.sigmaS2 0 = T.sigmaFlat 0 := by
      unfold TowerData.sigmaS2; rw [hAg, ← hσ0']; rfl
    have hpos' : 0 < T.sigmaFlat 0 := Real.sqrt_pos.2 (mul_pos hκ hflat)
    have hcl : T'.clock 0 t = T'.Om0 t / T.sigmaFlat 0 := by
      unfold TowerData.clock; rw [hS2]; simp [TowerData.Omega]
    rw [hcl] at hclock
    obtain ⟨h1, h2⟩ := hclock
    rw [le_div_iff₀ hpos'] at h1
    rw [div_le_iff₀ hpos'] at h2
    rw [abs_le]; constructor <;> nlinarith
  have hlay : ∀ i, 1 ≤ i → i ≤ k → T'.tIn i ≤ t ∧
      ∃ (R R₁ : RecipeKin κ (T'.P i).M (T'.bg i t₁)), T'.IsKinOn i t₁ R ∧ T'.IsKinOn i t₁ R₁ ∧
        t₁ - T'.tIn i ≤ T.t k + Tlen ∧
        (∀ t' ∈ Icc (T'.tIn i) t₁, ∀ x, T'.uL i t' x =
          Layer.uLayer Pr (T'.P i) R₁ (T'.N (i - 1)) t' x) ∧
        Evolution.RegData Pr (T'.P i) κ (T'.bg i t₁) R.kd t₁
          ((fun i ↦ max (kinR (T.P i) (Cg (T.P i).β))
            ((T.P i).gauge (Cg (T.P i).β) ^ ((T.P i).M + 2))) i)
          (T'.P i).gammaStar (1 / 8) (kinr0 (T'.P i)) := by
    intro i hi1 hik
    obtain ⟨_, hPi, _, -, -, -⟩ := hag i hik
    have htIni_eq : T'.tIn i = T.t (i - 1) := (hag (i - 1) (by omega)).1
    have htIni : T'.tIn i ≤ t := by
      rw [htIni_eq]; exact (hmonoT (i - 1) k (by omega) le_rfl).trans ht.1
    have htIni0 : 0 ≤ T'.tIn i := by
      rw [htIni_eq]; have h := hmonoT 0 (i - 1) (Nat.zero_le _) (by omega); rwa [hSR.t_zero] at h
    obtain ⟨⟨R, hR, hAmp, K, hS, hG, hGl⟩, -⟩ := hpde₁ i hi1 hik
    obtain ⟨R₁, hR₁, hlink⟩ := hkin i hi1 (by omega)
    have habs : AbsExplicit (T'.P i).β (Cg (T'.P i).β) (T'.P i).N := by
      rw [hPi]; exact hthr i hi1 hik
    have hRD := records_layer_regData Pr (T'.P i) R K hS hAmp hG hGl habs
    have hRc : max (kinR (T'.P i) (Cg (T'.P i).β))
        ((T'.P i).gauge (Cg (T'.P i).β) ^ ((T'.P i).M + 2)) =
        max (kinR (T.P i) (Cg (T.P i).β)) ((T.P i).gauge (Cg (T.P i).β) ^ ((T.P i).M + 2)) := by
          rw [hPi]
    rw [hRc] at hRD
    refine ⟨htIni, R, R₁, hR, hR₁, by linarith [ht.2], fun t' ht' x ↦ (hlink t' ht' x).2.2, hRD⟩
  exact hKU T' t₁ t hB' (fun i hi ↦ (hag i hi).2.1) (fun i hi ↦ (hag i hi).2.2.1) (by rw [hA.base])
      ht0 ht.2 hψdot hΩ
    hlay q a b hab

end Tower
end BoussinesqBlowup
