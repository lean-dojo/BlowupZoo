/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.NextStage.CentreRows.GrowingNode

public import EulerBlowup.StageStep.NextStage.RecipeRow
import CAS.CEGA

/-!
# The row context and the phase-curvature part of row 12

We read the times, the growth of the frequencies, the node kinematics and the schedule of a row
context, and the ring sizes of the older layers at the step. We bound the velocity of the child at
the centre (`pdeR_row12_Ljets_s_pr_2_aux_growSite`) and the base velocity at the centre while the
centre stays in the core (`pdeR_row12_Ljets_s_ba_2_aux_baseSite`). The phase-curvature part of row
12 bounds the second derivative of the phase of each layer on its life
(`pdeR_row12_Ljets_s_pot_12_aux_A8`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

section Rows
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ ts : ℝ)
  (m : ℕ)

/-- Times of the step in a row context: `t k` of the run is the tower time, it lies in `[0, ts]`,
`ts ≤ t₁`, and the child is born at `t k`. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_times
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) :
    T'.pl.t k = T.pl.t k ∧ 0 ≤ T'.pl.t k ∧ T'.pl.t k ≤ ts ∧ ts ≤ t₁ ∧
    T'.pl.tIn (k + 1) = T.pl.t k :=
  rowAnteRing_child_along_run_s_cyl_6_aux_times K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
    βnext Λnext aPrevNext
    ⟨h.hyps, h.run, h.baseRun, h.ts_mem, h.carried, h.lamAdm, h.logN4⟩

/-- In a row context consecutive frequencies grow at least quadratically: `N j ² ≤ N (j + 1)`. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_grow
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) :
    ∀ j, 1 ≤ j → j ≤ k → T'.pl.N j ^ 2 ≤ T'.pl.N (j + 1) :=
  rowAnteRing_child_along_run_s_cyl_6_aux_grow K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
    Λnext aPrevNext
    ⟨h.hyps, h.run, h.baseRun, h.ts_mem, h.carried, h.lamAdm, h.logN4⟩

/-- In a row context the run has node kinematics up to `ts`. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_kin
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) :
    T'.NodeKinematics k ts :=
  rowAnteRing_child_along_run_s_cyl_6_aux_kin K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
    Λnext aPrevNext
    ⟨h.hyps, h.run, h.baseRun, h.ts_mem, h.carried, h.lamAdm, h.logN4⟩

/-- The schedule part of the row antecedents of layer `n` in a row context. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_schedAt
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) (n : ℕ)
    (hn1 : 1 ≤ n) (hnk : n ≤ k + 1) :
    Nrow (T'.pl.P n).β ≤ T'.pl.N n ∧
    0 ≤ T'.pl.tIn n ∧ (∀ i, i < n → T'.pl.tIn i ≤ T'.pl.tIn n) ∧
    (2 ≤ Real.log (T'.pl.N n) ∧ T'.pl.base.N0 ≤ Real.log (T'.pl.N n) ∧
      T'.pl.base.A0 ≤ Real.log (T'.pl.N n) ∧ Real.sqrt (κc * T'.pl.base.A0) ≤ Real.log (T'.pl.N n) ∧
      b.Gbar0 ≤ Real.log (T'.pl.N n) ∧ g.r₀ ≤ Real.log (T'.pl.N n) ∧
      g.r₀⁻¹ ≤ Real.log (T'.pl.N n)) ∧
    (∀ i, 1 ≤ i → i < n → Real.exp 1 ≤ T'.pl.N i ∧ Nrow (T'.pl.P i).β ≤ T'.pl.N i ∧
      T'.pl.N i ≤ (Real.log (T'.pl.N n) / (2 * (T'.pl.P (i + 1)).β)) ^ (4 / (T'.pl.P i).β) ∧
      T'.pl.N i ^ 2 ≤ T'.pl.N (i + 1) ∧ 0 < (T'.pl.P i).β ∧ (T'.pl.P i).β ≤ 1 / 80 ∧
      ∃ e : ℕ, (T'.pl.P i).β = 2 ^ e * (T'.pl.P n).β) :=
  rowAnteRing_child_along_run_s_cyl_6_aux_schedAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b
    T k βnext Λnext
    aPrevNext ⟨h.hyps, h.run, h.baseRun, h.ts_mem, h.carried, h.lamAdm, h.logN4⟩ n hn1 hnk

/-- In a row context, the PDE rows of the layers up to `m` give the row antecedents of layer
`m + 1`. -/
theorem pdeR_row12_Ljets_s_cyl_6_aux_rowAnte
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hsz : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hpde : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts) :
    T'.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cr Cn Nrow b k (m + 1) ts :=
  pdeR_row4_interval_form_s_cyl_6_aux_rowAnteAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
    Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
    (m + 1) (by omega) (Nat.succ_le_succ h.hm) (fun j hj hjm ↦ hsz j hj (by omega)) (fun j hj hjm ↦
      hpde j hj (by omega))

/-- In a row context every layer `1 ≤ j ≤ m` has a kinematic recipe on its node background at each
time of its life up to `ts`. -/
theorem pdeR_row12_Ljets_s_pot_12_aux_olderKin
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) :
    ∀ j, 1 ≤ j → j ≤ m → ∀ u ∈ Icc (T'.pl.tIn j) ts,
      ∃ R : Layer.NodeRecipeKin κc (T'.pl.P j).M (T'.nbg j u), T'.IsKinOnRing j u R := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, hkin, -⟩ := h.run
  have hmk : m ≤ k := h.hm
  have hts1 : ts ≤ t₁ := h.ts_mem.2
  intro j hj1 hjm u hu
  have hR1 : T'.RealisedAtRing K χ₀ j t₁ := hreal j hj1 (by omega)
  have hτ : T'.pl.tIn j ≤ t₁ := hu.1.trans (hu.2.trans hts1)
  rcases eq_or_lt_of_le hu.1 with heq | hlt
  · subst heq
    obtain ⟨R, hR, -⟩ := realisedAtRing_at_tIn K hK χ₀ T' j t₁ hτ hR1
    exact ⟨R, hR⟩
  · have hreg : ∀ u' ∈ Icc (T'.pl.tIn j) t₁,
        DifferentiableWithinAt ℝ (T'.node j) (Icc (T'.pl.tIn j) t₁) u' :=
      fun u' hu' ↦ ((hkin.nodes_C1 j (by omega)).differentiableOn one_ne_zero) u' hu'
    obtain ⟨R, hR, -⟩ := realisedAtRing_restrict K χ₀ T' j t₁ u ⟨hu.1, hu.2.trans hts1⟩ hlt hreg hR1
    exact ⟨R, hR⟩

/-- The size rows of the layers `j ≤ m` at `ts` give the ring size bounds at every time after their
parking. -/
theorem pdeR_row12_Ljets_s_pot_12_aux_olderSizes
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hsz : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts) :
    ∀ j, 1 ≤ j → j ≤ m → ∀ u ∈ Icc (T'.pl.t j) ts, T'.StageSizesAtRing K hK χ₀ hχ Cr j u := by
  obtain ⟨hag, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hkin, -⟩ := h.run
  have hSR := h.hyps.state.1
  have hmk : m ≤ k := h.hm
  have hts1 : ts ≤ t₁ := h.ts_mem.2
  have htj : ∀ j, j ≤ k → T'.pl.t j = T.pl.t j := fun j hj ↦ (hag.pl.times j hj).1
  have hltT : ∀ i j, i < j → j ≤ k → T.pl.t i < T.pl.t j := fun i j hij hjk ↦
    hSR.t_mono (by simpa using hij.le.trans hjk) (by simpa using hjk) hij
  have htIn_lt : ∀ j, 1 ≤ j → j ≤ m → T'.pl.tIn j < T'.pl.t j := by
    intro j hj1 hjm
    change T'.pl.t (j - 1) < T'.pl.t j
    rw [htj (j - 1) (by omega), htj j (by omega)]
    exact hltT (j - 1) j (by omega) (by omega)
  intro j hj1 hjm u hu
  have hreg : ∀ u' ∈ Icc (T'.pl.tIn j) ts,
      DifferentiableWithinAt ℝ (T'.node j) (Icc (T'.pl.tIn j) ts) u' := by
    intro u' hu'
    have hsub : Icc (T'.pl.tIn j) ts ⊆ Icc (T'.pl.tIn j) t₁ := Icc_subset_Icc_right hts1
    exact (((hkin.nodes_C1 j (by omega)).differentiableOn one_ne_zero) u' (hsub hu')).mono hsub
  have hsj : T'.StageSizesAtRing K hK χ₀ hχ Cr j ts := hsz j hj1 hjm
  exact stageSizesAtRing_restrict K hK χ₀ hχ T' Cr j ts u (htIn_lt j hj1 hjm).le ⟨hu.1, hu.2⟩
    ((htIn_lt j hj1 hjm).trans_le hu.1) hreg hsj

/-- The `cnormOn` to Fréchet bridge after translation: `‖D^n (y ↦ g (x + y)) 0‖ ≤ 2^n M`. -/
theorem pdeR_row12_Ljets_s_pr_1_aux_bridge_translate {S : Set R2} (hS : IsOpen S)
    (n : ℕ) {g : R2 → ℝ}
    (hg : ContDiffOn ℝ n g S) {M : ℝ} (hM : 0 ≤ M) (hb : Analysis.cnormOn S n g ≤ ENNReal.ofReal M)
    (x : R2) (hx : x ∈ S) : ‖iteratedFDeriv ℝ n (fun y ↦ g (x + y)) 0‖ ≤ 2 ^ n * M := by
  rw [iteratedFDeriv_comp_add_left, add_zero]
  exact pdeR_row12_Ljets_s_pr_1_aux_bridge_local hS n hg hM hb x hx

/-- On the life of layer `m`, the fields of its node background seen from the node are the layer
fields: the swirl is `GamFlat m u`, the vorticity is `Wlt m u`, and the velocity is `Vlt m u` minus
the node velocity. -/
theorem pdeR_row12_Ljets_s_nr_2_aux_nbg_on_era {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr)
    (m : ℕ) (s u : ℝ) (hu : u ∈ Icc (T.pl.tIn m) s) :
    (T.nbg m s).xc u = T.node m u ∧
    (∀ x : R2, (T.nbg m s).Th u x = T.GamFlat m u (T.nodeRel m u + x)) ∧
    (∀ x : R2, (T.nbg m s).Om u x = T.Wlt m u (T.nodeRel m u + x)) ∧
    (∀ x : R2, (T.nbg m s).U u x = T.Vlt m u (T.nodeRel m u + x) -
      derivWithin (T.node m) (Icc (T.pl.tIn m) s) u) ∧
    ((fun y : R2 ↦ (T.nbg m s).Th u (-T.nodeRel m u + y)) = T.GamFlat m u) ∧
    ((fun y : R2 ↦ (T.nbg m s).Om u (-T.nodeRel m u + y)) = T.Wlt m u) ∧
    (∀ i : Fin 2, (fun y : R2 ↦ (T.nbg m s).U u (-T.nodeRel m u + y) i) =
      fun y : R2 ↦ T.Vlt m u y i - (derivWithin (T.node m) (Icc (T.pl.tIn m) s) u) i) := by
  obtain ⟨h1, h2⟩ := hu
  have hxc : (T.nbg m s).xc u = T.node m u := by
    simp only [Tower.TowerData.nbg, min_eq_left h2, max_eq_left h1, sub_self, zero_smul, add_zero]
  have hTh : ∀ x : R2, (T.nbg m s).Th u x = T.GamFlat m u (T.nodeRel m u + x) := fun x ↦ by
    simp only [Tower.TowerData.nbg, min_eq_left h2, max_eq_left h1]
  have hOm : ∀ x : R2, (T.nbg m s).Om u x = T.Wlt m u (T.nodeRel m u + x) := fun x ↦ by
    simp only [Tower.TowerData.nbg, min_eq_left h2, max_eq_left h1]
  have hU : ∀ x : R2, (T.nbg m s).U u x = T.Vlt m u (T.nodeRel m u + x) -
      derivWithin (T.node m) (Icc (T.pl.tIn m) s) u :=
    fun x ↦ by simp only [Tower.TowerData.nbg, min_eq_left h2, max_eq_left h1]
  refine ⟨hxc, hTh, hOm, hU, ?_, ?_, ?_⟩
  · funext y; rw [hTh, add_neg_cancel_left]
  · funext y; rw [hOm, add_neg_cancel_left]
  · intro i; funext y; rw [hU, add_neg_cancel_left, PiLp.sub_apply]

/-- Adding a constant does not change iterated derivatives of order at least 1. -/
private theorem pdeR_row12_Ljets_s_pr_2_aux_iter_add_const {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (c : F) (n : ℕ) (hn : 1 ≤ n) (x : E) :
    iteratedFDeriv ℝ n (fun y ↦ f y + c) x = iteratedFDeriv ℝ n f x := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
  have h : (fun y ↦ fderiv ℝ (fun y ↦ f y + c) y) = fun y ↦ fderiv ℝ f y :=
    funext fun y ↦ fderiv_add_const c
  rw [h]

/-- The velocity `Vtil m u` in the frame of the centre is the node background velocity shifted by
the node offset plus the relative node velocity, so they have the same derivatives of order `n ≥ 1`
and `|Vtil m u 0 i|` is at most the sum of the three speeds. -/
theorem pdeR_row12_Ljets_s_pr_2_aux_frame {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ) (s u : ℝ)
    (hu : u ∈ Icc (T.pl.tIn m) s) :
    (∀ y : R2, T.Vtil m u y = (T.nbg m s).U u (y - T.nodeRel m u) +
      (derivWithin (T.node m) (Icc (T.pl.tIn m) s) u - T.xcDot u)) ∧
    (∀ (i : Fin 2) (n : ℕ), 1 ≤ n →
      iteratedFDeriv ℝ n (fun x ↦ T.Vtil m u x i) 0 =
        iteratedFDeriv ℝ n (fun x ↦ (T.nbg m s).U u x i) (-T.nodeRel m u)) ∧
    (∀ i : Fin 2, |T.Vtil m u 0 i| ≤ ‖(T.nbg m s).U u (-T.nodeRel m u)‖ +
      ‖derivWithin (T.node m) (Icc (T.pl.tIn m) s) u‖ + ‖T.xcDot u‖) := by
  set nR : R2 := T.nodeRel m u
  set c : R2 := derivWithin (T.node m) (Icc (T.pl.tIn m) s) u
  have hmin : min u s = u := min_eq_left hu.2
  have hmax : max (min u s) (T.pl.tIn m) = u := by rw [hmin]; exact max_eq_left hu.1
  have hU : ∀ x : R2, (T.nbg m s).U u x = T.Vlt m u (nR + x) - c := by
    intro x
    change T.Vlt m (min u s) (T.nodeRel m (max (min u s) (T.pl.tIn m)) + x) -
      derivWithin (T.node m) (Icc (T.pl.tIn m) s) (max (min u s) (T.pl.tIn m)) = _
    rw [hmax, hmin]
  have hid : ∀ y : R2, T.Vtil m u y = (T.nbg m s).U u (y - nR) + (c - T.xcDot u) := by
    intro y
    rw [hU, show nR + (y - nR) = y by abel]
    change T.Vlt m u y - T.xcDot u = _
    abel
  refine ⟨hid, fun i n hn ↦ ?_, fun i ↦ ?_⟩
  · have hfun : (fun x ↦ T.Vtil m u x i) = fun x ↦ (fun z ↦ (T.nbg m s).U u z i) (x - nR) +
        (c - T.xcDot u) i := by
      cas
    rw [hfun, pdeR_row12_Ljets_s_pr_2_aux_iter_add_const _ _ n hn]
    have h := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun z ↦ (T.nbg m s).U u z i) n nR 0
    rw [zero_sub] at h
    exact h
  · rw [hid, zero_sub]
    have h1 : |((T.nbg m s).U u (-nR) + (c - T.xcDot u)) i| ≤ ‖(T.nbg m s).U u (-nR) +
        (c - T.xcDot u)‖ := by
      have h := PiLp.norm_apply_le ((T.nbg m s).U u (-nR) + (c - T.xcDot u)) i;
          rwa [Real.norm_eq_abs] at h
    refine h1.trans ?_
    calc ‖(T.nbg m s).U u (-nR) + (c - T.xcDot u)‖ ≤ ‖(T.nbg m s).U u (-nR)‖ + ‖c -
          T.xcDot u‖ := norm_add_le _ _
      _ ≤ ‖(T.nbg m s).U u (-nR)‖ + (‖c‖ + ‖T.xcDot u‖) := by linarith [norm_sub_le c (T.xcDot u)]
      _ = ‖(T.nbg m s).U u (-nR)‖ + ‖c‖ + ‖T.xcDot u‖ := by ring

/-- For `N j ≥ e` and `Cr ≤ Cn`, the gauges satisfy `0 ≤ gaugeL Cr j ≤ gaugeL Cn j`. -/
theorem pdeR_row12_Ljets_s_cyl_8_aux_gauge_mono {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (Cr Cn : ℝ → ℝ)
    (j : ℕ) (hj : 1 ≤ j) (he : Real.exp 1 ≤ T'.pl.N j) (hCrCn : ∀ β, Cr β ≤ Cn β) :
    0 ≤ T'.gaugeL Cr j ∧ T'.gaugeL Cr j ≤ T'.gaugeL Cn j := by
  have hN : T'.pl.N j = (T'.pl.P j).N := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hL1 : 1 ≤ Real.log (T'.pl.P j).N := by
    rw [← hN, Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) he)]; exact he
  unfold TowerData.gaugeL Layer.LayerParams.gauge
  exact ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_le_rpow_of_exponent_le hL1 (hCrCn _)⟩

/-- The intersection of the ball of radius 2 with the half-plane `halfPlaneN g xc` is open. -/
theorem pdeR_row12_Ljets_s_cyl_8_aux_siteSet_open (g : RingGeom) (xc : R2) :
    IsOpen (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g xc) := by
  have hc : Continuous (fun x : R2 ↦ g.radN xc x) := by
    unfold RingGeom.radN RingGeom.rad Ring3D.rr
    fun_prop
  exact Metric.isOpen_ball.inter (isOpen_lt continuous_const hc)

/-- The centre of the node background of layer `m` is the node itself. -/
theorem pdeR_row12_Ljets_s_cyl_8_aux_nbg_xc_eq {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (m : ℕ) (s : ℝ)
    {u : ℝ} (hu : u ∈ Icc (T.pl.tIn m) s) : (T.nbg m s).xc u = T.node m u := by
  change T.node m (max (min u s) (T.pl.tIn m)) + (u - max (min u s) (T.pl.tIn m)) •
    derivWithin (T.node m) (Icc (T.pl.tIn m) s) (max (min u s) (T.pl.tIn m)) = T.node m u
  rw [min_eq_left hu.2, max_eq_left hu.1, sub_self, zero_smul, add_zero]

/-- The centre seen from node `m`, the point `-nodeRel m u`, lies in the site set of the node
background. -/
theorem pdeR_row12_Ljets_s_cyl_8_aux_siteInBall {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (Cg : ℝ → ℝ)
    (m : ℕ) (s u : ℝ) (hu : u ∈ Icc (T.pl.tIn m) s) (he : Real.exp 1 ≤ T.pl.N m)
    (hβ : 0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80)
    (hdist : ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)
    (hSL : T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4))
    (hxc : ‖T.xc u‖ ≤ g.R₀ / 4) :
    -T.nodeRel m u ∈ Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T.nbg m s).xc u) := by
  have hN0 : 0 < T.pl.N m := lt_of_lt_of_le (Real.exp_pos 1) he
  have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) he
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_neg]
    have h1 : ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := by
      refine hdist.trans ?_
      calc T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m
          ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.pl.N m ^ ((T.pl.P m).β / 4) :=
            mul_le_mul_of_nonneg_left hSL (Real.rpow_nonneg hN0.le _)
        _ = T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := by rw [← Real.rpow_add hN0]; congr 1; ring
    have h2 : T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith [hβ.2])
    linarith
  · change 0 < g.radN ((T.nbg m s).xc u) (-T.nodeRel m u)
    rw [pdeR_row12_Ljets_s_cyl_8_aux_nbg_xc_eq T m s hu]
    unfold RingGeom.radN RingGeom.rad Ring3D.rr
    have hx : T.node m u + -T.nodeRel m u = T.xc u := by
      unfold TowerData.nodeRel; abel
    rw [hx]
    have h1 : |T.xc u 1| ≤ ‖T.xc u‖ := by
      have := PiLp.norm_apply_le (T.xc u) 1; rwa [Real.norm_eq_abs] at this
    have h2 := (abs_le.mp (h1.trans hxc)).1
    have hR := g.R₀_le
    have hr := g.r₀_pos
    linarith

/-- First budget term of the growing-site estimate: `V · 6 N ^ (β/2) Pr · N ^ (-2 + 3β/2)` is at
most a quarter of `N ^ (-2 + 13β/4) Pn`. -/
private theorem pdeR_row12_Ljets_s_pr_2_aux_budget1 (N β V Pr Pn : ℝ) (hN : 1 ≤ N) (hβ : 0 < β)
    (hPn : 1 ≤ Pn) (hthr : 24 * V * Pr ≤ N ^ (β / 4)) :
    V * 6 * (N ^ (β / 2) * Pr) * N ^ (-2 + 3 / 2 * β) ≤ N ^ (-2 + 13 / 4 * β) * Pn / 4 := by
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  have h6 : 6 * V * Pr ≤ N ^ (β / 4) / 4 := by linarith
  have e : V * 6 * (N ^ (β / 2) * Pr) * N ^ (-2 + 3 / 2 * β) =
      (6 * V * Pr) * (N ^ (β / 2) * N ^ (-2 + 3 / 2 * β)) := by ring
  have e2 : N ^ (β / 2) * N ^ (-2 + 3 / 2 * β) = N ^ (-2 + 2 * β) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  rw [e, e2]
  have s1 : 6 * V * Pr * N ^ (-2 + 2 * β) ≤ N ^ (β / 4) / 4 * N ^ (-2 + 2 * β) :=
    mul_le_mul_of_nonneg_right h6 (Real.rpow_pos_of_pos hN0 _).le
  have e3 : N ^ (β / 4) / 4 * N ^ (-2 + 2 * β) = N ^ (-2 + 9 / 4 * β) / 4 := by
    rw [div_mul_eq_mul_div, ← Real.rpow_add hN0]; congr 2; ring
  have s2 : N ^ (-2 + 9 / 4 * β) ≤ N ^ (-2 + 13 / 4 * β) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have s3 : N ^ (-2 + 13 / 4 * β) ≤ N ^ (-2 + 13 / 4 * β) * Pn :=
    le_mul_of_one_le_right (Real.rpow_pos_of_pos hN0 _).le hPn
  linarith

/-- Third budget term of the growing-site estimate: the offset term is at most a quarter of
`N ^ (-2 + 13β/4) Pn`. -/
private theorem pdeR_row12_Ljets_s_pr_2_aux_budget3 (N β V Pr Pn d : ℝ) (hN : 1 ≤ N)
    (hd0 : 0 ≤ d) (hd : d ≤ N ^ (-2 + 2 * β) * Pn) (hthr : 24 * V * Pr ≤ N ^ (β / 4)) :
    6 * (N ^ (β / 2) * Pr) * N ^ (β / 2) * V * d ≤ N ^ (-2 + 13 / 4 * β) * Pn / 4 := by
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  have h6 : 6 * V * Pr ≤ N ^ (β / 4) / 4 := by linarith
  have e : 6 * (N ^ (β / 2) * Pr) * N ^ (β / 2) * V * d =
      (6 * V * Pr) * (N ^ (β / 2) * N ^ (β / 2) * d) := by ring
  have e2 : N ^ (β / 2) * N ^ (β / 2) = N ^ β := by rw [← Real.rpow_add hN0]; congr 1; ring
  rw [e, e2]
  have hnn : 0 ≤ N ^ β * d := mul_nonneg (Real.rpow_pos_of_pos hN0 _).le hd0
  have s1 : 6 * V * Pr * (N ^ β * d) ≤ N ^ (β / 4) / 4 * (N ^ β * d) :=
    mul_le_mul_of_nonneg_right h6 hnn
  have s2 : N ^ β * d ≤ N ^ β * (N ^ (-2 + 2 * β) * Pn) :=
    mul_le_mul_of_nonneg_left hd (Real.rpow_pos_of_pos hN0 _).le
  have e3 : N ^ (β / 4) * (N ^ β * (N ^ (-2 + 2 * β) * Pn)) = N ^ (-2 + 13 / 4 * β) * Pn := by
    rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 2; ring
  have s3 : N ^ (β / 4) / 4 * (N ^ β * d) ≤ N ^ (β / 4) / 4 * (N ^ β * (N ^ (-2 + 2 * β) * Pn)) :=
    mul_le_mul_of_nonneg_left s2 (by have := Real.rpow_pos_of_pos hN0 (β / 4); positivity)
  linarith

/-- Second budget term of the growing-site estimate: the Taylor terms are at most half of
`N ^ (-2 + 13β/4) Pn`. -/
private theorem pdeR_row12_Ljets_s_pr_2_aux_budget2 (N β V Pr Pn d : ℝ) (hN : 1 ≤ N) (hβ : 0 < β)
    (hβ1 : β ≤ 1 / 80)
    (hPn : 1 ≤ Pn) (hd0 : 0 ≤ d) (hd : d ≤ N ^ (-2 + 2 * β) * Pn) (hSL : Pn ≤ N ^ (β / 4))
    (hthr : 24 * V * Pr ≤ N ^ (β / 4)) :
    6 * (N ^ (β / 2) * Pr) * V * (N ^ (-(3 / 2 * β)) * d + N ^ (1 + β / 2) * d ^ 2)
      ≤ N ^ (-2 + 13 / 4 * β) * Pn / 4 + N ^ (-2 + 13 / 4 * β) * Pn / 4 := by
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  have g0 : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  have hPn0 : 0 ≤ Pn := le_trans zero_le_one hPn
  have h6 : 6 * V * Pr ≤ N ^ (β / 4) / 4 := by linarith
  have hd' : d ≤ N ^ (-2 + 9 / 4 * β) := by
    have t : N ^ (-2 + 2 * β) * Pn ≤ N ^ (-2 + 2 * β) * N ^ (β / 4) :=
      mul_le_mul_of_nonneg_left hSL (g0 _).le
    have e : N ^ (-2 + 2 * β) * N ^ (β / 4) = N ^ (-2 + 9 / 4 * β) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    linarith
  set Y : ℝ := N ^ (-(3 / 2 * β)) * d + N ^ (1 + β / 2) * d ^ 2
  have hY0 : 0 ≤ Y := by positivity
  have e : 6 * (N ^ (β / 2) * Pr) * V * Y = (6 * V * Pr) * (N ^ (β / 2) * Y) := by ring
  rw [e]
  have s1 : (6 * V * Pr) * (N ^ (β / 2) * Y) ≤ N ^ (β / 4) / 4 * (N ^ (β / 2) * Y) :=
    mul_le_mul_of_nonneg_right h6 (mul_nonneg (g0 _).le hY0)
  have eA : N ^ (β / 4) * N ^ (β / 2) * N ^ (-(3 / 2 * β)) = N ^ (-(3 / 4 * β)) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
  have eB : N ^ (β / 4) * N ^ (β / 2) * N ^ (1 + β / 2) = N ^ (1 + 5 / 4 * β) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
  have eR : N ^ (β / 4) / 4 * (N ^ (β / 2) * Y) =
      (N ^ (β / 4) * N ^ (β / 2) * N ^ (-(3 / 2 * β))) * d / 4 +
        (N ^ (β / 4) * N ^ (β / 2) * N ^ (1 + β / 2)) * (d * d) / 4 := by
    linarith
  rw [eA, eB] at eR
  have hA : N ^ (-(3 / 4 * β)) * d / 4 ≤ N ^ (-2 + 13 / 4 * β) * Pn / 4 := by
    have t1 : N ^ (-(3 / 4 * β)) * d ≤ N ^ (-(3 / 4 * β)) * (N ^ (-2 + 2 * β) * Pn) :=
      mul_le_mul_of_nonneg_left hd (g0 _).le
    have t2 : N ^ (-(3 / 4 * β)) * (N ^ (-2 + 2 * β) * Pn) = N ^ (-2 + 5 / 4 * β) * Pn := by
      rw [← mul_assoc, ← Real.rpow_add hN0]; congr 2; ring
    have t3 : N ^ (-2 + 5 / 4 * β) * Pn ≤ N ^ (-2 + 13 / 4 * β) * Pn :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) hPn0
    linarith
  have hB : N ^ (1 + 5 / 4 * β) * (d * d) / 4 ≤ N ^ (-2 + 13 / 4 * β) * Pn / 4 := by
    have t1 : d * d ≤ N ^ (-2 + 9 / 4 * β) * (N ^ (-2 + 2 * β) * Pn) :=
      mul_le_mul hd' hd hd0 (g0 _).le
    have t2 : N ^ (1 + 5 / 4 * β) * (d * d) ≤
        N ^ (1 + 5 / 4 * β) * (N ^ (-2 + 9 / 4 * β) * (N ^ (-2 + 2 * β) * Pn)) :=
      mul_le_mul_of_nonneg_left t1 (g0 _).le
    have t3 : N ^ (1 + 5 / 4 * β) * (N ^ (-2 + 9 / 4 * β) * (N ^ (-2 + 2 * β) * Pn)) =
        N ^ (-3 + 11 / 2 * β) * Pn := by
      rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 2; ring
    have t4 : N ^ (-3 + 11 / 2 * β) * Pn ≤ N ^ (-2 + 13 / 4 * β) * Pn :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) hPn0
    linarith
  linarith

/-- The velocity of the child at the centre: on the step,
`‖uL (k + 1) u 0‖ ≤ N (k + 1) ^ (-2 + 13 betaL (k + 1) / 4) gaugeL Cn (k + 1)`. -/
theorem pdeR_row12_Ljets_s_pr_2_aux_growSite
    (hvlip : ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) ts),
      T'.IsKinOnRing (k + 1) ts R →
      (∀ u ∈ Icc (T.pl.t k) ts, ∀ x : R2, T'.pl.uL (k + 1) u x =
        Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u (x - T'.nodeRel (k + 1) u)) ∧
        (∀ u ∈ Icc (T.pl.t k) ts, ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0‖ ≤
          NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
            (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ (-2 + 3 / 2 * (T'.pl.P (k + 1)).β)) ∧
        (∀ u ∈ Icc (T.pl.t k) ts, ∀ δ : R2, ‖δ‖ ≤
          T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
          |inner ℝ ((‖R.xi (T'.pl.P (k + 1)).N u‖)⁻¹ • R.xi (T'.pl.P (k + 1)).N u)
            (Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ)| ≤
          NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ (-2 + (T'.pl.P (k + 1)).β / 2)) ∧
        (∃ ωk1 : ℝ → ℝ,
          (∀ u ∈ Icc (T.pl.t k) ts, |ωk1 u| ≤
              6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) *
            (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ)) ∧
          (∀ u ∈ Icc (T.pl.t k) ts, ∀ δ : R2, ‖δ‖ ≤
              T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
            ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ -
              Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0 -
                (ωk1 u) • ContinuousLinearMap.smulRight
                  (innerSL ℝ (Tower.unitVec (T'.pl.xi (k + 1) u)))
                  (Layer.perp (Tower.unitVec (T'.pl.xi (k + 1) u))) δ‖ ≤
              6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
                (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
                  Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
                  (Cr (T'.pl.P (k + 1)).β) χ₀ hχ) *
                (T'.pl.N (k + 1) ^ (-(3 / 2 * (T'.pl.P (k + 1)).β)) * ‖δ‖ +
                  T'.pl.N (k + 1) ^ (1 + (T'.pl.P (k + 1)).β / 2) * ‖δ‖ ^ 2))))
    (hR : ∃ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) ts),
              T'.IsKinOnRing (k + 1) ts R)
    (hnodeRel : ∀ u ∈ Icc (T.pl.t k) ts, ‖T'.nodeRel (k + 1) u‖ ≤
              T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1))
    (hSL : T'.gaugeL Cn (k + 1) ≤ T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 4))
    (hPn : 1 ≤ T'.gaugeL Cn (k + 1)) (hN : 1 ≤ T'.pl.N (k + 1))
              (hβ : 0 < (T'.pl.P (k + 1)).β ∧ (T'.pl.P (k + 1)).β ≤ 1 / 80)
    (hthr : 24 * (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
        Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ) *
        T'.gaugeL Cr (k + 1) ≤ T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 4)) :
    ∀ u ∈ Icc (T.pl.t k) ts, ‖T'.pl.uL (k + 1) u 0‖ ≤
              T'.pl.N (k + 1) ^ (-2 + 13 / 4 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1) := by
  obtain ⟨R, hKR⟩ := hR
  obtain ⟨huL, hv0, -, wk, hwk, hlip⟩ := hvlip R hKR
  intro u hu
  have hβL : T'.betaL (k + 1) = (T'.pl.P (k + 1)).β := rfl
  set N : ℝ := T'.pl.N (k + 1)
  set β : ℝ := (T'.pl.P (k + 1)).β
  set Pcn : ℝ := T'.gaugeL Cn (k + 1)
  set Pcr : ℝ := T'.gaugeL Cr (k + 1)
  set V : ℝ := NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
      Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
        (Cr (T'.pl.P (k + 1)).β) χ₀ hχ
  set δ : R2 := -T'.nodeRel (k + 1) u with hδdef
  have hd : ‖δ‖ ≤ N ^ (-2 + 2 * β) * Pcn := by rw [hδdef, norm_neg, ← hβL]; exact hnodeRel u hu
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  have hd' : ‖δ‖ ≤ N ^ (-2 + 9 / 4 * β) := by
    calc ‖δ‖ ≤ N ^ (-2 + 2 * β) * Pcn := hd
      _ ≤ N ^ (-2 + 2 * β) * N ^ (β / 4) :=
        mul_le_mul_of_nonneg_left hSL (Real.rpow_pos_of_pos hN0 _).le
      _ = N ^ (-2 + 9 / 4 * β) := by rw [← Real.rpow_add hN0]; congr 1; ring
  have hsite : T'.pl.uL (k + 1) u 0 = Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ := by
    cas
  set A : R2 := Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ
  set B : R2 := Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0
  set Lδ : R2 :=
    (wk u) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi (k + 1) u)))
      (Layer.perp (Tower.unitVec (T'.pl.xi (k + 1) u))) δ with hLδ
  have hrem : ‖A - B - Lδ‖ ≤
      6 * (N ^ (β / 2) * Pcr) * V * (N ^ (-(3 / 2 * β)) * ‖δ‖ + N ^ (1 + β / 2) * ‖δ‖ ^ 2) :=
    hlip u hu δ hd'
  have hB' : ‖B‖ ≤ V * 6 * (N ^ (β / 2) * Pcr) * N ^ (-2 + 3 / 2 * β) := hv0 u hu
  have hunit : ‖Tower.unitVec (T'.pl.xi (k + 1) u)‖ ≤ 1 := by
    unfold Tower.unitVec
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
    by_cases h0 : ‖T'.pl.xi (k + 1) u‖ = 0
    · rw [h0]; simp
    · rw [inv_mul_cancel₀ h0]
  have hL : ‖Lδ‖ ≤ |wk u| * ‖δ‖ := by
    rw [hLδ, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        norm_smul, Real.norm_eq_abs,
      Tower.frame2D_facts_aux_norm_perp]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |inner ℝ (Tower.unitVec (T'.pl.xi (k + 1) u)) δ| * ‖Tower.unitVec (T'.pl.xi (k + 1) u)‖
        ≤ (‖Tower.unitVec (T'.pl.xi (k + 1) u)‖ * ‖δ‖) * 1 :=
          mul_le_mul (abs_real_inner_le_norm _ _) hunit (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖δ‖) * 1 := by gcongr
      _ = ‖δ‖ := by ring
  have hwk' : |wk u| ≤ 6 * (N ^ (β / 2) * Pcr) * N ^ (β / 2) * V := hwk u hu
  have hL' : ‖Lδ‖ ≤ 6 * (N ^ (β / 2) * Pcr) * N ^ (β / 2) * V * ‖δ‖ :=
    hL.trans (mul_le_mul_of_nonneg_right hwk' (norm_nonneg _))
  have htri : ‖A‖ ≤ ‖A - B - Lδ‖ + ‖B‖ + ‖Lδ‖ := by
    have e : A = (A - B - Lδ) + B + Lδ := by abel
    calc ‖A‖ = ‖(A - B - Lδ) + B + Lδ‖ := by rw [← e]
      _ ≤ ‖(A - B - Lδ) + B‖ + ‖Lδ‖ := norm_add_le _ _
      _ ≤ ‖A - B - Lδ‖ + ‖B‖ + ‖Lδ‖ := by linarith [norm_add_le (A - B - Lδ) B]
  have hb1 := pdeR_row12_Ljets_s_pr_2_aux_budget1 N β V Pcr Pcn hN hβ.1 hPn hthr
  have hb2 := pdeR_row12_Ljets_s_pr_2_aux_budget2 N β V Pcr Pcn ‖δ‖ hN hβ.1 hβ.2 hPn
      (norm_nonneg _) hd hSL hthr
  have hb3 := pdeR_row12_Ljets_s_pr_2_aux_budget3 N β V Pcr Pcn ‖δ‖ hN (norm_nonneg _) hd hthr
  rw [hsite, hβL]
  change ‖A‖ ≤ N ^ (-2 + 13 / 4 * β) * Pcn
  linarith

/-- Inside the core, the base velocity at the centre is the explicit multiple of `rotJ (xiN 0)`,
with `rad xc ≥ r₀ / 2`, `‖xiN 0‖ = 1` and `N0 > 0`. -/
theorem pdeR_row12_Ljets_s_ba_2_aux_baseSiteForm (Cg0 : ℝ → ℝ) (b0 : RingBaseParams g)
    (T₁ : TowerData g κc Pr)
    (hB : T₁.BaseOKRing Cg0 b0) (u : ℝ) (hu : 0 ≤ u)
    (hxc : ‖T₁.xc u‖ ≤ min (b0.ell0 / 4) (g.r₀ / 2)) :
    T₁.pl.uL 0 u 0 =
      ((g.rad (T₁.xc u))⁻¹ * (T₁.pl.Om0 u / T₁.pl.base.N0 ^ 2 * g.r₀ * T₁.pl.base.N0 *
        Real.sin (T₁.pl.base.N0 * T₁.basePhaseOff u))) • Frame.rotJ (T₁.pl.xiN 0 u) ∧
      g.r₀ / 2 ≤ g.rad (T₁.xc u) ∧ ‖T₁.pl.xiN 0 u‖ = 1 ∧ 0 < T₁.pl.base.N0 := by
  have hr0 := g.r₀_pos
  have hℓ0 := b0.ell0_pos
  have hN0pos : 0 < T₁.pl.base.N0 := by
    have h := hB.N0_ge
    have : 0 ≤ Real.sqrt (κc * T₁.pl.base.A0) / 2 := by positivity
    have h3 := hB.N0r0
    nlinarith
  have hl := hB.layer0 u hu
  simp only at hl
  obtain ⟨-, huL, -⟩ := hl
  have hv : T₁.pl.uL 0 u 0 = vOfPsi g (fun z ↦ T₁.pl.Om0 u / T₁.pl.base.N0 ^ 2 * g.r₀ *
      Real.cos (T₁.pl.base.N0 * (inner ℝ (T₁.pl.xiN 0 u) (z - T₁.xc u) + T₁.basePhaseOff u)) *
      Pr.f (b0.ell0⁻¹ • z)) (T₁.xc u) := by
    have h := huL (T₁.xc u); rwa [sub_self] at h
  have hxl : ‖T₁.xc u‖ < 1 / 2 * b0.ell0 := by grind
  obtain ⟨hF1, -, hFg⟩ := row11_Lnode0_ring_s_cyl_0_aux_flat Pr.f b0.ell0 (1 / 2) hℓ0
      (fun y hy ↦ Pr.hf.eq_one y hy) (T₁.xc u) hxl
  have hFd : Differentiable ℝ (fun y : R2 ↦ Pr.f (b0.ell0⁻¹ • y)) := fun y ↦ by
    have h := ((Pr.hf.smooth.smooth.differentiable (by simp)) (b0.ell0⁻¹ • y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_smul b0.ell0⁻¹)
    exact h.differentiableAt
  have hform :=
    (row11_Lnode0_ring_aux_vOfPsi g (T₁.pl.Om0 u / T₁.pl.base.N0 ^ 2 * g.r₀) T₁.pl.base.N0
    (T₁.basePhaseOff u) (T₁.pl.xiN 0 u) (T₁.xc u)
      (fun y : R2 ↦ Pr.f (b0.ell0⁻¹ • y)) hFd (T₁.xc u)).1
  rw [← hv] at hform
  have hF1' : Pr.f (b0.ell0⁻¹ • T₁.xc u) = 1 := hF1
  rw [hF1', hFg, smul_zero, add_zero, sub_self, inner_zero_right, zero_add, mul_one] at hform
  have hξ : ‖T₁.pl.xiN 0 u‖ = 1 := by
    have : T₁.pl.xiN 0 u = Layer.frameE2 (T₁.pl.ψ u) := by simp [Tower.TowerData.xiN]
    rw [this]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hrad : g.r₀ / 2 ≤ g.rad (T₁.xc u) := by
    have h2 : |T₁.xc u 1| ≤ ‖T₁.xc u‖ := by
      have h := PiLp.norm_apply_le (T₁.xc u) 1; rwa [Real.norm_eq_abs] at h
    have h3 := hxc.trans (min_le_right _ _)
    change g.r₀ / 2 ≤ g.r₀ + T₁.xc u 1
    linarith [(abs_le.mp h2).1]
  exact ⟨hform, hrad, hξ, hN0pos⟩

/-- While the centre stays in the core, there is `Kb ≤ log (N 1)²` with
`‖uL 0 u 0‖ ≤ Kb |Om0 u| |basePhaseOff u|`, and the base velocity is orthogonal to `xiN 0`. -/
private theorem pdeR_row12_Ljets_s_ba_2_aux_baseSite (Cg0 : ℝ → ℝ) (b0 : RingBaseParams g)
    (T₁ : TowerData g κc Pr)
    (hB : T₁.BaseOKRing Cg0 b0) (s₁ : ℝ)
    (hxc : ∀ u ∈ Icc 0 s₁, ‖T₁.xc u‖ ≤ min (b0.ell0 / 4) (g.r₀ / 2))
    (hlog : 2 ≤ Real.log (T₁.pl.N 1) ^ 2) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ Kb ≤ Real.log (T₁.pl.N 1) ^ 2 ∧ ∀ u ∈ Icc 0 s₁,
      ‖T₁.pl.uL 0 u 0‖ ≤ Kb * |T₁.pl.Om0 u| * |T₁.basePhaseOff u| ∧
      inner ℝ (T₁.pl.xiN 0 u) (T₁.pl.uL 0 u 0) = 0 := by
  refine ⟨2, by norm_num, hlog, fun u hu ↦ ?_⟩
  have hr0 := g.r₀_pos
  obtain ⟨hform, hrad, hξ, hN0pos⟩ :=
    pdeR_row12_Ljets_s_ba_2_aux_baseSiteForm Cg0 b0 T₁ hB u hu.1 (hxc u hu)
  have hradpos : 0 < g.rad (T₁.xc u) := by linarith
  refine ⟨?_, ?_⟩
  · have hnJ : ‖Frame.rotJ (T₁.pl.xiN 0 u)‖ = 1 := by
      rw [(Frame.rotJ_eq_Jrot _).1, (Kker_norm_aux 1 _).2, hξ]
    rw [hform, norm_smul, hnJ, mul_one, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hradpos]
    have hsin : |Real.sin (T₁.pl.base.N0 * T₁.basePhaseOff u)| ≤
        T₁.pl.base.N0 * |T₁.basePhaseOff u| := by
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_mul, abs_of_pos hN0pos]
    rw [abs_mul, abs_mul, show |T₁.pl.Om0 u / T₁.pl.base.N0 ^ 2 * g.r₀| =
        |T₁.pl.Om0 u| / T₁.pl.base.N0 ^ 2 * g.r₀ by
      rw [abs_mul, abs_div, abs_of_pos (pow_pos hN0pos 2), abs_of_pos hr0], abs_of_pos hN0pos]
    have hinv : (g.rad (T₁.xc u))⁻¹ ≤ 2 / g.r₀ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hradpos hr0]; linarith
    calc (g.rad (T₁.xc u))⁻¹ * (|T₁.pl.Om0 u| / T₁.pl.base.N0 ^ 2 * g.r₀ * T₁.pl.base.N0 *
            |Real.sin (T₁.pl.base.N0 * T₁.basePhaseOff u)|)
        ≤ (2 / g.r₀) * (|T₁.pl.Om0 u| / T₁.pl.base.N0 ^ 2 * g.r₀ * T₁.pl.base.N0 *
            (T₁.pl.base.N0 * |T₁.basePhaseOff u|)) :=
          mul_le_mul hinv (mul_le_mul_of_nonneg_left hsin (by positivity)) (by positivity)
                (by positivity)
      _ = 2 * |T₁.pl.Om0 u| * |T₁.basePhaseOff u| := by field_simp
  · rw [hform, inner_smul_right,
        (row11_Lnode0_ring_aux_rotJ 0 (T₁.pl.xiN 0 u) (T₁.pl.xiN 0 u)).2.2, mul_zero]

/-- Inside the core, the base velocity at the centre is at most `2 |Om0 u| / N0`. -/
theorem pdeR_row12_Ljets_s_ba_2_aux_baseSiteCrude (Cg0 : ℝ → ℝ) (b0 : RingBaseParams g)
    (T₁ : TowerData g κc Pr)
    (hB : T₁.BaseOKRing Cg0 b0) (u : ℝ) (hu : 0 ≤ u)
    (hxc : ‖T₁.xc u‖ ≤ min (b0.ell0 / 4) (g.r₀ / 2)) :
    ‖T₁.pl.uL 0 u 0‖ ≤ 2 * |T₁.pl.Om0 u| / T₁.pl.base.N0 := by
  have hr0 := g.r₀_pos
  obtain ⟨hform, hrad, hξ, hN0pos⟩ := pdeR_row12_Ljets_s_ba_2_aux_baseSiteForm Cg0 b0 T₁ hB u hu hxc
  have hradpos : 0 < g.rad (T₁.xc u) := by linarith
  have hnJ : ‖Frame.rotJ (T₁.pl.xiN 0 u)‖ = 1 := by
    rw [(Frame.rotJ_eq_Jrot _).1, (Kker_norm_aux 1 _).2, hξ]
  rw [hform, norm_smul, hnJ, mul_one, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hradpos]
  have hsin : |Real.sin (T₁.pl.base.N0 * T₁.basePhaseOff u)| ≤ 1 := Real.abs_sin_le_one _
  rw [abs_mul, abs_mul, show |T₁.pl.Om0 u / T₁.pl.base.N0 ^ 2 * g.r₀| =
      |T₁.pl.Om0 u| / T₁.pl.base.N0 ^ 2 * g.r₀ by
    rw [abs_mul, abs_div, abs_of_pos (pow_pos hN0pos 2), abs_of_pos hr0], abs_of_pos hN0pos]
  have hinv : (g.rad (T₁.xc u))⁻¹ ≤ 2 / g.r₀ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hradpos hr0]; linarith
  calc (g.rad (T₁.xc u))⁻¹ * (|T₁.pl.Om0 u| / T₁.pl.base.N0 ^ 2 * g.r₀ * T₁.pl.base.N0 *
          |Real.sin (T₁.pl.base.N0 * T₁.basePhaseOff u)|)
      ≤ (2 / g.r₀) * (|T₁.pl.Om0 u| / T₁.pl.base.N0 ^ 2 * g.r₀ * T₁.pl.base.N0 * 1) :=
        mul_le_mul hinv (mul_le_mul_of_nonneg_left hsin (by positivity)) (by positivity)
              (by positivity)
    _ = 2 * |T₁.pl.Om0 u| / T₁.pl.base.N0 := by field_simp

/-- The velocity of layer 1 at the centre on the step is at most
`6 N 1 ^ (betaL 1 / 2) gaugeL (2 En + 2) 1 · N 1 ^ (-2 + 3 betaL 1 / 2)`. -/
theorem pdeR_row12_Ljets_s_nr_2_aux_siteSpeed1 {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (K : KOp) (χ₀ : R2 → ℝ)
    (Cr Cn En : ℝ → ℝ) (T T' : TowerData g κc Pr) (k : ℕ) (ts : ℝ)
    (R : Layer.NodeRecipeKin κc (T'.pl.P 1).M (T'.nbg 1 ts))
    (hread : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.uL 1 u 0 =
      Layer.vLayer K Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (-T'.nodeRel 1 u))
    (CL : ℝ) (Ω₁ : ℝ → ℝ)
    (hv0 : ∀ u ∈ Icc (T.pl.t k) ts, ‖Layer.vLayer K Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u 0‖ ≤
      CL * (T'.pl.N 1 ^ T'.betaL 1 * T'.gaugeL Cr 1) * T'.pl.N 1 ^ (-2 + T'.betaL 1))
    (hexp : ∀ u ∈ Icc (T.pl.t k) ts, ∀ d : R2, ‖d‖ ≤ T'.pl.N 1 ^ (-2 + 9 / 4 * T'.betaL 1) →
      ‖Layer.vLayer K Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u d -
        Layer.vLayer K Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u 0 +
          Ω₁ u • Layer.shearCLM (T'.pl.xi 1 u) d‖ ≤
        CL * (T'.pl.N 1 ^ T'.betaL 1 * T'.gaugeL Cr 1) *
          (T'.pl.N 1 ^ (-(2 * T'.betaL 1)) * ‖d‖ + T'.pl.N 1 * ‖d‖ ^ 2))
    (hΩ : ∀ u ∈ Icc (T.pl.t k) ts, |Ω₁ u| ≤ 34 / 10 * T'.pl.sigmaFlat 1)
    (hσ : T'.pl.sigmaFlat 1 ≤ 6 * T'.pl.N 1 ^ (T'.betaL 1 / 2) * T'.gaugeL Cr 1)
    (hsepN : ∀ u ∈ Icc (T.pl.t k) ts, T'.Nprime 1 u * |T'.sepPerp 1 u| ≤
      T'.pl.N 1 ^ (-1 + 3 / 2 * T'.betaL 1) * T'.gaugeL En 1)
    (hNp : ∀ u ∈ Icc (T.pl.t k) ts, (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N 1 ≤ T'.Nprime 1 u)
    (hd2 : ∀ u ∈ Icc (T.pl.t k) ts, ‖T'.nodeRel 2 u‖ ≤ T'.pl.N 1 ^ (-(3 : ℝ)))
    (hd1 : ∀ u ∈ Icc (T.pl.t k) ts, ‖T'.nodeRel 1 u‖ ≤
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1)
    (hβ : 0 < T'.betaL 1 ∧ T'.betaL 1 ≤ 1 / 80) (hL : 316 ≤ Real.log (T'.pl.N 1))
    (hGr1 : 1 ≤ T'.gaugeL Cr 1) (hCrEn : T'.gaugeL Cr 1 ≤ T'.gaugeL En 1)
    (hCL : CL ≤ T'.gaugeL En 1)
    (hCn : T'.gaugeL Cn 1 ≤ T'.pl.N 1 ^ (T'.betaL 1 / 4)) :
    ∀ u ∈ Icc (T.pl.t k) ts, ‖T'.pl.uL 1 u 0‖ ≤
      6 * (T'.pl.N 1 ^ (T'.betaL 1 / 2) * T'.gaugeL (fun β ↦ 2 * En β + 2) 1) * T'.pl.N 1 ^
        (-2 + 3 / 2 * T'.betaL 1) := by
  intro u hu
  have hNeq : T'.pl.N 1 = (T'.pl.P 1).N := by
    unfold Tower.TowerData.N; rw [ite_eq_right one_ne_zero]
  have hNpos : 0 < T'.pl.N 1 := by rw [hNeq]; exact Real.exp_pos _
  have hLpos : 0 < Real.log (T'.pl.N 1) := by linarith
  have hN1 : 1 ≤ T'.pl.N 1 := by
    by_contra h; push Not at h
    have := Real.log_nonpos hNpos.le h.le; linarith
  have hGr0 : 0 ≤ T'.gaugeL Cr 1 := zero_le_one.trans hGr1
  have hGe1 : 1 ≤ T'.gaugeL En 1 := hGr1.trans hCrEn
  have hGe0 : 0 ≤ T'.gaugeL En 1 := zero_le_one.trans hGe1
  have hrp : ∀ a : ℝ, 0 < T'.pl.N 1 ^ a := fun a ↦ Real.rpow_pos_of_pos hNpos a
  have hmono : ∀ a b : ℝ, a ≤ b → T'.pl.N 1 ^ a ≤ T'.pl.N 1 ^ b :=
    fun a b h ↦ Real.rpow_le_rpow_of_exponent_le hN1 h
  have hadd : ∀ a b : ℝ, T'.pl.N 1 ^ a * T'.pl.N 1 ^ b = T'.pl.N 1 ^ (a + b) :=
    fun a b ↦ (Real.rpow_add hNpos a b).symm
  set A : ℝ := T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) with hA
  have hA0 : 0 < A := hrp _
  have hAsplit : T'.pl.N 1 ^ (T'.betaL 1 / 2) * T'.pl.N 1 ^ (-2 + 3 / 2 * T'.betaL 1) = A := by
    rw [hadd, hA]; congr 1; ring
  set d : R2 := -T'.nodeRel 1 u with hddef
  have hdn : ‖d‖ = ‖T'.nodeRel 1 u‖ := norm_neg _
  have hdA : ‖d‖ ≤ A * T'.gaugeL Cn 1 := by rw [hdn]; exact hd1 u hu
  have hdr : ‖d‖ ≤ T'.pl.N 1 ^ (-2 + 9 / 4 * T'.betaL 1) := by
    refine hdA.trans ?_
    calc A * T'.gaugeL Cn 1 ≤
          A * T'.pl.N 1 ^ (T'.betaL 1 / 4) := mul_le_mul_of_nonneg_left hCn hA0.le
      _ = T'.pl.N 1 ^ (-2 + 9 / 4 * T'.betaL 1) := by rw [hA, hadd]; congr 1; ring
  set v := Layer.vLayer K Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u with hvdef
  have hv0u := hv0 u hu
  have hexpu := hexp u hu d hdr
  have hsplit : v d = v 0 + (v d - v 0 + Ω₁ u • Layer.shearCLM (T'.pl.xi 1 u) d) -
      Ω₁ u • Layer.shearCLM (T'.pl.xi 1 u) d := by abel
  have htri : ‖v d‖ ≤ ‖v 0‖ + ‖v d - v 0 + Ω₁ u • Layer.shearCLM (T'.pl.xi 1 u) d‖ +
      ‖Ω₁ u • Layer.shearCLM (T'.pl.xi 1 u) d‖ := by
    have h1 := norm_sub_le (v 0 + (v d - v 0 + Ω₁ u • Layer.shearCLM (T'.pl.xi 1 u) d))
        (Ω₁ u • Layer.shearCLM (T'.pl.xi 1 u) d)
    have h2 := norm_add_le (v 0) (v d - v 0 + Ω₁ u • Layer.shearCLM (T'.pl.xi 1 u) d)
    have h3 : ‖v d‖ = ‖v 0 + (v d - v 0 + Ω₁ u • Layer.shearCLM (T'.pl.xi 1 u) d) -
        Ω₁ u • Layer.shearCLM (T'.pl.xi 1 u) d‖ :=
      congrArg _ hsplit
    linarith
  have hξpos : 0 < ‖T'.pl.xi 1 u‖ := by
    have h := hNp u hu; unfold TowerData.Nprime at h
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hNpos) h
  have hshear : ‖Ω₁ u • Layer.shearCLM (T'.pl.xi 1 u) d‖ = |Ω₁ u| * |inner ℝ (T'.xiHat 1 u) d| := by
    have hξne : ‖T'.pl.xi 1 u‖ ≠ 0 := hξpos.ne'
    rw [norm_smul, Real.norm_eq_abs]
    congr 1
    unfold Layer.shearCLM TowerData.xiHat TowerData.Nprime
    rw [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, norm_smul,
      Tower.frame2D_facts_aux_norm_perp, real_inner_smul_left, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_inv, abs_inv,
      abs_of_pos (pow_pos hξpos 2), abs_of_pos hξpos]
    field_simp
  have hgeo : d = T'.sepVec 1 u - T'.nodeRel 2 u := by
    rw [hddef]; unfold TowerData.nodeRel TowerData.sepVec; abel
  have hξhat1 : ‖T'.xiHat 1 u‖ = 1 := by
    unfold TowerData.xiHat TowerData.Nprime; rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hξpos.ne']
  have hperp : |inner ℝ (T'.xiHat 1 u) d| ≤ |T'.sepPerp 1 u| + ‖T'.nodeRel 2 u‖ := by
    rw [hgeo, inner_sub_right]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    calc |inner ℝ (T'.xiHat 1 u) (T'.nodeRel 2 u)| ≤
          ‖T'.xiHat 1 u‖ * ‖T'.nodeRel 2 u‖ := abs_real_inner_le_norm _ _
      _ = ‖T'.nodeRel 2 u‖ := by rw [hξhat1, one_mul]
  have hsepP : |T'.sepPerp 1 u| ≤
      Real.sqrt 2 * (T'.pl.N 1 ^ (-1 + 3 / 2 * T'.betaL 1) / T'.pl.N 1) * T'.gaugeL En 1 := by
    have h1 := hsepN u hu
    have h2 := hNp u hu
    have hNp0 : 0 < T'.Nprime 1 u :=
      lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hNpos) h2
    have h3 : |T'.sepPerp 1 u| ≤ T'.pl.N 1 ^ (-1 + 3 / 2 * T'.betaL 1) * T'.gaugeL En 1 /
        T'.Nprime 1 u := by
      rw [le_div_iff₀ hNp0]; linarith
    refine h3.trans ?_
    have h4 : T'.pl.N 1 ^ (-1 + 3 / 2 * T'.betaL 1) * T'.gaugeL En 1 / T'.Nprime 1 u ≤
        T'.pl.N 1 ^ (-1 + 3 / 2 * T'.betaL 1) * T'.gaugeL En 1 /
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N 1) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hNpos) h2
    refine h4.trans (le_of_eq ?_)
    have hs : ((2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ = Real.sqrt 2 := by
      rw [← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]; norm_num
    field_simp
    rw [← hs]; field_simp
  have hT1 : ‖v 0‖ ≤ T'.gaugeL En 1 * T'.gaugeL Cr 1 * A := by
    refine hv0u.trans ?_
    have e : CL * (T'.pl.N 1 ^ T'.betaL 1 * T'.gaugeL Cr 1) * T'.pl.N 1 ^ (-2 + T'.betaL 1) =
        CL * T'.gaugeL Cr 1 * A := by
      grind
    rw [e]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL hGr0) hA0.le
  have hσ' : |Ω₁ u| ≤ 34 / 10 * (6 * T'.pl.N 1 ^ (T'.betaL 1 / 2) * T'.gaugeL Cr 1) :=
    (hΩ u hu).trans (mul_le_mul_of_nonneg_left hσ (by norm_num))
  have hT2 : ‖Ω₁ u • Layer.shearCLM (T'.pl.xi 1 u) d‖ ≤
      (204 / 10 * Real.sqrt 2 + 204 / 10) * (T'.gaugeL En 1 * T'.gaugeL Cr 1 * A) := by
    rw [hshear]
    have hpa : |inner ℝ (T'.xiHat 1 u) d| ≤
        Real.sqrt 2 * (T'.pl.N 1 ^ (-1 + 3 / 2 * T'.betaL 1) / T'.pl.N 1) * T'.gaugeL En 1 +
        T'.pl.N 1 ^ (-(3 : ℝ)) :=
      hperp.trans (add_le_add hsepP (hd2 u hu))
    have hq1 : T'.pl.N 1 ^ (T'.betaL 1 / 2) *
        (T'.pl.N 1 ^ (-1 + 3 / 2 * T'.betaL 1) / T'.pl.N 1) = A := by
      rw [div_eq_mul_inv (T'.pl.N 1 ^ (-1 + 3 / 2 * T'.betaL 1)) (T'.pl.N 1),
          ← Real.rpow_neg_one (T'.pl.N 1), hadd, hadd, hA]; congr 1; ring
    have hq2 : T'.pl.N 1 ^ (T'.betaL 1 / 2) * T'.pl.N 1 ^ (-(3 : ℝ)) ≤ A := by
      rw [hadd, hA]; exact hmono _ _ (by linarith)
    have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    calc |Ω₁ u| * |inner ℝ (T'.xiHat 1 u) d|
        ≤ (34 / 10 * (6 * T'.pl.N 1 ^ (T'.betaL 1 / 2) * T'.gaugeL Cr 1)) *
            (Real.sqrt 2 * (T'.pl.N 1 ^ (-1 + 3 / 2 * T'.betaL 1) / T'.pl.N 1) * T'.gaugeL En 1 +
              T'.pl.N 1 ^ (-(3 : ℝ))) :=
          mul_le_mul hσ' hpa (abs_nonneg _) (by positivity)
      _ = 204 / 10 * Real.sqrt 2 *
          (T'.gaugeL En 1 * T'.gaugeL Cr 1 *
            (T'.pl.N 1 ^ (T'.betaL 1 / 2) * (T'.pl.N 1 ^ (-1 + 3 / 2 * T'.betaL 1) / T'.pl.N 1)))
          + 204 / 10 * (T'.gaugeL Cr 1 *
            (T'.pl.N 1 ^ (T'.betaL 1 / 2) * T'.pl.N 1 ^ (-(3 : ℝ)))) := by ring
      _ ≤ 204 / 10 * Real.sqrt 2 * (T'.gaugeL En 1 * T'.gaugeL Cr 1 * A) +
          204 / 10 * (T'.gaugeL En 1 * T'.gaugeL Cr 1 * A) := by
          rw [hq1]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          calc T'.gaugeL Cr 1 * (T'.pl.N 1 ^ (T'.betaL 1 / 2) * T'.pl.N 1 ^ (-(3 : ℝ))) ≤
                T'.gaugeL Cr 1 * A :=
                mul_le_mul_of_nonneg_left hq2 hGr0
            _ = 1 * T'.gaugeL Cr 1 * A := by ring
            _ ≤ T'.gaugeL En 1 * T'.gaugeL Cr 1 * A := by gcongr
      _ = (204 / 10 * Real.sqrt 2 + 204 / 10) * (T'.gaugeL En 1 * T'.gaugeL Cr 1 * A) := by ring
  have hT3 : ‖v d - v 0 + Ω₁ u • Layer.shearCLM (T'.pl.xi 1 u) d‖ ≤
      2 * (T'.gaugeL En 1 * T'.gaugeL Cr 1 * A) := by
    refine hexpu.trans ?_
    have hlin : T'.pl.N 1 ^ T'.betaL 1 * (T'.pl.N 1 ^ (-(2 * T'.betaL 1)) * ‖d‖) ≤ A := by
      calc T'.pl.N 1 ^ T'.betaL 1 * (T'.pl.N 1 ^ (-(2 * T'.betaL 1)) * ‖d‖)
          ≤ T'.pl.N 1 ^ T'.betaL 1 *
            (T'.pl.N 1 ^ (-(2 * T'.betaL 1)) * (A * T'.pl.N 1 ^ (T'.betaL 1 / 4))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (hdA.trans (mul_le_mul_of_nonneg_left hCn hA0.le)) (hrp _).le) (hrp _).le
        _ = A * T'.pl.N 1 ^ (T'.betaL 1 + (-(2 * T'.betaL 1)) + T'.betaL 1 / 4) := by
          rw [← hadd, ← hadd]; ring
        _ ≤ A * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)) hA0.le
        _ = A := mul_one _
    have hquad : T'.pl.N 1 ^ T'.betaL 1 * (T'.pl.N 1 * ‖d‖ ^ 2) ≤ A := by
      have hd2' : ‖d‖ ^ 2 ≤ (A * T'.pl.N 1 ^ (T'.betaL 1 / 4)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hdA.trans (mul_le_mul_of_nonneg_left hCn hA0.le)) 2
      calc T'.pl.N 1 ^ T'.betaL 1 * (T'.pl.N 1 * ‖d‖ ^ 2)
          ≤ T'.pl.N 1 ^ T'.betaL 1 * (T'.pl.N 1 * (A * T'.pl.N 1 ^ (T'.betaL 1 / 4)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd2' hNpos.le) (hrp _).le
        _ = A * (T'.pl.N 1 ^ T'.betaL 1 * T'.pl.N 1 ^ (1 : ℝ) * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) *
              (T'.pl.N 1 ^ (T'.betaL 1 / 4) *
                T'.pl.N 1 ^ (T'.betaL 1 / 4))) := by rw [Real.rpow_one, hA]; ring
        _ = A * T'.pl.N 1 ^ (T'.betaL 1 + 1 + (-2 + 2 * T'.betaL 1) +
            (T'.betaL 1 / 4 + T'.betaL 1 / 4)) := by
            cas
        _ ≤ A * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)) hA0.le
        _ = A := mul_one _
    calc CL * (T'.pl.N 1 ^ T'.betaL 1 * T'.gaugeL Cr 1) * (T'.pl.N 1 ^ (-(2 * T'.betaL 1)) *
        ‖d‖ + T'.pl.N 1 * ‖d‖ ^ 2)
        = CL * T'.gaugeL Cr 1 * (T'.pl.N 1 ^ T'.betaL 1 * (T'.pl.N 1 ^ (-(2 * T'.betaL 1)) * ‖d‖) +
            T'.pl.N 1 ^ T'.betaL 1 * (T'.pl.N 1 * ‖d‖ ^ 2)) := by ring
      _ ≤ T'.gaugeL En 1 * T'.gaugeL Cr 1 * (A + A) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCL hGr0) (add_le_add hlin hquad) (by positivity)
            (by positivity)
      _ = 2 * (T'.gaugeL En 1 * T'.gaugeL Cr 1 * A) := by ring
  have hGsv : T'.gaugeL (fun β ↦ 2 * En β + 2) 1 =
      T'.gaugeL En 1 ^ 2 * Real.log (T'.pl.N 1) ^ 2 := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge
    rw [← hNeq]
    change Real.log (T'.pl.N 1) ^ (2 * En (T'.pl.P 1).β + 2) = _
    rw [show (2 * En (T'.pl.P 1).β + 2 : ℝ) = (En (T'.pl.P 1).β + En (T'.pl.P 1).β) + 2 by ring,
      Real.rpow_add hLpos, Real.rpow_add hLpos, Real.rpow_two]
    ring
  have hread' : T'.pl.uL 1 u 0 = v d := by rw [hvdef, hddef]; exact hread u hu
  rw [hread']
  have hsum : ‖v d‖ ≤ (1 + 2 + (204 / 10 * Real.sqrt 2 + 204 / 10)) *
      (T'.gaugeL En 1 * T'.gaugeL Cr 1 * A) := by
    linarith
  refine hsum.trans ?_
  have hs2 : Real.sqrt 2 ≤ 3 / 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans
        (le_of_eq (Real.sqrt_sq (by norm_num)))
  have hcoef : 1 + 2 + (204 / 10 * Real.sqrt 2 + 204 / 10) ≤ 54 := by linarith
  have hGG : T'.gaugeL En 1 * T'.gaugeL Cr 1 ≤ T'.gaugeL En 1 ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hCrEn hGe0
  have hL2 : (54 : ℝ) ≤ 6 * Real.log (T'.pl.N 1) ^ 2 := by nlinarith
  calc (1 + 2 + (204 / 10 * Real.sqrt 2 + 204 / 10)) * (T'.gaugeL En 1 * T'.gaugeL Cr 1 * A)
      ≤ 54 * (T'.gaugeL En 1 ^ 2 * A) := by
        have h0 : 0 ≤ T'.gaugeL En 1 * T'.gaugeL Cr 1 * A := by positivity
        calc _ ≤ 54 * (T'.gaugeL En 1 * T'.gaugeL Cr 1 * A) := mul_le_mul_of_nonneg_right hcoef h0
          _ ≤ 54 * (T'.gaugeL En 1 ^ 2 * A) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGG hA0.le) (by norm_num)
    _ ≤ 6 * Real.log (T'.pl.N 1) ^ 2 * (T'.gaugeL En 1 ^ 2 * A) :=
      mul_le_mul_of_nonneg_right hL2 (by positivity)
    _ = 6 * (T'.pl.N 1 ^ (T'.betaL 1 / 2) * T'.gaugeL (fun β ↦ 2 * En β + 2) 1) * T'.pl.N 1 ^
        (-2 + 3 / 2 * T'.betaL 1) := by
        grind

/-- In a row context the centre stays in the core `min (ell0 / 4) (r₀ / 2)` on `[0, ts]`. -/
theorem pdeR_row12_Ljets_s_pr_1_aux_coreWin28
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hcoreCn : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2)) :
    ∀ u ∈ Icc 0 ts, ‖T'.xc u‖ ≤ min (b.ell0 / 4) (g.r₀ / 2) := by
  have hk : 1 ≤ k := h.hyps.hk
  have hR := h.hyps.state.1
  have hrun := h.run
  have hB' := h.baseRun
  have hts := h.ts_mem
  have hA : T.AgreesUpTo T' k := hrun.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hR.t_mono
  have htk : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
  have hts0 : 0 ≤ ts := by
    have := hR.t_mono.monotoneOn (show 0 ≤ k by omega) (show k ≤ k from le_rfl) (Nat.zero_le k)
    rw [hR.t_zero] at this; exact this.trans hts.1
  have hNK : T'.NodeKinematics k t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNK' : T'.NodeKinematics k ts :=
    nodeKinematics_restrict T' k t₁ ts hNK
      ⟨by change T'.pl.t (k + 1 - 1) ≤ ts; rw [Nat.add_sub_cancel, htk]; exact hts.1, hts.2⟩ hts0
  obtain ⟨-, -, -, -, -, -, hdtot, -⟩ := h.carried ts ⟨hts.1, le_rfl⟩
  have hR₀ : g.R₀ / 2 ≤ g.r₀ / 2 := by linarith [g.R₀_le, g.one_le_R₀]
  intro u hu
  obtain ⟨h1, h2⟩ := chainR_burnin_aux_site T' k ts hNK' hB'.xc_zero u hu
  have hD : ‖T'.xc u‖ ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 :=
    (h1.trans h2).trans hdtot
  exact le_min ((hD.trans hcoreCn).trans (min_le_left _ _))
      (((hD.trans hcoreCn).trans (min_le_right _ _)).trans hR₀)

/-- The base velocity bound `‖uL 0 u 0‖ ≤ Kb |Om0| |basePhaseOff|` with `Kb ≤ log (N 1)²` in a row
context. -/
theorem pdeR_row12_Ljets_s_ba_2_aux_A12v
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar
    Cr Cd Cn Cε En EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m)
    (hcoreCn : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2)) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ Kb ≤ Real.log (T'.pl.N 1) ^ 2 ∧ ∀ u ∈ Icc 0 ts,
      ‖T'.pl.uL 0 u 0‖ ≤ Kb * |T'.pl.Om0 u| * |T'.basePhaseOff u| ∧
      inner ℝ (T'.pl.xiN 0 u) (T'.pl.uL 0 u 0) = 0 := by
  have hxc := pdeR_row12_Ljets_s_pr_1_aux_coreWin28 K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn
      NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h hcoreCn
  have hlog : 2 ≤ Real.log (T'.pl.N 1) ^ 2 := by
    have h4 : 4 ≤ Real.log (T'.pl.N 1) := h.logN4 1 le_rfl (by omega)
    nlinarith
  exact pdeR_row12_Ljets_s_ba_2_aux_baseSite Cn b T' h.baseRun ts hxc hlog

/-- The norm `hnorm` of the zero polynomial is 0. -/
private theorem pdeR_row12_Ljets_s_pot_12_aux_hnorm_zero (M : ℕ) :
    Layer.hnorm (0 : Analysis.Poly M) = 0 := by
  unfold Layer.hnorm
  have h : (fun x : R2 ↦ |Analysis.Poly.eval (0 : Analysis.Poly M) x|) = fun _ ↦ (0 : ℝ) := by
    funext x; simp [Analysis.Poly.eval]
  rw [h, (Metric.nonempty_closedBall.2 (zero_le_one : (0 : ℝ) ≤ 1)).image_const, csSup_singleton]

/-- Absorbs the phase constants into one power of `L`: for `L ≥ 4`, `0 ≤ L₁ ≤ L` and `c ≥ 1`, the
product `C2 (L^c)^4 (1 + 2 L₁)² ((M + 1) (L^c)^(M+1))²` is at most `L ^ e` with
`e = (2M + 8) c + logb 4 (16 (M + 1)^4 max 1 C2) + M + 2`. -/
private theorem pdeR_row12_Ljets_s_pot_12_aux_absorb (L L₁ c C2 : ℝ) (M : ℕ)
    (hL : 4 ≤ L) (hL₁ : 0 ≤ L₁)
    (hL₁L : L₁ ≤ L)
    (hc : 1 ≤ c) :
    C2 * (L ^ c) ^ 4 * (1 + 2 * L₁) ^ 2 * (((M : ℝ) + 1) * (L ^ c) ^ (M + 1)) ^ 2 ≤
      L ^ ((2 * (M : ℝ) + 8) * c +
        Real.logb 4 (16 * ((M : ℝ) + 1) ^ 4 * max 1 C2) + ((M : ℝ) + 2)) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set G : ℝ := L ^ c
  have hG0 : 0 ≤ G := Real.rpow_nonneg hL0.le c
  have hLG : L ≤ G := by
    have : L ^ (1 : ℝ) ≤ L ^ c := Real.rpow_le_rpow_of_exponent_le hL1 hc
    rwa [Real.rpow_one] at this
  set X : ℝ := 16 * ((M : ℝ) + 1) ^ 4 * max 1 C2 with hXdef
  have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith
  have hX1 : 1 ≤ X := by
    rw [hXdef]
    have h1 : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ 4 := one_le_pow₀ hM1
    have h2 : (1 : ℝ) ≤ max 1 C2 := le_max_left _ _
    nlinarith [mul_le_mul h1 h2 zero_le_one (zero_le_one.trans h1)]
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  have hsplit : L ^ ((2 * (M : ℝ) + 8) * c + Real.logb 4 X + ((M : ℝ) + 2)) =
      G ^ (2 * M + 8) * L ^ Real.logb 4 X * L ^ (M + 2) := by
    rw [Real.rpow_add hL0, Real.rpow_add hL0]
    congr 1
    · congr 1
      rw [show (2 * (M : ℝ) + 8) * c = c * ((2 * M + 8 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_mul hL0.le,
        Real.rpow_natCast]
    · rw [show ((M : ℝ) + 2) = ((M + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hlogb : X ≤ L ^ Real.logb 4 X := by
    have hz : 0 ≤ Real.logb 4 X := Real.logb_nonneg (by norm_num) hX1
    have h4 : (4 : ℝ) ^ Real.logb 4 X = X := Real.rpow_logb (by norm_num) (by norm_num) hX0
    calc X = (4 : ℝ) ^ Real.logb 4 X := h4.symm
      _ ≤ L ^ Real.logb 4 X := Real.rpow_le_rpow (by norm_num) hL hz
  have hkey : C2 * ((M : ℝ) + 1) ^ 2 * (1 + 2 * L₁) ^ 2 ≤ X * G ^ 2 * L ^ (M + 2) := by
    have h1 : (1 + 2 * L₁) ^ 2 ≤ 9 * G ^ 2 := by nlinarith
    have h2 : C2 ≤ max 1 C2 := le_max_right _ _
    have h3 : ((M : ℝ) + 1) ^ 2 ≤ ((M : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
    have h4 : (1 : ℝ) ≤ L ^ (M + 2) := one_le_pow₀ hL1
    calc C2 * ((M : ℝ) + 1) ^ 2 * (1 + 2 * L₁) ^ 2 ≤
          max 1 C2 * ((M : ℝ) + 1) ^ 4 * (9 * G ^ 2) := by
          gcongr
      _ = (9 * ((M : ℝ) + 1) ^ 4 * max 1 C2) * G ^ 2 * 1 := by ring
      _ ≤ X * G ^ 2 * L ^ (M + 2) := by
          have hX9 : 9 * ((M : ℝ) + 1) ^ 4 * max 1 C2 ≤ X := by linarith
          gcongr
  rw [hsplit]
  have hpow : C2 * G ^ 4 * (1 + 2 * L₁) ^ 2 * (((M : ℝ) + 1) * G ^ (M + 1)) ^ 2 =
      G ^ (2 * M + 6) * (C2 * ((M : ℝ) + 1) ^ 2 * (1 + 2 * L₁) ^ 2) := by ring
  rw [hpow]
  calc G ^ (2 * M + 6) * (C2 * ((M : ℝ) + 1) ^ 2 * (1 + 2 * L₁) ^ 2)
      ≤ G ^ (2 * M + 6) * (X * G ^ 2 * L ^ (M + 2)) :=
        mul_le_mul_of_nonneg_left hkey (pow_nonneg hG0 _)
    _ = G ^ (2 * M + 8) * X * L ^ (M + 2) := by ring
    _ ≤ G ^ (2 * M + 8) * L ^ Real.logb 4 X * L ^ (M + 2) := by
        gcongr

/-- Phase-curvature part of row 12: for layer `m + 1` at each time of its life there is a kinematic
recipe whose quadratic phase part has `hnorm` at most `C₂ γ⁴ (1 + Te)² P²`, and that bound is at
most `gaugeL (rowShareExp Cr) (m + 1)`. -/
theorem pdeR_row12_Ljets_s_pot_12_aux_A8
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar
    Cr Cd Cn Cε En EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m)
    (hγ : ∀ j, 1 ≤ j → j ≤ k + 1 → 10 / T'.pl.psi0 j ≤ T'.gaugeL Cr j)
    (hrows : BackgroundGaugeRowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr Nrow)
    (hA1 : T'.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cr Cn Nrow b k (m + 1) ts)
    (hreg : T'.RunRegular k t₁) (hts2 : ts ≤ 2 * Real.log (T'.pl.N 1)) :
    1 ≤ m + 1 → ∀ u ∈ Icc (T'.pl.tIn (m + 1)) ts,
      ∃ R : Layer.NodeRecipeKin κc (T'.pl.P (m + 1)).M (T'.nbg (m + 1) u),
      T'.IsKinOnRing (m + 1) u R ∧ ∃ γ P Te C₂ : ℝ,
        (∀ t ∈ Icc (T'.pl.tIn (m + 1)) u, Layer.hnorm ((R.Xt t).homog 2) ≤
          C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2) ∧
        C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2 ≤ T'.gaugeL (rowShareExp Cr) (m + 1) := by
  classical
  intro _ u hu
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, hkin, -⟩ := h.run
  have hmk : m ≤ k := h.hm
  have hm1k : m + 1 ≤ k + 1 := by omega
  obtain ⟨htkk, ht0, htks, hts1, htIn⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_times K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  obtain ⟨-, -, hlog4, hlogmono, hNpos⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  have hR1 : T'.RealisedAtRing K χ₀ (m + 1) t₁ := hreal (m + 1) (by omega) hm1k
  have hτ : T'.pl.tIn (m + 1) ≤ t₁ := hu.1.trans (hu.2.trans hts1)
  set N : ℝ := T'.pl.N (m + 1)
  set β : ℝ := (T'.pl.P (m + 1)).β
  set L : ℝ := Real.log N
  set G : ℝ := L ^ Cr β
  have hβ : 0 < β := (T'.pl.P (m + 1)).β_pos
  have hβle : β ≤ 1 / 80 := (T'.pl.P (m + 1)).β_le
  have hL4 : 4 ≤ L := hlog4 (m + 1) (by omega) hm1k
  have hL0 : 0 ≤ L := by linarith
  have hc1 : 1 ≤ Cr β := by
    have h1 := h.hyps.cg β hβ hβle
    have h2 : (0 : ℝ) < 8 / β := by positivity
    linarith
  have hG : T'.gaugeL Cr (m + 1) = G := by rfl
  have hG1 : 1 ≤ G := Real.one_le_rpow (by linarith) (by linarith)
  have hGrow : T'.gaugeL (rowShareExp Cr) (m + 1) = L ^ rowShareExp Cr β := by rfl
  have hGrow0 : 0 ≤ T'.gaugeL (rowShareExp Cr) (m + 1) := by
    rw [hGrow]; exact Real.rpow_nonneg hL0 _
  rcases eq_or_lt_of_le hu.1 with heq | hlt
  · subst heq
    obtain ⟨R, hR, -⟩ := realisedAtRing_at_tIn K hK χ₀ T' (m + 1) t₁ hτ hR1
    refine ⟨R, hR, 1, 1, 0, 0, fun t ht ↦ ?_, by norm_num; exact hGrow0⟩
    have ht' : t = T'.pl.tIn (m + 1) := le_antisymm ht.2 ht.1
    have hdat : R.Xt (T'.pl.tIn (m + 1)) =
        Layer.phaseDatum (T'.nbg (m + 1) (T'.pl.tIn (m + 1))).toBackground (T'.pl.P (m + 1)).M :=
      R.phase.datum
    have h0 : (R.Xt (T'.pl.tIn (m + 1))).homog 2 = 0 := by
      rw [hdat]; exact Layer.phaseDatum_homog_even_eq_zero _ _ 2 (by norm_num)
    rw [ht', h0, pdeR_row12_Ljets_s_pot_12_aux_hnorm_zero]; norm_num
  · have hregN : ∀ u' ∈ Icc (T'.pl.tIn (m + 1)) t₁,
        DifferentiableWithinAt ℝ (T'.node (m + 1)) (Icc (T'.pl.tIn (m + 1)) t₁) u' :=
      fun u' hu' ↦ ((hkin.nodes_C1 (m + 1) hm1k).differentiableOn one_ne_zero) u' hu'
    have hregS : ∀ u' ∈ Icc (T'.pl.tIn (m + 1)) ts,
        DifferentiableWithinAt ℝ (T'.node (m + 1)) (Icc (T'.pl.tIn (m + 1)) ts) u' :=
      fun u' hu' ↦ (hregN u' ⟨hu'.1, hu'.2.trans hts1⟩).mono (Icc_subset_Icc_right hts1)
    obtain ⟨R, hR, -⟩ := realisedAtRing_restrict K χ₀ T' (m + 1) t₁ u
        ⟨hu.1, hu.2.trans hts1⟩ hlt hregN hR1
    have hwf1 :=
      (nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ h.run hreg
          (m + 1) (by omega) hm1k
      (hlt.trans_le (hu.2.trans hts1))).1
    have hwf : (T'.nbg (m + 1) u).WellFormed :=
      pdeR_row4_interval_form_s_asm_2_aux_wf_restrict T' (m + 1) t₁ u
        (hu.2.trans hts1) hlt hregN hwf1
    have hH2 : T'.pl.H2m (m + 1) u := by
      by_cases hut : T.pl.t k ≤ u
      · have hc := h.carried u ⟨hut, hu.2⟩
        rcases Nat.lt_or_ge (m + 1) (k + 1) with hlt' | hge
        · exact hc.1.2.2.2.1 (m + 1) (by omega) (by omega)
        · have hmk' : m = k := by omega
          subst hmk'
          exact hc.2.2.2.2.2.2.2.2.1 (by rw [← htIn]; exact hlt)
      · have hut : u < T.pl.t k := lt_of_not_ge hut
        have hle : m + 1 ≤ k := by grind
        have hc := h.carried (T.pl.t k) ⟨le_rfl, by rw [← htkk]; exact htks⟩
        have hH := hc.1.2.2.2.1 (m + 1) (by omega) hle
        exact ⟨fun s hs v hv ↦ hH.1 s ⟨hs.1, hs.2.trans hut.le⟩ v ⟨hv.1, hv.2.trans hut.le⟩,
          fun v hv ↦ hH.2 v ⟨hv.1, hv.2.trans hut.le⟩⟩
    set γ : ℝ := max 1 (10 / T'.pl.psi0 (m + 1))
    have hγ1 : 1 ≤ γ := le_max_left _ _
    have hγG : γ ≤ G := max_le hG1 (by rw [← hG]; exact hγ (m + 1) (by omega) hm1k)
    have hγ0 : 0 ≤ γ := zero_le_one.trans hγ1
    have hdef : ∀ s' ∈ Icc (T'.nbg (m + 1) u).tIn (T'.nbg (m + 1) u).τ,
        ∀ t ∈ Icc (T'.nbg (m + 1) u).tIn (T'.nbg (m + 1) u).τ,
        ‖R.Phi t s'‖ ≤ γ := by
      intro s' hs' t ht
      rw [hR.Phi_eq s' hs' t ht]
      exact (hH2.1 s' hs' t ht).trans (le_max_right _ _)
    have hrw := (hrows T' Cn k (m + 1) ts hA1).1
    obtain ⟨-, -, -, hagu⟩ := realisedAtRing_restrict_aux_bg T' (m + 1) ts u hu.2 hlt hregS
    have hMle : (T'.pl.P (m + 1)).M ≤ (T'.pl.P (m + 1)).m0 + 2 + ((T'.pl.P (m + 1)).M + 1) *
        (2 * (T'.pl.P (m + 1)).M + 2) := by
      nlinarith
    have hU : ∀ t ∈ Icc (T'.nbg (m + 1) u).tIn (T'.nbg (m + 1) u).τ,
        ∀ n ≤ (T'.pl.P (m + 1)).M, ∀ i : Fin 2,
        Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg (m + 1) u).xc t)) n
          (fun x ↦ (T'.nbg (m + 1) u).U t x i) ≤ ENNReal.ofReal (G ^ (n + 1)) := by
      intro t ht n hn i
      have ht' : t ∈ Icc (T'.pl.tIn (m + 1)) ts := ⟨ht.1, le_trans ht.2 hu.2⟩
      have h1 := (hrw t ht' n (hn.trans hMle)).1 i
      have hxc : (T'.nbg (m + 1) ts).xc t = (T'.nbg (m + 1) u).xc t := (hagu t ⟨ht.1, ht.2⟩).2.2.2.1
      have hUeq : (T'.nbg (m + 1) ts).U t = (T'.nbg (m + 1) u).U t := (hagu t ⟨ht.1, ht.2⟩).2.1
      rw [hxc, hUeq] at h1
      exact h1
    have hS0 : ∀ t ∈ Icc (T'.nbg (m + 1) u).tIn (T'.nbg (m + 1) u).τ,
        (0 : R2) ∈ Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg (m + 1) u).xc t) := by
      intro t ht
      refine ⟨Metric.mem_ball_self (by norm_num), ?_⟩
      have ht' : t ∈ Icc (T'.pl.tIn (m + 1)) u := ht
      have hcl : max (min t u) (T'.pl.tIn (m + 1)) = t := by
        rw [min_eq_left ht'.2, max_eq_left ht'.1]
      have hxc : (T'.nbg (m + 1) u).xc t = T'.node (m + 1) t := by
        simp only [TowerData.nbg, hcl, sub_self, zero_smul, add_zero]
      have hn : ‖T'.node (m + 1) t‖ ≤ g.R₀ / 2 :=
        hreg.nodesOK (m + 1) hm1k t ⟨ht'.1, ht'.2.trans (hu.2.trans hts1)⟩
      change 0 < g.radN ((T'.nbg (m + 1) u).xc t) 0
      unfold RingGeom.radN; rw [add_zero, hxc]
      exact (nbg_regular_along_run_s_cyl_7_aux_rad_pos g _ hn).1
    have hL1le : Real.log (T'.pl.N 1) ≤ L := hlogmono 1 (m + 1) le_rfl (by omega) hm1k
    have hL10 : 0 ≤ Real.log (T'.pl.N 1) := by have := hlog4 1 le_rfl (by omega); linarith
    have htIn0 : 0 ≤ T'.pl.tIn (m + 1) := hreg.tIn_nonneg (m + 1) hm1k
    have hera : (T'.nbg (m + 1) u).τ - (T'.nbg (m + 1) u).tIn ≤ 2 * Real.log (T'.pl.N 1) := by
      change u - T'.pl.tIn (m + 1) ≤ 2 * Real.log (T'.pl.N 1)
      linarith [hu.2]
    have hL43 := pdeR_row4_interval_form_s_asm_4_aux_L43_of_rows R γ G (2 * Real.log (T'.pl.N 1))
        hwf hdef hγ1 hG1
      (fun t ↦ Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg (m + 1) u).xc t)) hS0 hU hera
    obtain ⟨hC0, hC⟩ := Classical.choose_spec (Layer.exists_hnorm_Xt_homog_le (T'.pl.P (m + 1)).M)
    set C : ℕ → ℝ := Classical.choose (Layer.exists_hnorm_Xt_homog_le (T'.pl.P (m + 1)).M)
    have hM2 : 2 ≤ (T'.pl.P (m + 1)).M := by
      have h1 : (6400 : ℝ) ≤ 1 / β ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_pos hβ hβ]
      have h2 : (1 / β ^ 2 : ℝ) ≤ ⌈1 / β ^ 2⌉₊ := Nat.le_ceil _
      have h3 : (6400 : ℝ) ≤ ((T'.pl.P (m + 1)).M : ℝ) := h1.trans h2
      exact_mod_cast (show (2 : ℝ) ≤ (T'.pl.P (m + 1)).M by linarith)
    set Pp : ℝ := (((T'.pl.P (m + 1)).M : ℝ) + 1) * G ^ ((T'.pl.P (m + 1)).M + 1)
    set Te : ℝ := 2 * Real.log (T'.pl.N 1)
    have hX2 : ∀ t ∈ Icc (T'.pl.tIn (m + 1)) u, Layer.hnorm ((R.Xt t).homog 2) ≤
        C 2 * γ ^ 4 * (1 + Te) ^ 2 * Pp ^ 2 := by
      intro t ht
      have h := hC κc g (T'.nbg (m + 1) u) R γ Pp Te hL43 t ht 2 hM2
      rwa [show (2 : ℕ) ^ 2 = 4 from rfl] at h
    refine ⟨R, hR, γ, Pp, Te, C 2, hX2, ?_⟩
    have habs := pdeR_row12_Ljets_s_pot_12_aux_absorb L (Real.log (T'.pl.N 1)) (Cr β) (C 2)
        (T'.pl.P (m + 1)).M hL4 hL10 hL1le hc1
    have hγ4 : γ ^ 4 ≤ G ^ 4 := pow_le_pow_left₀ hγ0 hγG 4
    have hrest : 0 ≤ (1 + Te) ^ 2 * Pp ^ 2 := by positivity
    calc C 2 * γ ^ 4 * (1 + Te) ^ 2 * Pp ^ 2 = C 2 * γ ^ 4 * ((1 + Te) ^ 2 * Pp ^ 2) := by ring
      _ ≤ C 2 * G ^ 4 * ((1 + Te) ^ 2 * Pp ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ4 (hC0 2)) hrest
      _ = C 2 * (L ^ Cr β) ^ 4 * (1 + 2 * Real.log (T'.pl.N 1)) ^ 2 *
            ((((T'.pl.P (m + 1)).M : ℝ) + 1) * (L ^ Cr β) ^ ((T'.pl.P (m + 1)).M + 1)) ^ 2 := by
          linarith
      _ ≤ L ^ ((2 * ((T'.pl.P (m + 1)).M : ℝ) + 8) * Cr β +
          Real.logb 4 (16 * (((T'.pl.P (m + 1)).M : ℝ) + 1) ^ 4 * max 1 (C 2)) +
            (((T'.pl.P (m + 1)).M : ℝ) + 2)) := habs
      _ = T'.gaugeL (rowShareExp Cr) (m + 1) := by rfl

end Rows
end Tower
end EulerBlowup.Ring
