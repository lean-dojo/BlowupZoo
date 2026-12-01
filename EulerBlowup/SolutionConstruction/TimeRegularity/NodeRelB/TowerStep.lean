/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import EulerBlowup.TowerData.CentreWeight
import PDE.FDeriv.PartialDeriv.Energy

public import EulerBlowup.SolutionConstruction.TimeRegularity.NodeRelA
import CAS.CEGA

/-!
# The tower step for the relative node position

Helpers for `nodeRel_deriv_bound`. On each stage the centre moves with the weighted sum of the
layer velocities, so the derivative of order `j + 2` of the centre is bounded by a bound on the
base layer and a uniform bound on the others (`node_deriv_bound_s_pot_6_aux_main2`,
`node_deriv_bound_s_pot_6_aux_R1`). The node velocity minus the centre velocity splits into the
steering velocity and older layer differences, whose time rows come from the shift and transport
rows along a small path. One step of the node induction bounds the derivative of order `i + 1` of
`nodeRel m` by the steering transport and the older layer terms.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
open PDE

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- Iterated derivatives within `[a, ∞)` commute with finite sums at points `s > a`. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_iter_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (S : Finset ι)
    (U : ι → ℝ → E) {a a' b : ℝ} {s : ℝ} (hs : s ∈ Ioo a' b)
    (hU : ∀ m ∈ S, ContDiffOn ℝ ∞ (U m) (Ioo a' b)) (n : ℕ) (ha : a < s) :
    iteratedDerivWithin n (fun r ↦ ∑ m ∈ S, U m r) (Ici a) s = ∑ m ∈ S,
      iteratedDerivWithin n (U m) (Ici a) s := by
  classical
  have hsI : s ∈ Ici a := ha.le
  have hUI : UniqueDiffOn ℝ (Ici a) := uniqueDiffOn_Ici a
  have hcd : ∀ m ∈ S, ContDiffWithinAt ℝ n (U m) (Ici a) s := fun m hm ↦
    (((hU m hm).of_le (by exact_mod_cast le_top)).contDiffAt
      (Ioo_mem_nhds hs.1 hs.2)).contDiffWithinAt
  induction S using Finset.induction_on with
  | empty => simp
  | insert a'' S' ha' ih =>
    have hU' : ∀ m ∈ S', ContDiffOn ℝ ∞ (U m) (Ioo a' b) :=
      fun m hm ↦ hU m (Finset.mem_insert_of_mem hm)
    have hcd' : ∀ m ∈ S', ContDiffWithinAt ℝ n (U m) (Ici a) s :=
      fun m hm ↦ hcd m (Finset.mem_insert_of_mem hm)
    simp only [Finset.sum_insert ha']
    have hsum : ContDiffWithinAt ℝ n (fun r ↦ ∑ m ∈ S', U m r) (Ici a) s :=
      ContDiffWithinAt.sum fun m hm ↦ hcd' m hm
    rw [show (fun r ↦ U a'' r + ∑ m ∈ S', U m r) = (U a'') + (fun r ↦ ∑ m ∈ S', U m r) from rfl,
      iteratedDerivWithin_add hsI hUI (hcd a'' (Finset.mem_insert_self _ _)) hsum, ih hU' hcd']

/-- If `x' = ∑ U_m` on `(a, b)`, then `x^(n+1) = ∑ U_m^(n)` there. -/
private theorem node_deriv_bound_s_pot_6_aux_openSum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {ι : Type*} (S : Finset ι)
    (x : ℝ → E) (U : ι → ℝ → E) {a b : ℝ} (ha : 0 ≤ a)
    (hU : ∀ m ∈ S, ContDiffOn ℝ ∞ (U m) (Ioo a b))
    (hder : ∀ s ∈ Ioo a b, derivWithin x (Ici 0) s = ∑ m ∈ S, U m s) (n : ℕ) :
    ∀ s ∈ Ioo a b, iteratedDerivWithin (n + 1) x (Ici 0) s = ∑ m ∈ S,
      iteratedDerivWithin n (U m) (Ici 0) s := by
  intro s hs
  have h0 : 0 < s := lt_of_le_of_lt ha hs.1
  rw [iteratedDerivWithin_succ']
  have hev : derivWithin x (Ici 0) =ᶠ[𝓝[Ici 0] s] fun r ↦ ∑ m ∈ S, U m r :=
    Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs.1 hs.2)) fun r hr ↦
      hder r hr
  rw [hev.iteratedDerivWithin_eq (hder s hs)]
  exact nodeRel_deriv_bound_s_pot_6_aux_iter_sum S U hs hU n h0

/-- On stage `i` the centre `xc` moves with the weighted sum of the layer velocities at the
centre. -/
private theorem node_deriv_bound_s_pot_6_aux_stage_deriv' {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : Tower.TowerData g κc Pr) (k i : ℕ)
    (hik : i ≤ k) (hNK : T.NodeKinematics k (T.pl.t (k + 1))) (hsm : StrictMono T.pl.t)
    (ht0 : T.pl.t 0 = 0) :
    ∀ s ∈ Ioo (T.pl.t i) (T.pl.t (i + 1)), derivWithin T.xc (Ici 0) s = ∑ m ∈ Finset.range (i + 2),
      T.cwt m s • T.pl.uL m s 0 := by
  intro s hs
  have hmono : Monotone T.pl.t := hsm.monotone
  have hti0 : 0 ≤ T.pl.t i := by rw [← ht0]; exact hmono (Nat.zero_le _)
  have hs0 : 0 < s := lt_of_le_of_lt hti0 hs.1
  have hsτ : s < T.pl.t (k + 1) := lt_of_lt_of_le hs.2 (hmono (by omega))
  have hc := hNK.centre s ⟨hs0.le, hsτ.le⟩
  have hd : HasDerivAt T.xc (∑ m ∈ Finset.range (k + 2),
      if T.pl.tIn m ≤ s then T.cwt m s • T.pl.uL m s 0 else 0) s :=
    hc.hasDerivAt (Icc_mem_nhds hs0 hsτ)
  rw [(hd.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 s hs0.le)]
  have hsplit := Finset.sum_range_add_sum_Ico (fun m ↦
      if T.pl.tIn m ≤ s then T.cwt m s • T.pl.uL m s 0 else 0) (show i + 2 ≤ k + 2 by omega)
  rw [← hsplit]
  have hoff : ∑ m ∈ Finset.Ico (i + 2) (k + 2),
      (if T.pl.tIn m ≤ s then T.cwt m s • T.pl.uL m s 0 else 0) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm2 : i + 2 ≤ m := (Finset.mem_Ico.1 hm).1
    have hge : T.pl.t (i + 1) ≤ T.pl.tIn m := by
      change T.pl.t (i + 1) ≤ T.pl.t (m - 1); exact hmono (by omega)
    rw [ite_eq_right (by linarith [hs.2])]
  rw [hoff, add_zero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : T.pl.tIn m ≤ T.pl.t i := by
    change T.pl.t (m - 1) ≤ T.pl.t i; exact hmono (by have := Finset.mem_range.1 hm; omega)
  rw [ite_eq_left (by linarith [hs.1])]

/-- The derivatives of order `n + 1` of the centre on stage `i` are sums of the `n`-th derivatives
of the weighted layer velocities. -/
private theorem node_deriv_bound_s_pot_6_aux_stage_iter' {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : Tower.TowerData g κc Pr) (k i : ℕ)
    (hik : i ≤ k) (hNK : T.NodeKinematics k (T.pl.t (k + 1))) (hsm : StrictMono T.pl.t)
    (ht0 : T.pl.t 0 = 0)
    (hUL : ∀ m, m ≤ i + 1 → ContDiffOn ℝ ∞ (fun s ↦ T.cwt m s • T.pl.uL m s 0)
      (Ioo (T.pl.t i) (T.pl.t (i + 1)))) (n : ℕ) :
    ∀ s ∈ Ioo (T.pl.t i) (T.pl.t (i + 1)),
      iteratedDerivWithin (n + 1) T.xc (Ici 0) s = ∑ m ∈ Finset.range (i + 2),
        iteratedDerivWithin n (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) s := by
  have hti0 : 0 ≤ T.pl.t i := by rw [← ht0]; exact hsm.monotone (Nat.zero_le _)
  exact node_deriv_bound_s_pot_6_aux_openSum (Finset.range (i + 2)) T.xc (fun m s ↦
      T.cwt m s • T.pl.uL m s 0) hti0
    (fun m hm ↦ hUL m (by have := Finset.mem_range.1 hm; omega))
    (node_deriv_bound_s_pot_6_aux_stage_deriv' T k i hik hNK hsm ht0) n

/-- The derivative of order `j + 2` of the centre is at most `C0 + B`, from a bound `C0` on the base
layer and a uniform bound `B` on the summed layer rows. -/
theorem node_deriv_bound_s_pot_6_aux_main2 {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : Tower.TowerData g κc Pr)
    (hsm : StrictMono T.pl.t) (ht0 : T.pl.t 0 = 0) (hbdd : BddAbove (Set.range T.pl.t))
    (htT : ∀ k, T.pl.t k < T.pl.Tstar)
    (hNK : ∀ k, 1 ≤ k → T.NodeKinematics k (T.pl.t (k + 1)))
    (hxs : ContDiffOn ℝ ∞ T.xc (Ico 0 T.pl.Tstar))
    (hUL : ∀ m, 1 ≤ m → ∀ k, 1 ≤ k → m ≤ k + 1 →
      ContDiffOn ℝ ∞ (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ioo (T.pl.tIn m) (T.pl.t (k + 1))))
    (hUL0 : ∀ τ, 0 < τ → τ < T.pl.Tstar → ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL 0 s 0) (Ioo 0 τ))
    (j : ℕ) (Row : ℕ → ℝ)
    (hrow : ∀ m, 1 ≤ m → ∀ k, 1 ≤ k → m ≤ k + 1 → ∀ t ∈ Ioo (T.pl.tIn m) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin (j + 1) (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤ Row m)
    (B : ℝ) (hB : ∀ k, ∑ m ∈ Finset.Icc 1 (k + 1), Row m ≤ B)
    (C0 : ℝ) (hbase1 : ∀ t ∈ Ico 0 T.pl.Tstar, 0 < t →
      ‖iteratedDerivWithin (j + 1) (fun s ↦ T.pl.uL 0 s 0) (Ici 0) t‖ ≤ C0) :
    ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin (j + 2) T.xc (Ici 0) t‖ ≤ C0 + B := by
  intro t ht
  have hmono : Monotone T.pl.t := hsm.monotone
  obtain ⟨i, k, hk1, hik, hti⟩ := node_deriv_bound_s_pot_6_aux_locate T ht0 hbdd t ht
  have hti0 : 0 ≤ T.pl.t i := by rw [← ht0]; exact hmono (Nat.zero_le _)
  have hcw0 : (fun s ↦ T.cwt 0 s • T.pl.uL 0 s 0) = fun s ↦ T.pl.uL 0 s 0 := by
    funext s; rw [Tower.TowerData.cwt_zero_eq, one_smul]
  have hULi : ∀ m, m ≤ i + 1 →
      ContDiffOn ℝ ∞ (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ioo (T.pl.t i) (T.pl.t (i + 1))) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | hm1
    · subst h0
      rw [hcw0]
      exact (hUL0 (T.pl.t (i + 1)) (lt_of_le_of_lt hti0 (hsm (Nat.lt_succ_self i))) (htT _)).mono
        (Ioo_subset_Ioo hti0 le_rfl)
    · refine (hUL m hm1 k hk1 (by omega)).mono (Ioo_subset_Ioo ?_ (hmono (by omega)))
      change T.pl.t (m - 1) ≤ T.pl.t i; exact hmono (by omega)
  have hopen : ∀ s ∈ Ioo (T.pl.t i) (T.pl.t (i + 1)),
      ‖iteratedDerivWithin (j + 2) T.xc (Ici 0) s‖ ≤ C0 + B := by
    intro s hs
    have hs0 : 0 < s := lt_of_le_of_lt hti0 hs.1
    have hsT : s ∈ Ico 0 T.pl.Tstar := ⟨hs0.le, lt_trans hs.2 (htT _)⟩
    rw [node_deriv_bound_s_pot_6_aux_stage_iter' T k i hik (hNK k hk1) hsm ht0 hULi (j + 1) s hs,
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < i + 2)]
    rw [hcw0]
    refine (norm_add_le _ _).trans (add_le_add (hbase1 s hsT hs0) ?_)
    refine (norm_sum_le _ _).trans ?_
    have hIcc : Finset.Ico 1 (i + 2) = Finset.Icc 1 (i + 1) := by rfl
    rw [hIcc]
    refine le_trans (Finset.sum_le_sum fun m hm ↦ ?_) (hB i)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    have htin : T.pl.tIn m < s := by
      have : T.pl.tIn m ≤ T.pl.t i := by
        change T.pl.t (m - 1) ≤ T.pl.t i; exact hmono (by have := (Finset.mem_Icc.1 hm).2; omega)
      linarith [hs.1]
    exact hrow m hm1 k hk1 (by have := (Finset.mem_Icc.1 hm).2; omega) s ⟨htin,
        lt_of_lt_of_le hs.2 (hmono (by omega))⟩
  have hcont := nodeRel_deriv_bound_s_pot_6_aux_iter_cont T.xc hxs (j + 2)
  exact nodeRel_deriv_bound_s_pot_6_aux_left_end (fun s ↦
      iteratedDerivWithin (j + 2) T.xc (Ici 0) s) hcont ht hti.2
    (htT _).le (fun s hs ↦ hopen s ⟨lt_of_le_of_lt hti.1 hs.1, hs.2⟩)

/-- The velocity of layer `m ≥ 1` at the centre is smooth after its birth. -/
theorem node_deriv_bound_s_pot_6_aux_hUL_layer {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {b : Tower.RingBaseParams g}
    (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) :
    ∀ m, 1 ≤ m → ∀ k, 1 ≤ k → m ≤ k + 1 →
    ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL m s 0) (Ioo (T.pl.tIn m) (T.pl.t (k + 1))) := by
  intro m hm k hk hmk
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  obtain ⟨-, -, hU⟩ := fanBridge_layer_cut NStar Cr Cg thr4 Kc hKc hNring hΘ.cg K hK χ₀ hχ η hΘ.cutR
    T hT hΘ m hm (k + 1) (by omega) hmk
  rw [contDiffOn_euclidean]
  intro c
  have h := (hU c).comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun s (hs : s ∈ Iic (T.pl.t (k + 1))) ↦
      Set.mk_mem_prod hs (Layer.NodeBackground.WellFormed.zero_mem_slab34 _))
  refine (h.mono (fun s hs ↦ ((And.right hs).le : s ≤ T.pl.t (k + 1)))).congr fun s hs ↦ ?_
  simp [ite_eq_left hs.1.le]

/-- The base velocity at the centre is smooth on every `[0, τ]` with `τ < Tstar`. -/
theorem node_deriv_bound_s_pot_6_aux_hUL_base {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {b : Tower.RingBaseParams g}
    (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    ∀ τ, 0 < τ → τ < T.pl.Tstar → ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL 0 s 0) (Icc 0 τ) := by
  intro τ hτ0 hτ
  obtain ⟨-, -, hU⟩ := fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT τ hτ0 hτ
  rw [contDiffOn_euclidean]
  intro c
  have h := (hU c).comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun s (hs : s ∈ Icc 0 τ) ↦
      Set.mk_mem_prod hs (Layer.NodeBackground.WellFormed.zero_mem_slab34 _))
  exact h.congr fun s _ ↦ by simp

/-- Iterated derivatives commute with taking a coordinate. -/
private theorem node_deriv_bound_s_pot_6_aux_iter_comp (F : ℝ → R2) {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffOn ℝ s) (ht : t ∈ s) (n : ℕ)
    (hF : ContDiffWithinAt ℝ n F s t) (i : Fin 2) :
    (iteratedDerivWithin n F s t) i = iteratedDerivWithin n (fun τ ↦ F τ i) s t := by
  have e : (fun τ ↦ F τ i) = (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) ∘ F := by funext τ; simp
  rw [e, iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    ContinuousLinearMap.iteratedFDerivWithin_comp_left _ hF hs ht le_rfl]
  simp

/-- A `C^0` bound on a set bounds the function at its points. -/
private theorem node_deriv_bound_s_pot_6_aux_abs_le_cnormOn {S : Set R2} {f : R2 → ℝ}
    {x : R2} (hx : x ∈ S)
    {C : ℝ} (hC : 0 ≤ C)
    (h : Analysis.cnormOn S 0 f ≤ ENNReal.ofReal C) : |f x| ≤ C := by
  have h1 : ((‖iteratedPartialDeriv [] f x‖₊ : ℝ≥0∞)) ≤ Analysis.cnormOn S 0 f := by
    unfold Analysis.cnormOn
    exact le_iSup_of_le [] (le_iSup_of_le (by simp) (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))
  have h2 := h1.trans h
  have : ‖iteratedPartialDeriv [] f x‖ ≤ C := by
    have := (ENNReal.le_ofReal_iff_toReal_le (by simp) hC).1 h2
    simpa using this
  simpa [iteratedPartialDeriv_word, Real.norm_eq_abs] using this

/-- The time derivatives of order `j + 1` of the base velocity at the centre are bounded. -/
theorem node_deriv_bound_s_pot_6_aux_R1 {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : Tower.TowerData g κc Pr) (j : ℕ)
    (hbase : ∀ j' ≤ j + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal C)
    (htIn0 : T.pl.tIn 0 = 0) (h0 : ∀ t ∈ Ico 0 T.pl.Tstar, (0 : R2) ∈ Layer.halfPlaneN g (T.xc t))
    (hUL0 : ∀ τ, 0 < τ → τ < T.pl.Tstar → ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL 0 s 0) (Icc 0 τ)) :
    ∃ C0 : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, 0 < t →
    ‖iteratedDerivWithin (j + 1) (fun s ↦ T.pl.uL 0 s 0) (Ici 0) t‖ ≤ C0 := by
  obtain ⟨C, hC0, hC⟩ := hbase (j + 1) le_rfl 0
  refine ⟨C + C, fun t ht htpos ↦ ?_⟩
  obtain ⟨τ, htτ, hτT⟩ := exists_between ht.2
  have hsm : ContDiffWithinAt ℝ ((j + 1 : ℕ) : ℕ∞) (fun s ↦ T.pl.uL 0 s 0) (Ici 0) t := by
    have h0 : ContDiffOn ℝ ((j + 1 : ℕ) : ℕ∞) (fun s ↦ T.pl.uL 0 s 0) (Icc 0 τ) :=
      (hUL0 τ (htpos.trans htτ) hτT).of_le (by exact_mod_cast le_top)
    have h1 : ContDiffWithinAt ℝ ((j + 1 : ℕ) : ℕ∞) (fun s ↦ T.pl.uL 0 s 0) (Icc 0 τ) t :=
      h0 t ⟨ht.1, htτ.le⟩
    refine h1.mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds htτ)) (fun y hy ↦
        ⟨hy.1, le_of_lt hy.2⟩)
  have hcomp : ∀ i : Fin 2, (iteratedDerivWithin (j + 1) (fun s ↦ T.pl.uL 0 s 0) (Ici 0) t) i =
      SolutionConstruction.Designed.dtj (j + 1) (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t 0 := by
    intro i
    rw [node_deriv_bound_s_pot_6_aux_iter_comp _ (uniqueDiffOn_Ici 0) ht.1 _
        (by exact_mod_cast hsm) i]
    unfold SolutionConstruction.Designed.dtj
    refine (Filter.EventuallyEq.iteratedDerivWithin_eq ?_ ?_).symm
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 ≤ y)
      change (if T.pl.tIn 0 ≤ y then T.pl.uL 0 y 0 i else 0) = T.pl.uL 0 y 0 i
      rw [htIn0, ite_eq_left hy]
    · change (if T.pl.tIn 0 ≤ t then T.pl.uL 0 t 0 i else 0) = T.pl.uL 0 t 0 i
      rw [htIn0, ite_eq_left ht.1]
  have hpt : ∀ i : Fin 2, |SolutionConstruction.Designed.dtj (j + 1) (fun τ y ↦
      if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t 0| ≤ C := fun i ↦
    node_deriv_bound_s_pot_6_aux_abs_le_cnormOn (S := Layer.halfPlaneN g (T.xc t) ∩
      Ring3D.halfPlane (3 * g.r₀ / 4))
      (Set.mem_inter (h0 t ht) (Layer.NodeBackground.WellFormed.zero_mem_slab34 _)) hC0
        ((hC t ht).2.2 i)
  calc ‖iteratedDerivWithin (j + 1) (fun s ↦ T.pl.uL 0 s 0) (Ici 0) t‖
      ≤ |(iteratedDerivWithin (j + 1) (fun s ↦ T.pl.uL 0 s 0) (Ici 0) t) 0| +
        |(iteratedDerivWithin (j + 1) (fun s ↦ T.pl.uL 0 s 0) (Ici 0) t) 1| :=
        norm_le_abs_add_abs _
    _ ≤ C + C := by rw [hcomp 0, hcomp 1]; exact add_le_add (hpt 0) (hpt 1)

/-- A `C^1` bound on a set bounds the first partial derivatives at its points. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_pd_le {V : Set R2} {F : R2 → ℝ}
    {x : R2} (hx : x ∈ V)
    (i : Fin 2) {A : ℝ} (hA : 0 ≤ A)
    (h : Analysis.cnormOn V 1 F ≤ ENNReal.ofReal A) : |iteratedPartialDeriv [i] F x| ≤ A := by
  have h1 : ((‖iteratedPartialDeriv [i] F x‖₊ : ℝ≥0) : ℝ≥0∞) ≤ Analysis.cnormOn V 1 F := by
    unfold Analysis.cnormOn
    exact le_iSup_of_le [i] (le_iSup_of_le (by simp) (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))
  have := (ENNReal.le_ofReal_iff_toReal_le (by simp) hA).1 (h1.trans h)
  simpa [Real.norm_eq_abs] using this

/-- Mean value bound `|F y - F 0| ≤ 2 A |y|` on a ball from a `C^1` bound `A`. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_meanValue {V : Set R2} (hV : IsOpen V) {ρ : ℝ}
    (hρV : Metric.ball (0 : R2) ρ ⊆ V)
    {F : R2 → ℝ} (hF : ContDiffOn ℝ 1 F V) {A : ℝ} (hA : 0 ≤ A)
    (h : Analysis.cnormOn V 1 F ≤ ENNReal.ofReal A)
    {y : R2} (hy : y ∈ Metric.ball (0 : R2) ρ) : |F y - F 0| ≤ 2 * A * ‖y‖ := by
  have hρ : 0 < ρ := by have := mem_ball_zero_iff.1 hy; linarith [norm_nonneg y]
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) ρ := Metric.mem_ball_self hρ
  have hdiff : ∀ x ∈ Metric.ball (0 : R2) ρ, DifferentiableAt ℝ F x := fun x hx ↦
    (hF.differentiableOn (by norm_num) x (hρV hx)).differentiableAt (hV.mem_nhds (hρV hx))
  have hgrad : ∀ x ∈ Metric.ball (0 : R2) ρ, ‖fderiv ℝ F x‖ ≤ 2 * A := by
    intro x hx
    have hpd : ∀ i : Fin 2, |fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ))| ≤ A := by
      intro i
      have := nodeRel_deriv_bound_s_pot_6_aux_pd_le (hρV hx) i hA h
      simpa [iteratedPartialDeriv_word, PDE.partialDeriv] using this
    have hn : ‖fderiv ℝ F x‖ ≤ |fderiv ℝ F x (EuclideanSpace.single 0 (1 : ℝ))| +
        |fderiv ℝ F x (EuclideanSpace.single 1 (1 : ℝ))| :=
      (fderiv ℝ F x).norm_le_sum_norm_apply_single.trans_eq (Fin.sum_univ_two _)
    linarith [hpd 0, hpd 1]
  have hmv := (convex_ball (0 : R2) ρ).norm_image_sub_le_of_norm_fderiv_le hdiff hgrad h0 hy
  rw [sub_zero] at hmv
  simpa [Real.norm_eq_abs] using hmv

/-- The velocity `Vlt m` at the node is the steering velocity plus the older layer velocities. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_Vlt_split (T : Tower.TowerData g κc Pr)
    (m : ℕ) (s : ℝ) :
    T.Vlt m s (T.nodeRel m s) = T.vSt s (T.node m s) + ∑ l ∈ Finset.range m,
      T.pl.uL l s (T.nodeRel m s) := by
  simp only [Tower.TowerData.Vlt, Tower.TowerData.vStS, Tower.TowerData.nodeRel, add_sub_cancel]

/-- Iterated derivatives within `[a, ∞)` commute with differences at points `s > a`. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_iter_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (U V : ℝ → E) {a a' b : ℝ} {s : ℝ} (hs : s ∈ Ioo a' b) (hU : ContDiffOn ℝ ∞ U (Ioo a' b))
    (hV : ContDiffOn ℝ ∞ V (Ioo a' b))
    (n : ℕ) (ha : a < s) :
    iteratedDerivWithin n (fun r ↦ U r - V r) (Ici a) s = iteratedDerivWithin n U (Ici a) s -
      iteratedDerivWithin n V (Ici a) s := by
  have hcd : ∀ W : ℝ → E, ContDiffOn ℝ ∞ W (Ioo a' b) →
      ContDiffWithinAt ℝ n W (Ici a) s := fun W hW ↦
    ((hW.of_le (by exact_mod_cast le_top)).contDiffAt (Ioo_mem_nhds hs.1 hs.2)).contDiffWithinAt
  exact iteratedDerivWithin_sub ha.le (uniqueDiffOn_Ici a) (hcd U hU) (hcd V hV)

/-- If `x' = F` on `(a', b)`, then `x^(n+1) = F^(n)` there. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_iter_of_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (x F : ℝ → E) {a a' b : ℝ}
    (hder : ∀ s ∈ Ioo a' b, derivWithin x (Ici a) s = F s) (n : ℕ) :
    ∀ s ∈ Ioo a' b, iteratedDerivWithin (n + 1) x (Ici a) s =
      iteratedDerivWithin n F (Ici a) s := by
  intro s hs
  rw [iteratedDerivWithin_succ']
  have hev : derivWithin x (Ici a) =ᶠ[𝓝[Ici a] s] F :=
    Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs.1 hs.2)) fun r hr ↦
      hder r hr
  rw [hev.iteratedDerivWithin_eq (hder s hs)]

/-- Iterated derivatives within `[a', b']` and within `[a, ∞)` agree on `(a', b')` for `a ≤ a'`. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_iter_setIcc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : ℝ → E)
    {a a' b' s : ℝ} (ha : a ≤ a') (hs : s ∈ Ioo a' b') (n : ℕ) :
    iteratedDerivWithin n x (Icc a' b') s = iteratedDerivWithin n x (Ici a) s := by
  have hset : (Icc a' b' : Set ℝ) =ᶠ[𝓝 s] (Ici a : Set ℝ) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    simp only [mem_Icc, mem_Ici]
    exact ⟨fun _ ↦ ha.trans hy.1.le, fun _ ↦ ⟨hy.1.le, hy.2.le⟩⟩
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [iteratedFDerivWithin_congr_set hset]

/-- Geometric weights `Λ^i` are submultiplicative with constant `1`. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_subMult {Λ : ℝ} (hΛ : 0 < Λ) :
    Kit.Weight.SubMult 1 (fun i ↦ Λ ^ i) where
  pos n := pow_pos hΛ n
  mul_le m n := by rw [← pow_add, one_mul]

/-- Time rows of `f(s, α(s)) - f(s, 0)` along a small path `α`, from the rows of `f` and of `α`. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_transportDiff (i : ℕ) {a b : ℝ} (hab : a < b)
    (f : ℝ → R2 → ℝ) (α : ℝ → R2)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : 2 * ρ ≤ R)
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ Metric.ball (0 : R2) R))
    (hα : ContDiffOn ℝ ∞ α (Icc a b)) (hαρ : ∀ s ∈ Icc a b, ‖α s‖ < ρ)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (A : ℕ → ℕ → ℝ) (hA0 : ∀ p k, 0 ≤ A p k)
    (hrows : ∀ p ≤ i, ∀ k ≤ i + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) R) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤ ENNReal.ofReal (A p k * Λ ^ p))
    {Y : ℝ} (hY : 0 ≤ Y) (hαrows : ∀ l, 1 ≤ l → l ≤ i →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Y * Λ ^ l) :
    ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun s ↦ f s (α s) - f s 0) (Icc a b) t| ≤
      ((i : ℝ) + 3) ^ i * (4 * A i 1 * ρ + ∑ p ∈ Finset.range i,
        ∑ q ∈ Finset.Icc 1 (i - p), 2 * A p q * Y ^ q) *
        (max 1 Y) ^ i * Λ ^ i := by
  intro t ht
  set V : Set R2 := Metric.ball (0 : R2) (2 * ρ) with hVdef
  set W : Set R2 := Metric.ball (0 : R2) ρ
  have hVR : V ⊆ Metric.ball (0 : R2) R := Metric.ball_subset_ball hρR
  have hV : IsOpen V := Metric.isOpen_ball
  have hW : IsOpen W := Metric.isOpen_ball
  have hWV : ∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V := by
    intro s hs x hx
    rw [hVdef, mem_ball_zero_iff]
    calc ‖x + α s‖ ≤ ‖x‖ + ‖α s‖ := norm_add_le _ _
      _ < ρ + ρ := add_lt_add (mem_ball_zero_iff.1 hx) (hαρ s hs)
      _ = 2 * ρ := by ring
  set h : ℝ → R2 → ℝ := fun s y ↦ f s y - f s 0 with hhdef
  have h0V : (0 : R2) ∈ Metric.ball (0 : R2) R := Metric.mem_ball_self (by linarith)
  have hhs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ h z.1 z.2) (Icc a b ×ˢ V) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) :=
      hf.mono (Set.prod_mono subset_rfl hVR)
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 0) (Icc a b ×ˢ V) :=
      (hf.comp (contDiffOn_fst.prodMk contDiffOn_const) (fun z hz ↦ ⟨(Set.mem_prod.1 hz).1, h0V⟩))
    exact h1.sub h2
  set Ah : ℕ → ℕ → ℝ := fun p k ↦ if k = 0 then 4 * A p 1 * ρ else 2 * A p k with hAh
  have hAh0 : ∀ p k, 0 ≤ Ah p k := fun p k ↦ by
    simp only [hAh]; split_ifs
    · have := hA0 p 1; positivity
    · have := hA0 p k; positivity
  have hslice : ∀ y ∈ Metric.ball (0 : R2) R, ContDiffOn ℝ ∞ (fun s ↦ f s y) (Icc a b) := fun y hy ↦
    hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, hy⟩)
  have hdt : ∀ p, ∀ s ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) R,
      iteratedDerivWithin p (fun s ↦ h s y) (Icc a b) s =
        iteratedDerivWithin p (fun s ↦ f s y) (Icc a b) s -
          iteratedDerivWithin p (fun s ↦ f s 0) (Icc a b) s := by
    intro p s hs y hy
    exact iteratedDerivWithin_sub hs (uniqueDiffOn_Icc hab)
        ((hslice y hy).contDiffWithinAt hs |>.of_le (by exact_mod_cast le_top))
      ((hslice 0 h0V).contDiffWithinAt hs |>.of_le (by exact_mod_cast le_top))
  have hrowsH : ∀ p ≤ i, ∀ k ≤ 0 + i, ∀ s ∈ Icc a b,
      Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ h s x) (Icc a b) s) ≤
        ENNReal.ofReal (Ah p k * Λ ^ p) := by
    intro p hp k hk s hs
    have hΛp : 0 ≤ Λ ^ p := pow_nonneg (zero_le_one.trans hΛ) p
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      have hA1 := hrows p hp 1 (by omega) s hs
      have hF1 : ContDiffOn ℝ 1 (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) s)
          (Metric.ball (0 : R2) R) :=
        ((rowTransportOn_ring_s_for_3_aux_dtp hab _ Metric.isOpen_ball p f hf).comp
          (contDiffOn_const.prodMk contDiffOn_id)
          (fun x hx ↦ ⟨hs, hx⟩)).of_le (by exact_mod_cast le_top)
      refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
      have hw0 : w = [] := by simpa using hw
      subst hw0
      have hxR : x ∈ Metric.ball (0 : R2) R := hVR hx
      simp only [iteratedPartialDeriv_word]
      rw [hdt p s hs x hxR]
      have hmv := nodeRel_deriv_bound_s_pot_6_aux_meanValue (V := Metric.ball (0 : R2) R)
          Metric.isOpen_ball hVR hF1
        (mul_nonneg (hA0 p 1) hΛp) hA1 hx
      have hx2 : ‖x‖ ≤ 2 * ρ := (mem_ball_zero_iff.1 hx).le
      simp only [hAh, ite_true]
      calc |iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) s -
            iteratedDerivWithin p (fun s ↦ f s 0) (Icc a b) s|
          ≤ 2 * (A p 1 * Λ ^ p) * ‖x‖ := hmv
        _ ≤ 2 * (A p 1 * Λ ^ p) * (2 * ρ) :=
          mul_le_mul_of_nonneg_left hx2 (by have := hA0 p 1; positivity)
        _ = 4 * A p 1 * ρ * Λ ^ p := by ring
    · have hk' : k ≠ 0 := by omega
      have hAk := hrows p hp k (by omega) s hs
      simp only [hAh, hk', ite_false]
      have hsmF : ContDiffOn ℝ ∞ (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) s) V :=
        ((rowTransportOn_ring_s_for_3_aux_dtp hab _ Metric.isOpen_ball p f hf).comp
          (contDiffOn_const.prodMk contDiffOn_id)
          (fun x hx ↦ ⟨hs, hVR hx⟩))
      have heq : EqOn (fun x ↦ iteratedDerivWithin p (fun s ↦ h s x) (Icc a b) s)
          (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) s -
            iteratedDerivWithin p (fun s ↦ f s 0) (Icc a b) s) V :=
        fun x hx ↦ hdt p s hs x (hVR hx)
      rw [BoussinesqBlowup.Evolution.cnormOn_congr hV heq]
      have hc0 : |iteratedDerivWithin p (fun s ↦ f s 0) (Icc a b) s| ≤ A p k * Λ ^ p :=
        node_deriv_bound_s_pot_6_aux_abs_le_cnormOn h0V (mul_nonneg (hA0 p k) hΛp)
          ((BoussinesqBlowup.Evolution.cnormOn_mono_order (Nat.zero_le k) _).trans hAk)
      have h1 : Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) s) ≤
          ENNReal.ofReal (A p k * Λ ^ p) :=
        (Analysis.cnormOn_mono_set hVR k _).trans hAk
      have h2 : Analysis.cnormOn V k (fun _ : R2 ↦
          iteratedDerivWithin p (fun s ↦ f s 0) (Icc a b) s) ≤
          ENNReal.ofReal (A p k * Λ ^ p) :=
        (BoussinesqBlowup.Evolution.cnormOn_const_le V k _).trans (ENNReal.ofReal_le_ofReal hc0)
      have := BoussinesqBlowup.Evolution.cnormOn_sub_le hV hsmF contDiffOn_const
          (mul_nonneg (hA0 p k) hΛp)
          (mul_nonneg (hA0 p k) hΛp) h1 h2
      exact this.trans (le_of_eq (by ring_nf))
  have hT := rowTransportW_ring i 0 hab h α V W hV hW hWV hhs hα 1 (fun n ↦ Λ ^ n)
    (nodeRel_deriv_bound_s_pot_6_aux_subMult (zero_lt_one.trans_le hΛ)) Ah hAh0 hrowsH Y hY hαrows i
      le_rfl 0 le_rfl t ht
  have h0W : (0 : R2) ∈ W := Metric.mem_ball_self hρ
  have hinner : ∀ p, (∑ q ∈ Finset.Icc 1 (i - p), Ah p (0 + q) * Y ^ q) =
      ∑ q ∈ Finset.Icc 1 (i - p), 2 * A p q * Y ^ q :=
    fun p ↦ Finset.sum_congr rfl fun q hq ↦ by grind
  have hAi0 : Ah i 0 = 4 * A i 1 * ρ := by simp [hAh]
  rw [Finset.sum_congr rfl (fun p _ ↦ hinner p), hAi0, max_self, one_pow, mul_one] at hT
  have hT0 : 0 ≤ ((i : ℝ) + 3) ^ i * (4 * A i 1 * ρ + ∑ p ∈ Finset.range i,
      ∑ q ∈ Finset.Icc 1 (i - p), 2 * A p q * Y ^ q) *
      (max 1 Y) ^ i * Λ ^ i := by
    have := hA0 i 1
    have hs0 : 0 ≤ ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p), 2 * A p q * Y ^ q :=
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ by have := hA0 p q; positivity
    have : 0 ≤ Λ := zero_le_one.trans hΛ
    positivity
  have hval := node_deriv_bound_s_pot_6_aux_abs_le_cnormOn h0W hT0 hT
  simpa [hhdef] using hval

/-- Iterated derivatives within `[a', ∞)` and within `[a, ∞)` agree at points beyond both. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_iter_setIci {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : ℝ → E)
    {a a' s : ℝ} (ha : a < s) (ha' : a' < s) (n : ℕ) :
    iteratedDerivWithin n x (Ici a') s = iteratedDerivWithin n x (Ici a) s := by
  have hset : (Ici a' : Set ℝ) =ᶠ[𝓝 s] (Ici a : Set ℝ) := by
    filter_upwards [Ioi_mem_nhds ha, Ioi_mem_nhds ha'] with y hy hy'
    simp only [mem_Ici]
    exact ⟨fun _ ↦ (mem_Ioi.1 hy).le, fun _ ↦ (mem_Ioi.1 hy').le⟩
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [iteratedFDerivWithin_congr_set hset]

/-- A bound on the open stages after the birth of layer `m` holds at every time after the birth. -/
theorem nodeRel_deriv_bound_s_pot_6_aux_cover {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (T : Tower.TowerData g κc Pr)
    (hsm : StrictMono T.pl.t) (ht0 : T.pl.t 0 = 0) (hbdd : BddAbove (Set.range T.pl.t))
    (htT : ∀ k, T.pl.t k < T.pl.Tstar)
    (m : ℕ) (hm : 1 ≤ m) (x : ℝ → E) (hx : ContDiffOn ℝ ∞ x (Ico (T.pl.tIn m) T.pl.Tstar))
    (n : ℕ) {B : ℝ}
    (hB : ∀ k, m ≤ k + 1 → ∀ s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin n x (Ici (T.pl.tIn m)) s‖ ≤ B) :
    ∀ s ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ s →
    ‖iteratedDerivWithin n x (Ici (T.pl.tIn m)) s‖ ≤ B := by
  intro s hs hms
  have htIn : T.pl.tIn m = T.pl.t (m - 1) := rfl
  obtain ⟨i, -, -, -, hi⟩ := node_deriv_bound_s_pot_6_aux_locate T ht0 hbdd s hs
  have him : m ≤ i + 1 := by
    by_contra h
    push Not at h
    have : T.pl.t (i + 1) ≤ T.pl.t (m - 1) := hsm.monotone (by omega)
    rw [htIn] at hms; linarith [hi.2]
  rcases eq_or_lt_of_le hi.1 with heq | hlt
  · have hcont := nodeRel_deriv_bound_s_pot_6_aux_iter_cont x hx n
    have := nodeRel_deriv_bound_s_pot_6_aux_left_end (fun s ↦
        iteratedDerivWithin n x (Ici (T.pl.tIn m)) s) hcont
      ⟨hms, hs.2⟩ (show s < T.pl.t (i + 1) from hi.2) (htT (i + 1)).le (fun u hu ↦
        hB i him u ⟨by rw [← heq] at hu; exact hu.1, hu.2⟩)
    exact this
  · exact hB i him s ⟨hlt, hi.2⟩

/-- Rows of a field rewritten with the geometric weights `Λ^p`. -/
theorem nodeRel_deriv_bound_s_pot_6_aux_fieldRows (F : ℝ → R2 → ℝ)
    {a b t0 Tst : ℝ} (hab : a < b)
    (h0 : 0 ≤ t0) (ha : t0 < a) (hbT : b < Tst)
    {S : ℝ → Set R2} {R : ℝ} (hSR : ∀ t ∈ Icc a b, Metric.ball (0 : R2) R ⊆ S t)
    (hsm : ∀ x ∈ Metric.ball (0 : R2) R, ContDiffOn ℝ ∞ (fun s ↦ F s x) (Ioo t0 Tst))
    (Afv : ℕ → ℕ → ℝ) (P : ℕ)
    (hrows : ∀ p ≤ P, ∀ k : ℕ, ∀ t ∈ Icc a b,
      Analysis.cnormOn (S t) k (SolutionConstruction.Designed.dtj p F t) ≤
      ENNReal.ofReal (Afv p k))
    {Λ : ℝ} (hΛ : 0 < Λ) :
    ∀ p ≤ P, ∀ k : ℕ, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) R) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal (Afv p k / Λ ^ p * Λ ^ p) := by
  intro p hp k t ht
  have hΛp : 0 < Λ ^ p := pow_pos hΛ p
  rw [div_mul_cancel₀ _ hΛp.ne']
  have htI : t ∈ Ioo t0 Tst := ⟨ha.trans_le ht.1, lt_of_le_of_lt ht.2 hbT⟩
  have ht0 : t ∈ Ici (0 : ℝ) := h0.trans htI.1.le
  have heq : EqOn (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t)
      (SolutionConstruction.Designed.dtj p F t) (Metric.ball (0 : R2) R) := by
    intro x hx
    have hcd : ContDiffAt ℝ (p : ℕ∞) (fun s ↦ F s x) t :=
      ((hsm x hx).of_le (by exact_mod_cast le_top)).contDiffAt (Ioo_mem_nhds htI.1 htI.2)
    change iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t =
        iteratedDerivWithin p (fun s ↦ F s x) (Ici 0) t
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hcd ht,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcd ht0]
  rw [BoussinesqBlowup.Evolution.cnormOn_congr Metric.isOpen_ball heq k]
  exact (Analysis.cnormOn_mono_set (hSR t ht) k _).trans (hrows p hp k t ht)

/-- Time rows of the steering velocity seen from the moving centre. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_steerRows (T : Tower.TowerData g κc Pr)
    (c : Fin 2) {a b : ℝ}
    (hab : a < b) (ha : 0 < a) (hbT : b < T.pl.Tstar)
    (hxc : ContDiffOn ℝ ∞ T.xc (Ico 0 T.pl.Tstar))
    {R : ℝ} (hRV : ∀ s ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) R, x + T.xc s ∈ Layer.halfPlaneN g 0)
{τ : ℝ} (hbτ : b < τ)
    (hvs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 c) (Icc 0 τ ×ˢ Layer.halfPlaneN g 0))
    (P : ℕ) (Est : ℕ → ℕ → ℝ)
    (hsteer : ∀ j' ≤ P, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y c) t) ≤
        ENNReal.ofReal (Est j' k))
    (X : ℝ) (hX : 0 ≤ X) (hxrows : ∀ l, 1 ≤ l → l ≤ P → ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin l T.xc (Ici 0) t‖ ≤ X)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (kTop : ℕ) :
    ∀ i ≤ P, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) R) k (fun x ↦
        iteratedDerivWithin i (fun s ↦ T.vSt s (T.xc s + x) c) (Icc a b) t) ≤
        ENNReal.ofReal (((P : ℝ) + 3) ^ P * (max (Est i k) 0 + ∑ p ∈ Finset.range i,
          ∑ q ∈ Finset.Icc 1 (i - p), max (Est p (k + q)) 0 * X ^ q) *
          (max 1 X) ^ i * Λ ^ i) := by
  have hV : IsOpen (Layer.halfPlaneN g (0 : R2)) := Layer.velCnormRing_add_s_pot_9_aux_open g 0
  have hvs' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 c) (Icc a b ×ˢ Layer.halfPlaneN g 0) :=
    hvs.mono (Set.prod_mono (fun t ht ↦ ⟨ha.le.trans ht.1, ht.2.trans hbτ.le⟩) subset_rfl)
  have hIcc : ∀ t ∈ Icc a b, t ∈ Ico 0 T.pl.Tstar :=
    fun t ht ↦ ⟨ha.le.trans ht.1, lt_of_le_of_lt ht.2 hbT⟩
  have hα : ContDiffOn ℝ ∞ T.xc (Icc a b) := hxc.mono fun t ht ↦ hIcc t ht
  set A : ℕ → ℕ → ℝ := fun p k ↦ max (Est p k) 0 with hA
  have hA0 : ∀ p k, 0 ≤ A p k := fun p k ↦ le_max_right _ _
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hrows : ∀ p ≤ P, ∀ k ≤ kTop + P, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Layer.halfPlaneN g (0 : R2)) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ T.vSt s x c) (Icc a b) t) ≤
        ENNReal.ofReal (A p k * Λ ^ p) := by
    intro p hp k _ t ht
    have heq : EqOn (fun x ↦ iteratedDerivWithin p (fun s ↦ T.vSt s x c) (Icc a b) t)
        (SolutionConstruction.Designed.dtj p (fun τ y ↦ T.vSt τ y c) t)
        (Layer.halfPlaneN g (0 : R2)) := by
      intro x hx
      have hsl : ContDiffOn ℝ ∞ (fun s ↦ T.vSt s x c) (Icc 0 τ) :=
        hvs.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, hx⟩)
      have hcd : ContDiffAt ℝ (p : ℕ∞) (fun s ↦ T.vSt s x c) t :=
        (hsl.of_le (by exact_mod_cast le_top)).contDiffAt
          (Icc_mem_nhds (ha.trans_le ht.1) (lt_of_le_of_lt ht.2 hbτ))
      change iteratedDerivWithin p (fun s ↦ T.vSt s x c) (Icc a b) t =
          iteratedDerivWithin p (fun s ↦ T.vSt s x c) (Ici 0) t
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hcd ht,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcd (show t ∈
          Ici (0 : ℝ) from ha.le.trans ht.1)]
    rw [BoussinesqBlowup.Evolution.cnormOn_congr hV heq k]
    have h1 := hsteer p hp k t (hIcc t ht)
    have hle : Analysis.cnormOn (Layer.halfPlaneN g (0 : R2)) k
        (SolutionConstruction.Designed.dtj p (fun τ y ↦ T.vSt τ y c) t) ≤
        Analysis.cnorm k (SolutionConstruction.Designed.dtj p (fun τ y ↦ T.vSt τ y c) t) := by
      rw [← Analysis.cnormOn_univ]; exact Analysis.cnormOn_mono_set (subset_univ _) k _
    refine hle.trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    calc Est p k ≤ A p k := le_max_left _ _
      _ = A p k * 1 := (mul_one _).symm
      _ ≤ A p k * Λ ^ p := mul_le_mul_of_nonneg_left (one_le_pow₀ hΛ) (hA0 p k)
  have hαrows : ∀ l, 1 ≤ l → l ≤ P → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l T.xc (Icc a b) t‖ ≤
      X * Λ ^ l := by
    intro l hl hlP t ht
    have hcd : ContDiffAt ℝ (l : ℕ∞) T.xc t :=
      ((hxc.mono Ioo_subset_Ico_self).of_le (by exact_mod_cast le_top)).contDiffAt
        (Ioo_mem_nhds (ha.trans_le ht.1) (lt_of_le_of_lt ht.2 hbT))
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hcd ht,
      ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcd (show t ∈
        Ici (0 : ℝ) from ha.le.trans ht.1)]
    calc ‖iteratedDerivWithin l T.xc (Ici 0) t‖ ≤ X := hxrows l hl hlP t (hIcc t ht)
      _ = X * 1 := (mul_one _).symm
      _ ≤ X * Λ ^ l := mul_le_mul_of_nonneg_left (one_le_pow₀ hΛ) hX
  intro i hi k hk t ht
  have hT := rowTransportW_ring P kTop hab (fun s y ↦ T.vSt s y c) T.xc (Layer.halfPlaneN g 0)
      (Metric.ball (0 : R2) R) hV
    Metric.isOpen_ball hRV hvs' hα 1 (fun n ↦ Λ ^ n) (nodeRel_deriv_bound_s_pot_6_aux_subMult hΛ0) A
      hA0 hrows X hX hαrows i hi k hk t ht
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ T.vSt s (T.xc s + x) c) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin i (fun s ↦ T.vSt s (x + T.xc s) c) (Icc a b) t := by grind
  rw [e]
  simpa [hA, max_self, one_pow, mul_one] using hT

/-- Time rows of `f(s, α₀(s) + x)` on a ball from the rows of `f` and of the path `α₀`. -/
theorem nodeRel_deriv_bound_s_pot_6_aux_shiftRows (f : ℝ → R2 → ℝ) (V : Set R2)
    (hV : IsOpen V) (α₀ : ℝ → R2)
    {a b a₁ b₁ A₀ : ℝ} (hab : a < b) (ha₁ : a₁ < a) (hb₁ : b < b₁) (h0a : 0 ≤ a) (hA₀ : A₀ < a)
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a₁ b₁ ×ˢ V))
    (hα₀ : ContDiffOn ℝ ∞ α₀ (Ioo a₁ b₁))
    {R : ℝ} (hRV : ∀ s ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) R, x + α₀ s ∈ V)
    (P : ℕ) (Af : ℕ → ℕ → ℝ)
    {Y₀ Λ : ℝ} (hY₀ : 0 ≤ Y₀) (hΛ : 1 ≤ Λ)
    (hfr : ∀ p ≤ P, ∀ k : ℕ, ∀ t ∈ Icc a b,
      Analysis.cnormOn V k (SolutionConstruction.Designed.dtj p f t) ≤
      ENNReal.ofReal (Af p k * Λ ^ p))
    (hα₀r : ∀ l, 1 ≤ l → l ≤ P → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α₀ (Ici A₀) t‖ ≤ Y₀ * Λ ^ l)
    (kTop : ℕ) :
    ∀ i ≤ P, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) R) k (fun x ↦
        iteratedDerivWithin i (fun s ↦ f s (α₀ s + x)) (Icc a b) t) ≤
        ENNReal.ofReal (((P : ℝ) + 3) ^ P * (max (Af i k) 0 + ∑ p ∈ Finset.range i,
          ∑ q ∈ Finset.Icc 1 (i - p), max (Af p (k + q)) 0 * Y₀ ^ q) *
          (max 1 Y₀) ^ i * Λ ^ i) := by
  have hIcc : ∀ t ∈ Icc a b, t ∈ Ioo a₁ b₁ :=
    fun t ht ↦ ⟨ha₁.trans_le ht.1, lt_of_le_of_lt ht.2 hb₁⟩
  have hα : ContDiffOn ℝ ∞ α₀ (Icc a b) := hα₀.mono fun t ht ↦ hIcc t ht
  have hf' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) :=
    hf.mono (Set.prod_mono (fun t ht ↦ ⟨(hIcc t ht).1.le, (hIcc t ht).2.le⟩) subset_rfl)
  set A : ℕ → ℕ → ℝ := fun p k ↦ max (Af p k) 0 with hA
  have hA0 : ∀ p k, 0 ≤ A p k := fun p k ↦ le_max_right _ _
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hrows : ∀ p ≤ P, ∀ k ≤ kTop + P, ∀ t ∈ Icc a b,
      Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k * Λ ^ p) := by
    intro p hp k _ t ht
    have heq : EqOn (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t)
        (SolutionConstruction.Designed.dtj p f t) V := by
      intro x hx
      have hsl : ContDiffOn ℝ ∞ (fun s ↦ f s x) (Icc a₁ b₁) :=
        hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, hx⟩)
      have hcd : ContDiffAt ℝ (p : ℕ∞) (fun s ↦ f s x) t :=
        (hsl.of_le (by exact_mod_cast le_top)).contDiffAt (Icc_mem_nhds (hIcc t ht).1 (hIcc t ht).2)
      change iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t =
          iteratedDerivWithin p (fun s ↦ f s x) (Ici 0) t
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hcd ht,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcd (show t ∈
          Ici (0 : ℝ) from h0a.trans ht.1)]
    rw [BoussinesqBlowup.Evolution.cnormOn_congr hV heq k]
    exact (hfr p hp k t ht).trans
        (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hΛ0.le p)))
  have hαrows : ∀ l, 1 ≤ l → l ≤ P → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α₀ (Icc a b) t‖ ≤
      Y₀ * Λ ^ l := by
    intro l hl hlP t ht
    have hcd : ContDiffAt ℝ (l : ℕ∞) α₀ t :=
      (hα₀.of_le (by exact_mod_cast le_top)).contDiffAt (Ioo_mem_nhds (hIcc t ht).1 (hIcc t ht).2)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hcd ht,
      ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici A₀) hcd (show t ∈
        Ici A₀ from (hA₀.trans_le ht.1).le)]
    exact hα₀r l hl hlP t ht
  intro i hi k hk t ht
  have hT := rowTransportW_ring P kTop hab f α₀ V (Metric.ball (0 : R2) R) hV Metric.isOpen_ball hRV
      hf' hα 1 (fun n ↦ Λ ^ n)
    (nodeRel_deriv_bound_s_pot_6_aux_subMult hΛ0) A hA0 hrows Y₀ hY₀ hαrows i hi k hk t ht
  have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (α₀ s + x)) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α₀ s)) (Icc a b) t := by grind
  rw [e]
  simpa [hA, max_self, one_pow, mul_one] using hT

/-- If `x' = P + ∑ D_l + ∑ Y_l`, then `x^(i+1)` is bounded by the sum of the bounds on the `i`-th
derivatives. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_step (x P : ℝ → R2) (D Y : ℕ → ℝ → R2)
    (Sold Syoung : Finset ℕ) {A a' b' : ℝ} (hA : A ≤ a')
    (hder : ∀ s ∈ Ioo a' b', derivWithin x (Ici A) s = P s + ∑ l ∈ Sold,
      D l s - ∑ l ∈ Syoung, Y l s)
    (hP : ContDiffOn ℝ ∞ P (Ioo a' b')) (hD : ∀ l ∈ Sold, ContDiffOn ℝ ∞ (D l) (Ioo a' b'))
    (hY : ∀ l ∈ Syoung, ContDiffOn ℝ ∞ (Y l) (Ioo a' b'))
    (i : ℕ) {s : ℝ} (hs : s ∈ Ioo a' b') {BP : ℝ} {BD BY : ℕ → ℝ}
    (hBP : ‖iteratedDerivWithin i P (Ici A) s‖ ≤ BP)
    (hBD : ∀ l ∈ Sold, ‖iteratedDerivWithin i (D l) (Ici A) s‖ ≤ BD l)
    (hBY : ∀ l ∈ Syoung, ‖iteratedDerivWithin i (Y l) (Ici A) s‖ ≤ BY l) :
    ‖iteratedDerivWithin (i + 1) x (Ici A) s‖ ≤ BP + ∑ l ∈ Sold, BD l + ∑ l ∈ Syoung, BY l := by
  have hAs : A < s := lt_of_le_of_lt hA hs.1
  have hSD : ContDiffOn ℝ ∞ (fun r ↦ ∑ l ∈ Sold, D l r) (Ioo a' b') :=
    ContDiffOn.sum fun l hl ↦ hD l hl
  have hSY : ContDiffOn ℝ ∞ (fun r ↦ ∑ l ∈ Syoung, Y l r) (Ioo a' b') :=
    ContDiffOn.sum fun l hl ↦ hY l hl
  rw [nodeRel_deriv_bound_s_pot_6_aux_iter_of_deriv x (fun r ↦
      P r + ∑ l ∈ Sold, D l r - ∑ l ∈ Syoung, Y l r) hder i s hs]
  have e1 := nodeRel_deriv_bound_s_pot_6_aux_iter_sub (fun r ↦ P r + ∑ l ∈ Sold, D l r)
      (fun r ↦ ∑ l ∈ Syoung, Y l r) hs
    (hP.add hSD) hSY i hAs
  have e2 : iteratedDerivWithin i (fun r ↦ P r + ∑ l ∈ Sold, D l r) (Ici A) s =
      iteratedDerivWithin i P (Ici A) s + iteratedDerivWithin i (fun r ↦ ∑ l ∈ Sold, D l r)
        (Ici A) s := by
    have hcd : ∀ W : ℝ → R2, ContDiffOn ℝ ∞ W (Ioo a' b') →
        ContDiffWithinAt ℝ i W (Ici A) s := fun W hW ↦
      ((hW.of_le (by exact_mod_cast le_top)).contDiffAt (Ioo_mem_nhds hs.1 hs.2)).contDiffWithinAt
    exact iteratedDerivWithin_add hAs.le (uniqueDiffOn_Ici A) (hcd P hP) (hcd _ hSD)
  rw [show (fun r ↦ P r + ∑ l ∈ Sold, D l r - ∑ l ∈ Syoung, Y l r) = fun r ↦
      (P r + ∑ l ∈ Sold, D l r) - ∑ l ∈ Syoung, Y l r
    from rfl, e1, e2, nodeRel_deriv_bound_s_pot_6_aux_iter_sum Sold D hs hD i hAs,
      nodeRel_deriv_bound_s_pot_6_aux_iter_sum Syoung Y hs hY i hAs]
  calc ‖iteratedDerivWithin i P (Ici A) s + ∑ l ∈ Sold, iteratedDerivWithin i (D l) (Ici A) s -
        ∑ l ∈ Syoung, iteratedDerivWithin i (Y l) (Ici A) s‖
      ≤ ‖iteratedDerivWithin i P (Ici A) s‖ + ‖∑ l ∈ Sold, iteratedDerivWithin i (D l) (Ici A) s‖ +
          ‖∑ l ∈ Syoung, iteratedDerivWithin i (Y l) (Ici A) s‖ := by
        refine (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ BP + ∑ l ∈ Sold, BD l + ∑ l ∈ Syoung, BY l :=
        add_le_add (add_le_add hBP ((norm_sum_le _ _).trans (Finset.sum_le_sum hBD)))
          ((norm_sum_le _ _).trans (Finset.sum_le_sum hBY))

/-- The node velocity minus the centre velocity splits into the steering velocity, the older layer
differences `u_l(nodeRel) - u_l(0)` and the younger layer terms. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_F_split (T : Tower.TowerData g κc Pr) (k i m : ℕ)
    (hik : i ≤ k) (hm : m ≤ i + 1) {s : ℝ}
    (htIn : ∀ l, l ≤ i + 1 → T.pl.tIn l ≤ s) (htIn' : ∀ l, i + 2 ≤ l → ¬ T.pl.tIn l ≤ s)
    (hw : ∀ l, 1 ≤ l → l ≤ i → T.cwt l s = 1) (hw0 : T.cwt 0 s = 1) :
    T.Vlt m s (T.nodeRel m s) -
      (∑ l ∈ Finset.range (k + 2), if T.pl.tIn l ≤ s then T.cwt l s • T.pl.uL l s 0 else 0) =
      T.vSt s (T.node m s) + ∑ l ∈ Finset.range m, (T.pl.uL l s (T.nodeRel m s) - T.pl.uL l s 0) -
        ∑ l ∈ Finset.Ico m (i + 2), T.cwt l s • T.pl.uL l s 0 := by
  rw [nodeRel_deriv_bound_s_pot_6_aux_Vlt_split,
      nodeRel_deriv_bound_s_pot_6_aux_centre_split T k i hik htIn htIn',
    ← Finset.sum_range_add_sum_Ico _ (show m ≤ i + 2 by omega)]
  have hold : ∑ l ∈ Finset.range m, T.cwt l s • T.pl.uL l s 0 = ∑ l ∈ Finset.range m,
      T.pl.uL l s 0 :=
    Finset.sum_congr rfl fun l hl ↦ by
      have hlm := Finset.mem_range.1 hl
      rcases Nat.eq_zero_or_pos l with h0 | hpos
      · subst h0; rw [hw0, one_smul]
      · rw [hw l hpos (by omega), one_smul]
  rw [hold, Finset.sum_sub_distrib]
  abel

/-- One step of the node induction on stage `ks`: the derivative of order `i + 1` of `nodeRel m` is
at most the steering transport term plus the older layer transport terms plus the younger layer
bounds `By`. -/
theorem nodeRel_deriv_bound_s_pot_6_aux_towerStep (T : Tower.TowerData g κc Pr) (k ks m : ℕ)
    (hks : ks ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ ks + 1)
    (hNK : T.NodeKinematics k (T.pl.t (k + 1))) (hsm : StrictMono T.pl.t) (ht0 : T.pl.t 0 = 0)
    (htT : T.pl.t (k + 1) < T.pl.Tstar)
    {s : ℝ} (hs : s ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1))) (i : ℕ)
    (hnear : ∀ t ∈ Ico 0 T.pl.Tstar, ‖T.xc t‖ ≤ 1e-7 * g.r₀)
    {ρb Rf : ℝ} (hρb : 0 < ρb) (hRf2 : Rf ≤ g.r₀ / 2) (hρR : 2 * ρb ≤ Rf)
    (hαρ : ∀ u ∈ Icc (T.pl.t ks) (T.pl.t (ks + 1)), ‖T.nodeRel m u‖ < ρb)
    {Yα Λ : ℝ} (hYα : 0 ≤ Yα) (hΛ : 1 ≤ Λ)
    (hxcS : ContDiffOn ℝ ∞ T.xc (Ico 0 T.pl.Tstar))
    (hnodeS : ContDiffOn ℝ ∞ (T.node m) (Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar))
    (hvs : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 c)
      (Icc 0 (T.pl.t (k + 1)) ×ˢ Layer.halfPlaneN g 0))
    (hsteer0 : ∀ u ∈ Icc 0 (T.pl.t (k + 1)), T.vSt u (T.xc u) = 0)
    (hcutS : ∀ l, l < m → ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn l ≤ z.1 then T.pl.uL l z.1 z.2 c else 0)
      (Icc (T.pl.t ks) (T.pl.t (ks + 1)) ×ˢ Metric.ball (0 : R2) Rf))
    (hyoungS : ∀ l ∈ Finset.Ico m (ks + 2),
      ContDiffOn ℝ ∞ (fun u ↦ T.cwt l u • T.pl.uL l u 0) (Ioo (T.pl.t ks) (T.pl.t (ks + 1))))
    (hw : ∀ l, 1 ≤ l → l ≤ ks → ∀ u ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)), T.cwt l u = 1)
    (hw0 : ∀ u, T.cwt 0 u = 1)
    (AT : ℕ → ℕ → ℕ → ℝ) (hAT0 : ∀ l p k', 0 ≤ AT l p k')
    (hfvT : ∀ l, l < m → ∀ c : Fin 2, ∀ a' b' : ℝ, T.pl.t ks < a' → a' < b' → b' < T.pl.t (ks + 1) →
      ∀ p ≤ i, ∀ k' ≤ i + 1, ∀ t ∈ Icc a' b',
        Analysis.cnormOn (Metric.ball (0 : R2) Rf) k'
          (fun x ↦ iteratedDerivWithin p (fun s ↦
            (if T.pl.tIn l ≤ s then T.pl.uL l s x c else 0)) (Icc a' b') t) ≤
          ENNReal.ofReal (AT l p k' * Λ ^ p))
    (Est : ℕ → ℕ → ℝ)
    (hsteer : ∀ p ≤ i, ∀ k' : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ c : Fin 2,
      Analysis.cnorm k' (SolutionConstruction.Designed.dtj p (fun τ y ↦ T.vSt τ y c) t) ≤
        ENNReal.ofReal (Est p k'))
    (X : ℝ) (hX : 0 ≤ X) (hxrows : ∀ l, 1 ≤ l → l ≤ i → ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin l T.xc (Ici 0) t‖ ≤ X)
    (By : ℕ → ℝ) (hyoung : ∀ l ∈ Finset.Ico m (ks + 2),
      ‖iteratedDerivWithin i (fun u ↦ T.cwt l u • T.pl.uL l u 0) (Ici 0) s‖ ≤ By l)
    (hαrows : ∀ l', 1 ≤ l' → l' ≤ i → ∀ t ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)),
      ‖iteratedDerivWithin l' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ Yα * Λ ^ l') :
    ‖iteratedDerivWithin (i + 1) (T.nodeRel m) (Ici (T.pl.tIn m)) s‖ ≤
      2 *
        (((i : ℝ) + 3) ^ i * (4 *
          ((((i : ℝ) + 3) ^ i * (max (Est i 1) 0 + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            max (Est p (1 + q)) 0 * X ^ q) * (max 1 X) ^ i)) * ρb +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            2 * ((((i : ℝ) + 3) ^ i * (max (Est p q) 0 +
            ∑ p' ∈ Finset.range p, ∑ q' ∈ Finset.Icc 1 (p - p'),
              max (Est p' (q + q')) 0 * X ^ q') * (max 1 X) ^ p)) * Yα ^ q) *
          (max 1 Yα) ^ i * Λ ^ i) +
      ∑ l ∈ Finset.range m, 2 * (((i : ℝ) + 3) ^ i * (4 * AT l i 1 * ρb +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            2 * AT l p q * Yα ^ q) * (max 1 Yα) ^ i * Λ ^ i) +
      ∑ l ∈ Finset.Ico m (ks + 2), By l := by
  have hRf : 0 < Rf := by linarith
  set a : ℝ := (T.pl.t ks + s) / 2 with hadef
  set b : ℝ := (s + T.pl.t (ks + 1)) / 2 with hbdef
  have hab : a < b := by rw [hadef, hbdef]; linarith [hs.1, hs.2]
  have hka : T.pl.t ks < a := by rw [hadef]; linarith [hs.1]
  have hbk : b < T.pl.t (ks + 1) := by rw [hbdef]; linarith [hs.2]
  have hkk : T.pl.t (ks + 1) ≤ T.pl.t (k + 1) := hsm.monotone (by omega)
  have htT' : T.pl.t (ks + 1) < T.pl.Tstar := lt_of_le_of_lt hkk htT
  have hsab : s ∈ Ioo a b := ⟨by rw [hadef]; linarith [hs.1], by rw [hbdef]; linarith [hs.2]⟩
  have hsIcc : s ∈ Icc a b := ⟨hsab.1.le, hsab.2.le⟩
  have htk0 : 0 ≤ T.pl.t ks := by rw [← ht0]; exact hsm.monotone (Nat.zero_le _)
  have h0a : 0 < a := lt_of_le_of_lt htk0 hka
  have htInm : T.pl.tIn m ≤ T.pl.t ks := by
    change T.pl.t (m - 1) ≤ T.pl.t ks; exact hsm.monotone (by omega)
  have htIna : T.pl.tIn m ≤ a := htInm.trans hka.le
  have hIccI : ∀ u ∈ Icc a b, u ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)) :=
    fun u hu ↦ ⟨hka.trans_le hu.1, lt_of_le_of_lt hu.2 hbk⟩
  have hIccT : ∀ u ∈ Icc a b, u ∈ Ico 0 T.pl.Tstar :=
    fun u hu ↦ ⟨h0a.le.trans hu.1, (lt_of_le_of_lt hu.2 hbk).trans htT'⟩
  have hIoom : ∀ u ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)), u ∈ Ioo (T.pl.tIn m) T.pl.Tstar :=
    fun u hu ↦
    ⟨lt_of_le_of_lt htInm hu.1, hu.2.trans htT'⟩
  have hr := g.r₀_pos
  have hR2 : 2 * ρb ≤ g.r₀ / 2 := hρR.trans hRf2
  have hplaneN : ∀ u ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) (g.r₀ / 2), x + T.xc u ∈
      Layer.halfPlaneN g 0 := by
    intro u hu x hx
    have hx1 : |x 1| < g.r₀ / 2 := by
      have := PiLp.norm_apply_le x 1
      rw [Real.norm_eq_abs] at this
      exact lt_of_le_of_lt this (mem_ball_zero_iff.1 hx)
    have hc1 : |T.xc u 1| ≤ 1e-7 * g.r₀ := by
      have := PiLp.norm_apply_le (T.xc u) 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (hnear u (hIccT u hu))
    change 0 < g.radN 0 (x + T.xc u)
    have h1 := (abs_lt.1 hx1).1; have h2 := (abs_le.1 hc1).1
    simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply, zero_add]; nlinarith [hr]
  have hαS : ContDiffOn ℝ ∞ (T.nodeRel m) (Ioo (T.pl.tIn m) T.pl.Tstar) :=
    (hnodeS.mono fun u hu ↦ ⟨(And.left hu).le, And.right hu⟩).sub (hxcS.mono
      fun u hu ↦ ⟨(show 0 ≤ T.pl.tIn m from by
      change 0 ≤ T.pl.t (m - 1)
      rw [← ht0]
      exact hsm.monotone (Nat.zero_le _)).trans hu.1.le, hu.2⟩)
  have hαIcc : ContDiffOn ℝ ∞ (T.nodeRel m) (Icc a b) := hαS.mono fun u hu ↦ hIoom u (hIccI u hu)
  have hαρ' : ∀ u ∈ Icc a b, ‖T.nodeRel m u‖ < ρb :=
    fun u hu ↦ hαρ u ⟨(hIccI u hu).1.le, (hIccI u hu).2.le⟩
  have hαrows' : ∀ l', 1 ≤ l' → l' ≤ i →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin l' (T.nodeRel m) (Icc a b) t‖ ≤ Yα * Λ ^ l' := by
    intro l' h1 h2 t ht
    have htI := hIoom t (hIccI t ht)
    have hcd : ContDiffAt ℝ (l' : ℕ∞) (T.nodeRel m) t :=
      (hαS.of_le (by exact_mod_cast le_top)).contDiffAt (Ioo_mem_nhds htI.1 htI.2)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hcd ht,
      ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici (T.pl.tIn m)) hcd (show t ∈
        Ici (T.pl.tIn m) from htI.1.le)]
    exact hαrows l' h1 h2 t (hIccI t ht)
  have hTD : ∀ l, l < m → ∀ c : Fin 2, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i (fun u ↦
          (if T.pl.tIn l ≤ u then T.pl.uL l u (T.nodeRel m u) c else 0) -
          (if T.pl.tIn l ≤ u then T.pl.uL l u 0 c else 0)) (Icc a b) t| ≤
        ((i : ℝ) + 3) ^ i * (4 * AT l i 1 * ρb +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            2 * AT l p q * Yα ^ q) * (max 1 Yα) ^ i * Λ ^ i := by
    intro l hl c
    set f : ℝ → R2 → ℝ := fun u y ↦ if T.pl.tIn l ≤ u then T.pl.uL l u y c else 0
    have hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ Metric.ball (0 : R2) Rf) :=
      (hcutS l hl c).mono (Set.prod_mono (fun u hu ↦
        ⟨(hIccI u hu).1.le, (hIccI u hu).2.le⟩) subset_rfl)
    exact nodeRel_deriv_bound_s_pot_6_aux_transportDiff i hab f (T.nodeRel m) hρb hρR
        hf hαIcc hαρ' hΛ
      (AT l) (hAT0 l) (fun p hp k' hk' t ht ↦
        hfvT l hl c a b hka hab hbk p hp k' hk' t ht) hYα hαrows'
  have hTDst : ∀ c : Fin 2, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i (fun u ↦
          T.vSt u (T.xc u + T.nodeRel m u) c - T.vSt u (T.xc u + 0) c) (Icc a b) t| ≤
        ((i : ℝ) + 3) ^ i *
          (4 *
            ((((i : ℝ) + 3) ^ i * (max (Est i 1) 0 + ∑ p ∈ Finset.range i,
              ∑ q ∈ Finset.Icc 1 (i - p),
            max (Est p (1 + q)) 0 * X ^ q) * (max 1 X) ^ i)) * ρb +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            2 * ((((i : ℝ) + 3) ^ i * (max (Est p q) 0 +
            ∑ p' ∈ Finset.range p, ∑ q' ∈ Finset.Icc 1 (p - p'),
              max (Est p' (q + q')) 0 * X ^ q') * (max 1 X) ^ p)) * Yα ^ q) *
          (max 1 Yα) ^ i * Λ ^ i := by
    intro c
    set fs : ℝ → R2 → ℝ := fun u x ↦ T.vSt u (T.xc u + x) c
    have hfs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ fs z.1 z.2)
        (Icc a b ×ˢ Metric.ball (0 : R2) (g.r₀ / 2)) := by
      have hmap : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, T.xc z.1 + z.2) : ℝ × R2))
          (Icc a b ×ˢ Metric.ball (0 : R2) (g.r₀ / 2)) := by
        refine contDiffOn_fst.prodMk ((hxcS.comp contDiffOn_fst ?_).add contDiffOn_snd)
        intro z hz; exact hIccT z.1 (Set.mem_prod.1 hz).1
      refine (hvs c).comp hmap ?_
      intro z hz
      obtain ⟨hz1, hz2⟩ := Set.mem_prod.1 hz
      refine ⟨⟨h0a.le.trans hz1.1, ((lt_of_le_of_lt hz1.2 hbk).trans_le hkk).le⟩, ?_⟩
      have := hplaneN z.1 hz1 z.2 hz2; rwa [add_comm] at this
    have hrowsS := nodeRel_deriv_bound_s_pot_6_aux_steerRows T c hab h0a (hbk.trans htT') hxcS
        hplaneN (hbk.trans_le hkk) (hvs c)
      i Est (fun p hp k' t ht ↦ hsteer p hp k' t ht c) X hX hxrows hΛ (i + 1)
    exact nodeRel_deriv_bound_s_pot_6_aux_transportDiff i hab fs (T.nodeRel m) hρb hR2
        hfs hαIcc hαρ' hΛ
      (fun p k' ↦ ((i : ℝ) + 3) ^ i * (max (Est p k') 0 + ∑ p' ∈ Finset.range p,
        ∑ q' ∈ Finset.Icc 1 (p - p'),
        max (Est p' (k' + q')) 0 * X ^ q') * (max 1 X) ^ p)
      (fun p k' ↦ by positivity)
      (fun p hp k' hk' t ht ↦ hrowsS p hp k' hk' t ht) hYα hαrows'
  set Pst : ℝ → R2 := fun u ↦ T.vSt u (T.node m u) with hPst
  set Dl : ℕ → ℝ → R2 := fun l u ↦ T.pl.uL l u (T.nodeRel m u) - T.pl.uL l u 0 with hDl
  set Yl : ℕ → ℝ → R2 := fun l u ↦ T.cwt l u • T.pl.uL l u 0
  have hder : ∀ u ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)),
      derivWithin (T.nodeRel m) (Ici (T.pl.tIn m)) u =
      Pst u + ∑ l ∈ Finset.range m, Dl l u - ∑ l ∈ Finset.Ico m (ks + 2), Yl l u := by
    intro u hu
    have hd := nodeRel_deriv_bound_s_pot_6_aux_stage_deriv T k m (by omega) hNK (show 0 ≤
        T.pl.tIn m from by
      change 0 ≤ T.pl.t (m - 1)
      rw [← ht0]
      exact hsm.monotone (Nat.zero_le _)) (le_of_lt (lt_of_le_of_lt htInm hu.1)) (hu.2.trans_le hkk)
    rw [hd.derivWithin (uniqueDiffOn_Ici (T.pl.tIn m) u (le_of_lt (lt_of_le_of_lt htInm hu.1)))]
    exact nodeRel_deriv_bound_s_pot_6_aux_F_split T k ks m hks hmk
      (fun l hl ↦ (show T.pl.t (l - 1) ≤ T.pl.t ks from hsm.monotone (by omega)).trans hu.1.le)
      (fun l hl hle ↦ by
        have : T.pl.t (ks + 1) ≤ T.pl.t (l - 1) := hsm.monotone (by omega)
        exact absurd hle (by change ¬ T.pl.t (l - 1) ≤ u; linarith [hu.2]))
      (fun l h1 h2 ↦ hw l h1 h2 u hu) (hw0 u)
  have hnodeN : ∀ u ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)), T.node m u ∈ Layer.halfPlaneN g 0 := by
    intro u hu
    have e : T.node m u = T.nodeRel m u + T.xc u := by simp [Tower.TowerData.nodeRel]
    rw [e]
    have hx1 : |T.nodeRel m u 1| < g.r₀ / 2 := by
      have := PiLp.norm_apply_le (T.nodeRel m u) 1; rw [Real.norm_eq_abs] at this
      exact lt_of_le_of_lt this ((hαρ u ⟨hu.1.le, hu.2.le⟩).trans_le (by linarith))
    have hc1 : |T.xc u 1| ≤ 1e-7 * g.r₀ := by
      have := PiLp.norm_apply_le (T.xc u) 1; rw [Real.norm_eq_abs] at this
      exact this.trans (hnear u ⟨htk0.trans hu.1.le, hu.2.trans htT'⟩)
    change 0 < g.radN 0 (T.nodeRel m u + T.xc u)
    have h1 := (abs_lt.1 hx1).1; have h2 := (abs_le.1 hc1).1
    simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply, zero_add]; nlinarith [hr]
  have hnodeI : ContDiffOn ℝ ∞ (T.node m) (Ioo (T.pl.t ks) (T.pl.t (ks + 1))) :=
    hnodeS.mono fun u hu ↦ ⟨(lt_of_le_of_lt htInm hu.1).le, hu.2.trans htT'⟩
  have hPstS : ContDiffOn ℝ ∞ Pst (Ioo (T.pl.t ks) (T.pl.t (ks + 1))) := by
    rw [contDiffOn_euclidean]; intro c
    exact (hvs c).comp (contDiffOn_id.prodMk hnodeI) (fun u hu ↦
        ⟨⟨htk0.trans hu.1.le, (hu.2.trans_le hkk).le⟩, hnodeN u hu⟩)
  have hαI : ContDiffOn ℝ ∞ (T.nodeRel m) (Ioo (T.pl.t ks) (T.pl.t (ks + 1))) :=
    hαS.mono fun u hu ↦ hIoom u hu
  have hαball : ∀ u ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)), T.nodeRel m u ∈ Metric.ball (0 : R2) Rf :=
    fun u hu ↦
    mem_ball_zero_iff.2 ((hαρ u ⟨hu.1.le, hu.2.le⟩).trans_le (by linarith))
  have hDlS : ∀ l ∈ Finset.range m, ContDiffOn ℝ ∞ (Dl l) (Ioo (T.pl.t ks) (T.pl.t (ks + 1))) := by
    intro l hl
    have hlm : l < m := Finset.mem_range.1 hl
    have htInl : ∀ u ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)), T.pl.tIn l ≤ u := fun u hu ↦
      (show T.pl.t (l - 1) ≤ T.pl.t ks from hsm.monotone (by omega)).trans hu.1.le
    rw [contDiffOn_euclidean]; intro c
    have h1 := (hcutS l hlm c).comp (contDiffOn_id.prodMk hαI) (fun u hu ↦
        ⟨⟨hu.1.le, hu.2.le⟩, hαball u hu⟩)
    have h2 := (hcutS l hlm c).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun u (hu : u ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1))) ↦
        ⟨⟨hu.1.le, hu.2.le⟩, Metric.mem_ball_self hRf⟩)
    refine (h1.sub h2).congr fun u hu ↦ ?_
    simp [hDl, ite_eq_left (htInl u hu)]
  have hsm' : T.pl.tIn m < s := lt_of_le_of_lt htInm hs.1
  have hcomp : ∀ (G : ℝ → R2), ContDiffOn ℝ ∞ G (Ioo (T.pl.t ks) (T.pl.t (ks + 1))) → ∀ c : Fin 2,
      (iteratedDerivWithin i G (Ici (T.pl.tIn m)) s) c =
        iteratedDerivWithin i (fun u ↦ G u c) (Icc a b) s := by
    intro G hG c
    rw [node_deriv_bound_s_pot_6_aux_iter_comp G (uniqueDiffOn_Ici _) hsm'.le i
      (((hG.of_le (by exact_mod_cast le_top)).contDiffAt
        (Ioo_mem_nhds hs.1 hs.2)).contDiffWithinAt) c,
      nodeRel_deriv_bound_s_pot_6_aux_iter_setIcc _ htIna hsab]
  have hev : ∀ (φ ψ : ℝ → ℝ), (∀ u ∈ Ioo a b, φ u = ψ u) →
      iteratedDerivWithin i φ (Icc a b) s = iteratedDerivWithin i ψ (Icc a b) s := by
    intro φ ψ h
    have hE : φ =ᶠ[𝓝[Icc a b] s] ψ :=
      Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hsab.1 hsab.2)) h
    exact hE.iteratedDerivWithin_eq (h s hsab)
  have hBP : ‖iteratedDerivWithin i Pst (Ici (T.pl.tIn m)) s‖ ≤
      2 * (((i : ℝ) + 3) ^ i * (4 * ((((i : ℝ) + 3) ^ i *
      (max (Est i 1) 0 + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        max (Est p (1 + q)) 0 * X ^ q) * (max 1 X) ^ i)) * ρb +
      ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p), 2 * ((((i : ℝ) + 3) ^ i * (max (Est p q) 0 +
        ∑ p' ∈ Finset.range p, ∑ q' ∈ Finset.Icc 1 (p - p'),
          max (Est p' (q + q')) 0 * X ^ q') * (max 1 X) ^ p)) * Yα ^ q) *
      (max 1 Yα) ^ i * Λ ^ i) := by
    have hPc : ∀ c : Fin 2, |(iteratedDerivWithin i Pst (Ici (T.pl.tIn m)) s) c| ≤
        ((i : ℝ) + 3) ^ i * (4 * ((((i : ℝ) + 3) ^ i *
      (max (Est i 1) 0 + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        max (Est p (1 + q)) 0 * X ^ q) * (max 1 X) ^ i)) * ρb +
      ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p), 2 * ((((i : ℝ) + 3) ^ i * (max (Est p q) 0 +
        ∑ p' ∈ Finset.range p, ∑ q' ∈ Finset.Icc 1 (p - p'),
          max (Est p' (q + q')) 0 * X ^ q') * (max 1 X) ^ p)) * Yα ^ q) *
      (max 1 Yα) ^ i * Λ ^ i := by
      intro c
      rw [hcomp Pst hPstS c, hev (fun u ↦ Pst u c) (fun u ↦
          T.vSt u (T.xc u + T.nodeRel m u) c - T.vSt u (T.xc u + 0) c)
        (fun u hu ↦ by
          have hu' := hIccI u ⟨hu.1.le, hu.2.le⟩
          have h0 : T.vSt u (T.xc u + 0) = 0 := by
            rw [add_zero]; exact hsteer0 u ⟨htk0.trans hu'.1.le, (hu'.2.trans_le hkk).le⟩
          have e : T.xc u + T.nodeRel m u = T.node m u := by simp [Tower.TowerData.nodeRel]
          rw [h0, e]; simp [hPst])]
      exact hTDst c s hsIcc
    have h0 := hPc 0; have h1 := hPc 1
    have := norm_le_abs_add_abs (iteratedDerivWithin i Pst (Ici (T.pl.tIn m)) s)
    linarith
  have hBD : ∀ l ∈ Finset.range m, ‖iteratedDerivWithin i (Dl l) (Ici (T.pl.tIn m)) s‖ ≤
      2 * (((i : ℝ) + 3) ^ i *
      (4 * AT l i 1 * ρb + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        2 * AT l p q * Yα ^ q) *
      (max 1 Yα) ^ i * Λ ^ i) := by
    intro l hl
    have hlm : l < m := Finset.mem_range.1 hl
    have htInl : ∀ u ∈ Ioo a b, T.pl.tIn l ≤ u := fun u hu ↦
      (show T.pl.t (l - 1) ≤ T.pl.t ks from hsm.monotone (by omega)).trans
        (hIccI u ⟨hu.1.le, hu.2.le⟩).1.le
    have hDc : ∀ c : Fin 2, |(iteratedDerivWithin i (Dl l) (Ici (T.pl.tIn m)) s) c| ≤
        ((i : ℝ) + 3) ^ i *
        (4 * AT l i 1 * ρb + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          2 * AT l p q * Yα ^ q) *
        (max 1 Yα) ^ i * Λ ^ i := by
      intro c
      rw [hcomp (Dl l) (hDlS l hl) c,
          hev (fun u ↦ Dl l u c) (fun u ↦
            (if T.pl.tIn l ≤ u then T.pl.uL l u (T.nodeRel m u) c else 0) -
        (if T.pl.tIn l ≤ u then T.pl.uL l u 0 c else 0)) (fun u hu ↦ by
          simp [hDl, ite_eq_left (htInl u hu)])]
      exact hTD l hlm c s hsIcc
    have h0 := hDc 0; have h1 := hDc 1
    have := norm_le_abs_add_abs (iteratedDerivWithin i (Dl l) (Ici (T.pl.tIn m)) s)
    linarith
  have hBY : ∀ l ∈ Finset.Ico m (ks + 2),
      ‖iteratedDerivWithin i (Yl l) (Ici (T.pl.tIn m)) s‖ ≤ By l := by
    intro l hl
    rw [← nodeRel_deriv_bound_s_pot_6_aux_iter_setIci (Yl l) hsm' (htk0.trans_lt hs.1) i]
    exact hyoung l hl
  exact nodeRel_deriv_bound_s_pot_6_aux_step (T.nodeRel m) Pst Dl Yl (Finset.range m)
      (Finset.Ico m (ks + 2)) htInm hder hPstS hDlS
    hyoungS i hs hBP hBD hBY

end SolutionConstruction
end Ring
end EulerBlowup
