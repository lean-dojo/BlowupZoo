/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import EulerBlowup.StageStep.GrowthTailRing.DressedCoeffs
import EulerBlowup.StageStep.StepRecordsR.Along
import EulerBlowup.StageStep.NextStage.CentreRows
import EulerBlowup.TowerData.CentreWeight

public import EulerBlowup.StageStep.StageFamily.StageSystem.Landing

/-!
# The window amplitude and the stage members

A run that agrees with the window run enters the manoeuvre at the window time with the window
amplitude (`aman_of_window_of_agree`, `aman_of_window`), and every control member gives a member of
the ring stage family (`stageMember_of_Lr`). The window run, the landing and the extension of the
stage system are in `EulerBlowup.StageStep.StageFamily.StageSystem.Landing`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section StageFamily
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- Two functions continuous on `[a, m]` that agree on `[a, m)` also agree at `m`. -/
private theorem aman_of_window_aux_limit {V : Type*} [TopologicalSpace V] [T2Space V] {f g' : ℝ → V}
    {a m : ℝ} (ham : a < m)
    (hf : ContinuousOn f (Icc a m)) (hg : ContinuousOn g' (Icc a m))
    (h : ∀ u, a ≤ u → u < m → f u = g' u) : f m = g' m := by
  have hE : EqOn f g' (Icc a m) :=
    Set.EqOn.of_subset_closure
      (fun u hu ↦ h u (And.left hu) (And.right hu)) hf hg Ico_subset_Icc_self
      (by rw [closure_Ico ham.ne])
  exact hE ⟨ham.le, le_rfl⟩

/-- A nonzero pinned child slope forces a nonzero pairing `⟪ξ_{k+1}^⊥, ξ_k⟫`. -/
private theorem aman_of_window_aux_level_of_pin (Tr : TowerData g κc Pr) (k : ℕ)
    (u x : ℝ) (hx : x ≠ 0)
    (hpin : Tr.pl.childC k u = x) :
    inner ℝ (perp (Tr.pl.xiN (k + 1) u)) (Tr.pl.xiN k u) ≠ 0 := by
  intro h0
  apply hx
  rw [← hpin]
  unfold Tower.TowerData.childC
  simp only [inner_smul_right, h0, mul_zero, div_zero]

/-- The steering angle of a partial run is differentiable at every time in `(0, t₁)`. -/
theorem aman_of_window_aux_diffAt {pde : PDEIface g κc Pr} {K' : KOp}
    {T T' : TowerData g κc Pr} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {β Λ a t₁ : ℝ}
    (h : T.IsPartialRun pde K' T' k c β Λ a t₁)
    (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < t₁) : DifferentiableAt ℝ T'.pl.ψ u := by
  have hsm : ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 t₁) := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ((hsm.differentiableOn (by simp)) u ⟨hu0.le, hu1.le⟩).differentiableAt
      (Icc_mem_nhds hu0 hu1)

/-- Towers whose planar parts agree through stage `k` have the same centre weights for the layers
`m ≤ k`. -/
theorem aman_of_window_aux_cwt (T T' : TowerData g κc Pr) (k : ℕ) (Cg : ℝ → ℝ)
    (hSR : T.StateRed Cg k) (hA : T.pl.AgreesUpTo T'.pl k)
    (m : ℕ) (hm : m ≤ k) (t : ℝ) : T'.cwt m t = T.cwt m t := by
  refine TowerData.cwt_congr_of_slow T' T m t fun hm0 ↦ ?_
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  have hj : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  have hP : T'.pl.P m = T.pl.P m := (hA.params m hm).1
  have hms : T'.pl.manStart m = T.pl.manStart m := (hA.times m hm).2
  have hman := hSR.man_mem m hm1 hm
  have htm : T.pl.t m ≤ T.pl.t k := hSR.t_mono.monotoneOn (by simpa using hm) (by simp) hm
  have hmsk : T.pl.manStart m ≤ T.pl.t k := hman.2.le.trans htm
  have hN : ∀ j, j ≤ k → T'.pl.N j = T.pl.N j := fun j hj ↦ by
    unfold Tower.TowerData.N; rw [(hA.params j hj).1, hA.base]
  have hAg : T'.pl.Agrad (m - 1) (T.pl.manStart m) = T.pl.Agrad (m - 1) (T.pl.manStart m) := by
    have hPj : T'.pl.P (m - 1) = T.pl.P (m - 1) := (hA.params (m - 1) (by omega)).1
    have htIn : T'.pl.tIn (m - 1) = T.pl.tIn (m - 1) := by
      unfold Tower.TowerData.tIn; exact (hA.times (m - 1 - 1) (by omega)).1
    have htIn_le : T.pl.tIn (m - 1) ≤ T.pl.t k := by
      unfold Tower.TowerData.tIn
      exact hSR.t_mono.monotoneOn (show m - 1 - 1 ∈ {i | i ≤ k} by simp; omega)
          (show k ∈ {i | i ≤ k} by simp) (by omega)
    have hxiN : T'.pl.xiN (m - 1) (T.pl.manStart m) = T.pl.xiN (m - 1) (T.pl.manStart m) := by
      unfold Tower.TowerData.xiN
      by_cases h0 : m - 1 = 0
      · simp [h0, hA.control _ hmsk]
      · simp [h0, (hA.fields (m - 1) (by omega) _ hmsk).2.2.2]
    have hxi : T'.pl.xi (m - 1) (T.pl.manStart m) = T.pl.xi (m - 1) (T.pl.manStart m) := by
      unfold Tower.TowerData.xi; rw [hN (m - 1) (by omega), hxiN]
    have hTh : T'.pl.Theta (m - 1) (T.pl.manStart m) = T.pl.Theta (m - 1) (T.pl.manStart m) := by
      unfold Tower.TowerData.Theta Tower.TowerData.ramp Tower.TowerData.growth
      rw [hA.base, hPj, htIn, (hA.kin (m - 1) (by omega) (T.pl.tIn (m - 1)) htIn_le _ hmsk).2]
      by_cases h0 : m - 1 = 0
      · simp [h0]
      · rw [ite_eq_right h0, ite_eq_right h0, hN (m - 1 - 1) (by omega)]
    unfold Tower.TowerData.Agrad; rw [hTh, hxi]
  have hψ0 : T'.pl.psi0 (m - 1 + 1) = T.pl.psi0 (m - 1 + 1) := by
    rw [hj]; unfold Tower.TowerData.psi0; rw [hP]
  rw [TowerData.slow_congr T' T (m - 1) hψ0 (by rw [hj, hms]) (by rw [hj, hms, hAg])]

/-- A run that agrees with the window run before its manifold start enters the next stage at the
window time with the window amplitude. -/
theorem aman_of_window_of_agree
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (pn : LayerParams) (Λ₂ : ℝ)
    (c₀ : Tower.ControlMember Tower.flatScheme) (W : TowerData g κc Pr) (tW : ℝ)
    (hW : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K W k c₀ pn.β pn.Λ pn.aPrev tW)
    (hmsW : W.pl.manStart (k + 1) = tW)
    (hrecW : ∀ s ∈ Ico (T.pl.t k) tW, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En
      T W k s ∧ StageCarried Cn T W k s ∧
      (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(W.nbg (k + 1) s).kappaC t| ≤ 2 * κc))
    (haW : pn.aPrev = W.pl.frakAman k)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ₂ pn.aPrev t₁)
    (hrec : ∀ s ∈ Ico (T.pl.t k) (T'.pl.manStart (k + 1)), s ≤ t₁ →
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
      StageCarried Cn T T' k s ∧
      (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(T'.nbg (k + 1) s).kappaC t| ≤ 2 * κc))
    (hms : T'.pl.manStart (k + 1) ≤ t₁)
    (hagree : 0 < T.pl.steerSched (k + 1) →
      (∀ (c' : Tower.ControlMember Tower.flatScheme) (Tr : TowerData g κc Pr) (Λ' t : ℝ),
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K Tr k c' pn.β Λ' pn.aPrev t →
        t ≤ Tr.pl.manStart (k + 1) →
        Evolution.NotLandedBefore Tr k c' t) →
      ∀ τ, T.pl.t k ≤ τ → τ < tW → τ < T'.pl.manStart (k + 1) → Evolution.RunsAgreeUpTo W T' k τ) :
    T'.pl.manStart (k + 1) = tW ∧ pn.aPrev = T'.pl.frakAman k := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have hSR := hD.state.1
  have hmonoOn : MonotoneOn T.pl.t {i | i ≤ k} := hSR.t_mono.monotoneOn
  have hmono : T.pl.t (k - 1) ≤ T.pl.t k := hmonoOn (by simp) (by simp) (Nat.sub_le k 1)
  have ht0 : 0 ≤ T.pl.t k := sfR_book_aux_t_nonneg hSR k le_rfl
  have hsteer : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  obtain ⟨hagW, hstW, -, hltW', haPW⟩ := stageSystemR_window_aux_pr hW
  obtain ⟨hagT, hstT, -, hlt', haPT⟩ := stageSystemR_window_aux_pr hrun
  have hltW : T.pl.t k < tW := by rw [← hmsW]; exact hltW'
  set m' := T'.pl.manStart (k + 1) with hm'
  have hX : Tower.TowerData.entryXOf (k + 1) = 1 := by
    unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hψeq : T'.pl.psi0 (k + 1) = W.pl.psi0 (k + 1) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hstW, hstT, haPW, haPT]
  have hψpos : 0 < W.pl.psi0 (k + 1) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hstW]
    exact mul_pos hsteer (Real.rpow_pos_of_pos (W.pl.P (k + 1)).aPrev_pos _)
  have hpinne : Tower.TowerData.entryXOf (k + 1) * W.pl.psi0 (k + 1) ≠ 0 := by
    rw [hX, one_mul]; exact hψpos.ne'
  have hNL : ∀ (c' : Tower.ControlMember Tower.flatScheme) (Tr : TowerData g κc Pr) (Λ' t : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K Tr k c' pn.β Λ' pn.aPrev t →
      t ≤ Tr.pl.manStart (k + 1) → Evolution.NotLandedBefore Tr k c' t := by
    intro c' Tr Λ' t hr ht sv hsv
    have hϖ := stageSystemR_window_aux_varpiS_nonneg T Tr k c' _ _ _ _ hr hsteer
    have : Tr.pl.manStart (k + 1) ≤ Tr.pl.ofSlow k (sv + c'.D) := by
      unfold Tower.TowerData.ofSlow; have :=
        div_nonneg (by linarith [hsv.1, c'.pos] : 0 ≤ sv + c'.D) hϖ; linarith
    exact ht.trans this
  have hagree := hagree hsteer hNL
  have htInW1 : W.pl.tIn (k + 1) = T.pl.t k := by
    change W.pl.t (k + 1 - 1) = T.pl.t k; rw [Nat.add_sub_cancel]; exact (hagW.times k le_rfl).1
  have htInW0 : W.pl.tIn k = T.pl.t (k - 1) := (hagW.times (k - 1) (Nat.sub_le k 1)).1
  have htInT0 : T'.pl.tIn k = T.pl.t (k - 1) := (hagT.times (k - 1) (Nat.sub_le k 1)).1
  have hxiN_eq : ∀ u, T.pl.t k ≤ u → u < tW → u < m' →
      W.pl.xiN (k + 1) u = T'.pl.xiN (k + 1) u ∧ W.pl.xiN k u = T'.pl.xiN k u ∧
      W.pl.growth k u = T'.pl.growth k u := by
    intro u hku huW hu'
    obtain ⟨-, -, hkin, -⟩ := (hagree u hku huW hu').1
    have hX1 := (hkin (k + 1) (by omega) le_rfl u ⟨by rw [htInW1]; exact hku, le_rfl⟩).1
    have hX0 := (hkin k hk (by omega) u ⟨by rw [htInW0]; exact hmono.trans hku, le_rfl⟩).1
    have hR0 :=
      ((hkin k hk (by omega) u ⟨by rw [htInW0]; exact hmono.trans hku, le_rfl⟩).2 (W.pl.tIn k)
      ⟨le_rfl, by rw [htInW0]; exact hmono.trans hku⟩).2
    refine ⟨?_, ?_, ?_⟩
    · unfold Tower.TowerData.xiN; rw [ite_eq_right (by omega), ite_eq_right (by omega), funext hX1]
    · unfold Tower.TowerData.xiN; rw [ite_eq_right (by omega), ite_eq_right (by omega), funext hX0]
    · unfold Tower.TowerData.growth; rw [hR0, htInW0, htInT0]
  have hchildC : ∀ u, T.pl.t k ≤ u → u < tW → u < m' → W.pl.childC k u = T'.pl.childC k u := by
    intro u hku huW hu'
    obtain ⟨h1, h0, -⟩ := hxiN_eq u hku huW hu'
    unfold Tower.TowerData.childC; rw [hψeq, h1, h0]
  have hlevW : ∀ t' ∈ Icc (T.pl.t k) tW,
      inner ℝ (perp (W.pl.xiN (k + 1) t')) (W.pl.xiN k t') ≠ 0 := by
    intro t' ht'
    rcases ht'.2.lt_or_eq with hlt | heq
    · exact (Tower.stepFacts_suppliers_aux_sd_level (hrecW t' ⟨ht'.1, hlt⟩).1.2.1).ne'
    · have hpin : W.pl.childC k (W.pl.manStart (k + 1)) =
          Tower.TowerData.entryXOf (k + 1) * W.pl.psi0 (k + 1) :=
        hW.2.2.2.2.2.2.2.2.2.2.1 (le_of_eq hmsW)
      rw [hmsW, ← heq] at hpin
      exact aman_of_window_aux_level_of_pin W k t' _ hpinne hpin
  have hlevT : ∀ t' ∈ Icc (T.pl.t k) m',
      inner ℝ (perp (T'.pl.xiN (k + 1) t')) (T'.pl.xiN k t') ≠ 0 := by
    intro t' ht'
    rcases ht'.2.lt_or_eq with hlt | heq
    · exact (Tower.stepFacts_suppliers_aux_sd_level
          (hrec t' ⟨ht'.1, hlt⟩ (hlt.le.trans hms)).1.2.1).ne'
    · have hpin : T'.pl.childC k m' =
          Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1) := hrun.2.2.2.2.2.2.2.2.2.2.1 hms
      rw [hψeq, ← heq] at hpin
      exact aman_of_window_aux_level_of_pin T' k t' _ hpinne hpin
  have hcontW : ContinuousOn (W.pl.childC k) (Icc (T.pl.t k) tW) :=
    Evolution.childC_continuousOn K hK χ₀ hχ η T W b k hk pn c₀ tW hW hmono tW
      ⟨hltW.le, le_rfl⟩ hlevW
  have hcontT : ContinuousOn (T'.pl.childC k) (Icc (T.pl.t k) m') :=
    Evolution.childC_continuousOn K hK χ₀ hχ η T T' b k hk { pn with Λ := Λ₂ } c t₁ hrun hmono m'
      ⟨hlt'.le, hms⟩ hlevT
  have hmeq : m' = tW := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : W.pl.childC k m' = T'.pl.childC k m' :=
        aman_of_window_aux_limit hlt' (hcontW.mono (Icc_subset_Icc_right hlt.le)) hcontT
          (fun u hu hum ↦ hchildC u hu (hum.trans hlt) hum)
      have hpinT : T'.pl.childC k m' = Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1) :=
        hrun.2.2.2.2.2.2.2.2.2.2.1 hms
      have hltW : W.pl.childC k m' < Tower.TowerData.entryXOf (k + 1) * W.pl.psi0 (k + 1) :=
        hW.2.2.2.2.2.2.2.2.2.1 hk m' ⟨hlt'.le, hlt.le⟩ (by rw [hmsW]; exact hlt)
      rw [heq, hpinT, hψeq] at hltW; exact lt_irrefl _ hltW
    · have heq : W.pl.childC k tW = T'.pl.childC k tW :=
        aman_of_window_aux_limit hltW hcontW (hcontT.mono (Icc_subset_Icc_right hgt.le))
          (fun u hu huW ↦ hchildC u hu huW (huW.trans hgt))
      have hpinW : W.pl.childC k tW = Tower.TowerData.entryXOf (k + 1) * W.pl.psi0 (k + 1) := by
        have := hW.2.2.2.2.2.2.2.2.2.2.1 (le_of_eq hmsW); rwa [hmsW] at this
      have hltT : T'.pl.childC k tW < Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1) :=
        hrun.2.2.2.2.2.2.2.2.2.1 hk tW ⟨hltW.le, hgt.le.trans hms⟩ hgt
      rw [← heq, hpinW, ← hψeq] at hltT; exact lt_irrefl _ hltT
  refine ⟨hmeq, ?_⟩
  have hkinOf : ∀ (Tr : TowerData g κc Pr) (c' : Tower.ControlMember Tower.flatScheme) (Λ' t : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K Tr k c' pn.β Λ' pn.aPrev t →
      ∀ m, 1 ≤ m → m ≤ k + 1 → ∃ R : Layer.NodeRecipeKin κc (Tr.pl.P m).M (Tr.nbg m t),
        Tr.IsKinOnRing m t R := by
    intro Tr c' Λ' t hr m hm1 hm
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := hr
    obtain ⟨R, hR, -⟩ := hreal m hm1 hm
    exact ⟨R, hR⟩
  have htinW : ∀ m, m ≤ k + 1 → W.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    change W.pl.t (m - 1) ≤ T.pl.t k; rw [(hagW.times (m - 1) (by omega)).1]; exact hmonoOn
        (by simp; omega) (by simp) (by omega)
  have htinT : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    change T'.pl.t (m - 1) ≤ T.pl.t k; rw [(hagT.times (m - 1) (by omega)).1]; exact hmonoOn
        (by simp; omega) (by simp) (by omega)
  have hAW : ContinuousOn (W.pl.Agrad k) (Icc (T.pl.t k) tW) :=
    ((theoremHR_chain_at_aux_cont ht0 htinW hW.2.2.2.2.2.2.2.2.2.2.2.2.1
      (fun m hm1 hm ↦ ⟨(hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m hm1 hm).1,
        (hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m hm1 hm).2.1⟩)
      (hkinOf W c₀ pn.Λ tW hW)).1 k (by omega)).1
  have hAT : ContinuousOn (T'.pl.Agrad k) (Icc (T.pl.t k) tW) :=
    ((theoremHR_chain_at_aux_cont ht0 htinT hrun.2.2.2.2.2.2.2.2.2.2.2.2.1
      (fun m hm1 hm ↦ ⟨(hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m hm1 hm).1,
        (hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m hm1 hm).2.1⟩)
      (hkinOf T' c Λ₂ t₁ hrun)).1 k (by omega)).1.mono (Icc_subset_Icc_right (hmeq ▸ hms))
  have hbase : W.pl.base = T'.pl.base := hagW.base.trans hagT.base.symm
  have hP : ∀ m, m ≤ k → W.pl.P m = T'.pl.P m :=
    fun m hm ↦ (hagW.params m hm).1.trans (hagT.params m hm).1.symm
  have hN : ∀ m, m ≤ k → W.pl.N m = T'.pl.N m := by
    intro m hm; unfold Tower.TowerData.N; split_ifs with h0
    · rw [hbase]
    · rw [hP m hm]
  have hAeq : ∀ u, T.pl.t k ≤ u → u < tW → W.pl.Agrad k u = T'.pl.Agrad k u := by
    intro u hku huW
    obtain ⟨-, hx0, hg⟩ := hxiN_eq u hku huW (by rw [hmeq]; exact huW)
    have hTheta : W.pl.Theta k u = T'.pl.Theta k u := by
      unfold Tower.TowerData.Theta
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      unfold Tower.TowerData.ramp
      rw [hg, hN (k - 1) (by omega), htInW0, htInT0, hP k le_rfl]
    unfold Tower.TowerData.Agrad Tower.TowerData.xi
    rw [hTheta, hN k le_rfl, hx0]
  have hAm : W.pl.Agrad k tW = T'.pl.Agrad k tW := aman_of_window_aux_limit hltW hAW hAT hAeq
  rw [haW]
  unfold Tower.TowerData.frakAman
  rw [hmsW, ← hm', hmeq, hAm]

/-- A run that agrees with the window run enters the manoeuvre at the window time `tW` with the
window amplitude: `manStart(k + 1) = tW` and `aPrev = 𝔞_man`. -/
private theorem aman_of_window
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hηb : ∀ s ≥ 0, b.η s = η (s / g.R₀))
    (pn : LayerParams)
    (c₀ : Tower.ControlMember Tower.flatScheme) (W : TowerData g κc Pr) (tW : ℝ)
    (hW : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K W k c₀ pn.β pn.Λ pn.aPrev tW)
    (hBW : W.BaseOKRing Cn b) (hregW : W.RunRegular k tW)
    (hmsW : W.pl.manStart (k + 1) = tW)
    (hrecW : ∀ s ∈ Ico (T.pl.t k) tW, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En
      T W k s ∧ StageCarried Cn T W k s ∧
      (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(W.nbg (k + 1) s).kappaC t| ≤ 2 * κc))
    (haW : pn.aPrev = W.pl.frakAman k)
    (Γ : Evolution.StepConsts k)
    (hSFc : ∀ (c' : Tower.ControlMember Tower.flatScheme) (T'' : TowerData g κc Pr) (t₀ : ℝ),
      T.pl.t k ≤ t₀ → t₀ ≤ tW →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'' k c' pn.β pn.Λ pn.aPrev t₀ →
      T''.BaseOKRing Cn b → T''.RunRegular k t₀ →
      (∀ s ∈ Icc (T.pl.t k) t₀, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T''
        k s ∧ StageCarried Cn T T'' k s) →
      (T.pl.t k < t₀ → ∀ t ∈ Icc (T.pl.t k) t₀, |(T''.nbg (k + 1) t₀).kappaC t| ≤ 2 * κc) →
      Evolution.NotLandedBefore T'' k c' t₀ → Evolution.StepFactsCore K χ₀ hχ T T'' b k pn c' t₀ Γ)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cn b) (hreg : T'.RunRegular k t₁)
    (hrec : ∀ s ∈ Ico (T.pl.t k) (T'.pl.manStart (k + 1)), s ≤ t₁ →
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
      StageCarried Cn T T' k s ∧
      (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(T'.nbg (k + 1) s).kappaC t| ≤ 2 * κc))
    (hms : T'.pl.manStart (k + 1) ≤ t₁) :
    T'.pl.manStart (k + 1) = tW ∧ pn.aPrev = T'.pl.frakAman k := by
  have hk : 1 ≤ k := hD.hk
  have hSR := hD.state.1
  have hmonoOn : MonotoneOn T.pl.t {i | i ≤ k} := hSR.t_mono.monotoneOn
  have h01 : 0 ≤ T.pl.tIn 1 := by unfold Tower.TowerData.tIn; simp [hSR.t_zero]
  have htkpos : 0 < T.pl.t k := by
    have := hSR.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} by simp)
        (show k ∈ {i | i ≤ k} by simp) (by omega)
    rwa [hSR.t_zero] at this
  obtain ⟨hagW, -⟩ := stageSystemR_window_aux_pr hW
  obtain ⟨hagT, -⟩ := stageSystemR_window_aux_pr hrun
  refine aman_of_window_of_agree K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD pn pn.Λ
      c₀ W tW hW hmsW
    hrecW haW c T' t₁ hrun hrec hms (fun hsteer hNL τ hkτ hτW hτ' ↦ ?_)
  have hWτ := Tower.isPartialRun_restrict K hK χ₀ hχ η T W b k c₀ tW τ hW hmonoOn h01 ⟨hkτ, hτW.le⟩
    (aman_of_window_aux_diffAt hW τ (by linarith) hτW)
  have hTτ := Tower.isPartialRun_restrict K hK χ₀ hχ η T T' b k c t₁ τ hrun hmonoOn h01
      ⟨hkτ, hτ'.le.trans hms⟩
    (aman_of_window_aux_diffAt hrun τ (by linarith) (lt_of_lt_of_le hτ' hms))
  have hregWτ : W.RunRegular k τ := hregW.mono hτW.le
  have hregTτ : T'.RunRegular k τ := hreg.mono (hτ'.le.trans hms)
  have hΓW := hSFc c₀ W τ hkτ hτW.le hWτ hBW hregWτ
    (fun s hs ↦ ⟨(hrecW s ⟨hs.1, lt_of_le_of_lt hs.2 hτW⟩).1,
      (hrecW s ⟨hs.1, lt_of_le_of_lt hs.2 hτW⟩).2.1⟩)
    (hrecW τ ⟨hkτ, hτW⟩).2.2 (hNL c₀ W pn.Λ τ hWτ (by rw [hmsW]; exact hτW.le))
  have hΓT := hSFc c T' τ hkτ hτW.le hTτ hB hregTτ
    (fun s hs ↦ ⟨(hrec s ⟨hs.1, lt_of_le_of_lt hs.2 hτ'⟩ (hs.2.trans (hτ'.le.trans hms))).1,
      (hrec s ⟨hs.1, lt_of_le_of_lt hs.2 hτ'⟩ (hs.2.trans (hτ'.le.trans hms))).2.1⟩)
    (hrec τ ⟨hkτ, hτ'⟩ (hτ'.le.trans hms)).2.2 (hNL c T' pn.Λ τ hTτ hτ'.le)
  have hcwt : ∀ m, m ≤ k → ∀ t ∈ Icc 0 (min τ τ), W.cwt m t = T'.cwt m t := fun m hm t _ ↦ by
    rw [aman_of_window_aux_cwt T W k Cn hSR hagW m hm t,
        aman_of_window_aux_cwt T T' k Cn hSR hagT m hm t]
  refine (Evolution.members_agree_preCrossing Cn K hK χ₀ hχ η T W T' b hηb k pn c₀ c τ τ Γ hWτ
      hBW hΓW hTτ hB hΓT hcwt).1 τ (by simp) ?_
  intro sv hsv
  have hϖ := stageSystemR_window_aux_varpiS_nonneg T W k c₀ _ _ _ _ hW hsteer
  unfold Tower.TowerData.ofSlow; have := div_nonneg hsv.1.le hϖ; rw [hmsW]; linarith

end StageFamily

section StageLrChain

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext : ℝ)
  (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
    (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
  (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
  (hη : ReducedSystem.SteerCutoff η) (hηb : ∀ s ≥ 0, b.η s = η (s / g.R₀))
  (hlam : ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ),
    T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' t₁ →
    NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log ((T'.pl.P (k + 1)).N) ∧
    T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
    Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
    T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
    5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
  (CM : ℕ → ℝ)
  (hthr : RingThresholdHyps κc Pr K hK χ₀ hχ η NStar Cr Cn Cε En EnFloor b CM)
  (hhalf : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j →
    T'.gaugeL En j ≤ T'.gaugeL Cn j / 2)
  (hthrEn : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
    T'.pl.N j → NEn (T'.pl.P j).β ≤ T'.pl.N j)
  (hthrCd : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
    T'.pl.N j → NCd (T'.pl.P j).β ≤ T'.pl.N j)
  (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
  (hR : ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ),
    T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' t₁ →
    T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
    (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) →
    t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
      3.75 / (T.pl.steerSched (k + 1) *
        (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
    ∀ s ∈ Icc (T.pl.t k) t₁, (T'.pl.manStart (k + 1) ≤ s → aPrev' = T'.pl.frakAman k) →
    (∀ s' ∈ Icc (T.pl.t k) s, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
      s' ∧ StageCarried Cn T T' k s') →
    TowerEstimates.TowerData.ClassFacts T'.pl k s → WindowsEvalRing Cn T'.pl k s)
  (pn : LayerParams) (hpnβ : pn.β = βnext) (hpnΛ : pn.Λ = Λnext)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
  (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
    pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
  (hlamP : NStar pn.β ≤ pn.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn.N ∧
    T.pl.sigmaFlat k ≤ pn.N ^ (pn.β / 4) ∧ Real.exp 1 ≤ pn.N ∧
    T.pl.N k ≤ (Real.log pn.N / (2 * pn.β)) ^ (4 / (T.pl.P k).β) ∧
    5.07 * pn.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log pn.N)
  (c : Tower.ControlMember Tower.flatScheme)
  (hGF : ∀ (T' : TowerData g κc Pr) (t₁ : ℝ),
    T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁ →
    T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
    t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
      3.75 / (T.pl.steerSched (k + 1) *
        (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
    (∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev w →
      T'.RunRegular k w →
      (T'.pl.manStart (k + 1) ≤ w → 0 < T'.pl.varpiS k) → 0 < T'.pl.psi0 (k + 1) →
      T'.pl.psi0 (k + 1) ≤ 1 / 800 →
      (T'.pl.manStart (k + 1) ≤ w → T'.pl.slow k w ≤ 4) →
      (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) →
      (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
      StageWindowRing T k T' w →
      (T'.pl.manStart (k + 1) ≤ w →
        0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
          T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
          T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
            (T'.pl.manStart (k + 1)) ≤ 3 / 2) →
      (∀ s ∈ Icc (T.pl.t k) w, ContinuousOn (T'.nbg (k + 1) s).mu
        (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) →
      (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k w ≤ sv + c.D + 1 / 20) →
      (w < T'.pl.manStart (k + 1) → ∀ s ∈ Ioc (T.pl.t k) w,
        (0.9967 * T'.pl.sigmaFlat k ≤ (T'.nbg (k + 1) s).sigma κc ∧ (T'.nbg (k + 1) s).sigma κc ≤
          1.0032 * T'.pl.sigmaFlat k) ∧
        (∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
          T'.IsKinOnRing (k + 1) s R →
          (ContinuousOn R.ac (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ) ∧
            ContinuousOn R.bc (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) ∧
          ∀ u ∈ Icc (T.pl.t k) s, 0 < R.ac u ∧ R.ac u ≤ 1.32 ∧ 0 < R.bc u ∧
            (u ≤ T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc → R.ac u ≤ 3 / 2 ∧ |R.bc u| ≤ 3 / 2)) ∧
        (∀ u ∈ Icc (T.pl.t k) s,
          T'.pl.whatD (k + 1) u ≤ (0.32 / T'.pl.psi0 (k + 1)) * T'.pl.growth (k + 1) u ∧
          (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc ≤ u → 0.619 * T'.pl.growth (k + 1) u ≤
            T'.pl.whatD (k + 1) u)) ∧
        (∀ u ∈ Icc (T.pl.t k) s,
          1 ≤ T'.pl.growth (k + 1) u ∧ 0 ≤ T'.pl.whatD (k + 1) u ∧ T'.pl.whatD (k + 1) u ≤
            1.44 * T'.pl.growth (k + 1) u)) →
      ∃ C' : ℝ, 0 < C' ∧ C' < 1000 / T'.pl.psi0 (k + 1) ^ 2 ∧ T'.pl.H1m (k + 1) C' w) ∧
    (∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w → T'.pl.manStart (k + 1) ≤ w →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev w →
      T'.RunRegular k w →
      0 < T'.pl.varpiS k → 0 < T'.pl.psi0 (k + 1) → T'.pl.psi0 (k + 1) ≤ 1 / 800 →
      T'.pl.slow k w ≤ 4 →
      DressedManoeuvreRing T' k w t₁ →
      (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
      StageWindowRing T k T' w →
      (0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
        T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
        T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
          (T'.pl.manStart (k + 1)) ≤ 3 / 2) →
      (∀ s ∈ Icc (T.pl.t k) w, ContinuousOn (T'.nbg (k + 1) s).mu
        (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) →
      (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k w ≤ sv + c.D + 1 / 20) →
      ∀ u ∈ Icc (T'.pl.manStart (k + 1)) w, 0 < T'.pl.growth (k + 1) u ∧
      (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤ T'.pl.growth (k + 1) u) ∧
    (∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev w →
      T'.RunRegular k w →
      (T'.pl.manStart (k + 1) ≤ w → 0 < T'.pl.varpiS k) → 0 < T'.pl.psi0 (k + 1) →
      T'.pl.psi0 (k + 1) ≤ 1 / 800 →
      (T'.pl.manStart (k + 1) ≤ w → T'.pl.slow k w ≤ 4) →
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      (∀ s ∈ Icc (T.pl.t k) w, StageRecords
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s) →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w →
      (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) →
      (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
      StageWindowRing T k T' w →
      (T'.pl.manStart (k + 1) ≤ w →
        0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
          T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
          T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
            (T'.pl.manStart (k + 1)) ≤ 3 / 2) →
      (∀ s ∈ Icc (T.pl.t k) w, ContinuousOn (T'.nbg (k + 1) s).mu
        (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) →
      (∀ t ∈ Icc (T.pl.t k) w, |(T'.nbg (k + 1) w).kappaC t / (κc * T'.conjFactor (k + 1) t) - 1| ≤
        1e-6 ∧ |(T'.nbg (k + 1) w).kappaC t| ≤ 2 * κc) →
      (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k w ≤ sv + c.D + 1 / 20) →
      ∀ u ∈ Icc (T.pl.t k) w, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp pn.Λ) ∧
    (∀ w ∈ Icc (T.pl.t k) t₁,
      T.pl.t k < w →
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
      (∀ u ∈ Icc (T.pl.t k) w, T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤
        32 * (T'.pl.P (k + 1)).thetaPark) →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w) ∧
    (∀ w ∈ Icc (T.pl.t k) t₁,
      T.pl.t k < w →
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
      (∀ u ∈ Icc (T.pl.t k) w, T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤
        32 * (T'.pl.P (k + 1)).thetaPark) →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k w) ∧
    (∀ w ∈ Icc (T.pl.t k) t₁,
      T.pl.t k < w →
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      ∀ w' ∈ Ioc (T.pl.t k) w, ∫ t in (T'.nbg (k + 1) w').tIn..(T'.nbg (k + 1) w').τ,
        |(T'.nbg (k + 1) w').mu t| ≤ 1e-7))
include hK hχ hD hNR hη hηb hlam hthr hhalf hthrEn hthrCd hlogN4 hR hpnβ hpnΛ hpns hpa hlamP hGF

omit hη in
/-- Every control member gives a member of the ring stage family: a full stage run of `T` from stage
`k` with the records, carried bounds, dressed manoeuvre, slot bounds, layer proposition, growth
bounds, stage window, buoyancy bound and gain clause a little past its end. -/
theorem stageMember_of_Lr
    (hKfix : (sfRcDen g b)⁻¹ ∈ Kc.fixed ∧ (sfRcSig g b)⁻¹ ∈ Kc.fixed)
    (hINIT : ∃ T₀ : TowerData g κc Pr, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₀ k
      c pn.β pn.Λ pn.aPrev (T.pl.t k) ∧
      T₀.BaseOKRing Cn b ∧ T₀.RunRegular k (T.pl.t k) ∧ T₀.pl.manStart (k + 1) = T.pl.t k + 1)
    (c₀ : Tower.ControlMember Tower.flatScheme) (W : TowerData g κc Pr) (tW : ℝ)
    (hW : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K W k c₀ pn.β pn.Λ pn.aPrev tW)
    (hBW : W.BaseOKRing Cn b) (hregW : W.RunRegular k tW)
    (hmsW : W.pl.manStart (k + 1) = tW)
    (hrecW : ∀ s ∈ Ico (T.pl.t k) tW, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En
      T W k s ∧ StageCarried Cn T W k s ∧
      (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(W.nbg (k + 1) s).kappaC t| ≤ 2 * κc))
    (haW : pn.aPrev = W.pl.frakAman k)
    (hGROW : ∀ (T' : TowerData g κc Pr) (t₁ : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      T.pl.t k < t₁ →
      t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      (∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
        s ∧ StageCarried Cn T T' k s) →
      (∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
          ∀ s ∈ Icc (T.pl.t k) t₁, T'.pl.H1m (k + 1) C s) ∧
        (∃ CX : ℝ, 0 < CX ∧ CX ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
          ∀ s ∈ Icc (T.pl.t k) t₁,
          ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
            T'.IsKinOnRing (k + 1) s R →
            ∀ t ∈ Icc (T.pl.t k) s, Layer.PhaseRegimeRing g (R.X t) (T'.pl.P (k + 1)).M
              (T'.pl.P (k + 1)).gammaStar CX
              ((T'.pl.P (k + 1)).gammaStar * (T'.pl.P (k + 1)).ell))) :
    ∃ T' : TowerData g κc Pr, T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β
      pn.Λ pn.aPrev ∧ T'.BaseOKRing Cn b ∧
      T'.pl.t (k + 1) ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) ∧
      (T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev
        (T'.pl.t (k + 1)) ∧
        T'.RunRegular k (T'.pl.t (k + 1)) ∧
        ContDiffOn ℝ ∞ T'.pl.ψ (Icc (T.pl.t k) (T'.pl.t (k + 1))) ∧
        ContDiffOn ℝ ∞ T'.xc (Icc 0 (T'.pl.t (k + 1))) ∧
        T'.node (k + 2) (T'.pl.t (k + 1)) = T'.xc (T'.pl.t (k + 1)) ∧
        (∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
          ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)), T'.pl.H1m (k + 1) C s) ∧
        (∀ u ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)),
          T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤ 32 * (T'.pl.P (k + 1)).thetaPark) ∧
        (∀ u ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)), 0 < T'.pl.growth (k + 1) u) ∧
        (∃ CX : ℝ, 0 < CX ∧ CX ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
          ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)),
          ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
            T'.IsKinOnRing (k + 1) s R →
            ∀ t ∈ Icc (T.pl.t k) s, Layer.PhaseRegimeRing g (R.X t) (T'.pl.P (k + 1)).M
              (T'.pl.P (k + 1)).gammaStar CX
              ((T'.pl.P (k + 1)).gammaStar * (T'.pl.P (k + 1)).ell)) ∧
        ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)),
          StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
          StageCarried Cn T T' k s ∧
          T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) s ∧
          TowerEstimates.TowerData.ClassFacts T'.pl k s ∧
          (∃ (Cring : ℕ → ℝ) (εring : ℝ),
            RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c pn.β pn.Λ pn.aPrev s
            Cn Cε Cring εring ∧
            ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧ 2 * Cring m ≤ (T'.pl.P m).gauge (Cn (T'.pl.P m).β)) ∧
          StageExitRing T k T' s ∧
          (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m s) ∧
          (T'.pl.manStart (k + 1) ≤ s → DressedManoeuvreRing T' k s (T'.pl.t (k + 1))) ∧
          (T'.pl.manStart (k + 1) ≤ s →
            ∀ s' ∈ Icc 0 (T'.pl.slow k s), |T'.pl.realEps1 k s'| ≤ 0.0015 ∧ |T'.pl.realEps2 k s'| ≤
              0.0015 ∧ |T'.pl.realEps3 k s'| ≤ 0.0015 ∧ |T'.pl.realLam k s'| ≤ 3.2e-4 ∧
              |T'.pl.realEta k s'| ≤ 1e-10) ∧
          (T.pl.t k < s → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k s) ∧
          (T'.pl.manStart (k + 1) ≤ s → ∀ u ∈ Icc (T'.pl.manStart (k + 1)) s,
            0 < T'.pl.growth (k + 1) u ∧
            (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤ T'.pl.growth (k + 1) u) ∧
          (∀ u ∈ Icc (T.pl.t k) s, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp pn.Λ) ∧
            StageWindowRing T k T' s ∧
            (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
              |(T'.nbg (k + 1) s).kappaC t / (κc * T'.conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
              |(T'.nbg (k + 1) s).kappaC t| ≤ 2 * κc) ∧
          GwClause T T' k pn.Λ s) ∧
      (Tower.TowerData.landingFn Tower.flatScheme k (fun _ ↦ T'.pl) c.D = 0 →
        ∃ ε > 0, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev
          (T'.pl.t (k + 1) + ε) ∧
        ContDiffOn ℝ ∞ T'.pl.ψ (Icc (T.pl.t k) (T'.pl.t (k + 1) + ε)) ∧
        ContDiffOn ℝ ∞ T'.xc (Icc 0 (T'.pl.t (k + 1) + ε)) ∧
        T'.RunRegular k (T'.pl.t (k + 1) + ε) ∧
        ∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1) + ε),
          StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
          StageCarried Cn T T' k s ∧
          T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) s ∧
                  TowerEstimates.TowerData.ClassFacts T'.pl k s ∧
          (∃ (Cring : ℕ → ℝ) (εring : ℝ),
            RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c pn.β pn.Λ pn.aPrev s
            Cn Cε Cring εring ∧
            ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧ 2 * Cring m ≤ (T'.pl.P m).gauge (Cn (T'.pl.P m).β)) ∧
          StageExitRing T k T' s ∧
          (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m s) ∧
          (T'.pl.manStart (k + 1) ≤ s → DressedManoeuvreRing T' k s (T'.pl.t (k + 1) + ε)) ∧
          (T'.pl.manStart (k + 1) ≤ s →
            ∀ s' ∈ Icc 0 (T'.pl.slow k s), |T'.pl.realEps1 k s'| ≤ 0.0015 ∧ |T'.pl.realEps2 k s'| ≤
              0.0015 ∧ |T'.pl.realEps3 k s'| ≤ 0.0015 ∧ |T'.pl.realLam k s'| ≤ 3.2e-4 ∧
              |T'.pl.realEta k s'| ≤ 1e-10) ∧
          (T.pl.t k < s → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k s) ∧
          (T'.pl.manStart (k + 1) ≤ s → ∀ u ∈ Icc (T'.pl.manStart (k + 1)) s,
            0 < T'.pl.growth (k + 1) u ∧
            (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤ T'.pl.growth (k + 1) u) ∧
          (∀ u ∈ Icc (T.pl.t k) s, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp pn.Λ) ∧
            StageWindowRing T k T' s ∧
            (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
              |(T'.nbg (k + 1) s).kappaC t / (κc * T'.conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
              |(T'.nbg (k + 1) s).kappaC t| ≤ 2 * κc) ∧
          GwClause T T' k pn.Λ s) := by
  obtain ⟨hCM, henf, -, hnondeg, habs14⟩ := id hthr
  subst hpnβ hpnΛ
  obtain ⟨Γ, hSF, -⟩ := stepFactsR_along (hD := hD) (hNR := hNR) (hηb := hηb) (CM := CM)
      (hCM := hCM) (hnondeg := hnondeg)
    (habs14 := habs14) (hhalf := hhalf) (henf := henf) (hthrEn := hthrEn) (hlogN4 := hlogN4)
      (hKfix := hKfix)
    (pn := pn) (hpnβ := rfl) (hpnΛ := rfl) (hpns := hpns) (hpa := hpa) (hlam := hlamP) (c := c)
  obtain ⟨δ, hδ, hls⟩ := Evolution.local_step Cn K hK χ₀ hχ η T b hηb k pn c Γ
  have hPSI1 : ∀ (T' : TowerData g κc Pr) (t : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t →
      T'.BaseOKRing Cn b → T'.RunRegular k t →
      t ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      (∀ s ∈ Icc (T.pl.t k) t, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
        s ∧ StageCarried Cn T T' k s) →
      ∀ v ∈ Icc 0 t, |deriv T'.pl.ψ v| ≤ 1 :=
    fun T' t hr _ _ _ hrc ↦ psiDot_le_one_of_carried (hD := hD) (c := c) (T' := T') (t₁ := t)
      (hrun := hr) (w := t)
      (hw := ⟨hr.2.2.2.1, le_rfl⟩) (hrate := fun s hs ↦ ((hrc s ⟨hs.1, hs.2.le⟩).2).1.2.1)
  obtain ⟨ΓOf, hU, hSa, hSb, -⟩ := stepFactsR_suppliers (hD := hD) (hNR := hNR) (hηb := hηb)
      (CM := CM) (hCM := hCM) (hnondeg := hnondeg)
    (habs14 := habs14) (hhalf := hhalf) (henf := henf) (hthrEn := hthrEn) (hlogN4 := hlogN4)
      (hKfix := hKfix)
    (pn := pn) (hpnβ := rfl) (hpnΛ := rfl) (hpns := hpns) (hpa := hpa) (hlam := hlamP)
    (Dlo := Tower.flatScheme.u0) (Dhi := Tower.flatScheme.Dhi) (hDlo := le_rfl) (hDhi := le_rfl)
  have hSFc : ∀ (c' : Tower.ControlMember Tower.flatScheme) (T'' : TowerData g κc Pr) (t₀ : ℝ),
      T.pl.t k ≤ t₀ → t₀ ≤ tW →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'' k c' pn.β pn.Λ pn.aPrev t₀ →
      T''.BaseOKRing Cn b → T''.RunRegular k t₀ →
      (∀ s ∈ Icc (T.pl.t k) t₀, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T''
        k s ∧ StageCarried Cn T T'' k s) →
      (T.pl.t k < t₀ → ∀ t ∈ Icc (T.pl.t k) t₀, |(T''.nbg (k + 1) t₀).kappaC t| ≤ 2 * κc) →
      Evolution.NotLandedBefore T'' k c' t₀ →
      Evolution.StepFactsCore K χ₀ hχ T T'' b k pn c' t₀ (ΓOf (tW + 1)) := by
    intro c' T'' t₀ hk0 htW hr hB hrg hrc hkc hNL
    have hψ : ∀ v ∈ Icc 0 t₀, |deriv T''.pl.ψ v| ≤ 1 :=
      psiDot_le_one_of_carried (hD := hD) (c := c') (T' := T'') (t₁ := t₀) (hrun := hr) (w := t₀)
        (hw := ⟨hk0, le_rfl⟩)
        (hrate := fun s hs ↦ ((hrc s ⟨hs.1, hs.2.le⟩).2).1.2.1)
    have hroom : t₀ + (ΓOf (tW + 1)).r ≤ tW + 1 := by
      linarith [((hU.2 (tW + 1)).2.1 : (ΓOf (tW + 1)).r ≤ 1)]
    rcases eq_or_lt_of_le hk0 with h0 | hlt
    · subst h0
      exact (hSb c' T'' (tW + 1) c'.lo c'.le hr hB hrg hψ
          (hrc _ ⟨le_rfl, le_rfl⟩) hroom).1.toStepFactsCore
    · exact (hSa c' T'' t₀ (tW + 1) c'.lo c'.le hlt hr hB hrg
          hψ hrc hkc hNL hroom).1.toStepFactsCore
  have haman : ∀ (T' : TowerData g κc Pr) (t₁ : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      (∀ s ∈ Ico (T.pl.t k) (T'.pl.manStart (k + 1)), s ≤ t₁ →
        StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
        StageCarried Cn T T' k s ∧
        (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(T'.nbg (k + 1) s).kappaC t| ≤ 2 * κc)) →
      T'.pl.manStart (k + 1) ≤ t₁ → pn.aPrev = T'.pl.frakAman k :=
    fun T' t₁ hr hB hrg hrc hms ↦
      (aman_of_window (hD := hD) (hηb := hηb) (pn := pn) (c₀ := c₀) (W := W)
      (tW := tW) (hW := hW) (hBW := hBW) (hregW := hregW) (hmsW := hmsW) (hrecW := hrecW)
      (haW := haW) (Γ := ΓOf (tW + 1)) (hSFc := hSFc)
      (c := c) (T' := T') (t₁ := t₁) (hrun := hr) (hB := hB) (hreg := hrg) (hrec := hrc)
      (hms := hms)).2
  have hCH := hCH_of_chain_at K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k pn.β
      pn.Λ hD hNR hlam CM hthr hhalf hthrEn hthrCd hlogN4 hR pn rfl rfl hpa c hGF
  exact stageSystemR_extend (hD := hD) (c := c) (pn := pn) (hINIT := hINIT) (Γ := Γ)
      (hSF := hSF) (hPSI1 := hPSI1) (δ := δ) (hδ := hδ)
    (hSTEP := fun T' t₀ ηs h0 hle ht hr hB hrg hnode hms hsf hpre hpost ↦
      hls T' t₀ ηs h0 hle ht hr hB hD.base hrg hnode hms hsf (fun _ ↦ hD.self) hpre hpost)
    (hCH := hCH) (haman := haman) (hGROW := hGROW)

end StageLrChain
end Tower
end EulerBlowup.Ring
