/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.TowerEstimates.TheoremR.OrrStrain.TorqueFeed
import EulerBlowup.Evolution.PDE.BackgroundRows.Propagators
import EulerBlowup.StageStep.TheoremH.CentreRows.GrowingNode
import Mathlib.Analysis.Complex.ExponentialBounds

public import EulerBlowup.StageStep.TheoremH.ChainClosed
import CAS.CEGA
import EulerBlowup.StageStep.TheoremH.JetRow.PhaseCurvature
import EulerBlowup.StageStep.TheoremH.NodeRows.NodeBounds

/-!
# Rows 6, 7 and 9 and the stretching of a parked layer

In a row context the stage PDE row of a layer gives its size row (`pdeR_row6_sizes`), the force row
(`pdeR_row7_force`) and the site jet bounds `SiteJetBoundsRing` (`pdeR_row9_jets`). The stretching
rate of a node background is sharp against a `C¹` bound on the node segment (`nbg_mu_sharp_ring`),
and the accumulated stretching of a parked layer is at most `1e-7` (`mu_L1_small_parked_ring`). We
also prove `steerSiteJetsConstR_spec`, the defining property of `steerSiteJetsConstR`.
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

/-- At the parking time of a kinematic layer with `growth ≥ exp Λ`, the recipe has the selection dip
`HabSelDip` and reads off its gain `ReadsOffLambdaR`. -/
theorem pdeR_row6_sizes_birth_aux {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T' : TowerData g κc Pr)
    (m : ℕ) (s : ℝ)
    (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m s)) (hK : T'.IsKinOnRing m s R) (tv : ℝ)
    (htv : T'.pl.tIn m ≤ tv) (htm : T'.pl.t m ≤ s) (htin : T'.pl.tIn m ≤ T'.pl.t m)
    (hmono : MonotoneOn (T'.pl.growth m) (Icc tv (T'.pl.t m)))
    (hpark : T'.pl.whatD m (T'.pl.t m) = 0)
    (hΛ : Real.exp (T'.pl.P m).Λ ≤ T'.pl.growth m (T'.pl.t m)) :
    Layer.HabSelDip R tv (T'.pl.t m) 0 ∧ Layer.ReadsOffLambdaR (T'.pl.P m) R (T'.pl.t m) := by
  have hgr : ∀ t ∈ Icc (T'.pl.tIn m) s, R.growth t = T'.pl.growth m t := by
    intro t ht
    rw [← (Layer.Rtil_design R t).1]
    change R.Rtil t (T'.pl.tIn m) (e 0) 0 = T'.pl.Rhat m t (T'.pl.tIn m) (e 0) 0
    rw [hK.Rtil_eq (T'.pl.tIn m) ⟨le_rfl, ht.1.trans ht.2⟩ t ht]
  have hwd : R.whatDc (T'.pl.t m) = T'.pl.whatD m (T'.pl.t m) := by
    rw [← (Layer.Rtil_design R (T'.pl.t m)).2]
    change R.Rtil (T'.pl.t m) (T'.pl.tIn m) (e 0) 1 = T'.pl.Rhat m (T'.pl.t m) (T'.pl.tIn m) (e 0) 1
    rw [hK.Rtil_eq (T'.pl.tIn m) ⟨le_rfl, htin.trans htm⟩ (T'.pl.t m) ⟨htin, htm⟩]
  refine ⟨⟨⟨le_rfl, by norm_num⟩, fun s' t hs' hst ht ↦ ?_, by rw [hwd, hpark]⟩, ?_⟩
  · have hs'I : s' ∈ Icc (T'.pl.tIn m) s := ⟨htv.trans hs', (hst.trans ht).trans htm⟩
    have htI : t ∈ Icc (T'.pl.tIn m) s := ⟨htv.trans (hs'.trans hst), ht.trans htm⟩
    rw [sub_zero, one_mul, hgr s' hs'I, hgr t htI]
    exact hmono ⟨hs', hst.trans ht⟩ ⟨hs'.trans hst, ht⟩ hst
  · change Real.exp (T'.pl.P m).Λ ≤ R.growth (T'.pl.t m)
    rw [hgr (T'.pl.t m) ⟨htin, htm⟩]; exact hΛ

/-- Row 6 at a general letter: in a row context, the stage PDE row of layer `m` with letter `Cg`
above the threshold gives its size row with the same letter. -/
theorem pdeR_row6_sizes_at (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε
    En EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m) (hm1 : 1 ≤ m)
    (Cg : ℝ → ℝ) (hthrCg : NthrRingOf g K hK Pr (T'.pl.P m).β (Cg (T'.pl.P m).β)
      χ₀ hχ ≤ (T'.pl.P m).N)
    (hIF : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cg m ts) :
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cg m ts := by
  have hmk : m ≤ k := h.hm
  have hSR := h.hyps.state.1
  have hA : T.AgreesUpTo T' k := h.run.1
  have hS' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
    stateR_transport _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T T' k hA h.hyps.state
  have hSR' := hS'.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  have htk : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
  obtain ⟨_, _, -⟩ := hSR.beta_dyadic m m hm1 le_rfl hmk
  have hthr := hthrCg
  have hNprev : 0 < T'.pl.N (m - 1) := (h.burnin hm1).1
  have htin : T'.pl.tIn m ≤ T'.pl.t m :=
    le_trans (le_add_of_nonneg_right (inv_pos.2 hNprev).le) (h.ramp_in_era hm1)
  have htmk : T'.pl.t m ≤ T'.pl.t k :=
    hSR'.t_mono.monotoneOn (show m ∈ {i | i ≤ k} from hmk) (show k ∈
      {i | i ≤ k} from (le_rfl : k ≤ k)) hmk
  have hs : T'.pl.t m ≤ ts := htmk.trans (htk ▸ h.ts_mem.1)
  have hts1 : ts ≤ t₁ := h.ts_mem.2
  have hreal : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).realised T' m t₁ :=
    h.run.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m hm1 (by omega)
  have hNK : T'.NodeKinematics k t₁ := h.run.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htin_lt : T'.pl.tIn m < ts :=
    lt_of_lt_of_le (lt_of_lt_of_le
      (lt_add_of_pos_right _ (inv_pos.2 hNprev)) (h.ramp_in_era hm1)) hs
  have htIn0 : 0 ≤ T'.pl.tIn m := by
    have h0 : T'.pl.t 0 ≤ T'.pl.t (m - 1) :=
      hSR'.t_mono.monotoneOn (show 0 ∈ {i | i ≤ k} from Nat.zero_le k) (show m - 1 ∈ {i | i ≤ k} by
        change m - 1 ≤ k; omega) (Nat.zero_le _)
    rw [hSR'.t_zero] at h0
    exact h0
  have hreg : ∀ u ∈ Icc (T'.pl.tIn m) t₁,
      DifferentiableWithinAt ℝ (T'.node m) (Icc (T'.pl.tIn m) t₁) u :=
    fun u hu ↦ (hNK.nodes m (by omega) u hu (htIn0.trans hu.1)).differentiableWithinAt
  obtain ⟨R₀, hR₀, hθ, hω, hu, hσ, hΩ, hsm⟩ :=
    realisedAtRing_restrict K χ₀ T' m t₁ ts ⟨htin.trans hs, hts1⟩ htin_lt hreg hreal
  obtain ⟨tv, htv1, _, hburn3, hmono, -, hD0, hΛ, -⟩ := hS'.2.birth m hm1 hmk
  refine sizes_on_era_ring K hK χ₀ hχ T' Cg m ts hs hthr hIF ?_
  intro R hR
  have hcongr := layerR_congr_of_isKinOnRing K T' m ts (T'.pl.N (m - 1)) χ₀ R₀ R hR₀ hR
  obtain ⟨hHab, hReads⟩ := pdeR_row6_sizes_birth_aux T' m ts R hR tv htv1.le hs htin hmono hD0 hΛ
  have htmI : T'.pl.t m ∈ Icc (T'.pl.tIn m) ts := ⟨htin, hs⟩
  refine ⟨tv, 0, hHab, hReads, fun t ht htr ↦ ?_, (h.burnin hm1).2.2, h.ramp_in_era hm1,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR.Rtil_eq (T'.pl.tIn m) ⟨le_rfl, ht.1.trans ht.2⟩ t ht]
    exact hburn3 t ⟨ht.1, htr⟩
  · intro hle
    rw [← ((hcongr (T'.pl.t m) htmI 0).2.2.2.2.2.1 (T'.pl.t m) htmI)]
    exact hσ hle
  · intro hm t' ht'
    rw [hΩ hm t' ht', (hcongr t' ht' 0).2.2.2.2.2.2]
  · intro t' ht' x; rw [hθ t' ht' x, (hcongr t' ht' _).1]
  · intro t' ht' x; rw [hω t' ht' x, (hcongr t' ht' _).2.1]
  · intro t' ht' x; rw [hu t' ht' x, (hcongr t' ht' _).2.2.1]
  · intro t' ht'
    obtain ⟨h1, h2, h3⟩ := hsm t' ht'
    have e1 : Layer.gamLayer Pr (T'.pl.P m) R (T'.pl.N (m - 1)) t' =
        Layer.gamLayer Pr (T'.pl.P m) R₀ (T'.pl.N (m - 1)) t' :=
      funext fun x ↦ ((hcongr t' ht' x).1).symm
    have e2 : Layer.omegaLayerR Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ t' =
        Layer.omegaLayerR Pr (T'.pl.P m) R₀ (T'.pl.N (m - 1)) χ₀ t' :=
          funext fun x ↦ ((hcongr t' ht' x).2.1).symm
    have e3 : Layer.vLayer K Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ t' =
        Layer.vLayer K Pr (T'.pl.P m) R₀ (T'.pl.N (m - 1)) χ₀ t' :=
      funext fun x ↦ ((hcongr t' ht' x).2.2.1).symm
    rw [e1, e2, e3]
    exact ⟨h1, h2, h3⟩

/-- Row 6: in a row context the stage PDE row of layer `m` gives its size row `sizes T' Cr m ts`. -/
theorem pdeR_row6_sizes (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En
    EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m) (hm1 : 1 ≤ m)
    (hIF : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr m ts) :
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr m ts := by
  have hmk : m ≤ k := h.hm
  have hSR := h.hyps.state.1
  have hA : T.AgreesUpTo T' k := h.run.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  have hP : T'.pl.P m = T.pl.P m := (hsc m hmk).2.2.1
  have hN : T'.pl.N m = T.pl.N m := (hsc m hmk).2.2.2.1
  obtain ⟨hβ0, hβ1, -⟩ := hSR.beta_dyadic m m hm1 le_rfl hmk
  have hCg : 0 < Cr (T.pl.P m).β := by
    have h1 := h.hyps.cg _ hβ0 hβ1
    have h2 : 0 < 8 / (T.pl.P m).β := by positivity
    linarith
  have hthrN : thr4RingOf g K hK Pr Cr χ₀ hχ (T.pl.P m).β ≤ T.pl.N m :=
    (nstarRing_spec _ Cr Kc _ _ hβ0 hβ1 hCg
      ((h.hyps.ndom _ hβ0 hβ1).1.trans (h.hyps.thr m hm1 hmk))).1
  have hNm : (T'.pl.P m).N = T'.pl.N m := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  refine pdeR_row6_sizes_at K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k βnext
      Λnext aPrevNext c t₁ ts m h hm1 Cr
    ?_ hIF
  rw [hNm, hN, hP]; exact (thr4RingOf_spec g K hK Pr Cr χ₀ hχ _ _ hthrN).1

/-- Row 7: in a row context, with the swirl sizes small against `Gbar0` and a regular run, layer `m`
satisfies the force row `forceOK` at `ts`. -/
theorem pdeR_row7_force (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En
    EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m) (hm1 : 1 ≤ m)
    (hH2 : T'.pl.H2m m ts)
    (hH1c : ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧ T.pl.H1m m C (T.pl.t m) ∧
      T.pl.H1m m (1.05 * C) (T.pl.t k))
    (hAflat : 1 ≤ T'.pl.Aflat4 m ∧ T'.pl.Aflat4 m ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β))
    (hNprev : T'.pl.N (m - 1) ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β))
    (hmuS : ∫ t in (T'.nbg m ts).tIn..(T'.nbg m ts).τ, |(T'.nbg m ts).mu t| ≤ 1e-7)
    (hthrκP : 12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) / g.r₀ +
        (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) +
          ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ
              0| * (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7)
    (hampwin : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.growth m u * (T'.pl.P m).thetaSeed ≤
      32 * (T'.pl.P m).thetaPark)
    (hreg : T'.RunRegular k t₁) : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' m ts := by
  have hmk : m ≤ k := h.hm
  have hSR := h.hyps.state.1
  have hA : T.AgreesUpTo T' k := h.run.1
  have hS' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
    stateR_transport _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T T' k hA h.hyps.state
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  have hP : T'.pl.P m = T.pl.P m := (hsc m hmk).2.2.1
  have hN : T'.pl.N m = T.pl.N m := (hsc m hmk).2.2.2.1
  obtain ⟨hβ0, hβ1, -⟩ := hSR.beta_dyadic m m hm1 le_rfl hmk
  have hCg : 0 < Cr (T.pl.P m).β := by
    have h1 := h.hyps.cg _ hβ0 hβ1
    have h2 : 0 < 8 / (T.pl.P m).β := by positivity
    linarith
  have hthrN : thr4RingOf g K hK Pr Cr χ₀ hχ (T.pl.P m).β ≤ T.pl.N m :=
    (nstarRing_spec _ Cr Kc _ _ hβ0 hβ1 hCg
      ((h.hyps.ndom _ hβ0 hβ1).1.trans (h.hyps.thr m hm1 hmk))).1
  have hNm : (T'.pl.P m).N = T'.pl.N m := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hCg' : 0 ≤ Cr (T'.pl.P m).β := by rw [hP]; exact hCg.le
  have hthr :
      Classical.choose (Layer.cnorm_good_forces_le_ring g K hK Pr (T'.pl.P m).β
        (Cr (T'.pl.P m).β) hCg') ≤
      (T'.pl.P m).N := by
    have h2 := (thr4RingOf_spec g K hK Pr Cr χ₀ hχ _ _ hthrN).2
    have hmax : max (Cr (T.pl.P m).β) 0 = Cr (T.pl.P m).β := max_eq_left hCg.le
    rw [hNm, hN]
    have key : ∀ (p' : LayerParams) (_ : p' = T.pl.P m) (x : ℝ) (hx : 0 ≤ x) (_ : x =
        max (Cr (T.pl.P m).β) 0),
        Classical.choose (Layer.cnorm_good_forces_le_ring g K hK Pr p'.β x hx) ≤ T.pl.N m := by
      intro p' hp' x hx hxe; subst hp'; subst hxe; exact h2
    exact key _ hP _ hCg' (by rw [hP]; exact hmax.symm)
  have hIF := pdeR_row4_interval_form K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T
      T' k βnext Λnext aPrevNext c t₁ ts m h hm1 hH2 hH1c hAflat hNprev hmuS hthrκP hampwin hreg
  obtain ⟨tv, -, -, hburn3, -⟩ := hS'.2.birth m hm1 hmk
  refine force_on_era_ring K hK T' Cr m ts hCg' hthr hIF ?_
  intro R hR
  refine ⟨fun t ht htr ↦ ?_, (h.burnin hm1).2.2⟩
  rw [hR.Rtil_eq (T'.pl.tIn m) ⟨le_rfl, ht.1.trans ht.2⟩ t ht]
  exact hburn3 t ⟨ht.1, htr⟩

/-- When the node of layer `m` keeps a positive ring radius, `exp (imu t)` equals the conjugation
factor. -/
private theorem pdeR_row9_jets_s_pot_3_aux_conj2 {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (m : ℕ) (τ : ℝ)
    (h0 : 0 ≤ T.pl.tIn m) (hτ : T.pl.tIn m < τ)
    (hder : ∀ u ∈ Icc (T.pl.tIn m) τ,
      HasDerivWithinAt (T.node m) (T.Vlt m u (T.nodeRel m u)) (Icc (T.pl.tIn m) τ) u)
    (hcont : ContinuousOn (fun u ↦ T.Vlt m u (T.nodeRel m u)) (Icc (T.pl.tIn m) τ))
    (hpos : ∀ u ∈ Icc (T.pl.tIn m) τ, 0 < g.rad (T.node m u)) :
    ∀ t ∈ Icc (T.pl.tIn m) τ, Real.exp ((T.nbg m τ).imu t) = T.conjFactor m t := by
  intro t ht
  have hxc : ∀ u ∈ Icc (T.pl.tIn m) τ, (T.nbg m τ).xc u = T.node m u := by
    intro u hu
    change T.node m (max (min u τ) (T.pl.tIn m)) + (u - max (min u τ) (T.pl.tIn m)) •
        derivWithin (T.node m) (Icc (T.pl.tIn m) τ) (max (min u τ) (T.pl.tIn m)) = T.node m u
    rw [min_eq_left hu.2, max_eq_left hu.1, sub_self, zero_smul, add_zero]
  have hnodeC : ContinuousOn (T.node m) (Icc (T.pl.tIn m) τ) :=
    fun u hu ↦ (hder u hu).continuousWithinAt
  have hAt : ∀ u ∈ Ioo (T.pl.tIn m) τ, HasDerivAt (T.node m) (T.Vlt m u (T.nodeRel m u)) u :=
    fun u hu ↦
    (hder u ⟨hu.1.le, hu.2.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  have hradC : ContinuousOn (fun s ↦ g.rad (T.node m s)) (Icc (T.pl.tIn m) τ) := by
    change ContinuousOn (fun s ↦ Ring3D.rr g.r₀ (T.node m s)) _
    unfold Ring3D.rr
    exact continuousOn_const.add
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp_continuousOn hnodeC)
  have hradAt : ∀ u ∈ Ioo (T.pl.tIn m) τ,
      HasDerivAt (fun s ↦ g.rad (T.node m s)) ((T.Vlt m u (T.nodeRel m u)) 1) u := by
    intro u hu
    have h1 : HasDerivAt (fun s ↦ (T.node m s) 1) ((T.Vlt m u (T.nodeRel m u)) 1) u := by
      have :=
        ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt).comp_hasDerivAt u
            (hAt u hu)
      exact this
    change HasDerivAt (fun s ↦ Ring3D.rr g.r₀ (T.node m s)) _ u
    unfold Ring3D.rr
    exact h1.const_add g.r₀
  have hFC : ContinuousOn (fun s ↦ Real.log (g.rad (T.node m s))) (Icc (T.pl.tIn m) τ) :=
    hradC.log fun u hu ↦ (hpos u hu).ne'
  have hF : ∀ u ∈ Ioo (T.pl.tIn m) τ,
      HasDerivAt (fun s ↦ Real.log (g.rad (T.node m s)))
        ((T.Vlt m u (T.nodeRel m u)) 1 / g.rad (T.node m u)) u :=
    fun u hu ↦ (hradAt u hu).log (hpos u ⟨hu.1.le, hu.2.le⟩).ne'
  have hf'C : ContinuousOn (fun u ↦ (T.Vlt m u (T.nodeRel m u)) 1 / g.rad (T.node m u))
      (Icc (T.pl.tIn m) τ) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp_continuousOn hcont).div hradC
      fun u hu ↦ (hpos u hu).ne'
  have hmu : ∀ u ∈ Ioo (T.pl.tIn m) τ, (T.nbg m τ).mu u =
      (T.Vlt m u (T.nodeRel m u)) 1 / g.rad (T.node m u) := by
    intro u hu
    have hev : (T.nbg m τ).xc =ᶠ[𝓝 u] T.node m :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hu.1 hu.2) fun w hw ↦ hxc w ⟨hw.1.le, hw.2.le⟩
    have hu0 : 0 < u := lt_of_le_of_lt h0 hu.1
    change (derivWithin (T.nbg m τ).xc (Ici 0) u) 1 / g.rad ((T.nbg m τ).xc u) = _
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hu0), hev.deriv_eq, (hAt u hu).deriv,
        hxc u ⟨hu.1.le, hu.2.le⟩]
  have hsubI : Icc (T.pl.tIn m) t ⊆ Icc (T.pl.tIn m) τ := Icc_subset_Icc le_rfl ht.2
  have hint : ∫ s in T.pl.tIn m..t, (T.nbg m τ).mu s =
      Real.log (g.rad (T.node m t)) - Real.log (g.rad (T.node m (T.pl.tIn m))) := by
    have hae : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), x ∈ Set.uIoc (T.pl.tIn m) t →
        (T.nbg m τ).mu x = (T.Vlt m x (T.nodeRel m x)) 1 / g.rad (T.node m x) := by
      rw [MeasureTheory.ae_iff]
      refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_) (Real.volume_singleton (a := t))
      have hx' : x ∈ Set.uIoc (T.pl.tIn m) t ∧
          ¬ (T.nbg m τ).mu x = (T.Vlt m x (T.nodeRel m x)) 1 / g.rad (T.node m x) := by grind
      obtain ⟨hxI, hne⟩ := hx'
      rw [Set.uIoc_of_le ht.1] at hxI
      rcases eq_or_lt_of_le hxI.2 with hxt | hxt
      · exact Set.mem_singleton_iff.mpr hxt
      · exact absurd (hmu x ⟨hxI.1, hxt.trans_le ht.2⟩) hne
    rw [intervalIntegral.integral_congr_ae hae]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hFC.mono hsubI)
      (fun x hx ↦ hF x ⟨hx.1, hx.2.trans_le ht.2⟩)
        ((hf'C.mono hsubI).intervalIntegrable_of_Icc ht.1)
  have himu : (T.nbg m τ).imu t = ∫ s in T.pl.tIn m..t, (T.nbg m τ).mu s := rfl
  rw [himu, hint, Real.exp_sub, Real.exp_log (hpos t ht), Real.exp_log (hpos _ ⟨le_rfl, hτ.le⟩)]
  rfl

/-- Row 9 in a row context: layer `m` satisfies the site jet bounds `SiteJetBoundsRing` with errors
`epsJRing Cε` at `ts`. -/
theorem pdeR_row9_jets (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En
    EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m)
    (hsz : 1 ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr m ts)
    (hbase0 : m = 0 → SiteJetBoundsRing T' (T'.epsJRing Cε) 0 ts)
    (hH1c : 1 ≤ m → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧
      T.pl.H1m m C (T.pl.t m) ∧ T.pl.H1m m (1.05 * C) (T.pl.t k))
    (hAflat : 1 ≤ m → 1 ≤ T'.pl.Aflat4 m ∧ T'.pl.Aflat4 m ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β))
    (hNprev : 1 ≤ m → T'.pl.N (m - 1) ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β))
    (hmuS : 1 ≤ m → ∫ t in (T'.nbg m ts).tIn..(T'.nbg m ts).τ, |(T'.nbg m ts).mu t| ≤ 1e-7)
    (hthrκP : 1 ≤ m → 12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) / g.r₀ +
        (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) +
          ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ
              0| * (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7)
    (hampwin : 1 ≤ m → ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.growth m u * (T'.pl.P m).thetaSeed ≤
      32 * (T'.pl.P m).thetaPark)
    (hreg : T'.RunRegular k t₁) :
    SiteJetBoundsRing T' (T'.epsJRing Cε) m ts := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · subst hm0
    exact hbase0 rfl
  have hrows : RowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr Cε Nrow NStar :=
    h.hyps.rows
  obtain ⟨-, hR1, -⟩ := hrows
  have hH2 : T'.pl.H2m m ts :=
    pdeR_row2_H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hm1
  have hst : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr m ts :=
    pdeR_row4_interval_form _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hm1 hH2
        (hH1c hm1) (hAflat hm1)
    (hNprev hm1) (hmuS hm1) (hthrκP hm1) (hampwin hm1) hreg
  obtain ⟨R, hKin, hAmp, Kc', hRH, hGl, hDress⟩ :
      ∃ R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m ts), T'.IsKinOnRing m ts R ∧
      Layer.AmpBound (T'.pl.P m) R ∧
        ∃ Kc' : Layer.S4Const, Layer.RecipeHyp (T'.pl.P m) R Kc' (T'.pl.N (m - 1))
          (Cr (T'.pl.P m).β) ∧
          Layer.S4GlobalHypRing (T'.nbg m ts) (T'.pl.P m) Kc' ∧ ∃ ε : ℝ, ε ≤ 1e-5 ∧
          Layer.DressHyp R ε := hst
  have hmk : m ≤ k := h.hm
  have hβpos : 0 < (T'.pl.P m).β := (T'.pl.P m).β_pos
  have hβle : (T'.pl.P m).β ≤ 1 / 80 := (T'.pl.P m).β_le
  have hAg := h.run.1
  have hPm : T'.pl.P m = T.pl.P m := (hAg.pl.params m hmk).1
  have htmEq : T'.pl.t m = T.pl.t m := (hAg.pl.times m hmk).1
  have hSR := h.hyps.state.1
  have hmonoT : ∀ a b', a ≤ b' → b' ≤ k → T.pl.t a ≤ T.pl.t b' := fun a b' hab hbk ↦
    (hSR.t_mono.le_iff_le (by simpa using hab.trans hbk) (by simpa using hbk)).2 hab
  have hNm : T'.pl.N m = (T'.pl.P m).N := by
    have : m ≠ 0 := by omega
    simp [Tower.TowerData.N, this]
  have hNmT : T.pl.N m = (T.pl.P m).N := by
    have : m ≠ 0 := by omega
    simp [Tower.TowerData.N, this]
  have hNrow : Nrow (T'.pl.P m).β ≤ T'.pl.N m := by
    have h1 := h.hyps.nrow (T.pl.P m).β (T.pl.P m).β_pos
    have h2 := h.hyps.thr m hm1 hmk
    have hNmT : T.pl.N m = (T.pl.P m).N := by linarith
    rw [hPm, hNm, hPm, ← hNmT]; exact h1.trans h2
  obtain ⟨hNprev, _, _⟩ := h.burnin hm1
  have htm : T'.pl.t m ≤ ts := by
    rw [htmEq]; exact (hmonoT m k hmk le_rfl).trans h.ts_mem.1
  have hramp : T'.pl.tIn m + (T'.pl.N (m - 1))⁻¹ ≤ ts := (h.ramp_in_era hm1).trans htm
  have htIn : T'.pl.tIn m ≤ ts := le_trans (by have := inv_nonneg.mpr hNprev.le; linarith) hramp
  have htIn0 : 0 ≤ T'.pl.tIn m := by
    change 0 ≤ T'.pl.t (m - 1)
    rw [(hAg.pl.times (m - 1) (by omega)).1, ← hSR.t_zero]
    exact hmonoT 0 (m - 1) (Nat.zero_le _) (by omega)
  have hcore : ∀ u ∈ Icc (T'.pl.tIn m) ts, HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (T'.xc u) :=
    fun u hu ↦
    h.core u ⟨htIn0.trans hu.1, hu.2⟩
  obtain ⟨-, -, -, hkt₁, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hNK, -⟩ := h.run
  have hins : T'.node m (T'.pl.tIn m) = T'.xc (T'.pl.tIn m) :=
    hNK.insert m hm1 (by omega) (htIn.trans h.ts_mem.2)
  have hLnC : T'.Lnode Cn m (T'.pl.tIn m) ts := by
    exact (h.carried ts ⟨h.ts_mem.1, le_rfl⟩).2.1 m hm1 (by omega)
  have hnodeRel : ‖T'.nodeRel m ts‖ ≤ T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
    have hd := hLnC.dist ts ⟨htIn, le_rfl⟩
    have habs := ((h.hyps.absRing m hm1 hmk).2.1).abs5R_drift.1
    have hNmT : T.pl.N m = (T.pl.P m).N := by linarith
    have hgCn : T'.gaugeL Cn m = Tower.gaugeP (Cn (T.pl.P m).β) (T.pl.N m) := by
      simp only [TowerData.gaugeL, Layer.LayerParams.gauge, Tower.gaugeP, hPm, hNmT]
    have hg0 : 0 ≤ T'.gaugeL Cn m := by
      rw [hgCn]; unfold Tower.gaugeP
      exact Real.rpow_nonneg (Real.log_nonneg (by
        rw [hNmT, ← hPm]
        exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hRH.gauge.N_ge)) _
    have hβ' : T'.betaL m = (T'.pl.P m).β := rfl
    rw [hβ'] at hd
    calc ‖T'.nodeRel m ts‖ ≤ T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m := hd
      _ ≤ T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by grind
  have hconj : Real.exp ((T'.nbg m ts).imu ts) = T'.conjFactor m ts := by
    have htInlt : T'.pl.tIn m < ts := lt_of_lt_of_le (by have := inv_pos.mpr hNprev; linarith) hramp
    have hts₁ := h.ts_mem.2
    refine pdeR_row9_jets_s_pot_3_aux_conj2 T' m ts htIn0 htInlt ?_ ?_ ?_ ts ⟨htIn, le_rfl⟩
    · exact fun u hu ↦ (hNK.nodes m (by omega) u ⟨hu.1, hu.2.trans hts₁⟩ (htIn0.trans hu.1)).mono
        (Icc_subset_Icc le_rfl hts₁)
    · exact (hNK.nodes_cont m (by omega)).mono (Icc_subset_Icc le_rfl hts₁)
    · intro u hu
      have hr0 := g.r₀_pos
      have hu0 : 0 ≤ u := htIn0.trans hu.1
      have huts : u ≤ ts := hu.2
      have hut₁ : u ≤ t₁ := huts.trans hts₁
      have hv := fun w (hw : w ∈ Icc 0 u) ↦
          (hNK.centre w ⟨hw.1, hw.2.trans hut₁⟩).mono (Icc_subset_Icc le_rfl hut₁)
      have hx0 : T'.xc 0 = 0 := by
        rw [hAg.site 0 (by rw [← hSR.t_zero]; exact hmonoT 0 k (Nat.zero_le _) le_rfl)];
            exact hSR.xc_zero
      have hxc_le : ‖T'.xc u‖ ≤ T'.dTot 0 u := by
        rcases eq_or_lt_of_le hu0 with h00 | hupos
        · rw [← h00, hx0, norm_zero]; change 0 ≤ ∫ w in (0 : ℝ)..0, ‖T'.xcDot w‖; simp
        have hsm : ContDiffOn ℝ 1 T'.xc (Icc 0 u) := by
          rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
              contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hupos)]
          refine ⟨fun w hw ↦ (hv w hw).differentiableWithinAt, by simp, ?_⟩
          have hdw := fun w (hw : w ∈ Icc 0 u) ↦ (hv w hw).derivWithin (uniqueDiffOn_Icc hupos w hw)
          have hdd : ∀ w ∈ Icc 0 u, derivWithin T'.xc (Icc 0 u) w = T'.xcDot w := by
            intro w hw
            rw [hdw w hw]
            rcases lt_or_eq_of_le (hw.2.trans hut₁) with hwlt | hweq
            · have h1 := hNK.centre w ⟨hw.1, hw.2.trans hut₁⟩
              have hnh : Icc (0 : ℝ) t₁ =ᶠ[𝓝 w] Ici (0 : ℝ) := by
                have : Iio t₁ ∈ 𝓝 w := Iio_mem_nhds hwlt
                filter_upwards [this] with z hz
                simp only [eq_iff_iff, mem_Icc, mem_Ici, mem_Iio] at hz ⊢
                exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hz.le⟩⟩
              have h2 := h1.congr_set hnh
              exact (h2.derivWithin (uniqueDiffOn_Ici 0 w hw.1)).symm
            · subst hweq
              exact ((hNK.centre_at).derivWithin (uniqueDiffOn_Ici 0 _ hw.1)).symm
          have hcx : ContinuousOn T'.xcDot (Icc 0 u) :=
            hNK.centre_cont.mono (Icc_subset_Icc le_rfl hut₁)
          exact contDiffOn_zero.2 (hcx.congr hdd)
        exact (Tower.site_within_dTot T' u hu0 hx0 hsm).1
      have hdmono : T'.dTot 0 u ≤ T'.dTot 0 ts := by
        change (∫ w in (0 : ℝ)..u, ‖T'.xcDot w‖) ≤ ∫ w in (0 : ℝ)..ts, ‖T'.xcDot w‖
        have hc : ContinuousOn (fun w ↦ ‖T'.xcDot w‖) (Icc 0 ts) :=
          continuous_norm.comp_continuousOn (hNK.centre_cont.mono (Icc_subset_Icc le_rfl hts₁))
        exact intervalIntegral.integral_mono_interval le_rfl hu0 huts
          (Filter.Eventually.of_forall fun w ↦ norm_nonneg _)
            (hc.intervalIntegrable_of_Icc (hu0.trans huts))
      have hdtot : T'.dTot 0 ts ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 := by
        exact (h.carried ts ⟨h.ts_mem.1, le_rfl⟩).2.2.2.2.2.2.1
      have hk1 : 1 ≤ k := h.hyps.hk
      have hP1 : T'.pl.P 1 = T.pl.P 1 := (hAg.pl.params 1 hk1).1
      have hN1T : T.pl.N 1 = (T.pl.P 1).N := by simp [Tower.TowerData.N]
      have hN1' : T'.pl.N 1 = (T.pl.P 1).N := by simp [Tower.TowerData.N, hP1]
      have habs1 := ((h.hyps.absRing 1 le_rfl hk1).2.1).abs9_dtot
      have habsm := ((h.hyps.absRing m hm1 hmk).2.1).abs9_dtot
      have hKr : Kc.r₀ = g.r₀ := h.hyps.kgeom.1
      have key : ∀ (N β P : ℝ), Real.exp 1 ≤ N → 0 ≤ P → N ^ (-1 + 2 * β) * P ≤ g.r₀ →
          N ^ (-2 + 2 * β) * P ≤ g.r₀ / Real.exp 1 := by
        intro N β P hN hP hle
        have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hN
        have e1 : N ^ (-2 + 2 * β) = N ^ (-1 : ℝ) * N ^ (-1 + 2 * β) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
        rw [e1, mul_assoc, Real.rpow_neg_one, le_div_iff₀ (Real.exp_pos 1)]
        calc N⁻¹ * (N ^ (-1 + 2 * β) * P) * Real.exp 1 =
              (Real.exp 1 / N) * (N ^ (-1 + 2 * β) * P) := by
              ring
          _ ≤ 1 * g.r₀ := by
              apply mul_le_mul ((div_le_one hNpos).mpr hN) hle (by positivity) zero_le_one
          _ = g.r₀ := one_mul _
      have hlog1 : 1 ≤ Real.log (T.pl.N 1) := by
        obtain ⟨-, -, -, -, h5, h6⟩ := h.hyps.basesmall
        by_cases hr1 : 1 ≤ g.r₀
        · exact hr1.trans h6
        · push Not at hr1
          exact le_trans ((one_le_inv₀ hr0).mpr hr1.le) h5
      have hN1pos : 0 < T.pl.N 1 := by rw [hN1T]; unfold Layer.LayerParams.N; positivity
      have hNe1 : Real.exp 1 ≤ T.pl.N 1 := by
        rwa [← Real.log_le_log_iff (Real.exp_pos 1) hN1pos, Real.log_exp]
      have hg1 : T'.gaugeL Cn 1 = Tower.gaugeP (Cn (T.pl.P 1).β) (T.pl.N 1) := by
        simp only [TowerData.gaugeL, Layer.LayerParams.gauge, Tower.gaugeP, hP1, hN1T]
      have hg1nn : 0 ≤ T'.gaugeL Cn 1 := by
        rw [hg1]; unfold Tower.gaugeP; exact Real.rpow_nonneg (by linarith) _
      have hxc_small : ‖T'.xc u‖ ≤ g.r₀ / Real.exp 1 := by
        refine (hxc_le.trans (hdmono.trans hdtot)).trans ?_
        have hβ1 : T'.betaL 1 = (T.pl.P 1).β := by change (T'.pl.P 1).β = _; rw [hP1]
        rw [hβ1, hN1', ← hN1T]
        refine key _ _ _ hNe1 hg1nn ?_
        rw [hg1, ← hKr]; exact habs1
      have hNem : Real.exp 1 ≤ T.pl.N m := by rw [hNmT, ← hPm]; exact hRH.gauge.N_ge
      have hgm : T'.gaugeL Cn m = Tower.gaugeP (Cn (T.pl.P m).β) (T.pl.N m) := by
        simp only [TowerData.gaugeL, Layer.LayerParams.gauge, Tower.gaugeP, hPm, hNmT]
      have hgmnn : 0 ≤ T'.gaugeL Cn m := by
        rw [hgm]; unfold Tower.gaugeP; exact Real.rpow_nonneg
            (Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])) _
      have hrel_small : ‖T'.nodeRel m u‖ ≤ g.r₀ / Real.exp 1 := by
        have hd := hLnC.dist u ⟨hu.1, hu.2⟩
        have hβm : T'.betaL m = (T'.pl.P m).β := rfl
        rw [hβm] at hd
        refine hd.trans ?_
        rw [hNm, hPm, ← hNmT]
        refine key _ _ _ hNem hgmnn ?_
        rw [hgm, ← hKr]; exact habsm
      have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hnode_eq : T'.node m u = T'.nodeRel m u + T'.xc u := by unfold TowerData.nodeRel; abel
      have hc1 : |(T'.node m u) 1| ≤ ‖T'.nodeRel m u‖ + ‖T'.xc u‖ := by
        rw [hnode_eq]
        calc |(T'.nodeRel m u + T'.xc u) 1| ≤ ‖T'.nodeRel m u + T'.xc u‖ := by
              have := PiLp.norm_apply_le (T'.nodeRel m u + T'.xc u) 1;
                  rwa [Real.norm_eq_abs] at this
          _ ≤ ‖T'.nodeRel m u‖ + ‖T'.xc u‖ := norm_add_le _ _
      have hsum : ‖T'.nodeRel m u‖ + ‖T'.xc u‖ ≤ 2 * (g.r₀ / Real.exp 1) := by linarith
      have hlt : 2 * (g.r₀ / Real.exp 1) < g.r₀ := by
        rw [mul_div_assoc', div_lt_iff₀ (Real.exp_pos 1)]
        have := mul_lt_mul_of_pos_left he2 hr0
        linarith only [this]
      change 0 < Ring3D.rr g.r₀ (T'.node m u)
      unfold Ring3D.rr
      have := (abs_le.mp (hc1.trans hsum)).1
      linarith only [this, hlt]
  have hident : (∀ x, T'.pl.θL m ts x =
      Layer.gamLayer Pr (T'.pl.P m) R (T'.pl.N (m - 1)) ts (x - T'.nodeRel m ts)) ∧
      (∀ x, T'.pl.uL m ts x = Layer.vLayer K Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ ts
        (x - T'.nodeRel m ts)) ∧
      (∀ x, T'.pl.omL m ts x = Layer.omegaLayerR Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ ts
        (x - T'.nodeRel m ts)) := by
    obtain ⟨R₀, hKin₀, tv, -, -, -, hθ, hom, hu, -⟩ := hsz hm1
    have hcg := layerR_congr_of_isKinOnRing K T' m ts (T'.pl.N (m - 1)) χ₀ R₀ R hKin₀ hKin
        ts ⟨htIn, le_rfl⟩
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [hθ ts ⟨htIn, le_rfl⟩ x, (hcg _).1]
    · rw [hu ts ⟨htIn, le_rfl⟩ x, (hcg _).2.2.1]
    · rw [hom ts ⟨htIn, le_rfl⟩ x, (hcg _).2.1]
  have hOm : |T'.pl.Omega m ts| ≤ 3.3 * T'.pl.sigmaFlat m := by
    have hcar := (h.carried ts ⟨h.ts_mem.1, le_rfl⟩).1
    have hL := ((hcar.1).2.2.1 m hm1 hmk).1
    exact hL.Omega_le ts ⟨htIn, le_rfl⟩ htm
  have htInEq : T'.pl.tIn m = T.pl.tIn m := (hAg.pl.times (m - 1) (by omega)).1
  have htInk : T.pl.tIn m ≤ T.pl.t k := hmonoT (m - 1) k (by omega) le_rfl
  have htmk : T.pl.t m ≤ T.pl.t k := hmonoT m k hmk le_rfl
  have hbirth : Real.exp (T'.pl.P m).Λ ≤ T'.pl.growth m (T'.pl.t m) := by
    have hR := (hAg.pl.kin m hmk (T.pl.tIn m) htInk (T.pl.t m) htmk).2
    have hgr : T'.pl.growth m (T'.pl.t m) = T.pl.growth m (T.pl.t m) := by
      unfold Tower.TowerData.growth; rw [htmEq, htInEq, hR]
    have hb : Real.exp (T.pl.P m).Λ ≤ T.pl.growth m (T.pl.t m) := by
      (obtain ⟨tv, -, -, -, -, -, -, hb, -⟩ := h.hyps.state.2.birth m hm1 hmk; exact hb)
    rw [hPm, hgr]; exact hb
  have hW3 : 3.2 ≤ T'.pl.psi0 m * ‖T'.pl.xiN m (T'.pl.t m)‖ := by
    have hw := (hSR.W3_stretch m hm1 hmk).1
    have hX := (hAg.pl.fields m hmk (T.pl.t m) htmk).2.2.2
    have hxi : T'.pl.xiN m (T'.pl.t m) = T.pl.xiN m (T.pl.t m) := by
      rw [htmEq]
      have hm0 : m ≠ 0 := by omega
      simp only [Tower.TowerData.xiN, hm0, ↓reduceIte, hX]
    have hψ : T'.pl.psi0 m = T.pl.psi0 m := by unfold Tower.TowerData.psi0; rw [hPm]
    rw [hxi, hψ]; exact hw
  have htInm : T'.pl.tIn m ≤ T'.pl.t m :=
    le_trans (by have := inv_nonneg.mpr hNprev.le; linarith) (h.ramp_in_era hm1)
  have hG4 : 4 ≤ T'.pl.gaugeJ Cr m := by
    have hlog := h.logN4 m hm1 (by omega)
    have hCr1 : 1 ≤ Cr (T'.pl.P m).β := by
      have := h.hyps.cg (T'.pl.P m).β hβpos hβle
      have : 0 < 8 / (T'.pl.P m).β := by positivity
      linarith
    have hgJ : T'.pl.gaugeJ Cr m = Real.log (T'.pl.N m) ^ Cr (T'.pl.P m).β := by rfl
    rw [hgJ]
    calc (4 : ℝ) ≤ Real.log (T'.pl.N m) := hlog
      _ = Real.log (T'.pl.N m) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log (T'.pl.N m) ^ Cr (T'.pl.P m).β :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hCr1
  obtain ⟨hνΘ, hσ⟩ := pdeR_row9_jets_s_pot_10_aux_gauges T' Cr m ts hm1 R hKin hAmp hRH.gauge hNm
      htInm htm hNprev
    (h.ramp_in_era hm1) hbirth hW3 hG4
  have hLn : T'.Lnode Cn m ts ts :=
    { vel := fun htm' u hu ↦ hLnC.vel htm' u ⟨htIn.trans hu.1, hu.2⟩
      vel_normal := fun htm' u hu ↦ hLnC.vel_normal htm' u ⟨htIn.trans hu.1, hu.2⟩
      vel_normal_fine := fun htm' u hu ↦ hLnC.vel_normal_fine htm' u ⟨htIn.trans hu.1, hu.2⟩
      sep_normal := fun u hu h1 ↦ hLnC.sep_normal u ⟨htIn.trans hu.1, hu.2⟩ h1
      sep := fun u hu h1 ↦ hLnC.sep u ⟨htIn.trans hu.1, hu.2⟩ h1
      dist := fun u hu ↦ hLnC.dist u ⟨htIn.trans hu.1, hu.2⟩ }
  have hslack : T'.gaugeL Cn m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4) := by
    have habs := ((h.hyps.absRing m hm1 hmk).2.1).abs5R_drift.1
    have hgCn : T'.gaugeL Cn m = Tower.gaugeP (Cn (T.pl.P m).β) (T.pl.N m) := by
      simp only [TowerData.gaugeL, Layer.LayerParams.gauge, Tower.gaugeP, hPm, hNmT]
    have hNTpos : 0 < T.pl.N m := by rw [hNmT]; unfold Layer.LayerParams.N; positivity
    rw [hgCn, hNm, hPm, ← hNmT]
    have e : T.pl.N m ^ (-2 + 9 * (T.pl.P m).β / 4) =
        T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.pl.N m ^ ((T.pl.P m).β / 4) := by
      rw [← Real.rpow_add hNTpos]; congr 1; ring
    rw [e] at habs
    exact le_of_mul_le_mul_left habs (Real.rpow_pos_of_pos hNTpos _)
  exact hR1 T' Cn m ts ts R Kc' hm1 hβpos hβle hNrow hNprev h.hyps.cn hslack ⟨htIn, le_rfl⟩ hramp
      hKin hRH hGl hAmp (hsz hm1)
    hDress hcore hins hnodeRel hconj hident.1 hident.2.1 hident.2.2 htm hOm hνΘ hσ hLn

/-- Points of the segment from `0` to `d` have norm at most `‖d‖`. -/
private theorem nbg_mu_sharp_ring_s_asm_6_aux_norm_le_of_mem_segment {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (d x : E) (hx : x ∈ segment ℝ (0 : E) d) : ‖x‖ ≤ ‖d‖ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  rw [smul_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  calc b * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ = ‖d‖ := one_mul _

/-- The stretching rate of a node background is the radial node velocity over the radius: if the
node moves with speed at most `b` and stays at distance `D` inside the ring radius,
`|mu u| ≤ b / D`. -/
private theorem nbg_mu_sharp_ring_s_nr_1_aux_core {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (m : ℕ) (τ' : ℝ)
    (htin0 : 0 ≤ T.pl.tIn m) {u : ℝ} (hu : u ∈ Icc (T.pl.tIn m) τ') {V : R2}
    (hnode : HasDerivWithinAt (T.node m) V (Icc (T.pl.tIn m) τ') u) {D : ℝ} (hD : 0 < D)
    (hin : ‖T.node m u‖ ≤ g.r₀ - D) {b : ℝ} (hb : ‖V‖ ≤ b) :
    |(T.nbg m τ').mu u| ≤ b / D := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hnv : ‖nodeVel (T.nbg m τ').xc u‖ ≤ b := by
    rcases eq_or_lt_of_le (hu.1.trans hu.2) with heq | hlt
    · have hcl : ∀ t : ℝ, max (min t τ') (T.pl.tIn m) = τ' := fun t ↦ by grind
      have hs : Icc (T.pl.tIn m) τ' = {τ'} := by rw [heq, Set.Icc_self]
      have hnot : ¬AccPt τ' (𝓟 ({τ'} : Set ℝ)) := by
        rw [accPt_iff_nhds]; push Not; exact ⟨Set.univ, Filter.univ_mem, fun y hy ↦ hy.2⟩
      have hxcc : (T.nbg m τ').xc = fun _ ↦ T.node m τ' := by
        funext t
        change T.node m (max (min t τ') (T.pl.tIn m)) + (t - max (min t τ') (T.pl.tIn m)) •
          derivWithin (T.node m) (Icc (T.pl.tIn m) τ') (max (min t τ') (T.pl.tIn m)) = T.node m τ'
        rw [hcl t, hs, derivWithin_zero_of_not_accPt hnot, smul_zero, add_zero]
      have : nodeVel (T.nbg m τ').xc u = 0 := by
        unfold nodeVel; rw [hxcc, derivWithin_fun_const]; rfl
      rw [this, norm_zero]; exact hb0
    · have hd' : HasDerivWithinAt (T.nbg m τ').xc V (Icc (T.pl.tIn m) τ') u :=
        hnode.congr (fun t ht ↦ pdeR_row12_Ljets_s_cyl_8_aux_nbg_xc_eq T m τ' ht)
          (pdeR_row12_Ljets_s_cyl_8_aux_nbg_xc_eq T m τ' hu)
      exact (backgroundRowsRing_above_s_unq_3_aux_nodeVel_le _ hlt htin0 hu hd').trans hb
  have hrc : D ≤ g.rc (T.nbg m τ').xc u := by
    change D ≤ g.rad ((T.nbg m τ').xc u)
    rw [pdeR_row12_Ljets_s_cyl_8_aux_nbg_xc_eq T m τ' hu]
    have h1 : |(T.node m u) 1| ≤ ‖T.node m u‖ := by
      have := PiLp.norm_apply_le (T.node m u) 1; rwa [Real.norm_eq_abs] at this
    have := abs_le.mp h1
    change D ≤ g.r₀ + (T.node m u) 1
    linarith [hin]
  have hrcpos : 0 < g.rc (T.nbg m τ').xc u := hD.trans_le hrc
  have h1 : |(nodeVel (T.nbg m τ').xc u) 1| ≤ b := (abs_apply_le_norm _ 1).trans hnv
  change |(nodeVel (T.nbg m τ').xc u) 1 / g.rc (T.nbg m τ').xc u| ≤ _
  rw [abs_div, abs_of_pos hrcpos]
  exact div_le_div₀ hb0 h1 hD hrc

/-- Mean value bound: a map with derivative at most `S` on the segment to `d` satisfies
`‖f d‖ ≤ ‖f 0‖ + S ‖d‖`. -/
private theorem nbg_mu_sharp_ring_s_nr_1_aux_meanValue (f : R2 → R2) (d : R2) (S : ℝ)
    (hS : ∀ x ∈ segment ℝ (0 : R2) d, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ S) :
    ‖f d‖ ≤ ‖f 0‖ + S * ‖d‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x hx ↦ (hS x hx).1)
      (fun x hx ↦ (hS x hx).2)
    (convex_segment (0 : R2) d) (left_mem_segment ℝ (0 : R2) d) (right_mem_segment ℝ (0 : R2) d)
  rw [sub_zero] at h
  calc ‖f d‖ = ‖f 0 + (f d - f 0)‖ := by congr 1; abel
    _ ≤ ‖f 0‖ + ‖f d - f 0‖ := norm_add_le _ _
    _ ≤ ‖f 0‖ + S * ‖d‖ := by linarith

/-- A `C¹` bound on a ball that contains the node offsets gives the same bound on the segments from
`0` to the node offsets. -/
theorem nbg_mu_sharp_ring_aux_hS_of_C1ball {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr)
    (m : ℕ) (a ts ρ S : ℝ)
    (hC1 : ∀ u ∈ Icc a ts, ∀ x ∈ Metric.closedBall (0 : R2) ρ,
      DifferentiableAt ℝ (T'.Vlt m u) x ∧ ‖fderiv ℝ (T'.Vlt m u) x‖ ≤ S)
    (hdist : ∀ u ∈ Icc a ts, ‖T'.nodeRel m u‖ ≤ ρ) :
    ∀ u ∈ Icc a ts, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
      DifferentiableAt ℝ (T'.Vlt m u) x ∧ ‖fderiv ℝ (T'.Vlt m u) x‖ ≤ S := by
  intro u hu x hx
  have hxρ : x ∈ Metric.closedBall (0 : R2) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (nbg_mu_sharp_ring_s_asm_6_aux_norm_le_of_mem_segment (T'.nodeRel m u) x hx).trans
        (hdist u hu)
  exact hC1 u hu x hxρ

/-- When the steering velocity vanishes at the centre, `Vlt m u 0` is the sum of the older layer
velocities there, and its norm is at most the sum of their norms. -/
theorem nbg_mu_sharp_ring_aux_Vlt_site {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (m : ℕ) (u : ℝ)
    (hst : T'.vStS u 0 = 0) :
    T'.Vlt m u 0 = ∑ i ∈ Finset.range m, T'.pl.uL i u 0 ∧ ‖T'.Vlt m u 0‖ ≤ ∑ i ∈ Finset.range m,
      ‖T'.pl.uL i u 0‖ := by
  have h : T'.Vlt m u 0 = ∑ i ∈ Finset.range m, T'.pl.uL i u 0 := by
    change T'.vStS u 0 + ∑ i ∈ Finset.range m, T'.pl.uL i u 0 = _
    rw [hst, zero_add]
  exact ⟨h, h ▸ norm_sum_le _ _⟩

/-- Sharp stretching rate of a node background: with a `C¹` bound `S` on the node segment,
`|mu u| ≤ (‖Vlt m u 0‖ + S ‖nodeRel m u‖) / (r₀ / 2)`. -/
theorem nbg_mu_sharp_ring {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T' : TowerData g κc Pr)
    (k m : ℕ) (a ts : ℝ)
    (hkin : T'.NodeKinematics k ts) (hm : m ≤ k + 1) (h0 : 0 ≤ T'.pl.tIn m) (ha : T'.pl.tIn m ≤ a)
    (hwf : (T'.nbg m ts).WellFormed)
    (S : ℝ) (hS : ∀ u ∈ Icc a ts, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
      DifferentiableAt ℝ (T'.Vlt m u) x ∧ ‖fderiv ℝ (T'.Vlt m u) x‖ ≤ S) :
    ∀ u ∈ Icc a ts, |(T'.nbg m ts).mu u| ≤ (‖T'.Vlt m u 0‖ + S * ‖T'.nodeRel m u‖) /
      (g.r₀ / 2) := by
  intro u hu
  have hue : u ∈ Icc (T'.pl.tIn m) ts := ⟨ha.trans hu.1, hu.2⟩
  have hu0 : 0 ≤ u := h0.trans hue.1
  have hnode := hkin.nodes m hm u hue hu0
  have hok : ‖(T'.nbg m ts).xc u‖ ≤ g.R₀ / 2 := hwf.node_ok u hue
  rw [pdeR_row12_Ljets_s_cyl_8_aux_nbg_xc_eq T' m ts hue] at hok
  have hR := g.R₀_le
  have hr := g.r₀_pos
  have hin : ‖T'.node m u‖ ≤ g.r₀ - g.r₀ / 2 := by linarith
  have hb := nbg_mu_sharp_ring_s_nr_1_aux_meanValue (T'.Vlt m u) (T'.nodeRel m u) S (hS u hu)
  exact nbg_mu_sharp_ring_s_nr_1_aux_core T' m ts h0 hue hnode (by positivity) hin hb

/-- From the background rows with constant `P`, the velocity `Vlt m u` has gradient at most `4 P²`
on the closed ball of radius `r` around the centre. -/
private theorem mu_L1_small_parked_ring_aux_C1ball {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (m : ℕ) (s : ℝ)
    (hwf : (T.nbg m s).WellFormed) {P : ℝ}
    (hC1 : ∀ u ∈ Icc (T.pl.tIn m) s, ∀ i : Fin 2,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) 1 (fun x ↦ (T.nbg m s).U u x i) ≤
        ENNReal.ofReal (P ^ 2))
    {r : ℝ} (hr : ∀ u ∈ Icc (T.pl.tIn m) s, ∀ x ∈ Metric.closedBall (0 : R2) r,
      ‖x - T.nodeRel m u‖ < 2 ∧ x - T.nodeRel m u ∈ Ring3D.halfPlane (3 * g.r₀ / 4)) :
    ∀ u ∈ Icc (T.pl.tIn m) s, ∀ x ∈ Metric.closedBall (0 : R2) r,
      DifferentiableAt ℝ (T.Vlt m u) x ∧ ‖fderiv ℝ (T.Vlt m u) x‖ ≤ 4 * P ^ 2 := by
  intro u hu x hx
  set B := T.nbg m s
  set nR := T.nodeRel m u
  set c : R2 := derivWithin (T.node m) (Icc (T.pl.tIn m) s) u
  set gU : R2 → R2 := B.U u
  set Uo : Set R2 := Ring3D.halfPlane (3 * g.r₀ / 4)
  have hUopen : IsOpen Uo := Ring3D.s_cyl_4_aux_ce_open _
  obtain ⟨hy2, hyU⟩ := hr u hu x hx
  have hmin : min u s = u := min_eq_left hu.2
  have hmax : max (min u s) (T.pl.tIn m) = u := by rw [hmin]; exact max_eq_left hu.1
  have hUz : ∀ z, gU z = T.Vlt m u (nR + z) - c := by
    intro z
    change T.Vlt m (min u s) (T.nodeRel m (max (min u s) (T.pl.tIn m)) + z) -
      derivWithin (T.node m) (Icc (T.pl.tIn m) s) (max (min u s) (T.pl.tIn m)) = _
    rw [hmax, hmin]
  have hV : T.Vlt m u = fun z ↦ gU (z - nR) + c := by cas
  have hsm := Layer.NodeBackground.WellFormed.smoothU_slab hwf
  have hgs : ContDiffOn ℝ 3 gU Uo := by
    have h1 : ContDiffOn ℝ 3 (fun z : R2 ↦ ((u, z) : ℝ × R2)) Uo :=
      (contDiffOn_const.prodMk contDiffOn_id)
    exact (hsm.of_le (by norm_cast)).comp h1 (fun z hz ↦ ⟨hu, hz⟩)
  have hgd : ∀ z ∈ Uo, DifferentiableAt ℝ gU z := fun z hz ↦
    (hgs.differentiableOn (by norm_num)).differentiableAt (hUopen.mem_nhds hz)
  have hfd : ∀ z, z - nR ∈ Uo → HasFDerivAt (T.Vlt m u) (fderiv ℝ gU (z - nR)) z := by
    intro z hz
    rw [hV]
    have h1 := ((hgd (z - nR) hz).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const nR)).add_const c
    simpa using h1
  have hy : x - nR ∈ Metric.ball (0 : R2) 2 := by rw [Metric.mem_ball, dist_zero_right]; exact hy2
  have hT1 : ∀ i j : Fin 2, |fderiv ℝ (fun x' ↦ gU x' i) (x - nR) (e j)| ≤ P ^ 2 := by
    intro i j
    have h1 := hC1 u hu i
    exact Evolution.abs_iterPartial_le_of_cnormOn (by positivity) h1 [j] (by simp) (x - nR) hy
  have hb1 := olderBackground_C2_near_site_aux_opnorm1 (hgd (x - nR) hyU) (by positivity) hT1
  refine ⟨(hfd x hyU).differentiableAt, ?_⟩
  rw [(hfd x hyU).fderiv]; linarith

/-- The velocity of a parked layer `j` at the centre when its node is close: at most the shear
constant times `sigmaFlat j · N ^ (-2 + 11β/4)`. -/
theorem mu_L1_small_parked_ring_aux_siteVel {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (Cr : ℝ → ℝ) (T' : TowerData g κc Pr) (j : ℕ) (s u : ℝ)
    (hsz : T'.StageSizesAtRing K hK χ₀ hχ Cr j s) (hu : u ∈ Icc (T'.pl.tIn j) s)
    (htj : T'.pl.t j ≤ s)
    (hdist : ‖T'.nodeRel j u‖ ≤ (T'.pl.P j).N ^ (-2 + 9 / 4 * (T'.pl.P j).β)) :
    ‖T'.pl.uL j u 0‖ ≤ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
      Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
        T'.pl.sigmaFlat j *
        (T'.pl.P j).N ^ (-2 + 11 / 4 * (T'.pl.P j).β) := by
  obtain ⟨R, -, tv, hSO, hσ, -, -, -, huL, -⟩ := hsz
  rw [huL u hu 0, zero_sub]
  have h := hSO.node_vel u hu (-T'.nodeRel j u) (by rw [norm_neg]; exact hdist)
  rw [hσ htj] at h
  exact h

/-- A pointwise bound `|mu| ≤ C` with `C (τ - tIn) ≤ 10⁻⁷` gives `∫ |mu| ≤ 10⁻⁷`. -/
private theorem mu_L1_small_parked_ring_aux_integrate {g : RingGeom} (B : Layer.NodeBackground g)
    (hle : B.tIn ≤ B.τ)
    (hcont : ContinuousOn B.mu (Icc B.tIn B.τ)) (C : ℝ) (hpt : ∀ u ∈ Icc B.tIn B.τ, |B.mu u| ≤ C)
    (hthr : C * (B.τ - B.tIn) ≤ 1e-7) :
    ∫ t in B.tIn..B.τ, |B.mu t| ≤ 1e-7 := by
  have _ := hcont
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := B.tIn) (b := B.τ) (C := C)
    (f := fun t ↦ |B.mu t|) (fun x hx ↦ by
      rw [uIoc_of_le hle] at hx
      rw [Real.norm_eq_abs, abs_abs]; exact hpt x ⟨hx.1.le, hx.2⟩)
  have hnn : 0 ≤ ∫ t in B.tIn..B.τ, |B.mu t| :=
    intervalIntegral.integral_nonneg hle (fun t _ ↦ abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ B.τ - B.tIn)] at hb
  exact hb.trans hthr

/-- From the reduced state and the carried conditions, the steering rate is at most 1 on `[0,
w]`. -/
theorem mu_L1_small_parked_ring_aux_psidot {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cn : ℝ → ℝ)
    (T T' : TowerData g κc Pr) (k : ℕ)
    (hψ : ∀ t', t' ≤ T.pl.t k → T'.pl.ψ t' = T.pl.ψ t') (hSR : T.StateRed Cn k) {w : ℝ}
    (hcar : ∀ s ∈ Icc (T.pl.t k) w, BoussinesqBlowup.Tower.StageCarried Cn T.pl T'.pl k s) :
    ∀ v ∈ Icc 0 w, |deriv T'.pl.ψ v| ≤ 1 := by
  intro v hv
  rcases le_or_gt (T.pl.t k) v with hge | hlt
  · exact (hcar v ⟨hge, hv.2⟩).2.1
  · by_cases hd : DifferentiableAt ℝ T'.pl.ψ v
    · have htk0 : 0 < T.pl.t k := lt_of_le_of_lt hv.1 hlt
      have hU : UniqueDiffWithinAt ℝ (Icc 0 (T.pl.t k)) v := uniqueDiffOn_Icc htk0 v ⟨hv.1, hlt.le⟩
      have h1 : deriv T'.pl.ψ v = derivWithin T'.pl.ψ (Icc 0 (T.pl.t k)) v :=
        (hd.derivWithin hU).symm
      have h2 : derivWithin T'.pl.ψ (Icc 0 (T.pl.t k)) v =
          derivWithin T.pl.ψ (Icc 0 (T.pl.t k)) v :=
        derivWithin_congr (fun y hy ↦ hψ y hy.2) (hψ v hlt.le)
      rw [h1, h2]; exact hSR.S9_vel v ⟨hv.1, hlt.le⟩
    · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact zero_le_one

/-- Pointwise stretching bound of a parked layer `m`: `|mu u|` is at most the base, parked and own
velocity contributions divided by `r₀ / 2`. -/
private theorem mu_L1_small_parked_ring_aux_pointwise
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hm1 : 1 ≤ m) (hreg : T'.RunRegular k t₁) :
    ContinuousOn (T'.nbg m ts).mu (Icc (T'.pl.tIn m) ts) ∧ T'.pl.tIn m < ts ∧
    ∀ u ∈ Icc (T'.pl.tIn m) ts, |(T'.nbg m ts).mu u| ≤
      (3.3 * Real.sqrt (κc * T'.pl.base.A0) *
        (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3) +
          (4 * T'.gaugeL Cr 1 ^ 2 + 2) * (2 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
        ∑ i ∈ Finset.Ico 1 m, CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ *
          Real.log (T'.pl.P i).N ^ CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ *
            T'.pl.sigmaFlat i *
            (T'.pl.P i).N ^ (-2 + 11 / 4 * (T'.pl.P i).β) +
        4 * T'.gaugeL Cr m ^ 2 * (T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m)) /
          (g.r₀ / 2) := by
  have hmk : m ≤ k := h.hm
  have hmk1 : m ≤ k + 1 := by omega
  have hante := pdeR_row4_interval_form_s_cyl_6_aux_rowAnteSelf (h := h) (hm1 := hm1)
  have hBG : BackgroundGaugeRowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr Nrow :=
    h.hyps.rows.1
  obtain ⟨hC1, -, -, -, -⟩ := hBG T' Cn k m ts hante
  obtain ⟨-, -, -, hβ0, hβ1, htIn0, htmono, ⟨hL2, -, -, hsqA, -, -, -, hOm'⟩, hψ, hsteer, -, -, hA5,
    -, hkin, hLn', hLn0', hnodeRel, _, hSLm, hxcR, -, -, -⟩ := hante
  have hgeo := pdeR_row4_interval_form_s_cyl_6_aux_hgeo (h := h) (hm1 := hm1)
  obtain ⟨⟨-, htin, hs, _, _⟩, hrealW⟩ :=
    pdeR_row4_interval_form_s_asm_2_aux_witness (h := h) (hm1 := hm1)
  obtain ⟨R, hkinR, -, -, -, -, -, -⟩ := hrealW
  have hlt : T'.pl.tIn m < ts := htin.trans_le hs
  obtain ⟨hwf, ⟨-, -, hmuS⟩, -, -, -⟩ := pdeR_row4_interval_form_s_asm_2_aux_K8 (h := h)
      (hm1 := hm1) (hreg := hreg) (R := R) (hkin := hkinR)
  refine ⟨hmuS.continuousOn, hlt, ?_⟩
  obtain ⟨-, -, hlog4, -, hNpos⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  have hNPj : ∀ j, 1 ≤ j → (T'.pl.P j).N = T'.pl.N j := fun j hj ↦ by
    simp [Tower.TowerData.N, show j ≠ 0 by omega]
  have hGpos : ∀ (C : ℝ → ℝ) j, 1 ≤ j → j ≤ k + 1 → 0 ≤ T'.gaugeL C j := by
    intro C j hj hjk
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' C j (by omega)]
    exact Real.rpow_nonneg (by linarith [hlog4 j hj hjk]) _
  have hr4 := g.four_le_r₀
  have hR := g.R₀_le
  have hR1 := g.one_le_R₀
  have hNinv : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.pl.N j ^ (-2 + 9 / 4 * (T'.pl.P j).β) ≤ 1 / 50 := by
    intro j hj hjk
    have hN := hNpos j hj hjk
    have h50 : (50 : ℝ) ≤ T'.pl.N j := by
      have h5 : Real.exp 4 ≤ T'.pl.N j := by rw [← Real.le_log_iff_exp_le hN]; exact hlog4 j hj hjk
      have : (50 : ℝ) ≤ Real.exp 4 := by cega
      linarith
    have h1 : T'.pl.N j ^ (-2 + 9 / 4 * (T'.pl.P j).β) ≤ T'.pl.N j ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [(T'.pl.P j).β_le])
    rw [Real.rpow_neg hN.le, Real.rpow_one] at h1
    exact h1.trans ((inv_anti₀ (by norm_num) h50).trans (by norm_num))
  have hball1 : ∀ j, 1 ≤ j → j ≤ m →
      T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j ≤
        T'.pl.N j ^ (-2 + 9 / 4 * (T'.pl.P j).β) := by
    intro j hj hjm
    have hN := hNpos j hj (by omega)
    have h1 := mul_le_mul_of_nonneg_left (hSLm j hj hjm)
        (Real.rpow_nonneg hN.le (-2 + 2 * (T'.pl.P j).β))
    rw [← Real.rpow_add hN] at h1
    rw [show T'.betaL j = (T'.pl.P j).β from rfl]
    have e : -2 + 2 * (T'.pl.P j).β + (T'.pl.P j).β / 4 = -2 + 9 / 4 * (T'.pl.P j).β := by ring
    rw [e] at h1; exact h1
  set ρ : ℝ := 2 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) with hρ
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hNpos m hm1 hmk1).le _)
  have hρs : ρ ≤ 1 / 25 := by have := hNinv m hm1 hmk1; rw [hρ]; linarith
  have hGm : T'.gaugeL Cr m = Real.log (T'.pl.N m) ^ Cr (T'.pl.P m).β :=
    pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cr m (by omega)
  have hXm : ∀ u ∈ Icc (T'.pl.tIn m) ts, ‖T'.nodeRel m u‖ ≤ ρ := by
    intro u hu
    have h1 : ‖T'.nodeRel m u‖ ≤ T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) :=
      (hnodeRel u hu).trans (hball1 m hm1 le_rfl)
    rw [hρ]; linarith [Real.rpow_nonneg (hNpos m hm1 hmk1).le (-2 + 9 / 4 * (T'.pl.P m).β)]
  have hC1raw : ∀ u ∈ Icc (T'.pl.tIn m) ts, ∀ i : Fin 2,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) 1 (fun x ↦ (T'.nbg m ts).U u x i) ≤
        ENNReal.ofReal (T'.gaugeL Cr m ^ 2) := by
    intro u hu i
    have h1 := (hC1 u hu 1 (by omega)).1 i
    rwa [Set.inter_eq_left.2 (hgeo u hu), ← hGm, show (1 : ℕ) + 1 = 2 from rfl] at h1
  have hr : ∀ u ∈ Icc (T'.pl.tIn m) ts, ∀ x ∈ Metric.closedBall (0 : R2) ρ,
      ‖x - T'.nodeRel m u‖ < 2 ∧ x - T'.nodeRel m u ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro u hu x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hn : ‖x - T'.nodeRel m u‖ ≤ 2 * ρ := (norm_sub_le _ _).trans (by linarith [hXm u hu])
    refine ⟨by linarith, ?_⟩
    change -(3 * g.r₀ / 4) < (x - T'.nodeRel m u) 1
    have h1 : |(x - T'.nodeRel m u) 1| ≤ ‖x - T'.nodeRel m u‖ := by
      have := PiLp.norm_apply_le (x - T'.nodeRel m u) 1; rwa [Real.norm_eq_abs] at this
    have := (abs_le.1 (h1.trans hn)).1; linarith
  have hC1ball := mu_L1_small_parked_ring_aux_C1ball T' m ts hwf hC1raw hr
  have hS := nbg_mu_sharp_ring_aux_hS_of_C1ball T' m (T'.pl.tIn m) ts ρ
      (4 * T'.gaugeL Cr m ^ 2) hC1ball hXm
  have hμ := nbg_mu_sharp_ring T' k m (T'.pl.tIn m) ts hkin hmk1 htIn0 le_rfl hwf _ hS
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k h.run.1.pl
      h.hyps.state.1.t_mono
  intro u hu
  have hu0 : 0 ≤ u := htIn0.trans hu.1
  have hxc4 : ‖T'.xc u‖ ≤ g.R₀ / 4 := hxcR u ⟨hu0, hu.2⟩
  have hxc2 : ‖T'.xc u‖ ≤ g.r₀ / 2 := by linarith [g.R₀_pos]
  obtain ⟨hηc, hstF⟩ := hsteer
  have hsite0 : T'.vStS u 0 = 0 := by
    unfold TowerData.vStS; rw [add_zero, (hstF u ⟨hu0, hu.2⟩).1]
    exact (ReducedSystem.vSt_eq_rotation_near_node g η hηc T'.xc T'.pl.ψ u hxc2).2.1
  have hOm0 : |T'.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T'.pl.base.A0) := hOm' u hu
  have hsv : ∀ i, 1 ≤ i → i < m →
      ‖T'.pl.uL i u 0‖ ≤ CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ *
      Real.log (T'.pl.P i).N ^ CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ *
        T'.pl.sigmaFlat i *
        (T'.pl.P i).N ^ (-2 + 11 / 4 * (T'.pl.P i).β) := by
    intro i hi him
    have hik : i ≤ k := by omega
    have htIi : T'.pl.tIn i ≤ u := (htmono i him).trans hu.1
    have hti : T'.pl.t i ≤ ts := by
      rw [(hsc i hik).1]
      exact (h.hyps.state.1.t_mono.monotoneOn (by simp; omega) (by simp) hik).trans h.ts_mem.1
    have hd : ‖T'.nodeRel i u‖ ≤ (T'.pl.P i).N ^ (-2 + 9 / 4 * (T'.pl.P i).β) := by
      have h1 := (hLn' i hi him).dist u ⟨htIi, hu.2⟩
      rw [hNPj i hi]; exact h1.trans (hball1 i hi (by omega))
    exact mu_L1_small_parked_ring_aux_siteVel K hK χ₀ hχ Cr T' i ts u (h.lower.1 i hi him).2.2
        ⟨htIi, hu.2⟩ hti hd
  set ρ1 : ℝ := 2 * T'.pl.N 1 ^ (-2 + 9 / 4 * (T'.pl.P 1).β) with hρ1
  have hC1one : ∀ x ∈ Metric.closedBall (0 : R2) ρ1,
      DifferentiableAt ℝ (T'.Vlt 1 u) x ∧ ‖fderiv ℝ (T'.Vlt 1 u) x‖ ≤ 4 * T'.gaugeL Cr 1 ^ 2 := by
    rcases Nat.lt_or_ge 1 m with h2 | h1
    · intro x hx
      have hN2 : Real.exp 2 ≤ T'.pl.N 1 := by
        rw [← Real.le_log_iff_exp_le (hNpos 1 le_rfl (by omega))];
            linarith [hlog4 1 le_rfl (by omega)]
      have hoff : ∀ v ∈ Icc (T'.pl.tIn 1) ts, ‖T'.nodeRel 1 v‖ ≤ 1 := fun v hv ↦
        (((hLn' 1 le_rfl h2).dist v hv).trans (hball1 1 le_rfl hm1)).trans
          (by linarith [hNinv 1 le_rfl (by omega)])
      have h := pdeR_row11_Lnode_parked_s_asm_7_aux_olderC2 Cr T' 1 ts
          (h.lower.1 1 le_rfl h2).1 hN2 hoff u
        ⟨(htmono 1 h2).trans hu.1, hu.2⟩ x hx
      exact ⟨h.1, h.2.2.1⟩
    · have hm : m = 1 := le_antisymm h1 hm1
      subst hm
      exact hC1ball u hu
  have hψ1 : |deriv T'.pl.ψ u| ≤ 1 :=
    mu_L1_small_parked_ring_aux_psidot Cn T T' k h.run.1.pl.control h.hyps.state.1
      (fun s hs ↦ (h.carried s hs).1) u ⟨hu0, hu.2⟩
  have hsv0 : ‖T'.pl.uL 0 u 0‖ ≤
      3.3 * Real.sqrt (κc * T'.pl.base.A0) *
      (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3) +
      (4 * T'.gaugeL Cr 1 ^ 2 + 2) * (2 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) := by
    have hu0u : u ∈ Icc (0 : ℝ) ts := ⟨hu0, hu.2⟩
    have hvel := hLn0'.vel u hu0u
    have hdd := hLn0'.dist u hu0u
    set d : R2 := T'.nodeRel 0 u with hd
    have hN1 := hNpos 1 le_rfl (by omega)
    have hdball : ‖d‖ ≤ ρ1 := by rw [hρ1]; linarith [hball1 1 le_rfl hm1]
    have hdR : ‖d‖ ≤ g.R₀ / 2 := by have := hNinv 1 le_rfl (by omega); rw [hρ1] at hdball; linarith
    have hvStd : ‖T'.vStS u d‖ ≤ 2 * ‖d‖ := by
      have hform := (ReducedSystem.vSt_eq_rotation_near_node g η hηc T'.xc T'.pl.ψ u hxc2).1 d hdR
      have hx1 : |T'.xc u 1| ≤ g.r₀ / 8 := by
        have := PiLp.norm_apply_le (T'.xc u) 1; rw [Real.norm_eq_abs] at this; linarith
      have hd1 : |d 1| ≤ g.r₀ / 8 := by
        have := PiLp.norm_apply_le d 1; rw [Real.norm_eq_abs] at this; linarith
      have hrc : g.rc T'.xc u = g.r₀ + T'.xc u 1 := rfl
      have hx1l := (abs_le.1 hx1).1
      have hd1l := (abs_le.1 hd1).1
      have hden : 0 < g.r₀ + T'.xc u 1 + d 1 := by linarith
      have hnum : 0 ≤ g.r₀ + T'.xc u 1 := by linarith
      have hrat : (g.r₀ + T'.xc u 1) / (g.r₀ + T'.xc u 1 + d 1) ≤ 2 := by
        rw [div_le_iff₀ hden]; linarith
      have hrat0 : 0 ≤ (g.r₀ + T'.xc u 1) / (g.r₀ + T'.xc u 1 + d 1) := div_nonneg hnum hden.le
      have hcoef : |deriv T'.pl.ψ u * ((g.r₀ + T'.xc u 1) / (g.r₀ + T'.xc u 1 + d 1))| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg hrat0]
        calc |deriv T'.pl.ψ u| * ((g.r₀ + T'.xc u 1) / (g.r₀ + T'.xc u 1 + d 1))
            ≤ 1 * ((g.r₀ + T'.xc u 1) / (g.r₀ + T'.xc u 1 + d 1)) :=
              mul_le_mul_of_nonneg_right hψ1 hrat0
          _ ≤ 2 := by linarith
      have hvS : T'.vStS u d = (deriv T'.pl.ψ u * ((g.r₀ + T'.xc u 1) / (g.r₀ + T'.xc u 1 + d 1))) •
          Frame.rotJ d := by
        change T'.vSt u (T'.xc u + d) = _
        rw [(hstF u ⟨hu0, hu.2⟩).1, hform, hrc]
      rw [hvS, norm_smul, ReducedSystem.norm_rotJ, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    have hball0 : (0 : R2) ∈ Metric.closedBall (0 : R2) ρ1 :=
      Metric.mem_closedBall_self (by positivity)
    have hballd : d ∈ Metric.closedBall (0 : R2) ρ1 := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hdball
    have hmv : ‖T'.Vlt 1 u d - T'.Vlt 1 u 0‖ ≤ 4 * T'.gaugeL Cr 1 ^ 2 * ‖d - 0‖ :=
      (convex_closedBall (0 : R2) _).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx ↦ (hC1one x hx).1)
        (fun x hx ↦ (hC1one x hx).2)
        hball0 hballd
    rw [sub_zero] at hmv
    have hV0 : T'.Vlt 1 u 0 = T'.pl.uL 0 u 0 := by
      unfold TowerData.Vlt; rw [Finset.sum_range_one, hsite0, zero_add]
    have hVd : T'.Vlt 1 u d = T'.vStS u d + T'.pl.uL 0 u d := by
      unfold TowerData.Vlt; rw [Finset.sum_range_one]
    have hvn : T'.vNode 0 u = T'.pl.uL 0 u d := by rw [hd]; rfl
    have hY0 : 0 ≤ T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3 :=
      mul_nonneg (Real.rpow_nonneg hN1.le _) (pow_nonneg (hGpos Cn 1 le_rfl (by omega)) 3)
    have hvel' : ‖T'.pl.uL 0 u d‖ ≤
        3.3 * Real.sqrt (κc * T'.pl.base.A0) *
        (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3) := by
      rw [← hvn]; exact hvel.trans (mul_le_mul_of_nonneg_right hOm0 hY0)
    have hG2 : 0 ≤ 4 * T'.gaugeL Cr 1 ^ 2 + 2 := by positivity
    have htri : ‖T'.Vlt 1 u 0‖ ≤ ‖T'.Vlt 1 u d‖ + ‖T'.Vlt 1 u d - T'.Vlt 1 u 0‖ := by
      have := norm_sub_le (T'.Vlt 1 u d) (T'.Vlt 1 u d - T'.Vlt 1 u 0); rwa [sub_sub_cancel] at this
    calc ‖T'.pl.uL 0 u 0‖ = ‖T'.Vlt 1 u 0‖ := by rw [hV0]
      _ ≤ ‖T'.Vlt 1 u d‖ + ‖T'.Vlt 1 u d - T'.Vlt 1 u 0‖ := htri
      _ ≤ (‖T'.vStS u d‖ + ‖T'.pl.uL 0 u d‖) + 4 * T'.gaugeL Cr 1 ^ 2 * ‖d‖ := by
          have hn : ‖T'.Vlt 1 u d‖ ≤ ‖T'.vStS u d‖ + ‖T'.pl.uL 0 u d‖ := by
            rw [hVd]; exact norm_add_le _ _
          exact add_le_add hn hmv
      _ ≤ (2 * ‖d‖ + 3.3 * Real.sqrt (κc * T'.pl.base.A0) *
          (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3)) +
            4 * T'.gaugeL Cr 1 ^ 2 * ‖d‖ := by gcongr
      _ = 3.3 * Real.sqrt (κc * T'.pl.base.A0) *
          (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3) +
            (4 * T'.gaugeL Cr 1 ^ 2 + 2) * ‖d‖ := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hdd hG2)
  have hsum : ∑ i ∈ Finset.Ico (0 + 1) m, ‖T'.pl.uL i u 0‖ ≤
      ∑ i ∈ Finset.Ico 1 m, CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ *
          Real.log (T'.pl.P i).N ^ CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ *
            T'.pl.sigmaFlat i *
            (T'.pl.P i).N ^ (-2 + 11 / 4 * (T'.pl.P i).β) :=
    Finset.sum_le_sum fun i hi ↦ by have h := Finset.mem_Ico.1 hi; exact hsv i h.1 h.2
  have hVlt := (nbg_mu_sharp_ring_aux_Vlt_site T' m u hsite0).2
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < m by omega)] at hVlt
  have hr2 : 0 < g.r₀ / 2 := by linarith [g.r₀_pos]
  have hSm0 : 0 ≤ 4 * T'.gaugeL Cr m ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left (hnodeRel u hu) hSm0
  refine (hμ u hu).trans (div_le_div_of_nonneg_right ?_ hr2.le)
  rw [show T'.betaL m = (T'.pl.P m).β from rfl]
  linarith

/-- Along a quadratic frequency ladder with `N 1 ≥ 16`, `2^i ≤ N i ^ (1/4)`. -/
private theorem mu_L1_small_parked_ring_aux_ladder (N : ℕ → ℝ) (m : ℕ)
    (hpos : ∀ i, 1 ≤ i → i < m → 0 < N i)
    (h1 : 1 < m → (16 : ℝ) ≤ N 1) (hsq : ∀ i, 1 ≤ i → i + 1 < m → N i ^ 2 ≤ N (i + 1)) :
    ∀ i, 1 ≤ i → i < m → (2 : ℝ) ^ i ≤ N i ^ (1 / 4 : ℝ) := by
  intro i hi him
  induction i with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 1 with hn0 | hn1
    · have hn : n = 0 := by omega
      subst hn
      have h16 := h1 (by omega)
      change (2 : ℝ) ^ (0 + 1) ≤ N (0 + 1) ^ (1 / 4 : ℝ)
      rw [zero_add, pow_one]
      have h2 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by norm_num
      rw [h2]
      exact Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
    · have ih' := ih hn1 (by omega)
      have hNn := hpos n hn1 (by omega)
      have hs := hsq n hn1 (by omega)
      have h1' : (N n ^ (1 / 4 : ℝ)) ^ 2 ≤ N (n + 1) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNn.le, mul_comm,
            Real.rpow_mul hNn.le, Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) hs (by norm_num)
      have h2n : (2 : ℝ) ^ (n + 1) ≤ ((2 : ℝ) ^ n) ^ 2 := by
        rw [← pow_mul, pow_succ]
        have : (2 : ℝ) ^ n * 2 ≤ 2 ^ n * 2 ^ n := by
          have h2 : (2 : ℝ) ≤ 2 ^ n := by
            calc (2 : ℝ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn1
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
        calc (2 : ℝ) ^ n * 2 ≤ 2 ^ n * 2 ^ n := this
          _ = 2 ^ (n * 2) := by rw [← pow_add]; ring_nf
      have h3 : ((2 : ℝ) ^ n) ^ 2 ≤ (N n ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ih' 2
      exact h2n.trans (h3.trans h1')

/-- Along such a ladder `∑_{1 ≤ i < m} N i ^ (-1/4) ≤ 1`. -/
private theorem mu_L1_small_parked_ring_aux_geomSum (N : ℕ → ℝ) (m : ℕ)
    (hpos : ∀ i, 1 ≤ i → i < m → 0 < N i)
    (hlad : ∀ i, 1 ≤ i → i < m → (2 : ℝ) ^ i ≤ N i ^ (1 / 4 : ℝ)) :
    ∑ i ∈ Finset.Ico 1 m, N i ^ (-(1 / 4 : ℝ)) ≤ 1 := by
  have hle : ∀ i ∈ Finset.Ico 1 m, N i ^ (-(1 / 4 : ℝ)) ≤ (1 / 2 : ℝ) ^ i := by
    intro i hi
    obtain ⟨hi1, him⟩ := Finset.mem_Ico.1 hi
    have hN := hpos i hi1 him
    have h12 : (1 / 2 : ℝ) ^ i = ((2 : ℝ) ^ i)⁻¹ := by rw [one_div, inv_pow]
    rw [Real.rpow_neg hN.le, h12]
    exact inv_anti₀ (by positivity) (hlad i hi1 him)
  refine (Finset.sum_le_sum hle).trans ?_
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · have hsplit := Finset.sum_eq_sum_Ico_succ_bot hm (fun i ↦ (1 / 2 : ℝ) ^ i)
    rw [← Finset.range_eq_Ico] at hsplit
    have h2 := sum_geometric_two_le m
    rw [hsplit, pow_zero] at h2
    linarith

/-- Arithmetic budget: the four contributions to the stretching rate, divided by `r₀ / 2` and times
the life of the layer, add up to at most `10⁻⁷`. -/
private theorem mu_L1_small_parked_ring_aux_budget (sA Y G1 X1 S Gm Xm r₀ life L₁ : ℝ)
    (hr : 4 ≤ r₀) (hlife0 : 0 ≤ life) (hlife : life ≤ 2 * L₁) (hsA0 : 0 ≤ sA)
    (hsA : sA ≤ L₁) (hY0 : 0 ≤ Y)
    (hY : L₁ ^ 2 * Y ≤ 1e-9) (hX1 : L₁ * ((4 * G1 ^ 2 + 2) * X1) ≤ 1e-9) (hS : L₁ * S ≤ 1e-9)
    (hXm : L₁ * (4 * Gm ^ 2 * Xm) ≤ 1e-9) :
    (3.3 * sA * Y + (4 * G1 ^ 2 + 2) * (2 * X1) + S + 4 * Gm ^ 2 * Xm) / (r₀ / 2) *
      life ≤ 1e-7 := by
  set Br : ℝ := 3.3 * sA * Y + (4 * G1 ^ 2 + 2) * (2 * X1) + S + 4 * Gm ^ 2 * Xm
  have hr2 : 0 < r₀ / 2 := by linarith
  rcases le_or_gt Br 0 with hneg | hpos
  · have : Br / (r₀ / 2) * life ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hneg hr2.le) hlife0
    linarith
  · have hL0 : 0 ≤ L₁ := hsA0.trans hsA
    have h1 : Br / (r₀ / 2) * life ≤ Br / (r₀ / 2) * (2 * L₁) :=
      mul_le_mul_of_nonneg_left hlife (div_nonneg hpos.le hr2.le)
    have h2 : Br / (r₀ / 2) * (2 * L₁) ≤ Br * L₁ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr2]
      have : Br * L₁ * 2 ≤ Br * L₁ * (r₀ / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hpos.le hL0)
      linarith
    have hA : 3.3 * sA * Y * L₁ ≤ 3.3 * (L₁ ^ 2 * Y) := by
      have : sA * L₁ ≤ L₁ * L₁ := mul_le_mul_of_nonneg_right hsA hL0
      nlinarith
    have hsum : Br * L₁ ≤ 3.3e-9 + 2e-9 + 1e-9 + 1e-9 := by
      dsimp only [Br]
      nlinarith only [hA, hY, hX1, hS, hXm]
    linarith

/-- The parked-layer velocity sum weighted by `log N 1` is at most `10⁻⁹`. -/
private theorem mu_L1_small_parked_ring_aux_sumVS
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hm1 : 1 ≤ m)
    (hthr1 : ∀ j, 1 ≤ j → j < m →
      Real.log (T'.pl.N j) * T'.pl.N j ^ (1 / 4 : ℝ) *
          (CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
              Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
            (6 * (T'.pl.N j ^ ((T'.pl.P j).β / 2) * T'.gaugeL Cr j)) * (T'.pl.P j).N ^
              (-2 + 11 / 4 * (T'.pl.P j).β)) ≤ 1e-9) :
    Real.log (T'.pl.N 1) * ∑ i ∈ Finset.Ico 1 m,
      CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ *
          Real.log (T'.pl.P i).N ^ CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ *
            T'.pl.sigmaFlat i *
            (T'.pl.P i).N ^ (-2 + 11 / 4 * (T'.pl.P i).β) ≤ 1e-9 := by
  have hmk : m ≤ k := h.hm
  have hag : T.AgreesUpTo T' k := h.run.1
  have hSR := h.hyps.state.1
  obtain ⟨-, -, hlog4, hmono, hNpos⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  have hante := pdeR_row4_interval_form_s_cyl_6_aux_rowAnteSelf (h := h) (hm1 := hm1)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hA5, -⟩ := hante
  have hNPj : ∀ j, 1 ≤ j → (T'.pl.P j).N = T'.pl.N j := fun j hj ↦ by
    simp [Tower.TowerData.N, show j ≠ 0 by omega]
  have hmonoT : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hSR.t_mono.monotoneOn (by simp; omega) (by simpa using hjk) hij
  have hlad := mu_L1_small_parked_ring_aux_ladder T'.pl.N m (fun i hi him ↦ hNpos i hi (by omega))
    (fun _ ↦ by
      have hN := hNpos 1 le_rfl (by omega)
      have h5 : Real.exp 4 ≤ T'.pl.N 1 := by
        rw [← Real.le_log_iff_exp_le hN]; exact hlog4 1 le_rfl (by omega)
      have : (16 : ℝ) ≤ Real.exp 4 := by cega
      linarith)
    (fun i hi him ↦ by have := (hA5 i hi (by omega)).2.2.2.1; simpa [sq] using this)
  have hgeom := mu_L1_small_parked_ring_aux_geomSum T'.pl.N m (fun i hi him ↦
      hNpos i hi (by omega)) hlad
  have hper : ∀ i ∈ Finset.Ico 1 m,
      Real.log (T'.pl.N 1) * (CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ *
          Real.log (T'.pl.P i).N ^ CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ *
            T'.pl.sigmaFlat i *
            (T'.pl.P i).N ^ (-2 + 11 / 4 * (T'.pl.P i).β)) ≤ 1e-9 * T'.pl.N i ^ (-(1 / 4 : ℝ)) := by
    intro i hi
    obtain ⟨hi1, him⟩ := Finset.mem_Ico.1 hi
    have hik : i ≤ k := by omega
    have hN := hNpos i hi1 (by omega)
    have hL1 : 0 ≤ Real.log (T'.pl.N 1) := by linarith [hlog4 1 le_rfl (by omega)]
    have hLi : Real.log (T'.pl.N 1) ≤ Real.log (T'.pl.N i) := hmono 1 i le_rfl hi1 (by omega)
    have hLi0 : 0 ≤ Real.log (T'.pl.N i) := hL1.trans hLi
    set Csh : ℝ := CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ
    have hlogP : 0 ≤ Real.log (T'.pl.P i).N ^ Csh := by cas
    have hPe : 0 ≤ (T'.pl.P i).N ^ (-2 + 11 / 4 * (T'.pl.P i).β) := by
      rw [hNPj i hi1]; exact Real.rpow_nonneg hN.le _
    have hq : 0 < T'.pl.N i ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hN _
    have hq' : T'.pl.N i ^ (-(1 / 4 : ℝ)) = (T'.pl.N i ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg hN.le _
    have hσ0 : 0 ≤ T'.pl.sigmaFlat i := Real.sqrt_nonneg _
    have htIn_ti : T'.pl.tIn i ≤ T'.pl.t i := by
      change T'.pl.t (i - 1) ≤ T'.pl.t i
      rw [(hag.pl.times (i - 1) (by omega)).1, (hag.pl.times i hik).1]; exact hmonoT (i - 1)
          i (by omega) hik
    have hti : T'.pl.t i ≤ ts := by
      rw [(hag.pl.times i hik).1]; exact (hmonoT i k hik le_rfl).trans h.ts_mem.1
    have hσ := sigmaFlat_le_of_sizes K hK χ₀ hχ T' Cr i ts hi1 htIn_ti hti (h.lower.1 i hi1 him).2.2
        (h.lower.1 i hi1 him).1
    have hitem := hthr1 i hi1 him
    rcases le_or_gt 0 Csh with hC0 | hCneg
    · have h1 : Csh * Real.log (T'.pl.P i).N ^ Csh * T'.pl.sigmaFlat i * (T'.pl.P i).N ^
          (-2 + 11 / 4 * (T'.pl.P i).β) ≤
          Csh * Real.log (T'.pl.P i).N ^ Csh *
            (6 * (T'.pl.N i ^ ((T'.pl.P i).β / 2) * T'.gaugeL Cr i)) *
            (T'.pl.P i).N ^ (-2 + 11 / 4 * (T'.pl.P i).β) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ (mul_nonneg hC0 hlogP)) hPe
      have h2 : Real.log (T'.pl.N 1) * (Csh * Real.log (T'.pl.P i).N ^ Csh * T'.pl.sigmaFlat i *
            (T'.pl.P i).N ^ (-2 + 11 / 4 * (T'.pl.P i).β)) ≤
          Real.log (T'.pl.N i) * (Csh * Real.log (T'.pl.P i).N ^ Csh *
            (6 * (T'.pl.N i ^ ((T'.pl.P i).β / 2) * T'.gaugeL Cr i)) *
            (T'.pl.P i).N ^ (-2 + 11 / 4 * (T'.pl.P i).β)) :=
        mul_le_mul hLi h1 (mul_nonneg (mul_nonneg (mul_nonneg hC0 hlogP) hσ0) hPe) hLi0
      rw [hq', ← div_eq_mul_inv, le_div_iff₀ hq]
      calc Real.log (T'.pl.N 1) * (Csh * Real.log (T'.pl.P i).N ^ Csh * T'.pl.sigmaFlat i *
              (T'.pl.P i).N ^ (-2 + 11 / 4 * (T'.pl.P i).β)) * T'.pl.N i ^ (1 / 4 : ℝ)
          ≤ Real.log (T'.pl.N i) * (Csh * Real.log (T'.pl.P i).N ^ Csh *
            (6 * (T'.pl.N i ^ ((T'.pl.P i).β / 2) * T'.gaugeL Cr i)) *
              (T'.pl.P i).N ^ (-2 + 11 / 4 * (T'.pl.P i).β)) * T'.pl.N i ^ (1 / 4 :
                ℝ) := mul_le_mul_of_nonneg_right h2 hq.le
        _ = Real.log (T'.pl.N i) * T'.pl.N i ^ (1 / 4 : ℝ) * (Csh * Real.log (T'.pl.P i).N ^ Csh *
              (6 * (T'.pl.N i ^ ((T'.pl.P i).β / 2) * T'.gaugeL Cr i)) * (T'.pl.P i).N ^
                (-2 + 11 / 4 * (T'.pl.P i).β)) := by ring
        _ ≤ 1e-9 := hitem
    · have hV : Csh * Real.log (T'.pl.P i).N ^ Csh * T'.pl.sigmaFlat i * (T'.pl.P i).N ^
          (-2 + 11 / 4 * (T'.pl.P i).β) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hCneg.le hlogP) hσ0) hPe
      have : Real.log (T'.pl.N 1) * (Csh * Real.log (T'.pl.P i).N ^ Csh * T'.pl.sigmaFlat i *
          (T'.pl.P i).N ^ (-2 + 11 / 4 * (T'.pl.P i).β)) ≤
            0 := mul_nonpos_of_nonneg_of_nonpos hL1 hV
      exact this.trans (by positivity)
  rw [Finset.mul_sum]
  calc ∑ i ∈ Finset.Ico 1 m,
        Real.log (T'.pl.N 1) * (CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ *
          Real.log (T'.pl.P i).N ^ CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ *
            T'.pl.sigmaFlat i *
            (T'.pl.P i).N ^ (-2 + 11 / 4 * (T'.pl.P i).β))
      ≤ ∑ i ∈ Finset.Ico 1 m, 1e-9 * T'.pl.N i ^ (-(1 / 4 : ℝ)) := Finset.sum_le_sum hper
    _ = 1e-9 * ∑ i ∈ Finset.Ico 1 m, T'.pl.N i ^ (-(1 / 4 : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 1e-9 * 1 := mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ = 1e-9 := by ring

/-- The pointwise stretching bound times the life of layer `m` is at most `10⁻⁷`. -/
private theorem mu_L1_small_parked_ring_aux_numerics
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hm1 : 1 ≤ m)
    (hμthrP : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      Real.log (T'.pl.N j) * T'.pl.N j ^ (1 / 4 : ℝ) *
          (CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
              Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
            (6 * (T'.pl.N j ^ ((T'.pl.P j).β / 2) * T'.gaugeL Cr j)) * (T'.pl.P j).N ^
              (-2 + 11 / 4 * (T'.pl.P j).β)) ≤ 1e-9 ∧
        Real.log (T'.pl.N j) * ((4 * T'.gaugeL Cr j ^ 2 + 2) *
          (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j)) ≤ 1e-9 ∧
        Real.log (T'.pl.N j) ^ 2 *
          (T'.pl.N j ^ (-4 + 4 * T'.betaL j) * T'.gaugeL Cn j ^ 3) ≤ 1e-9) :
    (3.3 * Real.sqrt (κc * T'.pl.base.A0) *
      (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3) +
          (4 * T'.gaugeL Cr 1 ^ 2 + 2) * (2 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
        ∑ i ∈ Finset.Ico 1 m, CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ *
          Real.log (T'.pl.P i).N ^ CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ *
            T'.pl.sigmaFlat i *
            (T'.pl.P i).N ^ (-2 + 11 / 4 * (T'.pl.P i).β) +
        4 * T'.gaugeL Cr m ^ 2 * (T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m)) /
          (g.r₀ / 2) *
      (ts - T'.pl.tIn m) ≤ 1e-7 := by
  have hmk : m ≤ k := h.hm
  have hmk1 : m ≤ k + 1 := by omega
  have hk : 1 ≤ k := h.hyps.hk
  obtain ⟨hPj, hNj, hlog4, hmono, hNpos⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
  have hNst : ∀ j, 1 ≤ j → j ≤ k → NStar (T'.pl.P j).β ≤ T'.pl.N j := by
    intro j hj hjk; rw [hPj j hjk, hNj j hj hjk]; exact h.hyps.thr j hj hjk
  obtain ⟨⟨htIn0, htin, hs, -, -⟩, -⟩ :=
    pdeR_row4_interval_form_s_asm_2_aux_witness (h := h) (hm1 := hm1)
  have hlife0 : 0 ≤ ts - T'.pl.tIn m := by linarith [htin.trans_le hs]
  have hera1 := pdeR_row4_interval_form_s_cyl_6_aux_eraAt (h := h) (n := 1) (hn1 := le_rfl)
      (hnk := by omega)
  have htIn1 : T'.pl.tIn 1 = 0 := by change T'.pl.t (1 - 1) = 0; exact h.baseRun.t_zero
  have hlife : ts - T'.pl.tIn m ≤ 2 * Real.log (T'.pl.N 1) := by
    rw [htIn1, sub_zero] at hera1; linarith [htIn0]
  have hante1 := pdeR_row4_interval_form_s_cyl_6_aux_rowAnteAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En
      EnFloor NEn NCd Nrow Kc b T T' k βnext Λnext
    aPrevNext c t₁ ts m h 1 le_rfl (by omega) (fun j hj hj1 ↦ absurd hj1 (by omega)) (fun j hj hj1 ↦
      absurd hj1 (by omega))
  obtain ⟨-, -, -, -, -, -, -, ⟨-, -, -, hsqA1, -, -, -, -⟩, -⟩ := hante1
  obtain ⟨-, hX1, hY⟩ := hμthrP T' 1 le_rfl (hNst 1 le_rfl hk)
  obtain ⟨-, hXm', -⟩ := hμthrP T' m hm1 (hNst m hm1 hmk)
  have hS := mu_L1_small_parked_ring_aux_sumVS K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
      Nrow Kc b T T' k βnext Λnext aPrevNext
    c t₁ ts m h hm1 (fun j hj hjm ↦ (hμthrP T' j hj (hNst j hj (by omega))).1)
  have hN1 := hNpos 1 le_rfl (by omega)
  have hG0 : ∀ (C : ℝ → ℝ) j, 1 ≤ j → j ≤ k + 1 → 0 ≤ T'.gaugeL C j := by
    intro C j hj hjk
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' C j (by omega)]
    exact Real.rpow_nonneg (by linarith [hlog4 j hj hjk]) _
  have hY0 : 0 ≤ T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3 :=
    mul_nonneg (Real.rpow_nonneg hN1.le _) (pow_nonneg (hG0 Cn 1 le_rfl (by omega)) 3)
  have hXm0 : 0 ≤ T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m :=
    mul_nonneg (Real.rpow_nonneg (hNpos m hm1 hmk1).le _) (hG0 Cn m hm1 hmk1)
  have hL1m : Real.log (T'.pl.N 1) ≤ Real.log (T'.pl.N m) := hmono 1 m le_rfl hm1 hmk1
  have hL10 : 0 ≤ Real.log (T'.pl.N 1) := by linarith [hlog4 1 le_rfl (by omega)]
  have hXm : Real.log (T'.pl.N 1) *
      (4 * T'.gaugeL Cr m ^ 2 * (T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m)) ≤ 1e-9 := by
    have h1 : 4 * T'.gaugeL Cr m ^ 2 * (T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) ≤
        (4 * T'.gaugeL Cr m ^ 2 + 2) * (T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) :=
      mul_le_mul_of_nonneg_right (by linarith) hXm0
    have h0 : 0 ≤ 4 * T'.gaugeL Cr m ^ 2 * (T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) :=
      mul_nonneg (by positivity) hXm0
    calc Real.log (T'.pl.N 1) * (4 * T'.gaugeL Cr m ^ 2 *
        (T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m))
        ≤ Real.log (T'.pl.N m) * ((4 * T'.gaugeL Cr m ^ 2 + 2) *
          (T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m)) :=
          mul_le_mul hL1m h1 h0 (hL10.trans hL1m)
      _ ≤ 1e-9 := hXm'
  have hfin := mu_L1_small_parked_ring_aux_budget (Real.sqrt (κc * T'.pl.base.A0))
      (T'.pl.N 1 ^ (-4 + 4 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 3)
    (T'.gaugeL Cr 1) (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1)
    (∑ i ∈ Finset.Ico 1 m, CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ *
          Real.log (T'.pl.P i).N ^ CshRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ *
            T'.pl.sigmaFlat i *
            (T'.pl.P i).N ^ (-2 + 11 / 4 * (T'.pl.P i).β))
    (T'.gaugeL Cr m) (T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) g.r₀ (ts - T'.pl.tIn m)
      (Real.log (T'.pl.N 1))
    g.four_le_r₀ hlife0 hlife (Real.sqrt_nonneg _) hsqA1 hY0 hY hX1 hS hXm
  have heq : (4 * T'.gaugeL Cr 1 ^ 2 + 2) *
      (2 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) =
      (4 * T'.gaugeL Cr 1 ^ 2 + 2) *
        (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1)) := by ring
  rw [heq]
  exact hfin

/-- The accumulated stretching of a parked layer is small: `∫ |mu| ≤ 10⁻⁷` over its node background,
under the smallness conditions on the gauges. -/
theorem mu_L1_small_parked_ring
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hm1 : 1 ≤ m) (hreg : T'.RunRegular k t₁)
    (hμthrP : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      Real.log (T'.pl.N j) * T'.pl.N j ^ (1 / 4 : ℝ) *
          (CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
              Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
            (6 * (T'.pl.N j ^ ((T'.pl.P j).β / 2) * T'.gaugeL Cr j)) * (T'.pl.P j).N ^
              (-2 + 11 / 4 * (T'.pl.P j).β)) ≤ 1e-9 ∧
        Real.log (T'.pl.N j) * ((4 * T'.gaugeL Cr j ^ 2 + 2) *
          (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j)) ≤ 1e-9 ∧
        Real.log (T'.pl.N j) ^ 2 *
          (T'.pl.N j ^ (-4 + 4 * T'.betaL j) * T'.gaugeL Cn j ^ 3) ≤ 1e-9) :
    ∫ t in (T'.nbg m ts).tIn..(T'.nbg m ts).τ, |(T'.nbg m ts).mu t| ≤ 1e-7 := by
  obtain ⟨hcont, hlt, hpt⟩ :=
    mu_L1_small_parked_ring_aux_pointwise K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
        Nrow Kc b T T' k
    βnext Λnext aPrevNext c t₁ ts m h hm1 hreg
  have hnum := mu_L1_small_parked_ring_aux_numerics K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn
      NCd Nrow Kc b T T' k
    βnext Λnext aPrevNext c t₁ ts m h hm1 hμthrP
  exact mu_L1_small_parked_ring_aux_integrate (T'.nbg m ts) hlt.le hcont _ hpt hnum

/-- The defining property of `steerSiteJetsConstR`: with the centre in the core and `|ψ'| ≤ 1`, the
jets of the steering velocity and its vorticity of order `j ≤ M` are at most
`steerSiteJetsConstR g η M`. -/
theorem steerSiteJetsConstR_spec (g : RingGeom) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) (M : ℕ) :
    0 ≤ steerSiteJetsConstR g η M ∧
    ∀ (xc : ℝ → R2) (ψ : ℝ → ℝ) (t : ℝ), ‖xc t‖ ≤ min (g.R₀ / 4) (g.r₀ / 2) → |deriv ψ t| ≤ 1 →
      ∀ j ≤ M, ContDiff ℝ j (fun y ↦ vorPhi (ReducedSystem.vSt g η xc ψ t) (xc t + y)) ∧
        (∀ i : Fin 2, ContDiff ℝ j (fun y ↦ ReducedSystem.vSt g η xc ψ t (xc t + y) i)) ∧
        ‖iteratedFDeriv ℝ j (fun y ↦ vorPhi (ReducedSystem.vSt g η xc ψ t) (xc t + y)) 0‖ ≤
          steerSiteJetsConstR g η M ∧
        ∀ i : Fin 2, ‖iteratedFDeriv ℝ j (fun y ↦ ReducedSystem.vSt g η xc ψ t (xc t + y) i) 0‖ ≤
          steerSiteJetsConstR g η M := by
  unfold steerSiteJetsConstR
  rw [dite_eq_left hη]
  exact Classical.choose_spec (chainR_pde_layer_aux_stJ g η hη M)

end Rows
end Tower
end EulerBlowup.Ring
