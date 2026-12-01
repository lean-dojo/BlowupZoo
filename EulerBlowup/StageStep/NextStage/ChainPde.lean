/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.NextStage.CentreRows
import EulerBlowup.StageStep.NextStage.JetRow
import EulerBlowup.StageStep.NextStage.NodeRows.NodeBounds

public import EulerBlowup.StageStep.NextStage.ChainPde.RowsAndStretching

/-!
# The partial differential equation records of the chain step

`chainR_pde_layer` collects the rows for one layer at a time of the stage, the recipe hypotheses,
the force, the sizes, the H2 bounds, the site jets and the node and jet bounds, and `chainR_pde`
assembles them over all layers into the partial differential equation records of the chain step,
through the rows of all layers `chainR_pde_pre`. Rows 6, 7 and 9 and the stretching bound
`mu_L1_small_parked_ring` are in `EulerBlowup.StageStep.NextStage.ChainPde.RowsAndStretching`.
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

/-- The rows of one layer `m` at time `ts` in a row context: the recipe hypotheses, force and size
rows, the H2 bounds, the site jets, the node bounds of the parked layers, the base node and jets,
and the jet bounds of layer `m + 1`. -/
private theorem chainR_pde_layer
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En
    EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (hbase0 : m = 0 → SiteJetBoundsRing T' (T'.epsJRing Cε) 0 ts)
    (hreg : T'.RunRegular k t₁)
    (hγ : ∀ j, 1 ≤ j → j ≤ k + 1 → 10 / T'.pl.psi0 j ≤ T'.gaugeL Cr j)
    (hlife : ∀ j, 1 ≤ j → j ≤ k → ts - T'.pl.tIn j ≤ 2 * Real.log (T'.pl.N j))
    (hthrvlR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlNthrRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤ T'.pl.N j)
    (hcoreCn : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2))
    (hstJ : steerSiteJetsConstR g η (T'.pl.P 1).M + b.Gbar0 + 1 ≤ T'.gaugeL En 1)
    (hthrκP : 1 ≤ m →
      12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
        T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) / g.r₀ +
        (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) +
          ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ
              0| * (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7)
    (hμthrP : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      Real.log (T'.pl.N j) * T'.pl.N j ^ (1 / 4 : ℝ) *
          (CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
              Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
            (6 * (T'.pl.N j ^ ((T'.pl.P j).β / 2) * T'.gaugeL Cr j)) * (T'.pl.P j).N ^
              (-2 + 11 / 4 * (T'.pl.P j).β)) ≤ 1e-9 ∧
        Real.log (T'.pl.N j) * ((4 * T'.gaugeL Cr j ^ 2 + 2) *
          (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j)) ≤ 1e-9 ∧
        Real.log (T'.pl.N j) ^ 2 * (T'.pl.N j ^ (-4 + 4 * T'.betaL j) * T'.gaugeL Cn j ^ 3) ≤ 1e-9)
    (hψnext : m = k → (T'.pl.psi0 (k + 1))⁻¹ ≤ T'.pl.N k ^ ((T'.pl.P k).β / 2) * T'.gaugeL Cr k)
    (hψwin : m = k → 0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1 / 100) :
    (1 ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr m ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' m ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr m ts ∧ T'.pl.H2m m ts) ∧
      SiteJetBoundsRing T' (T'.epsJRing Cε) m ts ∧
      (1 ≤ m → m < k → T'.Lnode En m (T'.pl.tIn m) ts) ∧
      (m = 0 → T'.Lnode0 Cn 0 ts ∧ T'.LjetsBase En 0 ts) ∧
      (m < k → T'.Ljets En (m + 1) (T'.pl.tIn (m + 1)) ts) := by
  have hNprevP : 1 ≤ m → T'.pl.N (m - 1) ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β) := fun hm1 ↦
    chainR_pde_layer_aux_nprev K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k
      βnext Λnext aPrevNext c t₁ ts m h hm1
  have hmuP : 1 ≤ m → ∫ t in (T'.nbg m ts).tIn..(T'.nbg m ts).τ, |(T'.nbg m ts).mu t| ≤
      1e-7 := fun hm1 ↦
    mu_L1_small_parked_ring K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k βnext
      Λnext aPrevNext c t₁ ts m h hm1 hreg hμthrP
  have hAflatP : 1 ≤ m → 1 ≤ T'.pl.Aflat4 m ∧
      T'.pl.Aflat4 m ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β) := fun hm1 ↦
    chainR_pde_layer_aux_aflat (h := h) (hm := hm1)
  have hampP : 1 ≤ m → ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.growth m u * (T'.pl.P m).thetaSeed ≤
      32 * (T'.pl.P m).thetaPark := fun hm1 ↦
    chainR_pde_layer_aux_ampwin K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k
      βnext Λnext aPrevNext c t₁ ts m h hm1
  have hH2 : 1 ≤ m → T'.pl.H2m m ts :=
    fun hm1 ↦ pdeR_row2_H2 K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k βnext
        Λnext aPrevNext c t₁ ts m h hm1
  have hPDE : 1 ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr m ts := fun hm1 ↦
    pdeR_row4_interval_form K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k βnext
      Λnext aPrevNext c t₁ ts m h hm1 (hH2 hm1)
      (h.hyps.h1Cr m hm1 h.hm)
      (hAflatP hm1)
      (hNprevP hm1)
      (hmuP hm1)
      (hthrκP hm1)
      (hampP hm1)
      hreg
  have hsz : 1 ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr m ts := fun hm1 ↦
    pdeR_row6_sizes K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k βnext Λnext
      aPrevNext c t₁ ts m h hm1 (hPDE hm1)
  have hF : 1 ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' m ts := fun hm1 ↦
    pdeR_row7_force K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k βnext Λnext
      aPrevNext c t₁ ts m h hm1 (hH2 hm1)
      (h.hyps.h1Cr m hm1 h.hm) (hAflatP hm1) (hNprevP hm1) (hmuP hm1) (hthrκP hm1) (hampP hm1)
      hreg
  obtain ⟨hηc, -⟩ := id hNR
  have hεJ : (∑ j ∈ Finset.range (k + 1), T'.epsJRing Cε j * T'.pl.sigmaFlat j) ≤ 5e-7 :=
    chainR_pde_layer_aux_epsJ_ofCtx K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T'
      k βnext Λnext aPrevNext c t₁ ts m h
  have hjets := pdeR_row9_jets K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k
      βnext Λnext aPrevNext c t₁ ts m h hsz hbase0
    (fun hm1 ↦ h.hyps.h1Cr m hm1 h.hm) hAflatP hNprevP hmuP hthrκP hampP
    hreg
  have hlow := h.lower
  have hszAll : ∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts := by
    intro j hj1 hjm
    rcases Nat.lt_or_eq_of_le hjm with hlt | rfl
    · exact (hlow.1 j hj1 hlt).2.2
    · exact hsz hj1
  have hpdeAll : ∀ j, 1 ≤ j → j ≤ m →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts := by
    intro j hj1 hjm
    rcases Nat.lt_or_eq_of_le hjm with hlt | rfl
    · exact (hlow.1 j hj1 hlt).1
    · exact hPDE hj1
  have hLN : m < k → ((1 ≤ m → T'.Lnode En m (T'.pl.tIn m) ts) ∧ (m = 0 → T'.LjetsBase En 0 ts)) ∧
      T'.Ljets En (m + 1) (T'.pl.tIn (m + 1)) ts := by
    intro hmk
    have hnode := pdeR_row11_Lnode K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T'
        k βnext Λnext aPrevNext c t₁ ts m h hNR hsz hH2
      (fun hm1 ↦ h.hyps.h1Cr m hm1 h.hm) hAflatP hNprevP hmuP hthrκP hampP
      hreg (fun j hj hjk ↦ hγ j hj (by omega))
      hlife (fun h ↦ absurd h (by omega)) (fun h ↦ absurd h (by omega))
      0 0 0 0 (fun h ↦ absurd h (by omega)) (fun h ↦ absurd h (by omega))
        (fun h ↦ absurd h (by omega)) (fun h ↦ absurd h (by omega))
      (fun h ↦ absurd h (by omega)) (fun h ↦ absurd h (by omega)) (fun h ↦ absurd h (by omega))
        (fun h ↦ absurd h (by omega)) (fun h ↦ absurd h (by omega)) (fun h ↦ absurd h (by omega))
        (fun h ↦ absurd h (by omega)) (fun h ↦ absurd h (by omega))
        (fun h ↦ absurd h (by omega)) hεJ
      (steerSiteJetsConstR g η (T'.pl.P 1).M) (fun _ ↦ hstJ) (fun _ ↦
        steerSiteJetsConstR_spec g η hηc (T'.pl.P 1).M)
    have hnodeAll : ∀ j, 1 ≤ j → j ≤ m → T'.Lnode En j (T'.pl.tIn j) ts := by
      intro j hj1 hjm
      rcases Nat.lt_or_eq_of_le hjm with hlt | rfl
      · exact (hlow.2.2.1 j hj1 hlt).1
      · exact hnode.1 hj1
    have hL := pdeR_row12_Ljets K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k
        βnext Λnext aPrevNext c t₁ ts m h hNR hreg hcoreCn hszAll hpdeAll hnodeAll hγ hthrvlR
      (fun h _ ↦ absurd h (by omega))
    exact ⟨hnode, hL.1⟩
  have hk1 : 1 ≤ k := h.hyps.hk
  exact ⟨fun hm1 ↦ ⟨hPDE hm1, hF hm1, hsz hm1, hH2 hm1⟩, hjets, fun hm1 hmk ↦ (hLN hmk).1.1 hm1,
    fun hm0 ↦ ⟨(h.carried ts ⟨h.ts_mem.1, le_rfl⟩).2.2.2.2.1, (hLN (by omega)).1.2 hm0⟩,
    fun hmk ↦ (hLN hmk).2⟩

end Rows

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- The rows of all layers at `ts` from the stage hypotheses and the carried facts on `[t k, ts]`:
the stage PDE, size and jet records, the planar H2 condition, the node bounds of the layers below
`k` and the jet bounds up to `k + 1` (all layers when `ts = t k`), the base node and jets, and the
size rows with letter `Cn`. -/
theorem chainR_pde_pre (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε
    En Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hlen : t₁ - T.pl.t k ≤ 2) (ts : ℝ)
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hcwtOld : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t k) ts, T'.cwt m u = 1)
    (hbase0 : ∀ s ∈ Icc (T.pl.t k) ts, SiteJetBoundsRing T' (T'.epsJRing Cε) 0 s)
    (hreg : T'.RunRegular k t₁)
    (hψnext : (T'.pl.psi0 (k + 1))⁻¹ ≤ T'.pl.N k ^ ((T'.pl.P k).β / 2) * T'.gaugeL Cr k)
    (hψwin : 0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (hγ : ∀ j, 1 ≤ j → j ≤ k + 1 → 10 / T'.pl.psi0 j ≤ T'.gaugeL Cr j)
    (hlife : ∀ j, 1 ≤ j → j ≤ k → ts - T'.pl.tIn j ≤ 2 * Real.log (T'.pl.N j))
    (hthrvlR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlNthrRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤ T'.pl.N j)
    (hcoreCn : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2))
    (hstJ : steerSiteJetsConstR g η (T'.pl.P 1).M + b.Gbar0 + 1 ≤ T'.gaugeL En 1)
    (hthrκP : ∀ m, 1 ≤ m → m ≤ k →
      12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
        T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) / g.r₀ +
        (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) +
          ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ
              0| * (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7)
    (hμthrP : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      Real.log (T'.pl.N j) * T'.pl.N j ^ (1 / 4 : ℝ) *
          (CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
              Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
            (6 * (T'.pl.N j ^ ((T'.pl.P j).β / 2) * T'.gaugeL Cr j)) * (T'.pl.P j).N ^
              (-2 + 11 / 4 * (T'.pl.P j).β)) ≤ 1e-9 ∧
        Real.log (T'.pl.N j) * ((4 * T'.gaugeL Cr j ^ 2 + 2) *
          (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j)) ≤ 1e-9 ∧
        Real.log (T'.pl.N j) ^ 2 * (T'.pl.N j ^ (-4 + 4 * T'.betaL j) * T'.gaugeL Cn j ^ 3) ≤ 1e-9)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hhalf : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL En j ≤ T'.gaugeL Cn j / 2)
    (hhalfExc : T'.gaugeL (excLetter En) 1 ≤ T'.gaugeL Cn 1 / 2)
    (henf : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → EnFloor β ≤ En β)
    (hthrEn : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
      T'.pl.N j → NEn (T'.pl.P j).β ≤ T'.pl.N j)
    (hthrCd : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
      T'.pl.N j → NCd (T'.pl.P j).β ≤ T'.pl.N j)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j))
    (hCrCn : ∀ β : ℝ, Cr β ≤ Cn β) (hthrCn : ∀ (T' : TowerData g κc Pr) (m : ℕ), 1 ≤ m →
      NStar (T'.pl.P m).β ≤ T'.pl.N m →
      NthrRingOf g K hK Pr (T'.pl.P m).β (Cn (T'.pl.P m).β) χ₀ hχ ≤ T'.pl.N m)
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) :
    StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k ts ∧
    StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k ts ∧
      StageJets Cε T' k ts ∧ Tower.StageH2 T'.pl k ts ∧
      (∀ m, 1 ≤ m → m ≤ k → (m < k ∨ ts = T.pl.t k) → T'.Lnode En m (T'.pl.tIn m) ts) ∧
      (∀ m, 1 ≤ m → m ≤ k + 1 → (m ≤ k ∨ ts = T.pl.t k) → T'.Ljets En m (T'.pl.tIn m) ts) ∧
      T'.Lnode0 Cn 0 ts ∧ T'.LjetsBase En 0 ts ∧
    (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m ts) := by
  have hag : T.pl.AgreesUpTo T'.pl k := hrun.1.pl
  have hNSt : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j := by
    intro j hj1 hjk
    rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
    · have hjk' : j ≤ k := by omega
      have hP : T'.pl.P j = T.pl.P j := (hag.params j hjk').1
      have hN : T'.pl.N j = T.pl.N j := by
        simp only [Tower.TowerData.N, hP, hag.base]
      rw [hP, hN]
      exact hD.thr j hj1 hjk'
    · have hβ : (T'.pl.P (k + 1)).β = βnext := hrun.2.1
      have hN : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by rfl
      rw [hβ, hN]
      exact hlam.1
  have hthr : ∀ j, 1 ≤ j → j ≤ k + 1 → NEn (T'.pl.P j).β ≤ T'.pl.N j := fun j hj1 hjk ↦
    hthrEn T' j hj1 hjk (hNSt j hj1 hjk)
  have hthrC : ∀ j, 1 ≤ j → j ≤ k + 1 → NCd (T'.pl.P j).β ≤ T'.pl.N j := fun j hj1 hjk ↦
    hthrCd T' j hj1 hjk (hNSt j hj1 hjk)
  have hctx : ∀ m, m ≤ k →
      ((∀ j, 1 ≤ j → j < m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts ∧
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' j ts ∧
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts) ∧
        (∀ j, j < m → SiteJetBoundsRing T' (T'.epsJRing Cε) j ts) ∧
        (∀ j, 1 ≤ j → j < m → T'.Lnode En j (T'.pl.tIn j) ts ∧ T'.Ljets En j (T'.pl.tIn j) ts) ∧
        (0 < m → T'.Lnode0 Cn 0 ts ∧ T'.LjetsBase En 0 ts)) →
      RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m :=
    fun m hm hl ↦
      ⟨hD, hrun, hB', hts, hm, hcar, hcwtOld, hlam, by linarith only [hlen, hts.2], helapsed, hhalf,
        hhalfExc, henf, hthr, hthrC, hlogN4,
        fun hm1 ↦
          (chainR_burnin K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T T' k βnext Λnext aPrevNext c
            t₁ ts m hD hrun hB' hts
          (hcar ts ⟨hts.1, le_rfl⟩) hm1 hm).1,
        fun hm1 ↦
          (chainR_burnin K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T T' k βnext Λnext aPrevNext c
            t₁ ts m hD hrun hB' hts
          (hcar ts ⟨hts.1, le_rfl⟩) hm1 hm).2.1,
        (chainR_burnin K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T T' k βnext Λnext aPrevNext c t₁
          ts 1 hD hrun hB' hts
          (hcar ts ⟨hts.1, le_rfl⟩) le_rfl hD.hk).2.2, hl⟩
  have main : ∀ m, m ≤ k →
      (∀ j, 1 ≤ j → j ≤ m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts ∧
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' j ts ∧
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts ∧
        T'.pl.H2m j ts) ∧
      (∀ j, j ≤ m → SiteJetBoundsRing T' (T'.epsJRing Cε) j ts) ∧
      (∀ j, 1 ≤ j → j ≤ m → j < k → T'.Lnode En j (T'.pl.tIn j) ts) ∧
      (T'.Lnode0 Cn 0 ts ∧ T'.LjetsBase En 0 ts) ∧
      (∀ j, 1 ≤ j → j ≤ m + 1 → j ≤ k → T'.Ljets En j (T'.pl.tIn j) ts) := by
    intro m
    induction m with
    | zero =>
        intro _
        have h0 := chainR_pde_layer K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T'
            k βnext Λnext aPrevNext c t₁ ts 0
          (hctx 0 (Nat.zero_le _) ⟨fun j hj1 hj0 ↦ absurd hj0 (by omega), fun j hj0 ↦
            absurd hj0 (by omega),
            fun j hj1 hj0 ↦ absurd hj0 (by omega), fun h00 ↦ absurd h00 (lt_irrefl 0)⟩) hNR
          (fun _ ↦ hbase0 ts ⟨hts.1, le_rfl⟩)
          hreg
          hγ hlife hthrvlR hcoreCn
          hstJ (fun h0 ↦ absurd h0 (by omega)) hμthrP
          (fun h0k ↦ absurd h0k (by have := hD.hk; omega)) (fun _ ↦ hψwin)
        obtain ⟨-, hjets, -, hnode0, hL1⟩ := h0
        refine ⟨fun j hj1 hj0 ↦ by omega, ?_, fun j hj1 hj0 ↦ by omega, hnode0 rfl, ?_⟩
        · intro j hj
          obtain rfl : j = 0 := by omega
          exact hjets
        · intro j hj1 hj hjk
          obtain rfl : j = 1 := by omega
          exact hL1 (by omega)
    | succ m ih =>
        intro hmk
        obtain ⟨hA, hB, hC, hDz, hE⟩ := ih (by omega)
        have hsucc := chainR_pde_layer K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T
            T' k βnext Λnext aPrevNext c t₁ ts (m + 1)
          (hctx (m + 1) hmk ⟨fun j hj1 hjm ↦ ⟨(hA j hj1 (by omega)).1, (hA j hj1 (by omega)).2.1,
              (hA j hj1 (by omega)).2.2.1⟩,
            fun j hjm ↦ hB j (by omega), fun j hj1 hjm ↦
              ⟨hC j hj1 (by omega) (by omega), hE j hj1 (by omega) (by omega)⟩,
            fun _ ↦ hDz⟩) hNR (fun h0 ↦ absurd h0 (Nat.succ_ne_zero m))
          hreg
          hγ hlife hthrvlR hcoreCn
          hstJ (fun hm1 ↦ hthrκP (m + 1) hm1 hmk) hμthrP
          (fun _ ↦ hψnext) (fun _ ↦ hψwin)
        obtain ⟨hrec, hjets, hnode, -, hLnext⟩ := hsucc
        refine ⟨?_, ?_, ?_, hDz, ?_⟩
        · intro j hj1 hjm
          rcases Nat.lt_or_eq_of_le hjm with hlt | rfl
          · exact hA j hj1 (by omega)
          · exact hrec (by omega)
        · intro j hjm
          rcases Nat.lt_or_eq_of_le hjm with hlt | rfl
          · exact hB j (by omega)
          · exact hjets
        · intro j hj1 hjm hjk
          rcases Nat.lt_or_eq_of_le hjm with hlt | rfl
          · exact hC j hj1 (by omega) hjk
          · exact hnode (by omega) hjk
        · intro j hj1 hjm hjk
          rcases Nat.lt_or_eq_of_le hjm with hlt | rfl
          · exact hE j hj1 (by omega) hjk
          · exact hLnext (by omega)
  obtain ⟨hA, hB, hC, hDz, hE⟩ := main k le_rfl
  have hk : 1 ≤ k := hD.hk
  have hdeg : ts = T.pl.t k → T'.Lnode En k (T'.pl.tIn k) ts ∧
      T'.Ljets En (k + 1) (T'.pl.tIn (k + 1)) ts := by
    intro hts0
    subst hts0
    have hctxk := hctx k le_rfl ⟨fun j hj1 hjk ↦
        ⟨(hA j hj1 (by omega)).1, (hA j hj1 (by omega)).2.1, (hA j hj1 (by omega)).2.2.1⟩,
      fun j hjk ↦ hB j (by omega), fun j hj1 hjk ↦
        ⟨hC j hj1 (by omega) hjk, hE j hj1 (by omega) (by omega)⟩, fun _ ↦ hDz⟩
    have hψk : 0 < (T'.pl.P k).psi0 ∧ (T'.pl.P k).psi0 ≤ 0.01 := by
      obtain ⟨R, -, -, Kc', hRH, -⟩ := (hA k hk le_rfl).1
      exact ⟨hRH.gauge.psi0_pos, hRH.gauge.psi0_le⟩
    have hSWk : ∀ u ∈ Icc (T.pl.t k) (T.pl.t k), (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k u‖ ∧
        ‖T'.pl.xiN k u‖ ≤ 6.5 / (T'.pl.P k).psi0 := by
      intro u hu
      obtain rfl : u = T.pl.t k := le_antisymm hu.2 hu.1
      have hX := (hag.fields k le_rfl (T.pl.t k) le_rfl).2.2.2
      have hk0 : k ≠ 0 := by omega
      have hxi : T'.pl.xiN k (T.pl.t k) = T.pl.xiN k (T.pl.t k) := by
        simp only [Tower.TowerData.xiN, hk0, ↓reduceIte, hX]
      have hPk : T'.pl.P k = T.pl.P k := (hag.params k le_rfl).1
      have hw := hD.state.1.W3_stretch k hk le_rfl
      have hψ : T.pl.psi0 k = (T'.pl.P k).psi0 := by unfold Tower.TowerData.psi0; rw [hPk]
      rw [hψ] at hw
      rw [hxi]
      obtain ⟨hw1, hw2⟩ := hw
      have hp := hψk.1
      constructor
      · have h1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
            1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
        have h2 : (1 : ℝ) ≤ ‖T.pl.xiN k (T.pl.t k)‖ := by
          nlinarith [hψk.2, norm_nonneg (T.pl.xiN k (T.pl.t k))]
        linarith
      · rw [le_div_iff₀ hp]; linarith
    have hT12k : ∃ Dk : ℝ → (R2 →L[ℝ] R2), ∃ Ek : ℝ → (R2 →L[ℝ] R2), ∃ trk : ℝ → ℝ,
      (∀ u ∈ Icc (T.pl.t k) (T.pl.t k),
        HasDerivWithinAt (T'.pl.xi k) (-(ContinuousLinearMap.adjoint (Dk u)) (T'.pl.xi k u))
        (Icc (T.pl.t k) (T.pl.t k)) u) ∧
      (∀ u ∈ Icc (T.pl.t k) (T.pl.t k), Dk u = (deriv T'.pl.ψ u) • Tower.Jop +
        (trk u) • ContinuousLinearMap.id ℝ R2 +
        (∑ j ∈ Finset.range k, (T'.conjFactor j u * T'.pl.Omega j u) •
          ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi j u)))
            (Layer.perp (Tower.unitVec (T'.pl.xi j u)))) + Ek u) ∧
      (∀ u ∈ Icc (T.pl.t k) (T.pl.t k), ‖Ek u‖ * ((T.pl.t k) - T.pl.t k) ≤ 1 / 2) ∧
      (∀ u ∈ Icc (T.pl.t k) (T.pl.t k), ‖fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
        (T'.conjFactor k u * T'.pl.Omega k u) • ContinuousLinearMap.smulRight
          (innerSL ℝ (Tower.unitVec (T'.pl.xi k u))) (Layer.perp (Tower.unitVec (T'.pl.xi k u)))‖ ≤
            (0 : ℝ)) ∧
      (∀ u ∈ Icc (T.pl.t k) (T.pl.t k),
        |inner ℝ (Tower.unitVec (T'.pl.xi k u)) ((fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
        (T'.conjFactor k u * T'.pl.Omega k u) • ContinuousLinearMap.smulRight
          (innerSL ℝ (Tower.unitVec (T'.pl.xi k u))) (Layer.perp (Tower.unitVec (T'.pl.xi k u))))
        (Layer.perp (Tower.unitVec (T'.pl.xi k u))))| ≤ (0 : ℝ)) ∧
      (∀ u ∈ Icc (T.pl.t k) (T.pl.t k), trk u = 0) := by
      refine ⟨(fun u ↦ fderiv ℝ (T'.Vlt (k + 1) u) 0 - (T'.conjFactor k u * T'.pl.Omega k u) •
          ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
          (Layer.perp (Tower.unitVec (T'.pl.xi k u)))),
          (fun u ↦ (fderiv ℝ (T'.Vlt (k + 1) u) 0 - (T'.conjFactor k u * T'.pl.Omega k u) •
            ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
            (Layer.perp (Tower.unitVec (T'.pl.xi k u)))) -
          ((deriv T'.pl.ψ u) • Tower.Jop + (0 : ℝ) • ContinuousLinearMap.id ℝ R2 +
            (∑ j ∈ Finset.range k, (T'.conjFactor j u * T'.pl.Omega j u) •
              ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi j u)))
              (Layer.perp (Tower.unitVec (T'.pl.xi j u)))))), fun _ ↦
          0, ?_, ?_, ?_, ?_, ?_, fun _ _ ↦ rfl⟩
      · intro u _
        exact HasFDerivWithinAt.of_subsingleton
            (by rw [Set.Icc_self]; exact Set.subsingleton_singleton)
      · intro u _; exact (add_sub_cancel _ _).symm
      · intro u _; rw [sub_self, mul_zero]; norm_num
      · intro u _; simp
      · intro u _; simp
    have hΛkk : ∃ Λk : ℝ → ℝ, Λk (T.pl.t k) = 0 ∧ MonotoneOn Λk (Icc (T.pl.t k) (T.pl.t k)) ∧
      (∀ u ∈ Icc (T.pl.t k) (T.pl.t k), HasDerivWithinAt Λk |T'.conjFactor k u *
        T'.pl.Omega k u| (Icc (T.pl.t k) (T.pl.t k)) u) ∧ Λk (T.pl.t k) ≤ (0 : ℝ) :=
      ⟨fun _ ↦ 0, rfl, fun _ _ _ _ _ ↦ le_rfl,
        fun u _ ↦ HasFDerivWithinAt.of_subsingleton
          (by rw [Set.Icc_self]; exact Set.subsingleton_singleton), le_rfl⟩
    have hεJk := chainR_pde_layer_aux_epsJ_ofCtx K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
        Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ (T.pl.t k) k hctxk
    have hnodeK := pdeR_row11_Lnode K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T'
        k βnext Λnext aPrevNext c t₁ (T.pl.t k) k hctxk hNR (fun _ ↦ (hA k hk le_rfl).2.2.1)
        (fun _ ↦ (hA k hk le_rfl).2.2.2)
      (fun hm1 ↦ hD.h1Cr k hm1 le_rfl)
      (fun hm1 ↦ chainR_pde_layer_aux_aflat (h := hctxk) (hm := hm1))
      (fun hm1 ↦ chainR_pde_layer_aux_nprev K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ (T.pl.t k) k hctxk hm1)
      (fun hm1 ↦ mu_L1_small_parked_ring K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b
        T T' k βnext Λnext aPrevNext c t₁ (T.pl.t k) k hctxk hm1 hreg hμthrP)
      (fun hm1 ↦ hthrκP k hm1 le_rfl)
      (fun hm1 ↦ chainR_pde_layer_aux_ampwin K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁ (T.pl.t k) k hctxk hm1)
      hreg (fun j hj hjk ↦ hγ j hj (by omega)) hlife (fun _ ↦ hψnext) (fun _ ↦
        hψwin.2.trans (by norm_num))
      0 0 0 0 (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ hT12k)
      (fun _ ↦ by rw [sub_self, zero_mul, zero_mul]; norm_num)
      (fun _ u _ ↦ by rw [sub_self, mul_zero])
      (fun _ ↦ hΛkk) (fun _ ↦ by norm_num)
      (fun _ ↦ by have : 0 < (T'.pl.P (k + 1)).psi0 := hψwin.1; positivity)
      (fun _ ↦ by rw [sub_self]; norm_num)
      (fun _ u _ ↦ by rw [sub_self, mul_zero]; norm_num)
      (fun _ ↦ hSWk) hεJk
      (steerSiteJetsConstR g η (T'.pl.P 1).M) (fun h0 ↦ absurd h0 (by omega)) (fun h0 ↦
        absurd h0 (by omega))
    have hCk : ∀ j, 1 ≤ j → j ≤ k → T'.Lnode En j (T'.pl.tIn j) (T.pl.t k) := by
      intro j hj1 hjk
      rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
      · exact hC j hj1 hjk hlt
      · exact hnodeK.1 hj1
    have hLK := pdeR_row12_Ljets K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k
        βnext Λnext aPrevNext c t₁ (T.pl.t k) k hctxk hNR hreg hcoreCn (fun j hj1 hjk ↦
          (hA j hj1 hjk).2.2.1)
      (fun j hj1 hjk ↦ (hA j hj1 hjk).1) hCk hγ hthrvlR (fun _ hlt ↦ absurd hlt (lt_irrefl _))
    exact ⟨hnodeK.1 hk, hLK.1⟩
  have hSzCn : ∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m ts := by
    intro m hm1 hmk
    have hctxm := hctx m hmk ⟨fun j hj1 hjm ↦
        ⟨(hA j hj1 (by omega)).1, (hA j hj1 (by omega)).2.1, (hA j hj1 (by omega)).2.2.1⟩,
      fun j hjm ↦ hB j (by omega), fun j hj1 hjm ↦
        ⟨hC j hj1 (by omega) (by omega), hE j hj1 (by omega) (by omega)⟩, fun _ ↦ hDz⟩
    have hPDEm : T'.StagePDEAtRing Cr m ts := (hA m hm1 hmk).1
    have hNm : T'.pl.N m = (T'.pl.P m).N := by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hIF : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cn m ts :=
      stagePDEAtRing_mono T' Cr Cn hCrCn m ts hPDEm
    exact pdeR_row6_sizes_at K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k
        βnext Λnext aPrevNext c t₁ ts m hctxm hm1 Cn
      (by rw [← hNm]; exact hthrCn T' m hm1 (hNSt m hm1 (by omega))) hIF
  refine ⟨fun m hm1 hmk ↦ ⟨(hA m hm1 hmk).1, (hA m hm1 hmk).2.1⟩, fun m hm1 hmk ↦
      (hA m hm1 hmk).2.2.1, fun i hi ↦ hB i hi,
    fun m hm1 hmk ↦ (hA m hm1 hmk).2.2.2, ?_, ?_, hDz.1, hDz.2, hSzCn⟩
  · intro m hm1 hmk hor
    rcases Nat.lt_or_eq_of_le hmk with hlt | rfl
    · exact hC m hm1 hmk hlt
    · rcases hor with hlt | heq
      · exact absurd hlt (lt_irrefl _)
      · exact (hdeg heq).1
  · intro m hm1 hmk hor
    by_cases hle : m ≤ k
    · exact hE m hm1 hmk hle
    · obtain rfl : m = k + 1 := by omega
      rcases hor with hle' | heq
      · exact absurd hle' hle
      · exact (hdeg heq).2

/-- Gauge arithmetic for `L ≥ 4` and `0 ≤ a ≤ e`: `(L^(e+10))²` dominates 1 and `12000 L^a L^e`,
`L^(2e+8)` dominates `48000 L^a L^e`, and `1 ≤ L^a ≤ L^e`. -/
private theorem chainR_pde_aux_rootGauge (L a e : ℝ) (hL : 4 ≤ L) (ha : 0 ≤ a) (hae : a ≤ e) :
    1 ≤ (L ^ (e + 10)) ^ 2 ∧ 12000 * (L ^ a * L ^ e) ≤ (L ^ (e + 10)) ^ 2 ∧
    48000 * (L ^ a * L ^ e) ≤ L ^ (2 * e + 8) ∧
    (1 ≤ L ^ a ∧ L ^ a ≤ L ^ e) := by
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hae0 : L ^ a * L ^ e = L ^ (a + e) := by rw [Real.rpow_add hL0]
  have hsq : (L ^ (e + 10)) ^ 2 = L ^ (a + e) * L ^ (e - a + 20) := by
    rw [sq, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; ring_nf
  have hph : L ^ (2 * e + 8) = L ^ (a + e) * L ^ (e - a + 8) := by
    rw [← Real.rpow_add hL0]; ring_nf
  have h4_20 : (12000 : ℝ) ≤ L ^ (e - a + 20) := by
    have h1 : (4 : ℝ) ^ (20 : ℝ) ≤ L ^ (20 : ℝ) := Real.rpow_le_rpow (by norm_num) hL (by norm_num)
    have h2 : L ^ (20 : ℝ) ≤ L ^ (e - a + 20) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    linarith
  have h4_8 : (48000 : ℝ) ≤ L ^ (e - a + 8) := by
    have h1 : (4 : ℝ) ^ (8 : ℝ) ≤ L ^ (8 : ℝ) := Real.rpow_le_rpow (by norm_num) hL (by norm_num)
    have h2 : L ^ (8 : ℝ) ≤ L ^ (e - a + 8) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    linarith
  have hpe : 0 ≤ L ^ (a + e) := Real.rpow_nonneg hL0.le _
  refine ⟨?_, ?_, ?_, Real.one_le_rpow hL1 ha, Real.rpow_le_rpow_of_exponent_le hL1 hae⟩
  · exact one_le_pow₀ (Real.one_le_rpow hL1 (by linarith))
  · rw [hae0, hsq, mul_comm (12000 : ℝ)]; exact mul_le_mul_of_nonneg_left h4_20 hpe
  · rw [hae0, hph, mul_comm (48000 : ℝ)]; exact mul_le_mul_of_nonneg_left h4_8 hpe

/-- On a carried window the centre stays in the core: `‖xc u‖ < ell0 / 2` and `‖xc u‖ ≤ r₀ / 2`. -/
private theorem chainR_pde_aux_coreX
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (ts : ℝ) (hts : ts ∈ Ioc (T.pl.t k) t₁) (hreg : T'.RunRegular k t₁)
    (hcoreCn : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2))
    (hhalfExc : T'.gaugeL (excLetter En) 1 ≤ T'.gaugeL Cn 1 / 2) (hlog4 : 4 ≤ Real.log (T'.pl.N 1))
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) :
    ∀ u ∈ Icc 0 ts, ‖T'.xc u‖ < 1 / 2 * b.ell0 ∧ ‖T'.xc u‖ ≤ g.r₀ / 2 := by
  intro u hu
  have hag : T.pl.AgreesUpTo T'.pl k := hrun.1.pl
  have hN1 : T'.pl.N 1 = (T'.pl.P 1).N := by simp [Tower.TowerData.N]
  have hN1pos : 0 < T'.pl.N 1 := by rw [hN1]; exact Real.exp_pos _
  have hGn0 : 0 ≤ T'.gaugeL Cn 1 := by
    simp only [EulerBlowup.Ring.Tower.TowerData.gaugeL, BoussinesqBlowup.Layer.LayerParams.gauge]
    exact Real.rpow_nonneg (by rw [← hN1]; linarith) _
  have hdTu : T'.dTot 0 u ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 := by
    rcases le_or_gt u (T.pl.t k) with hle | hlt
    · have hAg := hrun.1
      have hP1 : T'.pl.P 1 = T.pl.P 1 := (hag.params 1 hD.hk).1
      have hN1T : T'.pl.N 1 = T.pl.N 1 := by simp only [Tower.TowerData.N, hP1, hag.base]
      have hβ1 : T'.betaL 1 = T.betaL 1 := by unfold TowerData.betaL; rw [hP1]
      have hg1 : T'.gaugeL (excLetter En) 1 = T.gaugeL (excLetter En) 1 := by
        unfold TowerData.gaugeL; rw [hP1]
      have hxd : ∀ v, v ≤ T.pl.t k → T'.xcDot v = T.xcDot v := by
        intro v hv
        rcases lt_or_eq_of_le hv with hvlt | heq'
        · unfold TowerData.xcDot nodeVel
          have hev : T'.xc =ᶠ[nhds v] T.xc :=
            Filter.eventually_of_mem (Iio_mem_nhds hvlt) fun w hw ↦ hAg.site w (le_of_lt hw)
          exact (hev.filter_mono nhdsWithin_le_nhds).derivWithin_eq (hAg.site v hv)
        · rw [heq']; exact hAg.site_deriv
      have hI : T'.dTot 0 u = T.dTot 0 u := by
        unfold Tower.TowerData.dTot
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [uIcc_of_le hu.1] at hv
        show ‖T'.xcDot v‖ = ‖T.xcDot v‖
        rw [hxd v (hv.2.trans hle)]
      have hex := hD.excStrict u ⟨hu.1, hle⟩
      rw [← hN1T, ← hβ1, ← hg1, ← hI] at hex
      have hp0 : 0 ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) := Real.rpow_nonneg hN1pos.le _
      calc T'.dTot 0 u ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1 := hex
        _ ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * (T'.gaugeL Cn 1 / 2) :=
          mul_le_mul_of_nonneg_left hhalfExc hp0
        _ ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 := by nlinarith
    · exact (hcar u ⟨hlt.le, hu.2⟩).2.2.2.2.2.2.1
  have hsm : ContDiffOn ℝ 1 T'.xc (Icc 0 u) :=
    (hreg.site.of_le (by norm_num)).mono (Icc_subset_Icc le_rfl (hu.2.trans hts.2))
  have hxc : ‖T'.xc u‖ ≤ T'.dTot 0 u := (site_within_dTot T' u hu.1 hB'.xc_zero hsm).1
  have h1 := (hxc.trans hdTu).trans hcoreCn
  have hℓ := b.ell0_pos
  have hR := g.R₀_le
  have hr := g.r₀_pos
  have ha := h1.trans (min_le_left _ _)
  have hb := h1.trans (min_le_right _ _)
  exact ⟨by linarith, by linarith⟩

/-- For `1 ≤ N1 ≤ Nk`, `Nk² ≤ Nk1` and `β ≤ 1/80`, `Nk1 ^ (-2 + 5β) ≤ N1 ^ (-2 + 2β1)`. -/
private theorem chainR_pde_aux_childSlack (N1 Nk Nk1 β β1 : ℝ) (h1 : 1 ≤ N1) (h1k : N1 ≤ Nk)
    (hsq : Nk ^ 2 ≤ Nk1)
    (hβ : β ≤ 1 / 80) (hβ1 : 0 < β1) : Nk1 ^ (-2 + 5 * β) ≤ N1 ^ (-2 + 2 * β1) := by
  have hN1sq : N1 ^ 2 ≤ Nk1 := (pow_le_pow_left₀ (by linarith) h1k 2).trans hsq
  have h1sq : 1 ≤ N1 ^ 2 := one_le_pow₀ h1
  have hk1 : 1 ≤ Nk1 := h1sq.trans hN1sq
  have hk0 : 0 < Nk1 := by linarith
  have h10 : 0 < N1 := by linarith
  calc Nk1 ^ (-2 + 5 * β) ≤ Nk1 ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    _ = Nk1⁻¹ := Real.rpow_neg_one _
    _ ≤ (N1 ^ 2)⁻¹ := by rw [inv_le_inv₀ hk0 (by positivity)]; exact hN1sq
    _ = N1 ^ (-(2 : ℝ)) := by rw [Real.rpow_neg h10.le, Real.rpow_two]
    _ ≤ N1 ^ (-2 + 2 * β1) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

/-- With `log N 1 ≥ 4`, `1 ≤ N 1 ≤ N k` along the run and `N k` agrees with the tower. -/
private theorem chainR_pde_aux_N1le
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hlog4 : 4 ≤ Real.log (T.pl.N 1)) : 1 ≤ T'.pl.N 1 ∧ T'.pl.N 1 ≤ T'.pl.N k ∧
    T'.pl.N k = T.pl.N k := by
  have hk := hD.hk
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl
      hD.state.1.t_mono
  have hNpos' : ∀ m, 1 ≤ m → 0 < T.pl.N m := fun m hm ↦ by
    have : T.pl.N m = (T.pl.P m).N := by simp [Tower.TowerData.N, show m ≠ 0 by omega]
    rw [this]; exact Real.exp_pos _
  have hlogMono : ∀ n : ℕ, 1 ≤ n → n ≤ k → Real.log (T.pl.N 1) ≤ Real.log (T.pl.N n) := by
    intro n hn hnk
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; exact le_rfl
      · have h1 := ih hpos (by omega)
        have h3 := (hD.state.1.S7_gauge n hpos hnk).2.2.2
        linarith
  have hN1T : T'.pl.N 1 = T.pl.N 1 := (hsc 1 hk).2.2.2.1
  have hNkT : T'.pl.N k = T.pl.N k := (hsc k le_rfl).2.2.2.1
  have h1 : 1 ≤ T.pl.N 1 := by
    have h := Real.add_one_le_exp (Real.log (T.pl.N 1))
    rw [Real.exp_log (hNpos' 1 le_rfl)] at h; linarith
  refine ⟨by rw [hN1T]; exact h1, ?_, hNkT⟩
  rw [hN1T, hNkT]; exact (Real.log_le_log_iff (hNpos' 1 le_rfl) (hNpos' k hk)).1
      (hlogMono k hk le_rfl)

/-- The total drift `dTot 0` is monotone in time when the centre path is `C¹`. -/
private theorem chainR_pde_aux_dTotMono (T' : TowerData g κc Pr) (t u : ℝ) (hu : u ∈ Icc 0 t)
    (hsm : ContDiffOn ℝ 1 T'.xc (Icc 0 t)) :
    T'.dTot 0 u ≤ T'.dTot 0 t := by
  rcases eq_or_lt_of_le (hu.1.trans hu.2) with h0 | htpos
  · have hu0 : u = 0 := le_antisymm (h0 ▸ hu.2) hu.1
    subst hu0; rw [← h0]
  · have hg'c : ContinuousOn (derivWithin T'.xc (Icc 0 t)) (Icc 0 t) :=
      hsm.continuousOn_derivWithin (uniqueDiffOn_Icc htpos) le_rfl
    have heq : ∀ x ∈ Ioo 0 t, T'.xcDot x = derivWithin T'.xc (Icc 0 t) x := by
      intro x hx
      change derivWithin T'.xc (Ici 0) x = derivWithin T'.xc (Icc 0 t) x
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx.1),
          derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    set F : ℝ → ℝ := fun x ↦ ‖derivWithin T'.xc (Icc 0 t) x‖ with hF
    have hFc : ContinuousOn F (Icc 0 t) := hg'c.norm
    have hFi : ∀ a b, a ∈ Icc 0 t → b ∈ Icc 0 t → IntervalIntegrable F volume a b := fun a b ha hb ↦
      (hFc.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
    have hD : ∀ s ∈ Icc 0 t, T'.dTot 0 s = ∫ x in (0 : ℝ)..s, F x := by
      intro s hs
      unfold TowerData.dTot
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [MeasureTheory.Measure.ae_ne volume t] with x hxt hx
      rw [Set.uIoc_of_le hs.1] at hx
      rw [hF, heq x ⟨hx.1, lt_of_le_of_ne (hx.2.trans hs.2) hxt⟩]
    rw [hD u hu, hD t ⟨hu.1.trans hu.2, le_rfl⟩,
      ← intervalIntegral.integral_add_adjacent_intervals (hFi 0 u ⟨le_rfl, hu.1.trans hu.2⟩ hu)
        (hFi u t hu ⟨hu.1.trans hu.2, le_rfl⟩)]
    have hnn : 0 ≤ ∫ x in u..t, F x := intervalIntegral.integral_nonneg hu.2 fun x _ ↦ norm_nonneg _
    linarith

set_option maxHeartbeats 400000 in
-- 240318 heartbeats: 35 `omega`, 16 `norm_num`, 14 `simp`; 346-line proof, 155-line statement
/-- The partial differential equation records of the chain step at `ts`: from the stage hypotheses
and the carried facts on `[t k, ts]`, the run satisfies the stage PDE, size, jet, node and H2
records, the child has its growing node bound `LnodeGrow Cd`, and the size rows hold with letter
`Cn`. -/
theorem chainR_pde (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En
    Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hlen : t₁ - T.pl.t k ≤ 2) (ts : ℝ)
    (hts : ts ∈ Ioc (T.pl.t k) t₁)
    (hcwtOld : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t k) ts, T'.cwt m u = 1)
    (hgrow : ∀ s ∈ Ioc (T.pl.t k) ts, (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s)
    (hbase0 : ∀ s ∈ Icc (T.pl.t k) ts, SiteJetBoundsRing T' (T'.epsJRing Cε) 0 s)
    (εT εN LO LI : ℝ) (hεT0 : 0 ≤ εT) (hεN0 : 0 ≤ εN) (hLO0 : 0 ≤ LO) (hLI0 : 0 ≤ LI)
    (hxiT : ∀ u ∈ Icc (T.pl.t k) ts, HasDerivWithinAt (T'.pl.xi (k + 1))
      (-(ContinuousLinearMap.adjoint (fderiv ℝ (T'.Vlt (k + 1) u) (T'.nodeRel (k + 1) u)))
        (T'.pl.xi (k + 1) u)) (Icc (T.pl.t k) ts) u)
    (hT12 : ∃ Dk : ℝ → (R2 →L[ℝ] R2), ∃ Ek : ℝ → (R2 →L[ℝ] R2), ∃ trk : ℝ → ℝ,
      (∀ u ∈ Icc (T.pl.t k) ts,
        HasDerivWithinAt (T'.pl.xi k) (-(ContinuousLinearMap.adjoint (Dk u)) (T'.pl.xi k u))
        (Icc (T.pl.t k) ts) u) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, Dk u = (deriv T'.pl.ψ u) • Tower.Jop +
        (trk u) • ContinuousLinearMap.id ℝ R2 +
        (∑ j ∈ Finset.range k, (T'.conjFactor j u * T'.pl.Omega j u) •
          ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi j u)))
            (Layer.perp (Tower.unitVec (T'.pl.xi j u)))) + Ek u) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, ‖Ek u‖ * (ts - T.pl.t k) ≤ 1 / 2) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, ‖fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
        (T'.conjFactor k u * T'.pl.Omega k u) • ContinuousLinearMap.smulRight
          (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
            (Layer.perp (Tower.unitVec (T'.pl.xi k u)))‖ ≤ εT) ∧
      (∀ u ∈ Icc (T.pl.t k) ts,
        |inner ℝ (Tower.unitVec (T'.pl.xi k u)) ((fderiv ℝ (T'.Vlt (k + 1) u) 0 - Dk u -
        (T'.conjFactor k u * T'.pl.Omega k u) • ContinuousLinearMap.smulRight
          (innerSL ℝ (Tower.unitVec (T'.pl.xi k u))) (Layer.perp (Tower.unitVec (T'.pl.xi k u))))
        (Layer.perp (Tower.unitVec (T'.pl.xi k u))))| ≤ εN) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, trk u = 0))
    (hSt : εT * (ts - T.pl.t k) * (T'.pl.P k).gammaStar ≤ 1 / 2)
    (hΩolder : ∀ u ∈ Icc (T.pl.t k) ts,
      (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u|) * (ts - T.pl.t k) ≤ LO)
    (hΛk : ∃ Λk : ℝ → ℝ, Λk (T.pl.t k) = 0 ∧ MonotoneOn Λk (Icc (T.pl.t k) ts) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, HasDerivWithinAt Λk |T'.conjFactor k u *
        T'.pl.Omega k u| (Icc (T.pl.t k) ts) u) ∧ Λk ts ≤ LI)
    (hLO : LO ≤ 4) (hLI : LI ≤ 12 / (T'.pl.P (k + 1)).psi0)
    (hSn : εN * (ts - T.pl.t k) * (1 + LO + LI) * (T'.pl.P k).gammaStar ≤ 1 / 16)
    (hT3 : ∀ u ∈ Icc (T.pl.t k) ts, (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u| *
      |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (Layer.perp (Tower.unitVec (T'.pl.xi k u)))|) * (ts -
          T.pl.t k) ≤ 1 / 4)
    (hSW : ∀ u ∈ Icc (T.pl.t k) ts, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k u‖ ∧
          ‖T'.pl.xiN k u‖ ≤ 6.5 / (T'.pl.P k).psi0)
    (hψmono : (T'.pl.P (k + 1)).psi0 ≤ (T'.pl.P k).psi0)
    (hera : ts - T.pl.t k ≤ T.pl.varsigma k)
    (hfanAng : ∀ u ∈ Icc (T.pl.t k) ts, ∀ j, j < k →
      |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (perp (Tower.unitVec (T'.pl.xi k u)))| ≤
          0.7 * T'.pl.psi0 (j + 1))
    (hσw : ∀ (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) ts)),
          T'.IsKinOnRing (k + 1) ts R →
      Layer.sigmaNext κc Pr (T'.pl.P (k + 1)) R (T'.pl.N k) ts ≤
          T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1))
    (hreg : T'.RunRegular k t₁)
    (hψnext : (T'.pl.psi0 (k + 1))⁻¹ ≤ T'.pl.N k ^ ((T'.pl.P k).β / 2) * T'.gaugeL Cr k)
    (hψwin : 0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (hγ : ∀ j, 1 ≤ j → j ≤ k + 1 → 10 / T'.pl.psi0 j ≤ T'.gaugeL Cr j)
    (hlife : ∀ j, 1 ≤ j → j ≤ k → ts - T'.pl.tIn j ≤ 2 * Real.log (T'.pl.N j))
    (hthrvlR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlNthrRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤ T'.pl.N j)
    (hvlCR : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
          Real.log (T'.pl.N j) ^ NvlCRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤
            T'.pl.N j ^ ((T'.pl.P j).β / 2))
    (hcoreCn : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2))
    (hstJ : steerSiteJetsConstR g η (T'.pl.P 1).M + b.Gbar0 + 1 ≤ T'.gaugeL En 1)
    (hthrκP : ∀ m, 1 ≤ m → m ≤ k →
      12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) / g.r₀ +
        (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) +
          ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ
              0| * (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7)
    (hμthrP : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      Real.log (T'.pl.N j) * T'.pl.N j ^ (1 / 4 : ℝ) *
          (CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
              Real.log (T'.pl.P j).N ^ CshRingOf g K hK Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
            (6 * (T'.pl.N j ^ ((T'.pl.P j).β / 2) * T'.gaugeL Cr j)) * (T'.pl.P j).N ^
              (-2 + 11 / 4 * (T'.pl.P j).β)) ≤ 1e-9 ∧
        Real.log (T'.pl.N j) * ((4 * T'.gaugeL Cr j ^ 2 + 2) *
          (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j)) ≤ 1e-9 ∧
        Real.log (T'.pl.N j) ^ 2 * (T'.pl.N j ^ (-4 + 4 * T'.betaL j) * T'.gaugeL Cn j ^ 3) ≤ 1e-9)
    (hψ1 : ∀ v ∈ Icc 0 ts, |deriv T'.pl.ψ v| ≤ 1)
    (hphase0 : ∀ u ∈ Icc 0 (T.pl.t k),
      |T'.basePhaseOff u| ≤ u * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (phaseLetter En) 1))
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
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hhalf : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL En j ≤ T'.gaugeL Cn j / 2)
              (hhalfExc : T'.gaugeL (excLetter En) 1 ≤ T'.gaugeL Cn 1 / 2)
              (henf : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → EnFloor β ≤ En β)
    (hthrEn : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
              T'.pl.N j → NEn (T'.pl.P j).β ≤ T'.pl.N j)
    (hthrCd : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
              T'.pl.N j → NCd (T'.pl.P j).β ≤ T'.pl.N j)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j))
    (hCrCn : ∀ β : ℝ, Cr β ≤ Cn β) (hthrCn : ∀ (T' : TowerData g κc Pr) (m : ℕ), 1 ≤ m →
              NStar (T'.pl.P m).β ≤ T'.pl.N m →
      NthrRingOf g K hK Pr (T'.pl.P m).β (Cn (T'.pl.P m).β) χ₀ hχ ≤ T'.pl.N m)
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) :
    StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k ts ∧
              StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k ts ∧ StageJets Cε T' k ts ∧
              StageNodes En T' k ts ∧
      Tower.StageH2 T'.pl k ts ∧ T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) ts ∧
    (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m ts) := by
  have hag : T.pl.AgreesUpTo T'.pl k := hrun.1.pl
  have hNSt : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j := by
    intro j hj1 hjk
    rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
    · have hjk' : j ≤ k := by omega
      have hP : T'.pl.P j = T.pl.P j := (hag.params j hjk').1
      have hN : T'.pl.N j = T.pl.N j := by
        simp only [Tower.TowerData.N, hP, hag.base]
      rw [hP, hN]
      exact hD.thr j hj1 hjk'
    · have hβ : (T'.pl.P (k + 1)).β = βnext := hrun.2.1
      have hN : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by rfl
      rw [hβ, hN]
      exact hlam.1
  have hthr : ∀ j, 1 ≤ j → j ≤ k + 1 → NEn (T'.pl.P j).β ≤ T'.pl.N j := fun j hj1 hjk ↦
    hthrEn T' j hj1 hjk (hNSt j hj1 hjk)
  have hthrC : ∀ j, 1 ≤ j → j ≤ k + 1 → NCd (T'.pl.P j).β ≤ T'.pl.N j := fun j hj1 hjk ↦
    hthrCd T' j hj1 hjk (hNSt j hj1 hjk)
  have hctx : ∀ m, m ≤ k →
      ((∀ j, 1 ≤ j → j < m → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts ∧
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' j ts ∧
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts) ∧
        (∀ j, j < m → SiteJetBoundsRing T' (T'.epsJRing Cε) j ts) ∧
        (∀ j, 1 ≤ j → j < m → T'.Lnode En j (T'.pl.tIn j) ts ∧ T'.Ljets En j (T'.pl.tIn j) ts) ∧
        (0 < m → T'.Lnode0 Cn 0 ts ∧ T'.LjetsBase En 0 ts)) →
      RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m :=
    fun m hm hl ↦
      ⟨hD, hrun, hB', ⟨hts.1.le, hts.2⟩, hm, hcar, hcwtOld, hlam, by linarith only [hlen, hts.2],
        helapsed, hhalf, hhalfExc, henf, hthr, hthrC, hlogN4,
        fun hm1 ↦
          (chainR_burnin K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T T' k βnext Λnext aPrevNext c
            t₁ ts m hD hrun hB' ⟨hts.1.le, hts.2⟩
          (hcar ts ⟨hts.1.le, le_rfl⟩) hm1 hm).1,
        fun hm1 ↦
          (chainR_burnin K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T T' k βnext Λnext aPrevNext c
            t₁ ts m hD hrun hB' ⟨hts.1.le, hts.2⟩
          (hcar ts ⟨hts.1.le, le_rfl⟩) hm1 hm).2.1,
        (chainR_burnin K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T T' k βnext Λnext aPrevNext c t₁
          ts 1 hD hrun hB' ⟨hts.1.le, hts.2⟩
          (hcar ts ⟨hts.1.le, le_rfl⟩) le_rfl hD.hk).2.2, hl⟩
  obtain ⟨hPDEs, hSZ, hB, hH2s, hC0, hE0, hN0, hLB, hSzCn⟩ :=
    chainR_pde_pre K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k βnext
        Λnext aPrevNext
    hD hNR c T' t₁ hrun hB' hlam hlen ts ⟨hts.1.le, hts.2⟩ hcwtOld hbase0 hreg hψnext hψwin hγ hlife
      hthrvlR hcoreCn
    hstJ hthrκP hμthrP
    helapsed hhalf hhalfExc henf hthrEn hthrCd hlogN4 hCrCn hthrCn hcar
  have hA : ∀ j, 1 ≤ j → j ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' j ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts ∧ T'.pl.H2m j ts :=
    fun j hj1 hjk ↦ ⟨(hPDEs j hj1 hjk).1, (hPDEs j hj1 hjk).2, hSZ j hj1 hjk, hH2s j hj1 hjk⟩
  have hDz : T'.Lnode0 Cn 0 ts ∧ T'.LjetsBase En 0 ts := ⟨hN0, hLB⟩
  have hk : 1 ≤ k := hD.hk
  have hNe' : Real.exp 1 ≤ (T'.pl.P (k + 1)).N := hlam.2.2.2.1
  have hN'pos : 0 < (T'.pl.P (k + 1)).N := lt_of_lt_of_le (Real.exp_pos 1) hNe'
  have hgap : T.pl.N k ^ 2 ≤ (T'.pl.P (k + 1)).N := by
    by_cases h0 : T.pl.N k = 0
    · rw [h0]; simpa using hN'pos.le
    · have hsq : 0 < T.pl.N k ^ 2 := by positivity
      calc T.pl.N k ^ 2 = Real.exp (Real.log (T.pl.N k ^ 2)) := (Real.exp_log hsq).symm
        _ = Real.exp (2 * Real.log (T.pl.N k)) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.exp (Real.log ((T'.pl.P (k + 1)).N)) := Real.exp_le_exp.2 hlam.2.1
        _ = (T'.pl.P (k + 1)).N := Real.exp_log hN'pos
  have hctxk := hctx k le_rfl ⟨fun j hj1 hjk ↦ ⟨(hA j hj1 (by omega)).1, (hA j hj1 (by omega)).2.1,
      (hA j hj1 (by omega)).2.2.1⟩, fun j hjk ↦ hB j (by omega), fun j hj1 hjk ↦
        ⟨hC0 j hj1 (by omega) (Or.inl hjk), hE0 j hj1 (by omega) (Or.inl (by omega))⟩,
    fun _ ↦ hDz⟩
  have hεJk := chainR_pde_layer_aux_epsJ_ofCtx K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
      Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts k hctxk
  have hnodeK := pdeR_row11_Lnode K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k
      βnext Λnext aPrevNext c t₁ ts k hctxk hNR (fun _ ↦ hSZ k hk le_rfl) (fun _ ↦ hH2s k hk le_rfl)
    (fun hm1 ↦ hD.h1Cr k hm1 le_rfl)
    (fun hm1 ↦ chainR_pde_layer_aux_aflat (h := hctxk) (hm := hm1))
    (fun hm1 ↦ chainR_pde_layer_aux_nprev K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc
      b T T' k βnext Λnext aPrevNext c t₁ ts k hctxk hm1)
    (fun hm1 ↦ mu_L1_small_parked_ring K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T
      T' k βnext Λnext aPrevNext c t₁ ts k hctxk hm1 hreg hμthrP)
    (fun hm1 ↦ hthrκP k hm1 le_rfl)
    (fun hm1 ↦ chainR_pde_layer_aux_ampwin K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc
      b T T' k βnext Λnext aPrevNext c t₁ ts k hctxk hm1)
    hreg (fun j hj hjk ↦ hγ j hj (by omega)) hlife (fun _ ↦ hψnext) (fun _ ↦
      hψwin.2.trans (by norm_num))
    εT εN LO LI (fun _ ↦ hεT0) (fun _ ↦ hεN0) (fun _ ↦ hLO0) (fun _ ↦ hLI0) (fun _ ↦ hT12)
      (fun _ ↦ hSt) (fun _ ↦ hΩolder)
    (fun _ ↦ hΛk) (fun _ ↦ hLO) (fun _ ↦ hLI) (fun _ ↦ hSn) (fun _ ↦ hT3) (fun _ ↦ hSW) hεJk
    (steerSiteJetsConstR g η (T'.pl.P 1).M) (fun h0 ↦ absurd h0 (by omega)) (fun h0 ↦
      absurd h0 (by omega))
  have hC : ∀ m, 1 ≤ m → m ≤ k → T'.Lnode En m (T'.pl.tIn m) ts := by
    intro m hm1 hmk
    rcases Nat.lt_or_eq_of_le hmk with hlt | rfl
    · exact hC0 m hm1 hmk (Or.inl hlt)
    · exact hnodeK.1 hm1
  have hLK := pdeR_row12_Ljets K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k
      βnext Λnext aPrevNext c t₁ ts k hctxk hNR hreg hcoreCn (fun j hj1 hjk ↦ hSZ j hj1 hjk)
      (fun j hj1 hjk ↦ (hPDEs j hj1 hjk).1) hC
    hγ hthrvlR (fun _ _ ↦ hvlip)
  have hE : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.Ljets En m (T'.pl.tIn m) ts := by
    intro m hm1 hmk
    rcases Nat.lt_or_eq_of_le hmk with hlt | rfl
    · exact hE0 m hm1 hmk (Or.inl (by omega))
    · exact hLK.1
  have hdT : T'.dTot 0 ts ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1 :=
    hLK.2 rfl hts.1
  have hexcEra : ∀ u ∈ Icc 0 ts, T'.dTot 0 u ≤
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1 := fun u hu ↦
    (chainR_pde_aux_dTotMono T' ts u hu
      ((hreg.site.of_le (by norm_num)).mono (Icc_subset_Icc le_rfl hts.2))).trans hdT
  have h13 := pdeR_row13_growing K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k
      βnext Λnext aPrevNext c t₁ ts hctxk (hgrow ts ⟨hts.1, le_rfl⟩) hNR hk
    hctxk.eraLen hctxk.lamAdm.2.2.1 hctxk.lamAdm.2.2.2.1 hvlip εT εN LO LI hεT0 hεN0 hLO0 hLI0
    hxiT hT12 hSt hΩolder hΛk hLO hLI hSn hT3 hSW hψmono hσw hreg
  have hβposR : ∀ j, 0 < (T'.pl.P j).β := fun j ↦ (T'.pl.P j).β_pos
  have hβleR : ∀ j, (T'.pl.P j).β ≤ 1 / 80 := fun j ↦ (T'.pl.P j).β_le
  have hNjR : ∀ j, 1 ≤ j → T'.pl.N j = (T'.pl.P j).N := fun j hj ↦ by
    simp [Tower.TowerData.N, show j ≠ 0 by omega]
  have hL4R : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.P j).N := fun j hj hjk ↦ by
    rw [← hNjR j hj]; exact hlogN4 j hj hjk
  have hCr0R : ∀ j, 0 ≤ Cr (T'.pl.P j).β := fun j ↦ by
    have h1 := hD.cg _ (hβposR j) (hβleR j)
    have h2 : 0 < 8 / (T'.pl.P j).β := div_pos (by norm_num) (hβposR j)
    linarith
  have hCrEnR : ∀ j, Cr (T'.pl.P j).β ≤ En (T'.pl.P j).β := fun j ↦ by
    have h := hD.cd _ (hβposR j) (hβleR j); exact h.1.trans h.2
  have hRG := fun j (hj : 1 ≤ j) (hjk : j ≤ k + 1) ↦
    chainR_pde_aux_rootGauge (Real.log (T'.pl.P j).N) (Cr (T'.pl.P j).β) (En (T'.pl.P j).β)
      (hL4R j hj hjk) (hCr0R j) (hCrEnR j)
  have hN1posR : 0 < T'.pl.N 1 := by rw [hNjR 1 le_rfl]; exact Real.exp_pos _
  have hVc28 : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) ≤
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (speedLetter En) 1 ^ 2 := by
    have h := (hRG 1 le_rfl (by omega)).1
    simp only [EulerBlowup.Ring.Tower.TowerData.gaugeL,
        BoussinesqBlowup.Layer.LayerParams.gauge, speedLetter]
    exact le_mul_of_one_le_right (Real.rpow_nonneg hN1posR.le _) h
  have hroom28 : 12000 * (T'.gaugeL Cr 1 * T'.gaugeL En 1) ≤ T'.gaugeL (speedLetter En) 1 ^ 2 := by
    simp only [EulerBlowup.Ring.Tower.TowerData.gaugeL,
        BoussinesqBlowup.Layer.LayerParams.gauge, speedLetter]
    exact (hRG 1 le_rfl (by omega)).2.1
  have hroomφ28 : 48000 * (T'.gaugeL Cr 1 * T'.gaugeL En 1) ≤ T'.gaugeL (phaseLetter En) 1 := by
    simp only [EulerBlowup.Ring.Tower.TowerData.gaugeL,
        BoussinesqBlowup.Layer.LayerParams.gauge, phaseLetter]
    exact (hRG 1 le_rfl (by omega)).2.2.1
  have hP1_28 : ∀ m, 1 ≤ m → m ≤ k → 1 ≤ T'.gaugeL Cr m ∧ T'.gaugeL Cr m ≤ T'.gaugeL En m :=
    fun m hm hmk ↦ by
    simp only [EulerBlowup.Ring.Tower.TowerData.gaugeL, BoussinesqBlowup.Layer.LayerParams.gauge]
    exact (hRG m hm (by omega)).2.2.2
  have hSLCn := pdeR_row4_interval_form_s_cyl_6_aux_SLall K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor
      NEn NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts k hctxk
  have hNβ28 : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL En j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) ∧
      T'.pl.N j ^ (-(T'.pl.P j).β / 2) ≤ 1e-2 := by
    intro j hj hjk
    have hNpos : 0 < T'.pl.N j := by rw [hNjR j hj]; exact Real.exp_pos _
    have hL1 : 1 ≤ Real.log (T'.pl.P j).N := by linarith [hL4R j hj hjk]
    have hGn0 : 0 ≤ T'.gaugeL Cn j := by
      simp only [EulerBlowup.Ring.Tower.TowerData.gaugeL, BoussinesqBlowup.Layer.LayerParams.gauge]
      exact Real.rpow_nonneg (by linarith) _
    have hSL := hSLCn j hj hjk
    have h1 : T'.gaugeL En j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) := by
      have := hhalf j hj hjk; linarith
    have hCn2 : (2 : ℝ) ≤ Cn (T'.pl.P j).β := by
      have h8 := hD.cg _ (hβposR j) (hβleR j)
      have h9 : 0 < 8 / (T'.pl.P j).β := div_pos (by norm_num) (hβposR j)
      linarith [hCrCn (T'.pl.P j).β]
    have h16 : (16 : ℝ) ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) := by
      have ha : (4 : ℝ) ^ (2 : ℝ) ≤ Real.log (T'.pl.P j).N ^ (2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (hL4R j hj hjk) (by norm_num)
      have hb : Real.log (T'.pl.P j).N ^ (2 : ℝ) ≤ Real.log (T'.pl.P j).N ^ Cn (T'.pl.P j).β :=
        Real.rpow_le_rpow_of_exponent_le hL1 hCn2
      have hc : Real.log (T'.pl.P j).N ^ Cn (T'.pl.P j).β ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) := by
        have := hSL; simp only [EulerBlowup.Ring.Tower.TowerData.gaugeL,
            BoussinesqBlowup.Layer.LayerParams.gauge] at this; exact this
      have hd : (4 : ℝ) ^ (2 : ℝ) = 16 := by norm_num [Real.rpow_two]
      linarith
    have hsq : T'.pl.N j ^ ((T'.pl.P j).β / 2) = (T'.pl.N j ^ ((T'.pl.P j).β / 4)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
    have hneg : T'.pl.N j ^ (-(T'.pl.P j).β / 2) = (T'.pl.N j ^ ((T'.pl.P j).β / 2))⁻¹ := by
      rw [← Real.rpow_neg hNpos.le]; congr 1; ring
    refine ⟨h1, ?_⟩
    rw [hneg]
    have h256 : (100 : ℝ) ≤ T'.pl.N j ^ ((T'.pl.P j).β / 2) := by rw [hsq]; nlinarith [h16]
    have hp : 0 < T'.pl.N j ^ ((T'.pl.P j).β / 2) := by linarith
    rw [inv_le_comm₀ hp (by norm_num)]
    norm_num; linarith
  have hgap28 : ∀ m, 1 ≤ m → m ≤ k → T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL En m ≤
      T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
    intro m hm hmk
    have hNpos : 0 < T'.pl.N m := by rw [hNjR m hm]; exact Real.exp_pos _
    have h := (hNβ28 m hm (by omega)).1
    calc T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL En m
        ≤ T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.pl.N m ^ ((T'.pl.P m).β / 4) :=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hNpos.le _)
      _ = T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
          rw [← Real.rpow_add hNpos]; simp only [EulerBlowup.Ring.Tower.TowerData.betaL]; ring_nf
  have hpark28 : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ T.pl.growth j (T.pl.t j) ∧
      T.pl.growth j (T.pl.t j) * (T.pl.P j).thetaSeed ≤ 64 * (T.pl.P j).thetaPark := by
    intro j hj hjk
    obtain ⟨tv, -, -, -, -, -, -, h7, h8⟩ := hD.state.2.birth32 j hj hjk
    have hθ : 0 ≤ (T.pl.P j).thetaPark := by
      change 0 ≤ (T.pl.P j).N ^ (-1 + (T.pl.P j).β); exact Real.rpow_nonneg (Real.exp_pos _).le _
    exact ⟨(Real.exp_pos _).le.trans h7, h8.trans (by nlinarith)⟩
  have hf1half : ∀ y : R2, ‖y‖ ≤ 1 / 2 → Pr.f y = 1 := fun y hy ↦ Pr.hf.eq_one y hy
  have hcoreX := chainR_pde_aux_coreX K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext hD c T' t₁ hrun hB' ts hts hreg
    hcoreCn hhalfExc (hlogN4 1 le_rfl (by omega)) hcar
  have hchildVel : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.tIn (k + 1) ≤ u → ‖T'.pl.uL (k + 1) u 0‖ ≤
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) := by
    intro u hu _
    obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl
        hD.state.1.t_mono
    have htk : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
    have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
      change T'.pl.t (k + 1 - 1) = _; rw [Nat.add_sub_cancel, htk]
    have hun : u ∈ Icc (T'.pl.tIn (k + 1)) ts := by rw [htIn]; exact hu
    have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := hNjR (k + 1) (by omega)
    have hNpos : 0 < T'.pl.N (k + 1) := by rw [hNk1]; exact Real.exp_pos _
    have hst : T'.StagePDEAtRing Cr (k + 1) ts := by
      have h := hgrow ts ⟨hts.1, le_rfl⟩
      exact h.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := id hrun
    have hrealT : T'.RealisedAtRing K χ₀ (k + 1) ts :=
      realisedAtRing_restrict K χ₀ T' (k + 1) t₁ ts ⟨by rw [htIn]; exact hts.1.le, hts.2⟩
        (by rw [htIn]; exact hts.1)
        (fun v hv ↦ ((hreg.nodes (k + 1) le_rfl).differentiableOn (by simp)) v hv)
          (hreal (k + 1) (by omega) le_rfl)
    have hCg : 0 < Cr (T'.pl.P (k + 1)).β :=
      lt_of_lt_of_le (by have := hβposR (k + 1); positivity) (hD.cg _ (hβposR _) (hβleR _))
    have hthr := hthrvlR T' (k + 1) (by omega) (hNSt (k + 1) (by omega) le_rfl)
    have hCl := hvlCR T' (k + 1) (by omega) (hNSt (k + 1) (by omega) le_rfl)
    have hPg : 1 ≤ T'.gaugeL Cr (k + 1) ∧ T'.gaugeL Cr (k + 1) ≤ T'.gaugeL En (k + 1) := by
      simp only [EulerBlowup.Ring.Tower.TowerData.gaugeL, BoussinesqBlowup.Layer.LayerParams.gauge]
      exact (hRG (k + 1) (by omega) le_rfl).2.2.2
    have hNβ := hNβ28 (k + 1) (by omega) le_rfl
    have hdsmall : ‖T'.nodeRel (k + 1) u‖ ≤
        T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) := by
      have hd := h13.1.dist u hun
      have hL1 : 1 ≤ Real.log (T'.pl.P (k + 1)).N :=
        le_trans (by norm_num) (hL4R (k + 1) (by omega) le_rfl)
      have hCdEn : T'.gaugeL Cd (k + 1) ≤ T'.gaugeL En (k + 1) := by
        simp only [EulerBlowup.Ring.Tower.TowerData.gaugeL,
            BoussinesqBlowup.Layer.LayerParams.gauge]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (hD.cd _ (hβposR _) (hβleR _)).2
      calc ‖T'.nodeRel (k + 1) u‖ ≤ T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) *
            T'.gaugeL Cd (k + 1) := hd
        _ ≤ T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.pl.N (k + 1) ^
            ((T'.pl.P (k + 1)).β / 4) :=
            mul_le_mul_of_nonneg_left (hCdEn.trans hNβ.1) (Real.rpow_nonneg hNpos.le _)
        _ = T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) := by
            rw [← Real.rpow_add hNpos]; simp only [EulerBlowup.Ring.Tower.TowerData.betaL]; ring_nf
    have hv := vLayer_small_delta_absorbed_ring K hK χ₀ hχ T' Cr (k + 1) (by omega) ts u hst hrealT
        hCg hthr hCl hPg.1
      (hPg.2.trans hNβ.1) hNβ.2 hun hdsmall
    have h4T : 4 ≤ Real.log (T.pl.N 1) := by
      have h := hL4R 1 le_rfl (by omega); rw [← hNjR 1 le_rfl, (hsc 1 hk).2.2.2.1] at h; exact h
    obtain ⟨hN1one, hN1k, hNkT⟩ :=
      chainR_pde_aux_N1le K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext hD
          c T' t₁ hrun h4T
    have hsq : T'.pl.N k ^ 2 ≤ T'.pl.N (k + 1) := by rw [hNkT, hNk1]; exact hgap
    exact hv.trans (chainR_pde_aux_childSlack _ _ _ _ _ hN1one hN1k hsq (hβleR (k + 1)) (hβposR 1))
  have hnodesR : ∀ j, 1 ≤ j → j ≤ k → T'.Lnode En j (T'.pl.tIn j) ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts :=
        fun j hj1 hjk ↦ ⟨hC j hj1 hjk, (hA j hj1 hjk).1, (hA j hj1 hjk).2.2.1⟩
  have hphaseR := pdeR_rowPhase K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k
      βnext Λnext aPrevNext c t₁ ts hctxk hk hnodesR h13.1.dist
    (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1))
    hchildVel
    le_rfl hphase0
    (1 / 2) hf1half hcoreX
    hthrvlR hvlCR
    hgap28 hP1_28
    hγ
    hroomφ28
    hpark28
    hNβ28
  have hunit0 : 0 ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (phaseLetter En) 1 := by
    have hN1 : T'.pl.N 1 = (T'.pl.P 1).N := by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hN1pos : 0 < T'.pl.N 1 := by rw [hN1]; exact Real.exp_pos _
    have hlog1 : 0 ≤ Real.log (T'.pl.P 1).N := by
      have := hlogN4 1 le_rfl (by omega); rw [hN1] at this; linarith
    have hg : 0 ≤ T'.gaugeL (phaseLetter En) 1 := by
      change 0 ≤ (T'.pl.P 1).gauge (phaseLetter En (T'.pl.P 1).β); unfold Layer.LayerParams.gauge;
          exact Real.rpow_nonneg hlog1 _
    exact mul_nonneg (Real.rpow_nonneg hN1pos.le _) hg
  have hts2 : ts ≤ 2 * Real.log (T'.pl.N 1) := by
    have he := pdeR_row4_interval_form_s_cyl_6_aux_eraAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor
        NEn NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts k hctxk 1 le_rfl (by omega)
    have h0 : T'.pl.tIn 1 = 0 := by
      change T'.pl.t (1 - 1) = 0
      exact hctxk.baseRun.t_zero
    rw [h0, sub_zero] at he; exact he
  have hΦv : 2400 * (ts * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (phaseLetter En) 1)) ≤
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (speedLetter En) 1 ^ 2 := by
    have hN1 : T'.pl.N 1 = (T'.pl.P 1).N := by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    set L : ℝ := Real.log (T'.pl.P 1).N with hL
    have hL4 : 4 ≤ L := by have := hlogN4 1 le_rfl (by omega); rw [hN1] at this; exact this
    have hL0 : 0 < L := by linarith
    set E : ℝ := En (T'.pl.P 1).β
    have hGp : T'.gaugeL (phaseLetter En) 1 = L ^ (2 * E + 8) := by rfl
    have hGs : T'.gaugeL (speedLetter En) 1 = L ^ (E + 10) := by rfl
    set u : ℝ := T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1)
    rw [hGp, hGs]
    have hsq : (L ^ (E + 10)) ^ 2 = L ^ (2 * E + 8) * L ^ (12 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]; norm_num; ring_nf
    rw [hsq]
    have h12 : 2400 * ts ≤ L ^ (12 : ℝ) := by
      have h11 : (4 : ℝ) ^ (11 : ℝ) ≤ L ^ (11 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hL4 (by norm_num)
      have h4 : (4 : ℝ) ^ (11 : ℝ) = 4194304 := by
        rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      have hsplit : L ^ (12 : ℝ) = L ^ (11 : ℝ) * L := by cas
      rw [hsplit]
      have hts' : ts ≤ 2 * L := by rw [hL, ← hN1]; exact hts2
      have h4800 : (4800 : ℝ) ≤ L ^ (11 : ℝ) := by linarith [h11, h4]
      calc 2400 * ts ≤ 4800 * L := by linarith [hts']
        _ ≤ L ^ (11 : ℝ) * L := mul_le_mul_of_nonneg_right h4800 hL0.le
    calc 2400 * (ts * (u * L ^ (2 * E + 8))) = (2400 * ts) * (u * L ^ (2 * E + 8)) := by ring
      _ ≤ L ^ (12 : ℝ) * (u * L ^ (2 * E + 8)) := mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = u * (L ^ (2 * E + 8) * L ^ (12 : ℝ)) := by ring
  have hspeed := pdeR_rowSpeed K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k
      βnext Λnext aPrevNext c t₁ ts hctxk hk hnodesR h13.1.dist
    (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1))
    hchildVel
    hVc28
    (ts * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (phaseLetter En) 1))
    (fun u hu ↦ (hphaseR u hu).trans (mul_le_mul_of_nonneg_right hu.2 hunit0))
    hΦv
    (1 / 2) hf1half hcoreX
    hthrvlR hvlCR
    hgap28 hP1_28
    hγ
    hroom28
    hpark28
    hNβ28
  have hLn0 : T'.Lnode0 (excLetter En) 0 ts :=
    pdeR_rowBase0 K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T T' k βnext Λnext
      aPrevNext c t₁ ts hctxk hNR hψ1 hexcEra
      (hC 1 le_rfl hk) hts2
  unfold StagePDE StageSizes StageJets StageNodes Tower.StageH2
  exact ⟨fun m hm1 hmk ↦ ⟨(hA m hm1 hmk).1, (hA m hm1 hmk).2.1⟩, fun m hm1 hmk ↦
      (hA m hm1 hmk).2.2.1,
    fun i hi ↦ hB i hi, ⟨fun m hm1 hmk ↦ hC m hm1 hmk, h13.2, fun m hm1 hmk _ ↦ hE m hm1 hmk, hLn0,
      hDz.2, hdT, hspeed, hphaseR⟩,
    fun m hm1 hmk ↦ (hA m hm1 hmk).2.2.2, h13.1, hSzCn⟩

end Chain
end Tower
end EulerBlowup.Ring
