/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import EulerBlowup.TowerData.Transport

/-!
# The prefixes of the ring tower

`tower_prefixes_ring` iterates the step `HStepRing` from a first stage with `BaseFactsRing` and
`β₁ = 1/80`, giving a sequence of towers, each agreeing with the next through its stage. The
records of each stage pass from one tower to the next by the transport lemmas of
`EulerBlowup.TowerData.Transport`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- One step of the prefix induction: from the induction hypotheses at stage `n`, the step theorem
gives a tower `T'` that agrees through `n`, satisfies `StageFactsRing` at `n` and carries the
induction hypotheses at `n + 1`. -/
private theorem tower_prefixes_ring_s_cyl_1_aux_step {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (pde : PDEIface g κc Pr)
    (K : (R2 → ℝ) → R2 → R2) (NStar Cr Cd Cg Cε En : ℝ → ℝ) (b : RingBaseParams g)
    (hH : HStepRing Pr κc pde K NStar Cr Cd Cg Cε En b) (T : Tower.TowerData g κc Pr)
    (n : ℕ) (β : ℝ)
    (hI : (1 ≤ n ∧ T.BaseOKRing Cg b ∧ T.Ineq911At Cg b ∧ T.State pde Cg n ∧
      T.UsesKOn K (n - 1) (T.pl.t n) ∧ T.SelfRun pde K n ∧
      T.pl.base.firstFreeLength / Real.sqrt (κc * T.pl.base.A0) ≤ Real.log (T.pl.N 1) ∧
      (T.pl.base.N0 ≤ Real.log (T.pl.N 1) ∧ T.pl.base.A0 ≤ Real.log (T.pl.N 1) ∧
        Real.sqrt (κc * T.pl.base.A0) ≤ Real.log (T.pl.N 1) ∧ b.Gbar0 ≤ Real.log (T.pl.N 1) ∧
        g.r₀⁻¹ ≤ Real.log (T.pl.N 1) ∧ g.r₀ ≤ Real.log (T.pl.N 1)) ∧
      (∀ m, 1 ≤ m → m ≤ n → pde.childBuilt T Cr m) ∧
      (β = (T.pl.P n).β ∨ β = (T.pl.P n).β / 2) ∧ (2 : ℝ) ^ (-(((n : ℕ) : ℝ) - 1)) / 80 ≤ β ∧
      (n = 1 → β = 1 / 80) ∧
      (2 ≤ n →
        (SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho n ((T.pl.P n).β / 2) →
        β = (T.pl.P n).β / 2) ∧
        (¬ SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho n ((T.pl.P n).β / 2) →
          β = (T.pl.P n).β)) ∧
      SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho n β ∧
      (∀ m, 1 ≤ m → m ≤ n → NStar (T.pl.P m).β ≤ T.pl.N m) ∧
      T.pl.Abs10Sched Cε (n + 1) ∧
      (∀ i, i ≤ n → ∀ s ∈ Icc (T.pl.t i) (T.pl.t n), SiteJetBoundsRing T (T.epsJRing Cε) i s) ∧
      (0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
        T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T.pl.psi0Sched 1) ^ 2) ∧
      (∀ m, 1 ≤ m → m ≤ n → ‖T.nodeRel m (T.pl.t m)‖ ≤
        T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cd m ∧
      |inner ℝ (T.pl.xi m (T.pl.t m)) (T.nodeRel m (T.pl.t m))| ≤
          T.pl.N m ^ (-1 + T.betaL m) * T.gaugeL Cd m) ∧
      (∀ m, 1 ≤ m → m ≤ n → T.pl.H2m m (T.pl.t n)) ∧ T.LjetsBase Cg 0 (T.pl.t n) ∧
      (∀ m, 1 ≤ m → m + 1 ≤ n → T.Lnode En m (T.pl.tIn m) (T.pl.t n)) ∧
      (1 ≤ n → T.LnodeGrow Cd n (T.pl.tIn n) (T.pl.t n)) ∧
      (∀ m, 1 ≤ m → m ≤ n → T.Ljets En m (T.pl.tIn m) (T.pl.t n)) ∧
      (∀ j, 1 ≤ j → j + 1 ≤ n → T.pl.N j ^ (-(T.pl.P j).β / 2) ≤
          T.pl.psi0 (j + 1) * T.pl.gaugeJ Cg j) ∧
      (∀ u ∈ Icc 0 (T.pl.t n), ‖T.xcDot u‖ ≤
          16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (speedLetter En) 1 ^ 2) ∧
      (∀ u ∈ Icc 0 (T.pl.t n), |T.basePhaseOff u| ≤
          u * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (phaseLetter En) 1)) ∧
      (∀ u ∈ Icc 0 (T.pl.t n), T.dTot 0 u ≤
          T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (excLetter En) 1) ∧
      (∀ m, 1 ≤ m → m ≤ n → 0 < T.pl.psi0 m ∧ T.pl.psi0 m ≤ 1 / 100 ∧ (T.pl.P m).gammaStar ≤
          Real.log (T.pl.N m) ^ (8 / (T.pl.P m).β + 4)) ∧
      (∀ m, 1 ≤ m → m ≤ n → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧
        T.pl.H1m m C (T.pl.t m) ∧ T.pl.H1m m (1.05 * C) (T.pl.t n)))) :
    ∃ T' : Tower.TowerData g κc Pr, ∃ β' : ℝ,
      (1 ≤ (n + 1) ∧ T'.BaseOKRing Cg b ∧ T'.Ineq911At Cg b ∧ T'.State pde Cg (n + 1) ∧
      T'.UsesKOn K ((n + 1) - 1) (T'.pl.t (n + 1)) ∧ T'.SelfRun pde K (n + 1) ∧
      T'.pl.base.firstFreeLength / Real.sqrt (κc * T'.pl.base.A0) ≤ Real.log (T'.pl.N 1) ∧
      (T'.pl.base.N0 ≤ Real.log (T'.pl.N 1) ∧ T'.pl.base.A0 ≤ Real.log (T'.pl.N 1) ∧
        Real.sqrt (κc * T'.pl.base.A0) ≤ Real.log (T'.pl.N 1) ∧ b.Gbar0 ≤ Real.log (T'.pl.N 1) ∧
        g.r₀⁻¹ ≤ Real.log (T'.pl.N 1) ∧ g.r₀ ≤ Real.log (T'.pl.N 1)) ∧
      (∀ m, 1 ≤ m → m ≤ (n + 1) → pde.childBuilt T' Cr m) ∧
      (β' = (T'.pl.P (n + 1)).β ∨ β' = (T'.pl.P (n + 1)).β / 2) ∧
          (2 : ℝ) ^ (-((((n + 1) : ℕ) : ℝ) - 1)) / 80 ≤ β' ∧
      ((n + 1) = 1 → β' = 1 / 80) ∧
      (2 ≤ (n + 1) →
          (SolutionConstruction.Escalation.Esc NStar κc T'.pl.frakA T'.pl.rho (n + 1)
            ((T'.pl.P (n + 1)).β / 2) →
            β' = (T'.pl.P (n + 1)).β / 2) ∧
        (¬ SolutionConstruction.Escalation.Esc NStar κc T'.pl.frakA T'.pl.rho (n + 1)
          ((T'.pl.P (n + 1)).β / 2) →
          β' = (T'.pl.P (n + 1)).β)) ∧
      SolutionConstruction.Escalation.Esc NStar κc T'.pl.frakA T'.pl.rho (n + 1) β' ∧
      (∀ m, 1 ≤ m → m ≤ (n + 1) → NStar (T'.pl.P m).β ≤ T'.pl.N m) ∧
      T'.pl.Abs10Sched Cε ((n + 1) + 1) ∧
      (∀ i, i ≤ (n + 1) → ∀ s ∈ Icc (T'.pl.t i) (T'.pl.t (n + 1)),
          SiteJetBoundsRing T' (T'.epsJRing Cε) i s) ∧
      (0 ≤ T'.epsJRing Cε 0 ∧ T'.epsJRing Cε 0 ≤ 1e-10 ∧
          T'.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T'.pl.psi0Sched 1) ^ 2) ∧
      (∀ m, 1 ≤ m → m ≤ (n + 1) → ‖T'.nodeRel m (T'.pl.t m)‖ ≤
          T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cd m ∧
      |inner ℝ (T'.pl.xi m (T'.pl.t m)) (T'.nodeRel m (T'.pl.t m))| ≤
          T'.pl.N m ^ (-1 + T'.betaL m) * T'.gaugeL Cd m) ∧
      (∀ m, 1 ≤ m → m ≤ (n + 1) → T'.pl.H2m m (T'.pl.t (n + 1))) ∧
          T'.LjetsBase Cg 0 (T'.pl.t (n + 1)) ∧
      (∀ m, 1 ≤ m → m + 1 ≤ (n + 1) → T'.Lnode En m (T'.pl.tIn m) (T'.pl.t (n + 1))) ∧
      (1 ≤ (n + 1) → T'.LnodeGrow Cd (n + 1) (T'.pl.tIn (n + 1)) (T'.pl.t (n + 1))) ∧
      (∀ m, 1 ≤ m → m ≤ (n + 1) → T'.Ljets En m (T'.pl.tIn m) (T'.pl.t (n + 1))) ∧
      (∀ j, 1 ≤ j → j + 1 ≤ (n + 1) → T'.pl.N j ^ (-(T'.pl.P j).β / 2) ≤
          T'.pl.psi0 (j + 1) * T'.pl.gaugeJ Cg j) ∧
      (∀ u ∈ Icc 0 (T'.pl.t (n + 1)), ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) *
          T'.gaugeL (speedLetter En) 1 ^ 2) ∧
      (∀ u ∈ Icc 0 (T'.pl.t (n + 1)), |T'.basePhaseOff u| ≤
          u * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (phaseLetter En) 1)) ∧
      (∀ u ∈ Icc 0 (T'.pl.t (n + 1)), T'.dTot 0 u ≤
          T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1) ∧
      (∀ m, 1 ≤ m → m ≤ (n + 1) → 0 < T'.pl.psi0 m ∧ T'.pl.psi0 m ≤ 1 / 100 ∧
          (T'.pl.P m).gammaStar ≤ Real.log (T'.pl.N m) ^ (8 / (T'.pl.P m).β + 4)) ∧
      (∀ m, 1 ≤ m → m ≤ (n + 1) → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ∧
        T'.pl.H1m m C (T'.pl.t m) ∧ T'.pl.H1m m (1.05 * C) (T'.pl.t (n + 1)))) ∧
      T.AgreesUpTo T' n ∧ StageFactsRing pde K NStar Cr Cd Cg Cε En b T' n ∧
          (T'.pl.P (n + 1)).β = β := by
  obtain ⟨hn, hBOK, h911, hS, hUses, hself, hfree, hsmall, hbuilt, hβ, hfloor, hone, hrule, hEsc,
      hN, habs, hjets, heps, hDat, hH2, hLjB, hLn, hGr, hLj, hfl, hsp, hph, hexc, hpg, hh1⟩ := hI
  obtain ⟨T', hA, hbn, hSF, hEsc'⟩ :=
    hH T n β hn hBOK h911 hS hUses hself hfree hsmall hbuilt hβ hfloor hone hrule hEsc
    hN habs hjets heps hDat hH2 hLjB hLn hGr hLj hfl hsp hph hexc hpg hh1
  obtain ⟨hS', hUses', hrun', hpark', hparams', hgain', hlen', hN', hEscSF, hrule', hwin', hold',
      hnode', habs', hjets',
    hPDE', hchild', hself', hselfk', hreg', hBOK', h911', hcond', hslot', hdress'⟩ := hSF
  have hPm : ∀ m, m ≤ n → T'.pl.P m = T.pl.P m := fun m hm ↦ (hA.pl.params m hm).1
  have hbase : T'.pl.base = T.pl.base := hA.pl.base
  have hNm : ∀ m, m ≤ n → T'.pl.N m = T.pl.N m := by
    intro m hm
    unfold Tower.TowerData.N
    rw [hbase, hPm m hm]
  have hN1 : T'.pl.N 1 = T.pl.N 1 := hNm 1 hn
  obtain ⟨-, hss, -, -⟩ := BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars T.pl T'.pl n
      hA.pl hS.1.t_mono
  have heps' : (0 ≤ T'.epsJRing Cε 0 ∧ T'.epsJRing Cε 0 ≤ 1e-10 ∧
      T'.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T'.pl.psi0Sched 1) ^ 2) := by
    have he : T'.epsJRing Cε 0 = T.epsJRing Cε 0 := by
      simp only [Tower.TowerData.epsJRing, Tower.TowerData.betaL, Tower.TowerData.gaugeL, hN1,
          hPm 1 hn, ite_true,
        hNm 0 (Nat.zero_le _), hPm 0 (Nat.zero_le _)]
    rw [he, (hss 1 (by omega)).2]
    exact heps
  obtain ⟨β', hβ'rule, hβ'cases, hEscβ'⟩ : ∃ β' : ℝ,
      ((SolutionConstruction.Escalation.Esc NStar κc T'.pl.frakA T'.pl.rho (n + 1)
        (β / 2) → β' = β / 2) ∧
        (¬ SolutionConstruction.Escalation.Esc NStar κc T'.pl.frakA T'.pl.rho
          (n + 1) (β / 2) → β' = β)) ∧
      (β' = β ∨ β' = β / 2) ∧
      SolutionConstruction.Escalation.Esc NStar κc T'.pl.frakA T'.pl.rho (n + 1) β' := by
    by_cases hE : SolutionConstruction.Escalation.Esc NStar κc T'.pl.frakA T'.pl.rho (n + 1) (β / 2)
    · exact ⟨β / 2, ⟨fun _ ↦ rfl, fun h ↦ absurd hE h⟩, Or.inr rfl, hE⟩
    · exact ⟨β, ⟨fun h ↦ absurd h hE, fun _ ↦ rfl⟩, Or.inl rfl, hEsc'⟩
  refine ⟨T', β', ⟨by omega, hBOK', h911', hS', by simpa using hUses', hself', ?_, ?_, hchild', ?_,
      ?_, ?_, ?_, hEscβ',
    ?_, habs', hjets', heps', hPDE'.2.2.2.1, hPDE'.2.2.2.2.1, hPDE'.2.2.2.2.2.1,
      hPDE'.2.2.2.2.2.2.2.1, hPDE'.2.2.2.2.2.2.2.2.1, hPDE'.2.2.2.2.2.2.2.2.2.1,
    fun j hj hjn ↦ hPDE'.2.2.2.2.2.2.2.2.2.2.1 j hj (by omega), hPDE'.2.2.2.2.2.2.2.2.2.2.2.1,
      hPDE'.2.2.2.2.2.2.2.2.2.2.2.2.1, hPDE'.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun m hm hmn ↦ hPDE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m hm (by omega), fun m hm hmn ↦
      hPDE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 m hm (by omega)⟩, hA, ⟨hS', hUses', hrun', hpark',
      hparams', hgain', hlen', hN', hEscSF, hrule', hwin', hold', hnode',
    habs', hjets', hPDE', hchild', hself', hselfk', hreg', hBOK', h911', hcond',
      hslot', hdress'⟩, hbn⟩
  · rw [hbase, hN1]; exact hfree
  · rw [hbase, hN1]; exact hsmall
  · rw [hbn]; exact hβ'cases
  · refine Tower.tower_prefixes_aux_floor n β β' hfloor ?_
    rcases hβ'cases with h | h <;> linarith [lt_of_lt_of_le (by positivity) hfloor]
  · intro h; omega
  · intro _
    rw [hbn]
    exact hβ'rule
  · intro m hm1 hm2
    rcases Nat.lt_or_ge m (n + 1) with hm | hm
    · rw [hPm m (by omega), hNm m (by omega)]
      exact hN m hm1 (by omega)
    · have hm' : m = n + 1 := le_antisymm hm2 hm
      subst hm'
      exact hN'

/-- Iterating the ring step from a base stage: given `HStepRing` and a first stage with
`BaseFactsRing` and `β₁ = 1/80`, there is a sequence of towers starting at it, each agreeing with
the next through its stage, all with the same base and base conditions, and the `(n + 1)`-st tower
satisfying `StageFactsRing` at stage `n`. -/
theorem tower_prefixes_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (pde : PDEIface g κc Pr)
    (K : (R2 → ℝ) → R2 → R2)
    (NStar Cr Cd Cg Cε En : ℝ → ℝ) (b : RingBaseParams g)
    (hH : HStepRing Pr κc pde K NStar Cr Cd Cg Cε En b)
    (T₁ : Tower.TowerData g κc Pr) (hBF : BaseFactsRing pde K NStar Cr Cd Cg Cε En b T₁)
    (hβ1 : (T₁.pl.P 1).β = 1 / 80) :
    ∃ seq : ℕ → Tower.TowerData g κc Pr, seq 1 = T₁ ∧
      BaseFactsRing pde K NStar Cr Cd Cg Cε En b (seq 1) ∧ ((seq 1).pl.P 1).β = 1 / 80 ∧
      ((seq 2).pl.P 2).β = 1 / 80 ∧
      (∀ n, 1 ≤ n → (seq n).BaseOKRing Cg b ∧ (seq n).Ineq911At Cg b) ∧
      (∀ n, 1 ≤ n → (seq n).AgreesUpTo (seq (n + 1)) n) ∧
      (∀ n, 1 ≤ n → (seq n).pl.base = (seq 1).pl.base ∧ (seq n).pl.t 0 = 0) ∧
      (∀ n, 1 ≤ n → StageFactsRing pde K NStar Cr Cd Cg Cε En b (seq (n + 1)) n) ∧
      (∀ n, 1 ≤ n → (seq n).pl.base.firstFreeLength / Real.sqrt (κc * (seq n).pl.base.A0) ≤
        Real.log ((seq n).pl.N 1) ∧
        (seq n).pl.base.N0 ≤ Real.log ((seq n).pl.N 1) ∧ (seq n).pl.base.A0 ≤
          Real.log ((seq n).pl.N 1) ∧
        Real.sqrt (κc * (seq n).pl.base.A0) ≤ Real.log ((seq n).pl.N 1) ∧
        b.Gbar0 ≤ Real.log ((seq n).pl.N 1) ∧
        g.r₀⁻¹ ≤ Real.log ((seq n).pl.N 1) ∧ g.r₀ ≤ Real.log ((seq n).pl.N 1)) := by
  classical
  obtain ⟨INV, hINV⟩ : ∃ INV : ℕ → Tower.TowerData g κc Pr → ℝ → Prop,
      ∀ (n : ℕ) (T : Tower.TowerData g κc Pr) (β : ℝ),
      INV n T β ↔ (1 ≤ n ∧ T.BaseOKRing Cg b ∧ T.Ineq911At Cg b ∧ T.State pde Cg n ∧
      T.UsesKOn K (n - 1) (T.pl.t n) ∧ T.SelfRun pde K n ∧
      T.pl.base.firstFreeLength / Real.sqrt (κc * T.pl.base.A0) ≤ Real.log (T.pl.N 1) ∧
      (T.pl.base.N0 ≤ Real.log (T.pl.N 1) ∧ T.pl.base.A0 ≤ Real.log (T.pl.N 1) ∧
        Real.sqrt (κc * T.pl.base.A0) ≤ Real.log (T.pl.N 1) ∧ b.Gbar0 ≤ Real.log (T.pl.N 1) ∧
        g.r₀⁻¹ ≤ Real.log (T.pl.N 1) ∧ g.r₀ ≤ Real.log (T.pl.N 1)) ∧
      (∀ m, 1 ≤ m → m ≤ n → pde.childBuilt T Cr m) ∧
      (β = (T.pl.P n).β ∨ β = (T.pl.P n).β / 2) ∧ (2 : ℝ) ^ (-(((n : ℕ) : ℝ) - 1)) / 80 ≤ β ∧
      (n = 1 → β = 1 / 80) ∧
      (2 ≤ n →
        (SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho n ((T.pl.P n).β / 2) →
        β = (T.pl.P n).β / 2) ∧
        (¬ SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho n ((T.pl.P n).β / 2) →
          β = (T.pl.P n).β)) ∧
      SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho n β ∧
      (∀ m, 1 ≤ m → m ≤ n → NStar (T.pl.P m).β ≤ T.pl.N m) ∧
      T.pl.Abs10Sched Cε (n + 1) ∧
      (∀ i, i ≤ n → ∀ s ∈ Icc (T.pl.t i) (T.pl.t n), SiteJetBoundsRing T (T.epsJRing Cε) i s) ∧
      (0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
        T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T.pl.psi0Sched 1) ^ 2) ∧
      (∀ m, 1 ≤ m → m ≤ n → ‖T.nodeRel m (T.pl.t m)‖ ≤
        T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cd m ∧
      |inner ℝ (T.pl.xi m (T.pl.t m)) (T.nodeRel m (T.pl.t m))| ≤
          T.pl.N m ^ (-1 + T.betaL m) * T.gaugeL Cd m) ∧
      (∀ m, 1 ≤ m → m ≤ n → T.pl.H2m m (T.pl.t n)) ∧ T.LjetsBase Cg 0 (T.pl.t n) ∧
      (∀ m, 1 ≤ m → m + 1 ≤ n → T.Lnode En m (T.pl.tIn m) (T.pl.t n)) ∧
      (1 ≤ n → T.LnodeGrow Cd n (T.pl.tIn n) (T.pl.t n)) ∧
      (∀ m, 1 ≤ m → m ≤ n → T.Ljets En m (T.pl.tIn m) (T.pl.t n)) ∧
      (∀ j, 1 ≤ j → j + 1 ≤ n → T.pl.N j ^ (-(T.pl.P j).β / 2) ≤
          T.pl.psi0 (j + 1) * T.pl.gaugeJ Cg j) ∧
      (∀ u ∈ Icc 0 (T.pl.t n), ‖T.xcDot u‖ ≤
          16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (speedLetter En) 1 ^ 2) ∧
      (∀ u ∈ Icc 0 (T.pl.t n), |T.basePhaseOff u| ≤
          u * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (phaseLetter En) 1)) ∧
      (∀ u ∈ Icc 0 (T.pl.t n), T.dTot 0 u ≤
          T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (excLetter En) 1) ∧
      (∀ m, 1 ≤ m → m ≤ n → 0 < T.pl.psi0 m ∧ T.pl.psi0 m ≤ 1 / 100 ∧ (T.pl.P m).gammaStar ≤
          Real.log (T.pl.N m) ^ (8 / (T.pl.P m).β + 4)) ∧
      (∀ m, 1 ≤ m → m ≤ n → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧
        T.pl.H1m m C (T.pl.t m) ∧ T.pl.H1m m (1.05 * C) (T.pl.t n))) :=
    ⟨fun n T β ↦ (1 ≤ n ∧ T.BaseOKRing Cg b ∧ T.Ineq911At Cg b ∧ T.State pde Cg n ∧
      T.UsesKOn K (n - 1) (T.pl.t n) ∧ T.SelfRun pde K n ∧
      T.pl.base.firstFreeLength / Real.sqrt (κc * T.pl.base.A0) ≤ Real.log (T.pl.N 1) ∧
      (T.pl.base.N0 ≤ Real.log (T.pl.N 1) ∧ T.pl.base.A0 ≤ Real.log (T.pl.N 1) ∧
        Real.sqrt (κc * T.pl.base.A0) ≤ Real.log (T.pl.N 1) ∧ b.Gbar0 ≤ Real.log (T.pl.N 1) ∧
        g.r₀⁻¹ ≤ Real.log (T.pl.N 1) ∧ g.r₀ ≤ Real.log (T.pl.N 1)) ∧
      (∀ m, 1 ≤ m → m ≤ n → pde.childBuilt T Cr m) ∧
      (β = (T.pl.P n).β ∨ β = (T.pl.P n).β / 2) ∧ (2 : ℝ) ^ (-(((n : ℕ) : ℝ) - 1)) / 80 ≤ β ∧
      (n = 1 → β = 1 / 80) ∧
      (2 ≤ n →
          (SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho n ((T.pl.P n).β / 2) →
          β = (T.pl.P n).β / 2) ∧
        (¬ SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho n ((T.pl.P n).β / 2) →
          β = (T.pl.P n).β)) ∧
      SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho n β ∧
      (∀ m, 1 ≤ m → m ≤ n → NStar (T.pl.P m).β ≤ T.pl.N m) ∧
      T.pl.Abs10Sched Cε (n + 1) ∧
      (∀ i, i ≤ n → ∀ s ∈ Icc (T.pl.t i) (T.pl.t n), SiteJetBoundsRing T (T.epsJRing Cε) i s) ∧
      (0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
          T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T.pl.psi0Sched 1) ^ 2) ∧
      (∀ m, 1 ≤ m → m ≤ n → ‖T.nodeRel m (T.pl.t m)‖ ≤
          T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cd m ∧
      |inner ℝ (T.pl.xi m (T.pl.t m)) (T.nodeRel m (T.pl.t m))| ≤
          T.pl.N m ^ (-1 + T.betaL m) * T.gaugeL Cd m) ∧
      (∀ m, 1 ≤ m → m ≤ n → T.pl.H2m m (T.pl.t n)) ∧ T.LjetsBase Cg 0 (T.pl.t n) ∧
      (∀ m, 1 ≤ m → m + 1 ≤ n → T.Lnode En m (T.pl.tIn m) (T.pl.t n)) ∧
      (1 ≤ n → T.LnodeGrow Cd n (T.pl.tIn n) (T.pl.t n)) ∧
      (∀ m, 1 ≤ m → m ≤ n → T.Ljets En m (T.pl.tIn m) (T.pl.t n)) ∧
      (∀ j, 1 ≤ j → j + 1 ≤ n → T.pl.N j ^ (-(T.pl.P j).β / 2) ≤
          T.pl.psi0 (j + 1) * T.pl.gaugeJ Cg j) ∧
      (∀ u ∈ Icc 0 (T.pl.t n), ‖T.xcDot u‖ ≤
          16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (speedLetter En) 1 ^ 2) ∧
      (∀ u ∈ Icc 0 (T.pl.t n), |T.basePhaseOff u| ≤
          u * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (phaseLetter En) 1)) ∧
      (∀ u ∈ Icc 0 (T.pl.t n), T.dTot 0 u ≤
          T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (excLetter En) 1) ∧
      (∀ m, 1 ≤ m → m ≤ n → 0 < T.pl.psi0 m ∧ T.pl.psi0 m ≤ 1 / 100 ∧ (T.pl.P m).gammaStar ≤
          Real.log (T.pl.N m) ^ (8 / (T.pl.P m).β + 4)) ∧
      (∀ m, 1 ≤ m → m ≤ n → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧
        T.pl.H1m m C (T.pl.t m) ∧ T.pl.H1m m (1.05 * C) (T.pl.t n))), fun _ _ _ ↦ Iff.rfl⟩
  have step : ∀ (n : ℕ) (T : Tower.TowerData g κc Pr) (β : ℝ), INV n T β →
      ∃ T' : Tower.TowerData g κc Pr, ∃ β' : ℝ,
        INV (n + 1) T' β' ∧ T.AgreesUpTo T' n ∧ StageFactsRing pde K NStar Cr Cd Cg Cε En b T' n ∧
        (T'.pl.P (n + 1)).β = β := by
    intro n T β h
    obtain ⟨T', β', h1, h2⟩ :=
      tower_prefixes_ring_s_cyl_1_aux_step pde K NStar Cr Cd Cg Cε En b hH T n β ((hINV n T β).1 h)
    exact ⟨T', β', (hINV (n + 1) T' β').2 h1, h2⟩
  have step' : ∀ s : {q : ℕ × Tower.TowerData g κc Pr × ℝ // INV q.1 q.2.1 q.2.2},
      ∃ s' : {q : ℕ × Tower.TowerData g κc Pr × ℝ // INV q.1 q.2.1 q.2.2},
        s'.val.1 = s.val.1 + 1 ∧ s.val.2.1.AgreesUpTo s'.val.2.1 s.val.1 ∧
        StageFactsRing pde K NStar Cr Cd Cg Cε En b s'.val.2.1 s.val.1 ∧
        (s'.val.2.1.pl.P (s.val.1 + 1)).β = s.val.2.2 := by
    intro s
    obtain ⟨T', β', h1, h2, h3, h4⟩ := step s.val.1 s.val.2.1 s.val.2.2 s.property
    exact ⟨⟨(s.val.1 + 1, T', β'), h1⟩, rfl, h2, h3, h4⟩
  choose G hG using step'
  have hBF' := hBF
  obtain ⟨hB1, h911, hS1, hUses1, hN1, hC1, hfree1, hsmall1, hself1, _, habs1, heps1, hjets1, hEsc1,
      _, _, hdat1, hH2_1, hLjB1, _, hnode1, _,
    _⟩ := hBF'
  have hI1 : INV 1 T₁ (1 / 80) := by
    refine (hINV 1 T₁ (1 / 80)).2 ⟨le_rfl, hB1, h911, hS1, hUses1, hself1, hfree1, hsmall1, ?_,
        Or.inl hβ1.symm, ?_,
      fun _ ↦ rfl, fun h ↦ absurd h (by norm_num), hEsc1, ?_, habs1, hjets1, heps1, ?_, ?_, hLjB1,
      fun m h1 h2 ↦ absurd h2 (by omega), fun _ ↦ hnode1.1, ?_, ?_, hnode1.2.2.2.1,
        hnode1.2.2.2.2.1, hnode1.2.2.2.2.2.1,
      hnode1.2.2.2.2.2.2.1, hnode1.2.2.2.2.2.2.2.1⟩
    · intro m h1 h2
      obtain rfl : m = 1 := le_antisymm h2 h1
      exact hC1
    · rw [show -(((1 : ℕ) : ℝ) - 1) = 0 by norm_num, Real.rpow_zero]
    · intro m h1 h2
      obtain rfl : m = 1 := le_antisymm h2 h1
      exact hN1
    · intro m h1 h2
      obtain rfl : m = 1 := le_antisymm h2 h1
      exact hdat1
    · intro m h1 h2
      obtain rfl : m = 1 := le_antisymm h2 h1
      exact hH2_1
    · intro m h1 h2
      obtain rfl : m = 1 := le_antisymm h2 h1
      exact hnode1.2.1
    · intro j h1 h2
      exact absurd h2 (by omega)
  let s₁ : {q : ℕ × Tower.TowerData g κc Pr × ℝ // INV q.1 q.2.1 q.2.2} := ⟨(1, T₁, 1 / 80), hI1⟩
  let a : ℕ → {q : ℕ × Tower.TowerData g κc Pr × ℝ // INV q.1 q.2.1 q.2.2} := fun n ↦ G^[n] s₁
  have haS : ∀ n, a (n + 1) = G (a n) := fun n ↦ Function.iterate_succ_apply' G n s₁
  have hidx : ∀ n, (a n).val.1 = n + 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => rw [haS, (hG (a m)).1, ih]
  have hbq : ∀ m, (a m).val.2.1.pl.base = T₁.pl.base := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [haS]; exact (hG (a m)).2.1.pl.base.trans ih
  refine ⟨fun n ↦ (a (n - 1)).val.2.1, rfl, hBF, hβ1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((G s₁).val.2.1.pl.P 2).β = 1 / 80
    exact (hG s₁).2.2.2
  · intro n _
    have h := (hINV _ _ _).1 (a (n - 1)).property
    exact ⟨h.2.1, h.2.2.1⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    change (a m).val.2.1.AgreesUpTo (a (m + 1)).val.2.1 (m + 1)
    have h := (hG (a m)).2.1
    rw [hidx m, ← haS m] at h
    exact h
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    change (a m).val.2.1.pl.base = T₁.pl.base ∧ (a m).val.2.1.pl.t 0 = 0
    exact ⟨hbq m, ((hINV _ _ _).1 (a m).property).2.1.t_zero⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    change StageFactsRing pde K NStar Cr Cd Cg Cε En b (a (m + 1)).val.2.1 (m + 1)
    have h := (hG (a m)).2.2.1
    rw [hidx m, ← haS m] at h
    exact h
  · intro n _
    have h := (hINV _ _ _).1 (a (n - 1)).property
    exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

end Tower
end EulerBlowup.Ring
