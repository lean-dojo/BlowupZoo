/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Tower.BaseRun.ChildRecords
import EulerBlowup.Tower.BaseRun.Family
import EulerBlowup.Tower.BaseRun.Prefix
import EulerBlowup.Tower.BaseRun.Selection
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Tower.BaseRun.Family.LocalStep
public import EulerBlowup.TowerData.Specification
import EulerBlowup.Tower.BaseRun.HabState

/-!
# The selected member of the base family

Along a regular partial base run the wave vector of layer 1 is dual transported by the gradient of
`Vlt 1` at node 1. The selected member of the base family is a full regular stage run with the run
facts, the landing margins and a single crossing, and the built first stage satisfies
`BaseFactsRing` with `β₁ = 1/80` and the base bounds.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- Along a regular partial base run the wave vector of layer 1 is dual transported by the gradient
of `Vlt 1` at node 1. -/
theorem base_exists_ring_aux_xiT1 (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁) :
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ → T'.RunRegular 0 t₁ →
      ∀ u ∈ Icc 0 t₁, HasDerivWithinAt (T'.pl.xi 1)
        (-(ContinuousLinearMap.adjoint (fderiv ℝ (T'.Vlt 1 u) (T'.nodeRel 1 u))) (T'.pl.xi 1 u))
          (Icc 0 t₁) u := by
  intro T' c t₁ hrun hreg u hu
  obtain ⟨hA, -, -, hkt₁, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := id hrun
  have ht0' : T'.pl.t 0 = 0 := by rw [(hA.pl.times 0 le_rfl).1]; exact hT₀.t_zero
  have htIn : T'.pl.tIn 1 = 0 := by change T'.pl.t (1 - 1) = 0; rw [Nat.sub_self]; exact ht0'
  rw [hT₀.t_zero] at hkt₁
  rcases hkt₁.lt_or_eq with h01 | h01
  swap
  · have hsub : (Icc (0 : ℝ) t₁).Subsingleton := Set.subsingleton_Icc_of_ge (by rw [← h01])
    exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivWithinAt.of_subsingleton hsub)
  obtain ⟨R, hKin, -⟩ := hreal 1 le_rfl le_rfl
  obtain ⟨hwf, -⟩ := nbg_regular_along_run g b.kapC Pr Kop hK χ₀ hχ η b T₀ T' 0 c (1 / 80) _ _ t₁
      hrun hreg 1 le_rfl le_rfl
    (by rw [htIn]; exact h01)
  have htr := (K1_xiN_transport_ring T' 1 t₁ R hKin hwf).2.1
  rw [htIn] at htr
  have h := htr u hu
  have hnb : (T'.nbg 1 u).D u = fderiv ℝ (T'.Vlt 1 u) (T'.nodeRel 1 u) := by
    have hl : T'.pl.tIn 1 ≤ u := by rw [htIn]; exact hu.1
    simp only [Tower.TowerData.nbg, Layer.Background.D, min_self, max_eq_left hl]
    rw [fderiv_sub_const, fderiv_comp_add_left, add_zero]
  exact h.congr_deriv (by simp only [hnb])

/-- Facts of the selected base run: its step facts and landing margins, and a crossing `sv > 0` with
landing at slow time `sv + D`. -/
private theorem base_exists_ring_aux_member_facts (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (p : Tower.BaseParams)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (T₁ : TowerData g b.kapC Pr) (c : ControlMember flatScheme)
    (hcI : c.D ∈ Icc rbZlo rbZhi)
    (hbase : T₁.pl.base = p) (hB1 : T₁.BaseOKRing Cg b)
    (hsr1 : T₁.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₁ 0 c (1 / 80)
      (T₁.pl.P 1).Λ (T₁.pl.P 1).aPrev)
    (hsr0 : T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₁ 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev)
    (hag : Evolution.RunsAgreeUpTo T₀ T₁ 0 (T₀.pl.manStart 1))
    (h38 : T₁.pl.t 1 - T₁.pl.manStart 1 ≤ 3.8 / (T₁.pl.psi0 1 * Real.sqrt (b.kapC * p.A0))) :
    (T₁.pl.t 0 = 0 ∧ T₁.pl.tIn 1 = 0 ∧ T₁.pl.manStart 1 = T₀.pl.manStart 1 ∧
      T₁.pl.N 1 = T₀.pl.N 1 ∧ T₁.betaL 1 = T₀.betaL 1 ∧
      (∀ C : ℝ → ℝ, T₁.gaugeL C 1 = T₀.gaugeL C 1) ∧
      T₁.pl.psi0 1 = T₀.pl.psi0 1 ∧ T₁.pl.varpiS 0 = T₀.pl.varpiS 0 ∧
      (T₁.pl.P 1).Λ = Λ₁ ∧ (T₀.pl.P 1).Λ = Λ₁ ∧ (T₁.pl.P 1).gammaStar = (T₀.pl.P 1).gammaStar ∧
      (T₁.pl.P 1).ell = (T₀.pl.P 1).ell ∧
      0 < T₀.pl.manStart 1 ∧ T₀.pl.manStart 1 < T₁.pl.t 1 ∧ 0 < T₁.pl.psi0 1 ∧
      T₁.pl.psi0 1 ≤ 1 / 100 ∧ 0 < T₁.pl.varpiS 0 ∧
      T₁.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ∧ T₁.pl.psi0Sched 1 =
        T₁.pl.psi0 1) ∧
    (T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₁ 0 c (1 / 80) (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev (T₁.pl.t 1) ∧
      c.D ≤ rbD2 ∧ T₁.pl.t 1 ≤ T₁.pl.manStart 1 + 4 / T₁.pl.varpiS 0 ∧
      Evolution.RunsAgreeUpTo T₀ T₁ 0 (min (T₁.pl.t 1) (T₀.pl.manStart 1)) ∧
      T₀.pl.manStart 1 ≤ T₁.pl.t 1 ∧
      (∀ sv : ℝ, Evolution.Crossed T₁ 0 sv → T₁.pl.slow 0 (T₁.pl.t 1) ≤ sv + c.D + 1 / 20) ∧
      (∀ sv : ℝ, Evolution.Crossed T₁ 0 sv → T₁.pl.slow 0 (T₁.pl.t 1) ≤ sv + c.D)) ∧
    (∃ sv : ℝ, 0 < sv ∧
      (∀ s ∈ Ico 0 sv, overTilt (T₁.pl.psi0 1) (flatControl s)
        (T₁.pl.childC 0 (T₁.pl.ofSlow 0 s)) < 1) ∧
      overTilt (T₁.pl.psi0 1) (flatControl sv) (T₁.pl.childC 0 (T₁.pl.ofSlow 0 sv)) = 1 ∧
      T₁.pl.slow 0 (T₁.pl.t 1) = sv + c.D) := by
  have hB₀ := hT₀.baseOK
  obtain ⟨hψT, hϖT, hψsT, hsT, hmsT, htInT⟩ := base_drive_ring_s_cyl_5_aux_scalars T₁ hB1
  obtain ⟨hψ0, hϖ0, -, hs0, hms0, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T₀ hB₀
  have hbb : T₁.pl.base = T₀.pl.base := by rw [hbase, hT₀.base]
  have hms : T₁.pl.manStart 1 = T₀.pl.manStart 1 := by rw [hmsT, hms0, hbb]
  have ht0 : T₁.pl.t 0 = 0 := hB1.t_zero
  have hP1 : T₁.pl.P 1 = T₀.pl.P 1 := by
    have h1 : (T₁.pl.P 1).β = (T₀.pl.P 1).β := by rw [hsr1.beta, hT₀.beta1]
    have h2 : (T₁.pl.P 1).Λ = (T₀.pl.P 1).Λ := hsr0.lam
    have h3 : (T₁.pl.P 1).steer = (T₀.pl.P 1).steer := by rw [hsT, hs0]
    have h4 : (T₁.pl.P 1).aPrev = (T₀.pl.P 1).aPrev := hsr0.sched.2
    rcases hq : T₁.pl.P 1 with ⟨β1, L1, s1, a1, p1, p2, p3⟩
    rcases hq0 : T₀.pl.P 1 with ⟨β0, L0, s0', a0, q1, q2, q3⟩
    rw [hq, hq0] at h1 h2 h3 h4
    simp only at h1 h2 h3 h4
    subst h1; subst h2; subst h3; subst h4; rfl
  have hψpos : 0 < T₁.pl.psi0 1 := by rw [hψT]; positivity
  have hψle : T₁.pl.psi0 1 ≤ 1 / 100 := by rw [hψT]; exact Tower.base_drive_aux_psi0_small
  have hϖpos : 0 < T₁.pl.varpiS 0 := by rw [hϖT]; positivity
  have hmslt : T₁.pl.manStart 1 < T₁.pl.t 1 := hsr1.tD_gt.2
  have hcD : c.D ≤ rbD2 :=
    hcI.2.trans (by unfold rbZhi rbD2; norm_num)
  obtain ⟨ψref, -, -, sv, σv, hsv, hb, hcr, -, -, hSD⟩ := hsr1.manoeuvre
  have hcrU : ∀ sv' : ℝ, Evolution.Crossed T₁ 0 sv' → sv' = sv := fun sv' h' ↦
    Evolution.crossed_unique T₁ 0 h' (by unfold Evolution.Crossed; exact ⟨hsv, hb, hcr⟩)
  have hκA : b.kapC * T₁.pl.base.A0 = 1e5 := hB1.normalisation
  have hhor : T₁.pl.t 1 ≤ T₁.pl.manStart 1 + 4 / T₁.pl.varpiS 0 := by
    have hnorm : b.kapC * p.A0 = 1e5 := by rw [← hbase]; exact hκA
    have hrate : T₁.pl.psi0 1 * Real.sqrt (b.kapC * p.A0) = T₁.pl.varpiS 0 := by
      rw [hnorm, hψT, hϖT]
    have hshort := h38
    rw [hrate] at hshort
    have hdiv : 3.8 / T₁.pl.varpiS 0 ≤ 4 / T₁.pl.varpiS 0 :=
      div_le_div_of_nonneg_right (by norm_num) hϖpos.le
    linarith only [hshort, hdiv]
  refine ⟨⟨ht0, htInT, hms, ?_, ?_, ?_, ?_, ?_, ?_, hT₀.lam1, ?_, ?_, hT₀.manStart_pos, hms ▸ hmslt,
      hψpos, hψle, hϖpos, hψT, ?_⟩,
    ⟨?_, hcD, hhor, ?_, (hms ▸ hmslt).le, ?_, ?_⟩, ⟨sv, hsv, hb, hcr, hSD⟩⟩
  · unfold Tower.TowerData.N; rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero, hP1]
  · unfold TowerData.betaL; rw [hP1]
  · intro C; unfold TowerData.gaugeL; rw [hP1]
  · rw [hψT, hψ0]
  · rw [hϖT, hϖ0]
  · rw [hsr0.lam, hT₀.lam1]
  · rw [hP1]
  · rw [hP1]
  · rw [hψsT, hψT]
  · refine isPartialRun_of_isStageRun_ring Kop hK χ₀ hχ η b T₀ T₁ 0 c (1 / 80) (T₀.pl.P 1).Λ
        (T₀.pl.P 1).aPrev hsr0
      (by rw [hT₀.t_zero]) (by change 0 ≤ T₀.pl.t 0; rw [hT₀.t_zero]) ?_ _ ⟨?_, le_rfl⟩
    · intro i hi j hj hij
      have hi0 : i = 0 := Nat.le_zero.1 hi
      have hj0 : j = 0 := Nat.le_zero.1 hj
      subst hi0; subst hj0; exact le_rfl
    · rw [hT₀.t_zero]; linarith [hT₀.manStart_pos, hms ▸ hmslt]
  · rw [min_eq_right (hms ▸ hmslt).le]; exact hag
  · intro sv' h'; rw [hcrU sv' h', hSD]; linarith
  · intro sv' h'; rw [hcrU sv' h', hSD]

/-- The selected member of the base family: a control `c*` whose run is a full regular stage run
with the run facts, the landing margins and a crossing followed by landing at `sv + D`. -/
theorem base_exists_ring_aux_member (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (hW : LandingWindowsW) (p : Tower.BaseParams)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (ρ : ℝ) (hAR : T₀.BaseAlongRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b ρ ρ ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρR : 4 * ρ ≤ g.R₀)
    (hreg₀ : T₀.RunRegular 0 (T₀.pl.manStart 1))
    (hnodes₀ : ∀ j, 2 ≤ j → ∀ t ∈ Ioc (T₀.pl.t 0) (T₀.pl.manStart 1), T₀.node j t = T₀.xc t)
    (Bd : ℝ) (hBd : ∀ box : Evolution.Tower.PhaseBox, box.Valid → 1 / 4 ≤ box.Cfloor →
      ∀ pd : Evolution.Tower.PhaseData, pd.InBox box →
      ∀ u : ℝ, ∀ C ∈ Icc box.Cfloor box.Chi, |Evolution.Tower.dPsiC pd u C| ≤ Bd)
    (hℓ : (T₀.pl.P 1).ell ≤ baseStepEpsEll Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0)
    (hρden : ρ ≤ baseStepRhoDen Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0 Bd hBd ρ hρ0
      hρ1 ρ hρ0 hρ1 p rfl rfl) :
    ∃ (run : ControlMember flatScheme →
      TowerData g b.kapC Pr) (εR ηR : ℝ) (cstar : ControlMember flatScheme),
      0 ≤ εR ∧ εR ≤ 0.0008 ∧ 0 ≤ ηR ∧ ηR ≤ 0.0002 ∧
      ((∀ c, c.D ≤ rbD2 → (run c).pl.base = p ∧ (run c).BaseOKRing Cg b ∧
        ((run c).pl.P 1).β = 1 / 80 ∧
        (run c).IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop (run c) 0 c (1 / 80)
          ((run c).pl.P 1).Λ ((run c).pl.P 1).aPrev) ∧
      (∀ c, c.D ≤ rbD2 → ∀ s ∈ Icc 0 ((run c).pl.t 1), Tower.BaseDrive (run c).pl (run c).pl s ∧
        |inner ℝ (perp ((run c).pl.xiN 1 s)) ((run c).pl.xiN 0 s) - 1| ≤ 1e-4) ∧
      (∀ c, c.D ≤ rbD2 → Tower.TowerData.landingFn flatScheme 0 (fun _ ↦ (run c).pl) c.D = 0 →
        ∃ ε > 0, (run c).IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop (run c) 0 c
            (1 / 80) ((run c).pl.P 1).Λ ((run c).pl.P 1).aPrev ((run c).pl.t 1 + ε) ∧
        (run c).RunRegular 0 ((run c).pl.t 1 + ε) ∧
        ContDiffOn ℝ ∞ (run c).pl.ψ (Icc 0 ((run c).pl.t 1 + ε)) ∧
        ∀ t' ∈ Icc ((run c).pl.t 1) ((run c).pl.t 1 + ε),
          HasDerivWithinAt (run c).pl.ψ (-((run c).StrueR 1 t'))
            (Icc ((run c).pl.t 1) ((run c).pl.t 1 + ε)) t') ∧
      (∀ c, c.D ≤ rbD2 → ∃ dR : ReducedSystem.Dressing, dR.IsC1 ∧ dR.InAdditiveBox εR ηR ∧
        ReducedSystem.SolvesDressedRs ((run c).pl.psi0 1) dR (fun s ↦
            (run c).pl.ψ ((run c).pl.ofSlow 0 s) / (run c).pl.psi0 1)
          ((run c).pl.zOf 0) 0 ((run c).pl.slow 0 ((run c).pl.t 1)) ∧
        (run c).pl.zOf 0 0 = rsInit ((run c).pl.psi0 1) 0
            ((run c).pl.growth 1 ((run c).pl.manStart 1))
          (Real.tanh (Real.sqrt (b.kapC * p.A0) * (run c).pl.manStart 1) * (run c).pl.growth 1
            ((run c).pl.manStart 1))) ∧
      ContinuousOn (Tower.TowerData.landingFn flatScheme 0 (fun c ↦ (run c).pl))
            (Icc flatScheme.u0 rbD2) ∧
      (∀ c, c.D ≤ rbD2 → T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop (run c) 0 c
            (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev ∧
        Evolution.RunsAgreeUpTo T₀ (run c) 0 (T₀.pl.manStart 1) ∧
        (run c).node 2 ((run c).pl.t 1) = (run c).xc ((run c).pl.t 1) ∧
            (run c).RunRegular 0 ((run c).pl.t 1) ∧
        Tower.BaseDrive T₀.pl (run c).pl ((run c).pl.t 1) ∧
        (∀ u ∈ Icc ((run c).pl.manStart 1) ((run c).pl.t 1), 0 ≤ (run c).pl.ψ u ∧
            (run c).pl.ψ u ≤ 1.35 * (run c).pl.psi0 1) ∧
        (run c).pl.P = T₀.pl.P)) ∧
      (cstar.D ∈ Icc rbZlo rbZhi ∧
      Tower.TowerData.landingFn flatScheme 0 (fun c ↦ (run c).pl) cstar.D = 0 ∧
      (∀ D, flatScheme.u0 ≤ D → D < cstar.D →
            0 < Tower.TowerData.landingFn flatScheme 0 (fun c ↦ (run c).pl) D) ∧
      (run cstar).pl.whatD 1 ((run cstar).pl.t 1) = 0 ∧
      (∀ u ∈ Ico ((run cstar).pl.manStart 1) ((run cstar).pl.t 1), 0 < (run cstar).pl.whatD 1 u) ∧
      (run cstar).pl.clock 0 ((run cstar).pl.t 1) ∈ Icc (2.12 : ℝ) 2.42 ∧
      (run cstar).pl.delta 0 ((run cstar).pl.t 1) ∈
            Icc (0.175 * (run cstar).pl.psi0 1) (0.311 * (run cstar).pl.psi0 1) ∧
      (run cstar).pl.psi0 1 * ‖(run cstar).pl.xiN 1 ((run cstar).pl.t 1)‖ ∈ Icc (3.2 : ℝ) 5.7 ∧
      (run cstar).pl.slow 0 ((run cstar).pl.t 1) ≤ 3.8 ∧
      (run cstar).pl.t 1 - (run cstar).pl.manStart 1 ≤
            3.8 / ((run cstar).pl.psi0 1 * Real.sqrt (b.kapC * p.A0)) ∧
      0 < (run cstar).pl.growth 1 ((run cstar).pl.t 1) ∧
      ((run cstar).pl.xiN 1 ((run cstar).pl.t 1) =
            ((run cstar).pl.xiN 1 ((run cstar).pl.t 1) 1) • e 1 ∧
        0 < (run cstar).pl.xiN 1 ((run cstar).pl.t 1) 1)) ∧
      (
    ((run cstar).pl.t 0 = 0 ∧ (run cstar).pl.tIn 1 = 0 ∧ (run cstar).pl.manStart 1 =
            T₀.pl.manStart 1 ∧
      (run cstar).pl.N 1 = T₀.pl.N 1 ∧ (run cstar).betaL 1 = T₀.betaL 1 ∧
            (∀ C : ℝ → ℝ, (run cstar).gaugeL C 1 = T₀.gaugeL C 1) ∧
      (run cstar).pl.psi0 1 = T₀.pl.psi0 1 ∧ (run cstar).pl.varpiS 0 = T₀.pl.varpiS 0 ∧
      ((run cstar).pl.P 1).Λ = Λ₁ ∧ (T₀.pl.P 1).Λ = Λ₁ ∧ ((run cstar).pl.P 1).gammaStar =
            (T₀.pl.P 1).gammaStar ∧ ((run cstar).pl.P 1).ell = (T₀.pl.P 1).ell ∧
      0 < T₀.pl.manStart 1 ∧ T₀.pl.manStart 1 < (run cstar).pl.t 1 ∧ 0 < (run cstar).pl.psi0 1 ∧
            (run cstar).pl.psi0 1 ≤ 1 / 100 ∧ 0 < (run cstar).pl.varpiS 0 ∧
      (run cstar).pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ∧
            (run cstar).pl.psi0Sched 1 = (run cstar).pl.psi0 1) ∧
    (T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop (run cstar) 0 cstar (1 / 80)
            (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev ((run cstar).pl.t 1) ∧
      cstar.D ≤ rbD2 ∧ (run cstar).pl.t 1 ≤ (run cstar).pl.manStart 1 +
            4 / (run cstar).pl.varpiS 0 ∧
      Evolution.RunsAgreeUpTo T₀ (run cstar) 0 (min ((run cstar).pl.t 1) (T₀.pl.manStart 1)) ∧
            T₀.pl.manStart 1 ≤ (run cstar).pl.t 1 ∧
      (∀ sv : ℝ, Evolution.Crossed (run cstar) 0 sv → (run cstar).pl.slow 0 ((run cstar).pl.t 1) ≤
            sv + cstar.D + 1 / 20) ∧
      (∀ sv : ℝ, Evolution.Crossed (run cstar) 0 sv →
            (run cstar).pl.slow 0 ((run cstar).pl.t 1) ≤ sv + cstar.D)) ∧
    (∃ sv : ℝ, 0 < sv ∧
            (∀ s ∈ Ico 0 sv, overTilt ((run cstar).pl.psi0 1) (flatControl s)
              ((run cstar).pl.childC 0 ((run cstar).pl.ofSlow 0 s)) < 1) ∧
      overTilt ((run cstar).pl.psi0 1) (flatControl sv)
            ((run cstar).pl.childC 0 ((run cstar).pl.ofSlow 0 sv)) = 1 ∧
      (run cstar).pl.slow 0 ((run cstar).pl.t 1) = sv + cstar.D)) := by
  obtain ⟨run, εR, ηR, hεR0, hεR1, hηR0, hηR1, hF1, hF2, hF3, hF4, hF5, hF6⟩ :=
    base_family_ring g Pr Kop hK χ₀ hχ η hη Cg b hηb p T₀ Λ₁ hT₀ hW ρ ρ ρ hAR ρ hρ0 hρ0 hρR
      le_rfl hreg₀ hnodes₀
      (fun T c t₁ ↦ base_holdLaw_of_run_ring g Pr Kop hK χ₀ hχ η Cg b T₀ T c t₁) Bd hBd
        hℓ hρ1 hρ1 hρden
  obtain ⟨cstar, hsel⟩ := base_select_ring g Pr Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ hW εR ηR
      ⟨hεR0, hεR1⟩ ⟨hηR0, hηR1⟩ run
    ⟨hF1, hF2, hF4, hF5⟩
  have hcI := hsel.1
  have hcD : cstar.D ≤ rbD2 :=
    hcI.2.trans (by unfold rbZhi rbD2; norm_num)
  obtain ⟨hbase1, hB1, -, hsr1⟩ := hF1 cstar hcD
  obtain ⟨hsr0, hag, -, -, -, -, -⟩ := hF6 cstar hcD
  have hmem := base_exists_ring_aux_member_facts g Pr Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ (run cstar)
      cstar hcI hbase1 hB1 hsr1 hsr0 hag
    hsel.2.2.2.2.2.2.2.2.2.1
  exact ⟨run, εR, ηR, cstar, hεR0, hεR1, hηR0, hηR1, ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩, hsel, hmem⟩

/-- `10⁵ ≤ 1.04 ρ^0.55` for `ρ ≥ 2.8·10²³`. -/
private theorem base_exists_ring_aux_records_rho (x r : ℝ) (hx : x = 1e5) (hr : (2.8e23 : ℝ) ≤ r) :
    x ≤ 1.04 * r ^ (0.55 : ℝ) := by
  have h10 : (1e10 : ℝ) ≤ r := le_trans (by norm_num) hr
  have h1 : (1e10 : ℝ) ^ (0.55 : ℝ) ≤ r ^ (0.55 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) h10 (by norm_num)
  have h2 : (1e10 : ℝ) ^ ((1 : ℝ) / 2) ≤ (1e10 : ℝ) ^ (0.55 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [hx]
  linarith

/-- Records of the built first stage: the tower satisfies `BaseFactsRing` with `β₁ = 1/80` and the
base bounds `L ≤ log N₁`, `A₀ ≥ 1`, `N₁ ≥ 139 √(κ_c A₀)`, `ρ₁ ≥ 2.8·10²³`, `κ_c A₀ ≤ 1.04 ρ₁^0.55`,
`N₀ ≤ (log N₁)⁵` and the manoeuvre length bound. -/
theorem base_exists_ring_aux_records (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (b : RingBaseParams g) (hW : LandingWindowsW)
    (N₀ A₀ : ℝ) (Cr Cb Cd Cg Cε En : ℝ → ℝ) (hCrCg : ∀ β : ℝ, Cr β ≤ Cg β)
    (hCrCb : ∀ β : ℝ, Cr β ≤ Cb β)
    (hCbCdR : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 →
      Cr β + Cb β + max (NvlCRingOf g Kop hK Pr β (Cr β) χ₀ hχ) 0 + 2 ≤ Cd β)
      (hCbCd : ∀ β : ℝ, Cb β ≤ Cd β)
    (hCdEn : ∀ β : ℝ, Cd β + 1 ≤ En β) (hEnCg : ∀ β : ℝ, En β ≤ Cg β) (hCgCε : ∀ β : ℝ, Cg β ≤ Cε β)
    (Nrow : ℝ → ℝ) (NStar : ℝ → ℝ)
    (hNrow : ∀ β : ℝ, 0 < β → Nrow β ≤ NStar β)
    (hrowsCr : (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b).rows Cr Cε Nrow NStar)
    (EnFloor NEn NCd : ℝ → ℝ)
    (hNR : NodeRowsBound g b.kapC Pr Kop hK χ₀ hχ η b Cr Cd Cg EnFloor NEn NCd Nrow)
    (hfloor : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → EnFloor β ≤ En β)
    (NEn' : ℝ → ℝ) (hNR' : NodeRowsBound g b.kapC Pr Kop hK χ₀ hχ η b Cr Cd En
      EnFloor NEn' NCd Nrow) (L : ℝ)
    (p : Tower.BaseParams) (hpN0 : p.N0 = N₀) (hpA0 : p.A0 = A₀) (hnorm : b.kapC * p.A0 = 1e5)
    (hN0 : Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0) (hN0r : 3e4 ≤ p.N0 * g.r₀)
    (hL : 2 ≤ p.firstFreeLength)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b p Λ₁)
    (hAR : T₀.BaseAlongRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b
      (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
      (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
      (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1))
    (hNStar : NStar (1 / 80) ≤ T₀.pl.N 1) (hNabs : Tower.NthrAbs (1 / 80) (Cε (1 / 80)) ≤ T₀.pl.N 1)
    (hNexp : Real.exp (Cε (1 / 80) + 80) ≤ T₀.pl.N 1) (hNEn : NEn (1 / 80) ≤ T₀.pl.N 1)
    (hNEn' : NEn' (1 / 80) ≤ T₀.pl.N 1) (hNCd : NCd (1 / 80) ≤ T₀.pl.N 1)
    (hLlog : L ≤ Real.log (T₀.pl.N 1)) (hL1le : p.firstFreeLength ≤ Real.log (T₀.pl.N 1) / 80 + 1)
    (hNe : Real.exp 1 ≤ T₀.pl.N 1)
    (hthrCr : NthrRingOf g Kop hK Pr (1 / 80) (Cr (1 / 80)) χ₀ hχ ≤ T₀.pl.N 1)
    (hNA : (p.N0 + p.A0 + Real.sqrt (b.kapC * p.A0) + b.Gbar0 + g.r₀ + g.r₀⁻¹ + b.ell0⁻¹) ^ 2 ≤
      Real.log (T₀.pl.N 1))
    (hcoreCb : (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1) ≤ min (b.ell0 / 4) (g.R₀ / 2))
    (hN4 : 4 * ((T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1) *
      (T₀.pl.manStart 1 + 4 / T₀.pl.varpiS 0) +
      (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)) +
      2 * (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1) ^ 2 ≤ 0.0004)
    (hN5a : (p.N0 * (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)) ^ 2 ≤ 1e-4)
    (hN5b : 1415 ≤ p.firstFreeLength)
    (hN6a : 8 * (1 + p.N0 ^ 2 + g.r₀⁻¹ ^ 2) * T₀.gaugeL Cg 1 ≤ T₀.gaugeL Cε 1)
    (hN6b : T₀.gaugeL Cε 1 ≤ T₀.pl.N 1 ^ ((1 : ℝ) / 320))
    (hN6c : T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cg 1 ≤ min (b.ell0 / 4) (g.R₀ / 2))
    (hN7 : NthrRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ ≤ T₀.pl.N 1)
    (hN8 : (Real.log (NStar (1 / 80)) + |Real.log b.kapC| + 200) ^ 2 ≤ Real.log (T₀.pl.N 1))
    (hN11a : T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cε 1 ≤ 1e-10)
    (hN11b : T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cε 1 ≤
      2.7e-4 * (Real.exp (-0.05) * (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)))) ^ 2)
    (hN12 : p.A0 * ((T₀.pl.P 1).gammaStar * (T₀.pl.P 1).ell) ≤
      b.Gbar0 * T₀.pl.N 1 ^ (-(2 * (1 / 80 : ℝ))) * T₀.gaugeL Cg 1)
    (h911a : p.A0 / (p.N0 * b.Gbar0) ≤ p.N0 ^ (-(1 / 80 : ℝ)))
    (h1Cr : 1 ≤ Cr (1 / 80)) (h4e7 : 4e7 ≤ Real.log (T₀.pl.N 1))
    (hNpsi2 : T₀.pl.N 1 ^ (-(1 / 80 : ℝ) / 2) ≤
      (T₀.pl.P 2).psi0 * Real.log (T₀.pl.N 1) ^ Cg (1 / 80))
    (hstJ : steerSiteJetsConst g η hη (T₀.pl.P 1).M + b.Gbar0 + 1 ≤ T₀.gaugeL En 1)
    (hN19 : p.firstFreeLength / Real.sqrt (b.kapC * p.A0) +
      3.8 / (T₀.pl.psi0 1 * Real.sqrt (b.kapC * p.A0)) ≤ Real.log (T₀.pl.N 1))
    (hNvl : NvlNthrRingOf g Kop hK Pr (1 / 80) (Cr (1 / 80)) χ₀ hχ ≤ T₀.pl.N 1)
    (hbgJ0 : steerSiteJetsConst g η hη (T₀.pl.P 1).M + baseLayerSiteJetsConst g Pr b p.N0 p.A0
      (T₀.pl.P 1).M + b.Gbar0
      + 16 * T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1 ^ 2 ≤ T₀.gaugeL Cr 1) (hP1 :
        1 ≤ T₀.gaugeL Cr 1)
    (C₁b : ℝ) (hC1r : C₁b ≤ Cr (1 / 80))
    (hbuilt : ∀ Cr Cg Cε : ℝ → ℝ, C₁b ≤ Cr (1 / 80) → (∀ β : ℝ, Cr β ≤ Cg β) →
      (∀ β : ℝ, Cg β ≤ Cε β) →
      ∀ (Nrow NStar thr4 : ℝ → ℝ) (Kc : ThrConsts), Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀ →
      (∀ β : ℝ, thr4RingOf g Kop hK Pr Cr χ₀ hχ β ≤ thr4 β) →
      (∀ β : ℝ, thr4RingOf g Kop hK Pr Cg χ₀ hχ β ≤ thr4 β) →
      (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b).rows Cr Cε Nrow NStar →
      ∀ (p : Tower.BaseParams), b.kapC * p.A0 = 1e5 → Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0 →
        3e4 ≤ p.N0 * g.r₀ → ∀ (T₀ T : TowerData g b.kapC Pr) (c : ControlMember flatScheme),
        T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p (T₀.pl.P 1).Λ →
        T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T 0 c (1 / 80) (T₀.pl.P 1).Λ
          (T₀.pl.P 1).aPrev → T.BaseOKRing Cg b → T.pl.base = T₀.pl.base →
        T.RunRegular 0 (T.pl.t 1) → (T.pl.P 1).β = 1 / 80 →
        T.pl.whatD 1 (T.pl.t 1) = 0 → 0 < T.pl.growth 1 (T.pl.t 1) →
        T.pl.psi0 1 * ‖T.pl.xiN 1 (T.pl.t 1)‖ ∈ Icc (3.2 : ℝ) 5.7 → T.pl.slow 0 (T.pl.t 1) ≤ 3.8 →
        (Real.exp (T.pl.P 1).Λ ≤ T.pl.growth 1 (T.pl.t 1) ∧
          T.pl.growth 1 (T.pl.t 1) * (T.pl.P 1).thetaSeed ≤ 31 * (T.pl.P 1).thetaPark) →
        ∀ CR' : ℝ, 0 < CR' → 2 * CR' ≤ (T.pl.P 1).gauge (Cg (1 / 80)) → T.pl.H1m 1 CR' (T.pl.t 1) →
        T.pl.H2m 1 (T.pl.t 1) →
        T.pl.IntervalL 1 0 (T.pl.t 1) →
        ∀ tv : ℝ, T.pl.tIn 1 < tv ∧ tv < T.pl.t 1 →
        (∀ t' ∈ Icc (T.pl.tIn 1) (T.pl.tIn 1 + (T.pl.base.N0)⁻¹),
          ‖T.pl.Rhat 1 t' (T.pl.tIn 1)‖ ≤ Real.exp 3) →
        (MonotoneOn (T.pl.growth 1) (Icc tv (T.pl.t 1)) ∧
          (∀ t' ∈ Ico tv (T.pl.t 1), 0 < T.pl.whatD 1 t') ∧
          T.pl.whatD 1 (T.pl.t 1) = 0) →
        (∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), 0 ≤ T.pl.growth 1 u ∧
          T.pl.growth 1 u * (T.pl.P 1).thetaSeed ≤ 32 * (T.pl.P 1).thetaPark) →
        (∀ u ∈ Icc 0 (T.pl.t 1), |deriv T.pl.ψ u| ≤ 1) →
        (∀ u ∈ Icc 0 (T.pl.t 1), |T.pl.Om0 u| ≤ 3.3 * Real.sqrt (b.kapC * T.pl.base.A0)) →
        T.pl.Abandoned 0 (T.pl.t 1) (T.pl.t 1) →
        (∀ R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1)),
          T.IsKinOnRing 1 (T.pl.t 1) R →
          Layer.HabRing R (T.pl.psi0 1) ((1e4 / T.pl.psi0 1) ^ 2) tv (T.pl.t 1) (T.pl.t 1) ∧
          Layer.HabSelDip R tv (T.pl.t 1) 0) →
        (∀ s ∈ Icc (T.pl.manStart 1) (T.pl.t 1),
          (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b).stagePDE T Cr 1 s) →
        (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b).sizes T Cr 1 (T.pl.t 1) →
        (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b).sizes T Cg 1 (T.pl.t 1) →
        T.Lnode Cg 1 0 (T.pl.t 1) → T.Ljets Cg 1 0 (T.pl.t 1) →
        (∀ s ∈ Icc 0 (T.pl.t 1), T.Lnode0 Cg 0 s ∧ T.LjetsBase Cg 0 s ∧
          T.dTot 0 s ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 ∧
          SiteJetBoundsRing T (T.epsJRing Cε) 0 s) →
        T.node 1 0 = T.xc 0 →
        NStarRing thr4 Cg Kc (1 / 80) ≤ T.pl.N 1 → Nrow (1 / 80) ≤ T.pl.N 1 →
        Tower.NthrAbs (1 / 80) (Cε (1 / 80)) ≤ T.pl.N 1 →
        Real.exp (Cε (1 / 80) + 80) ≤ T.pl.N 1 →
        (T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) +
          b.Gbar0 + g.r₀ + g.r₀⁻¹) ^ 2 ≤ Real.log (T.pl.N 1) →
        T.pl.base.firstFreeLength / Real.sqrt (b.kapC * T.pl.base.A0) ≤ Real.log (T.pl.N 1) →
        (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b).childBuilt T Cr 1 ∧
          T.StatePDE (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Cg 1 ∧ T.pl.Abs10Sched Cε 2 ∧
          (∀ i, i ≤ 1 → ∀ s ∈ Icc (T.pl.t i) (T.pl.t 1), SiteJetBoundsRing T (T.epsJRing Cε) i s) ∧
          139 * Real.sqrt (b.kapC * T.pl.base.A0) ≤ T.pl.N 1 ∧
          T.pl.base.firstFreeLength / Real.sqrt (b.kapC * T.pl.base.A0) ≤ Real.log (T.pl.N 1) ∧
          (T.pl.base.N0 ≤ Real.log (T.pl.N 1) ∧ T.pl.base.A0 ≤ Real.log (T.pl.N 1) ∧
            Real.sqrt (b.kapC * T.pl.base.A0) ≤ Real.log (T.pl.N 1) ∧
            b.Gbar0 ≤ Real.log (T.pl.N 1) ∧
            g.r₀⁻¹ ≤ Real.log (T.pl.N 1) ∧ g.r₀ ≤ Real.log (T.pl.N 1)))
    (KcB : ThrConsts) (hKcB : KcB.r₀ = g.r₀ ∧ KcB.R₀ = g.R₀)
    (hNSB : NStarRing (fun β ↦
      max (thr4RingOf g Kop hK Pr Cr χ₀ hχ β) (thr4RingOf g Kop hK Pr Cg χ₀ hχ β)) Cg KcB
      (1 / 80) ≤ T₀.pl.N 1)
    (hcap : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b T' c t₁
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1) →
      ∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
        32 * (T'.pl.P 1).thetaPark)
    (hcap31 : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b T' c t₁
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1) →
      ∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
        31 * (T'.pl.P 1).thetaPark)
    (hsv1 : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b T' c t₁
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1) →
      ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
        overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
        T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv)
    (hgain : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b T' c t₁
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1) →
      (∀ u ∈ Icc 0 t₁, u ≤ T'.pl.ofSlow 0 (8 / 5) → T'.pl.growth 1 u ≤ Real.exp Λ₁) ∧
      (T'.pl.ofSlow 0 (8 / 5) ≤ t₁ → Real.exp Λ₁ = T'.pl.growth 1 (T'.pl.ofSlow 0 (8 / 5))))
    (hsigma : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b T' c t₁
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1) →
      ∀ s ∈ Icc 0 t₁, (T'.nbg 1 s).sigma b.kapC = Real.sqrt (b.kapC * T'.pl.base.A0))
    (thrG thrE : ℝ) (hthrG : thrG ≤ T₀.pl.N 1) (hthrE : thrE ≤ T₀.pl.N 1)
    (hLnode0GS : ∀ (μδ ρ κδ Kφ : ℝ) (T' : TowerData g b.kapC Pr)
      (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b T' c t₁ μδ ρ κδ Kφ →
      thrG ≤ T'.pl.N 1 → t₁ ≤ Real.log (T'.pl.N 1) →
      T'.gaugeL Cg 1 ≤ T'.pl.N 1 ^ ((T'.pl.P 1).β / 4) → T'.pl.base.N0 ^ 2 ≤ T'.pl.N 1 →
      (∀ u ∈ Icc 0 t₁, ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cb 1 ^ 2) →
      ρ ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1 →
      ∀ s ∈ Icc 0 t₁, T'.Lnode0 Cg 0 s)
    (hLnode0ES : ∀ (μδ ρ κδ Kφ : ℝ) (T' : TowerData g b.kapC Pr)
      (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b T' c t₁ μδ ρ κδ Kφ →
      thrE ≤ T'.pl.N 1 → t₁ ≤ Real.log (T'.pl.N 1) →
      T'.gaugeL En 1 ≤ T'.pl.N 1 ^ ((T'.pl.P 1).β / 4) → T'.pl.base.N0 ^ 2 ≤ T'.pl.N 1 →
      (∀ u ∈ Icc 0 t₁, ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cb 1 ^ 2) →
      ρ ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1 →
      ∀ s ∈ Icc 0 t₁, T'.Lnode0 En 0 s)
    (hvlip1S : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b T' c t₁
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1) →
      (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b).stagePDE T' Cr 1 t₁ →
      NvlNthrRingOf g Kop hK Pr (1 / 80) (Cr (1 / 80)) χ₀ hχ ≤ T'.pl.N 1 →
      ∀ R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 t₁), T'.IsKinOnRing 1 t₁ R →
      (∀ u ∈ Icc (T'.pl.tIn 1) t₁, ∀ x : R2, T'.pl.uL 1 u x =
        Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) ∧
        (∀ u ∈ Icc (T'.pl.tIn 1) t₁, ‖Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u 0‖ ≤
          NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ * Real.log (T'.pl.N 1) ^
            NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ *
            6 * (T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1) * T'.pl.N 1 ^
              (-2 + 3 / 2 * (T'.pl.P 1).β)) ∧
        (∀ u ∈ Icc (T'.pl.tIn 1) t₁, ∀ δ : R2, ‖δ‖ ≤ T'.pl.N 1 ^ (-2 + 9 / 4 * (T'.pl.P 1).β) →
          |inner ℝ ((‖R.xi (T'.pl.P 1).N u‖)⁻¹ • R.xi (T'.pl.P 1).N u)
            (Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u δ)| ≤
          NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ * Real.log (T'.pl.N 1) ^
              NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ *
            6 * (T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1) * T'.pl.N 1 ^
              (-2 + (T'.pl.P 1).β / 2)) ∧
        (∃ ωk1 : ℝ → ℝ,
          (∀ u ∈ Icc (T'.pl.tIn 1) t₁, |ωk1 u| ≤
              6 * (T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1) * T'.pl.N 1 ^
              ((T'.pl.P 1).β / 2) *
            (NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ * Real.log (T'.pl.N 1) ^
              NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ)) ∧
          (∀ u ∈ Icc (T'.pl.tIn 1) t₁, ∀ δ : R2, ‖δ‖ ≤ T'.pl.N 1 ^ (-2 + 9 / 4 * (T'.pl.P 1).β) →
            ‖Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u δ -
              Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u 0 -
                (ωk1 u) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi 1 u)))
                  (Layer.perp (Tower.unitVec (T'.pl.xi 1 u))) δ‖ ≤
              6 * (T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1) *
                (NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cr (T'.pl.P 1).β) χ₀ hχ *
                  Real.log (T'.pl.N 1) ^ NvlCRingOf g Kop hK Pr (T'.pl.P 1).β
                  (Cr (T'.pl.P 1).β) χ₀ hχ) *
                (T'.pl.N 1 ^ (-(3 / 2 * (T'.pl.P 1).β)) * ‖δ‖ +
                  T'.pl.N 1 ^ (1 + (T'.pl.P 1).β / 2) * ‖δ‖ ^ 2))))
    (Pbg : ℝ)
    (hbgUjets1S : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b T' c t₁
              (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
              (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
              (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
              (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1) →
      ∀ u ∈ Ioc (T'.pl.tIn 1) t₁, ∀ t ∈ Icc (T'.pl.tIn 1) u,
        (∀ i : ℕ, 2 ≤ i → i ≤ (T'.pl.P 1).M → Layer.hnormV i ((T'.nbg 1 u).U t) ≤ Pbg) ∧
        (∀ (m : Fin 2) (p q : ℕ), 2 ≤ p + q → p + q ≤ (T'.pl.P 1).M →
              |Analysis.vjet ((T'.nbg 1 u).U t) m p q| ≤ Pbg))
    (Kcurv : ℝ) (hKcurv0 : 0 ≤ Kcurv)
              (hKcurvN : Kcurv * (1 + Real.log (T₀.pl.N 1)) ^ 2 ≤ T₀.gaugeL (rowShareExp Cr) 1)
    (hcurv1S : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b T' c t₁
              (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
              (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
              (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
              (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1) →
        (∀ u ∈ Ioc (T'.pl.tIn 1) t₁, ∀ t ∈ Icc (T'.pl.tIn 1) u,
            (∀ i : ℕ, 2 ≤ i → i ≤ (T'.pl.P 1).M → Layer.hnormV i ((T'.nbg 1 u).U t) ≤ Pbg) ∧
            (∀ (m : Fin 2) (p q : ℕ), 2 ≤ p + q → p + q ≤ (T'.pl.P 1).M →
              |Analysis.vjet ((T'.nbg 1 u).U t) m p q| ≤ Pbg)) →
        ∀ u ∈ Ioc (T'.pl.tIn 1) t₁, ∃ R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 u),
          T'.IsKinOnRing 1 u R ∧ ∃ γ P Te C₂ : ℝ, Layer.KinBoundsHypRing R γ P Te ∧
            (∀ t ∈ Icc (T'.pl.tIn 1) u, Layer.hnorm ((R.Xt t).homog 2) ≤
              C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2) ∧
            C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2 ≤ Kcurv * (1 + t₁) ^ 2)
    (hbgjets1S : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b T' c t₁
              (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
              (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
              (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
              (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1) →
      steerSiteJetsConst g η hη (T'.pl.P 1).M + baseLayerSiteJetsConst g Pr b p.N0 p.A0
              (T'.pl.P 1).M + b.Gbar0
        + 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1 ^ 2 ≤ T'.gaugeL Cr 1 →
      1 ≤ T'.gaugeL Cr 1 →
      (∀ u ∈ Icc 0 t₁, ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1 ^ 2) →
      ∀ u ∈ Icc (T'.pl.tIn 1) t₁, ∀ n ≤ (T'.pl.P 1).M,
      ‖iteratedFDeriv ℝ n (T'.GamFlat 1 u) 0‖ ≤ 2 ^ n * T'.gaugeL Cr 1 ^ (n + 1) ∧
      ‖iteratedFDeriv ℝ n (T'.Wlt 1 u) 0‖ ≤ 2 ^ n * T'.gaugeL Cr 1 ^ (n + 1) ∧
      (1 ≤ n → ∀ i : Fin 2, ‖iteratedFDeriv ℝ n (fun x ↦ T'.Vtil 1 u x i) 0‖ ≤
              2 ^ n * T'.gaugeL Cr 1 ^ (n + 1)) ∧
      (∀ i : Fin 2, |T'.Vtil 1 u 0 i| ≤ T'.gaugeL Cr 1 + 2 * Real.log (T'.pl.N 1) ^ 2))
    (hsigw1S : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b T' c t₁
              (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
              (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
              (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
              (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1) →
      (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
              32 * (T'.pl.P 1).thetaPark) →
              ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 t₁)),
                  T'.IsKinOnRing 1 t₁ R →
      Layer.sigmaNext b.kapC Pr (T'.pl.P 1) R (T'.pl.N 0) t₁ ≤
              T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1)
    (T₁ : TowerData g b.kapC Pr) (cstar : ControlMember flatScheme) (εR ηR : ℝ)
              (hεR : 0 ≤ εR ∧ εR ≤ 0.0008) (hηR : 0 ≤ ηR ∧ ηR ≤ 0.0002)
    (hF1 : T₁.pl.base = p ∧ T₁.BaseOKRing Cr b ∧ (T₁.pl.P 1).β = 1 / 80 ∧
        T₁.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₁ 0 cstar (1 / 80)
              (T₁.pl.P 1).Λ (T₁.pl.P 1).aPrev)
    (hF2 : ∀ s ∈ Icc 0 (T₁.pl.t 1), Tower.BaseDrive T₁.pl T₁.pl s ∧
        |inner ℝ (perp (T₁.pl.xiN 1 s)) (T₁.pl.xiN 0 s) - 1| ≤ 1e-4)
    (hF3 : Tower.TowerData.landingFn flatScheme 0 (fun _ ↦ T₁.pl) cstar.D = 0 →
        ∃ ε > 0, T₁.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₁ 0 cstar
            (1 / 80) (T₁.pl.P 1).Λ (T₁.pl.P 1).aPrev (T₁.pl.t 1 + ε) ∧
        T₁.RunRegular 0 (T₁.pl.t 1 + ε) ∧
        ContDiffOn ℝ ∞ T₁.pl.ψ (Icc 0 (T₁.pl.t 1 + ε)) ∧
        ∀ t' ∈ Icc (T₁.pl.t 1) (T₁.pl.t 1 + ε),
          HasDerivWithinAt T₁.pl.ψ (-(T₁.StrueR 1 t')) (Icc (T₁.pl.t 1) (T₁.pl.t 1 + ε)) t')
    (hF4 : ∃ dR : ReducedSystem.Dressing, dR.IsC1 ∧ dR.InAdditiveBox εR ηR ∧
        ReducedSystem.SolvesDressedRs (T₁.pl.psi0 1) dR (fun s ↦
            T₁.pl.ψ (T₁.pl.ofSlow 0 s) / T₁.pl.psi0 1)
          (T₁.pl.zOf 0) 0 (T₁.pl.slow 0 (T₁.pl.t 1)) ∧
        T₁.pl.zOf 0 0 = rsInit (T₁.pl.psi0 1) 0 (T₁.pl.growth 1 (T₁.pl.manStart 1))
          (Real.tanh (Real.sqrt (b.kapC * p.A0) * T₁.pl.manStart 1) *
            T₁.pl.growth 1 (T₁.pl.manStart 1)))
    (hF6 : T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₁ 0 cstar (1 / 80)
            (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev ∧
        Evolution.RunsAgreeUpTo T₀ T₁ 0 (T₀.pl.manStart 1) ∧
        T₁.node 2 (T₁.pl.t 1) = T₁.xc (T₁.pl.t 1) ∧ T₁.RunRegular 0 (T₁.pl.t 1) ∧
        Tower.BaseDrive T₀.pl T₁.pl (T₁.pl.t 1) ∧
        (∀ u ∈ Icc (T₁.pl.manStart 1) (T₁.pl.t 1), 0 ≤ T₁.pl.ψ u ∧
            T₁.pl.ψ u ≤ 1.35 * T₁.pl.psi0 1) ∧
        T₁.pl.P = T₀.pl.P)
    (hS : cstar.D ∈ Icc rbZlo rbZhi ∧
      T₁.pl.whatD 1 (T₁.pl.t 1) = 0 ∧
      (∀ u ∈ Ico (T₁.pl.manStart 1) (T₁.pl.t 1), 0 < T₁.pl.whatD 1 u) ∧
      T₁.pl.clock 0 (T₁.pl.t 1) ∈ Icc (2.12 : ℝ) 2.42 ∧
      T₁.pl.delta 0 (T₁.pl.t 1) ∈ Icc (0.175 * T₁.pl.psi0 1) (0.311 * T₁.pl.psi0 1) ∧
      T₁.pl.psi0 1 * ‖T₁.pl.xiN 1 (T₁.pl.t 1)‖ ∈ Icc (3.2 : ℝ) 5.7 ∧
      T₁.pl.slow 0 (T₁.pl.t 1) ≤ 3.8 ∧
      T₁.pl.t 1 - T₁.pl.manStart 1 ≤ 3.8 / (T₁.pl.psi0 1 * Real.sqrt (b.kapC * p.A0)) ∧
      0 < T₁.pl.growth 1 (T₁.pl.t 1) ∧
      (T₁.pl.xiN 1 (T₁.pl.t 1) = (T₁.pl.xiN 1 (T₁.pl.t 1) 1) • e 1 ∧
        0 < T₁.pl.xiN 1 (T₁.pl.t 1) 1))
    (δDlt : ℝ) (hδDlt0 : 0 ≤ δDlt)
    (hDlt : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b T' c t₁
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1)
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1) →
      ∀ t ∈ Icc 0 t₁, ‖T'.pl.Dlt 1 t - (T'.nbg 1 t₁).D t‖ ≤ δDlt)
    (hδDlt1 : δDlt * (T₀.pl.manStart 1 + 4 / T₀.pl.varpiS 0) * 8 ≤ T₀.pl.psi0 1 * 1e-4)
    (hδDlt2 : δDlt * 200 ≤ 1e-10 * T₀.pl.psi0 1 ^ 2 * Real.sqrt (b.kapC * p.A0)) :
    ∃ T₁ : TowerData g b.kapC Pr, T₁.pl.base.N0 = N₀ ∧ T₁.pl.base.A0 = A₀ ∧
        BaseFactsRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop NStar Cr Cd Cg Cε En b T₁ ∧
        (T₁.pl.P 1).β = 1 / 80 ∧
        (T₁.pl.P 1).Λ = Real.log (T₁.pl.growth 1 (T₁.pl.ofSlow 0 (8 / 5))) ∧
        (Real.exp (T₁.pl.P 1).Λ ≤ T₁.pl.growth 1 (T₁.pl.t 1) ∧
            T₁.pl.growth 1 (T₁.pl.t 1) * (T₁.pl.P 1).thetaSeed ≤ 31 * (T₁.pl.P 1).thetaPark) ∧
        L ≤ Real.log (T₁.pl.N 1) ∧ 1 ≤ T₁.pl.base.A0 ∧
            139 * Real.sqrt (b.kapC * T₁.pl.base.A0) ≤ T₁.pl.N 1 ∧
        (2.8e23 : ℝ) ≤ T₁.pl.rho 1 ∧ b.kapC * T₁.pl.base.A0 ≤ 1.04 * T₁.pl.rho 1 ^ (0.55 : ℝ) ∧
        T₁.pl.base.N0 ≤ Real.log (T₁.pl.N 1) ^ 5 ∧
        T₁.pl.t 1 - T₁.pl.manStart 1 ≤
            3.8 / (T₁.pl.psi0 1 * Real.sqrt (b.kapC * T₁.pl.base.A0)) := by
  classical
  obtain ⟨hbase1, hB1, hβ1, hrun1⟩ := hF1
  obtain ⟨hrun0, hag, hnode2, hreg1, hdrive0, hexc, hPall⟩ := hF6
  obtain ⟨hSDI, hSland, hSwpos, hSclock, hSdelta, hSW3, hSslow, hSman, hSgpos, hSvert⟩ := hS
  have hB1g : T₁.BaseOKRing Cg b := baseOKRing_exponent_irrel T₁ Cr Cg b hB1
  have hT₀g : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ :=
    isBasePrefixRing_exponent_irrel T₀ _ Kop Cr Cg b p Λ₁ hT₀
  set ρ₁ : ℝ := T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1 with hρ₁def
  have ht₀0 : T₀.pl.t 0 = 0 := hT₀.t_zero
  have ht0 : T₁.pl.t 0 = 0 := hB1.t_zero
  have htIn : T₁.pl.tIn 1 = 0 := by change T₁.pl.t 0 = 0; exact ht0
  have htIn₀ : T₀.pl.tIn 1 = 0 := by change T₀.pl.t 0 = 0; exact ht₀0
  have hms : 0 < T₁.pl.manStart 1 ∧ T₁.pl.manStart 1 < T₁.pl.t 1 := by
    have h := hrun0.tD_gt; rw [ht₀0] at h; exact h
  have ht1 : 0 < T₁.pl.t 1 := hms.1.trans hms.2
  have hmsEq : T₀.pl.manStart 1 = T₁.pl.manStart 1 := hag.1.2.2.2 (Or.inl le_rfl)
  have hmsle : T₀.pl.manStart 1 ≤ T₁.pl.t 1 := by rw [hmsEq]; exact hms.2.le
  have hb01 : T₁.pl.base = T₀.pl.base := by rw [hbase1, hT₀.base]
  have hP : T₁.pl.P 1 = T₀.pl.P 1 := congrFun hPall 1
  have hΛ01 : (T₁.pl.P 1).Λ = (T₀.pl.P 1).Λ := by rw [hP]
  have hN1 : T₁.pl.N 1 = T₀.pl.N 1 := by simp only [Tower.TowerData.N, one_ne_zero, ite_false, hP]
  have hgL : ∀ C : ℝ → ℝ, T₁.gaugeL C 1 = T₀.gaugeL C 1 := fun C ↦ by
    unfold TowerData.gaugeL; rw [hP]
  have hbL : T₁.betaL 1 = T₀.betaL 1 := by unfold TowerData.betaL; rw [hP]
  have hρT : ρ₁ = T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) * T₁.gaugeL Cb 1 := by
    rw [hρ₁def, hN1, hbL, hgL]
  have hκA : b.kapC * T₁.pl.base.A0 = 1e5 := hB1.normalisation
  have hA0T : T₁.pl.base.A0 = p.A0 := by rw [hbase1]
  have hN0T : T₁.pl.base.N0 = p.N0 := by rw [hbase1]
  have hL1T : T₁.pl.base.firstFreeLength = p.firstFreeLength := by rw [hbase1]
  set σ₀ : ℝ := Real.sqrt (b.kapC * p.A0) with hσ₀
  have hσ₀val : σ₀ = Real.sqrt 1e5 := by rw [hσ₀, hnorm]
  have hσ₀pos : 0 < σ₀ := by rw [hσ₀val]; positivity
  have hσ300 : (300 : ℝ) ≤ σ₀ := by rw [hσ₀val]; exact Real.le_sqrt_of_sq_le (by norm_num)
  have hN1pos : 0 < T₀.pl.N 1 := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1posT : 0 < T₁.pl.N 1 := hN1 ▸ hN1pos
  have hlog1 : 1 ≤ Real.log (T₀.pl.N 1) := by linarith only [h4e7]
  have hCg1 : 1 ≤ Cg (1 / 80) := h1Cr.trans (hCrCg _)
  have hCrCd' : ∀ β : ℝ, Cr β ≤ Cd β := fun β ↦ (hCrCb β).trans (hCbCd β)
  have hCdEn0 : ∀ β : ℝ, Cd β ≤ En β := fun β ↦ by linarith only [hCdEn β]
  have hCdg1 : ∀ β : ℝ, Cd β + 1 ≤ Cg β := fun β ↦ (hCdEn β).trans (hEnCg β)
  have hψpos : 0 < T₁.pl.psi0 1 := by
    change 0 < (T₁.pl.P 1).steer * (T₁.pl.P 1).aPrev ^ (-(1 / 3 : ℝ))
    rw [hB1.steer1, hB1.units1, hκA]; positivity
  have hψT : T₁.pl.psi0 1 = T₀.pl.psi0 1 := by unfold Tower.TowerData.psi0; rw [hP]
  have hAg0 : ∀ t', T₁.pl.Agrad 0 t' = T₁.pl.base.A0 :=
    fun t' ↦ chain_drive_man_budget_aux_Agrad0 T₁.pl t'
  have hϖ : T₁.pl.varpiS 0 = T₁.pl.psi0 1 * σ₀ := by
    unfold Tower.TowerData.varpiS; rw [hAg0, hA0T]
  have hϖpos : 0 < T₁.pl.varpiS 0 := by rw [hϖ]; positivity
  have hϖT : T₁.pl.varpiS 0 = T₀.pl.varpiS 0 := by
    have h0 : T₀.pl.varpiS 0 = T₀.pl.psi0 1 * Real.sqrt (b.kapC * T₀.pl.base.A0) := by
      unfold Tower.TowerData.varpiS; rw [chain_drive_man_budget_aux_Agrad0]
    rw [h0, hϖ, hψT, ← hb01, hA0T]
  have hmsval : T₁.pl.manStart 1 = p.firstFreeLength / σ₀ := by rw [← hmsEq, hT₀.manStart]
  have hpr : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₁ 0 cstar (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev (T₁.pl.t 1) :=
    isPartialRun_of_isStageRun_ring Kop hK χ₀ hχ η b T₀ T₁ 0 cstar (1 / 80) _ _ hrun0
      ht₀0.symm.le htIn₀.symm.le (fun a ha a' ha' _ ↦ by
        simp only [Set.mem_ofPred_eq, Nat.le_zero] at ha ha'; subst ha; subst ha'; exact le_rfl) _
      ⟨by rw [ht₀0]; exact ht1.le, le_rfl⟩
  obtain ⟨-, -, -, sv, -, hsv0, hbefore, hcross, -, -, hSD⟩ := hrun0.manoeuvre
  have hSD' : T₁.pl.slow 0 (T₁.pl.t 1) = sv + cstar.D := hSD
  have hcm0 : ∀ sv' : ℝ, Evolution.Crossed T₁ 0 sv' → T₁.pl.slow 0 (T₁.pl.t 1) ≤ sv' + cstar.D :=
    fun sv' h' ↦ by rw [Evolution.crossed_unique T₁ 0 h' ⟨hsv0, hbefore, hcross⟩, hSD']
  have hcm : ∀ sv' : ℝ, Evolution.Crossed T₁ 0 sv' → T₁.pl.slow 0 (T₁.pl.t 1) ≤
      sv' + cstar.D + 1 / 20 := fun sv' h' ↦ by linarith only [hcm0 sv' h']
  have hD2 : cstar.D ≤ rbD2 := hSDI.2.trans (by unfold rbZhi rbD2; norm_num)
  have hDlo : (1.5 : ℝ) ≤ cstar.D := le_trans (by unfold rbZlo; norm_num) hSDI.1
  have hslow : ∀ t', T₁.pl.slow 0 t' = T₁.pl.varpiS 0 * (t' - T₁.pl.manStart 1) := fun _ ↦ rfl
  have hsof : ∀ t', T₁.pl.ofSlow 0 (T₁.pl.slow 0 t') = t' := fun t' ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖpos.ne']; ring
  have hofmono : Monotone (T₁.pl.ofSlow 0) := fun a a' hab ↦ by
    unfold Tower.TowerData.ofSlow; linarith only [div_le_div_of_nonneg_right hab hϖpos.le]
  have ht1of : T₁.pl.t 1 = T₁.pl.ofSlow 0 (sv + cstar.D) := by rw [← hSD', hsof]
  have hofsv : T₁.pl.ofSlow 0 sv ≤ T₁.pl.t 1 := by
    rw [ht1of]; exact hofmono (by linarith only [hDlo])
  have hagmin : Evolution.RunsAgreeUpTo T₀ T₁ 0 (min (T₁.pl.t 1) (T₀.pl.manStart 1)) := by
    rw [min_eq_right hmsle]; exact hag
  have hal := hAR.along T₁ cstar (T₁.pl.t 1) hpr hB1 hD2 hdrive0.2 hreg1 hagmin
      le_rfl hmsle hcm hcm0
  have hfa : T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b T₁ cstar
      (T₁.pl.t 1) ρ₁ ρ₁ ρ₁ ρ₁ :=
    hal.2.2.2.2.2.2.1
  have hpre := hfa.pre
  have hconf := hpre.conf
  obtain ⟨μb, κb, εD, hμ1b, _, hE, hμb0, _, hεD0, hρ₁0, _, _, _, hbud3, hbud4, hbud5⟩ := hpre.budget
  have hcap1 := hcap T₁ cstar (T₁.pl.t 1) hfa
  have hgain1 := hgain T₁ cstar (T₁.pl.t 1) hfa
  have hsvge : 1 ≤ sv := hsv1 T₁ cstar (T₁.pl.t 1) hfa sv hsv0 hbefore hcross hofsv
  have hslowPark : 37 / 20 ≤ T₁.pl.slow 0 (T₁.pl.t 1) := by rw [hSD']; linarith only [hsvge, hDlo]
  have hof85 : T₁.pl.ofSlow 0 (8 / 5) ≤ T₁.pl.t 1 := by
    rw [ht1of]; exact hofmono (by linarith only [hsvge, hDlo])
  have hcapT : T₁.pl.growth 1 (T₁.pl.t 1) * (T₁.pl.P 1).thetaSeed ≤ 32 * (T₁.pl.P 1).thetaPark :=
    (hcap1 (T₁.pl.t 1) ⟨ht1.le, le_rfl⟩).2
  have hΛeq : (T₁.pl.P 1).Λ = Real.log (T₁.pl.growth 1 (T₁.pl.ofSlow 0 (8 / 5))) := by
    rw [← hgain1.2 hof85, Real.log_exp, hΛ01, hT₀.lam1]
  have hρℓ : 4 * ρ₁ ≤ b.ell0 := by linarith only [hcoreCb.trans (min_le_left _ _)]
  have ht14 : T₁.pl.t 1 ≤ T₀.pl.manStart 1 + 4 / T₀.pl.varpiS 0 := by
    rw [hmsEq, ← hϖT]; exact hdrive0.2
  have hμ0 : 0 ≤ min μb ρ₁ := le_min hμb0 hρ₁0
  have hhab_node1 : ∀ t' ∈ Icc 0 (T₁.pl.t 1), ‖T₁.node 1 t'‖ ≤ ρ₁ ∧ ‖T₁.nodeRel 1 t'‖ ≤ ρ₁ :=
    fun t' ht' ↦ by obtain ⟨-, -, -, h4, h5, -⟩ := hconf t' ht'; exact ⟨h4, h5⟩
  have hhab_mu : ∀ t' ∈ Icc 0 (T₁.pl.t 1), |(T₁.nbg 1 (T₁.pl.t 1)).mu t'| ≤ min μb ρ₁ ∧
      |(T₁.nbg 1 (T₁.pl.t 1)).imu t'| ≤ min μb ρ₁ * T₁.pl.t 1 := fun t' ht' ↦ by
    obtain ⟨-, -, -, -, -, h6, h7, -, -, -⟩ := hconf t' ht'
    obtain ⟨h6', h7'⟩ := hμ1b t' ht'
    exact ⟨le_min h6' h6, (min_mul_of_nonneg _ _ ht1.le).symm ▸ le_min h7' h7⟩
  have hhab_kap : ∀ t' ∈ Icc 0 (T₁.pl.t 1), |(T₁.nbg 1 (T₁.pl.t 1)).kappaC t' / b.kapC - 1| ≤ ρ₁ :=
    fun t' ht' ↦ by obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := hconf t' ht'; exact h8
  have hhab_X01 : ∀ t' ∈ Icc 0 (T₁.pl.t 1),
      |T₁.pl.base.N0 * (inner ℝ (T₁.pl.xiN 0 t') (T₁.node 1 t' - T₁.xc t') + T₁.basePhaseOff t')| ≤
          ρ₁ := fun t' ht' ↦ by obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := hconf t' ht'; exact h9
  have hsmall1 : 4 * (min μb ρ₁ * T₁.pl.t 1 + ρ₁) + 2 * ρ₁ ^ 2 ≤ 0.0004 := by
    have h1 : min μb ρ₁ * T₁.pl.t 1 ≤ ρ₁ * (T₀.pl.manStart 1 + 4 / T₀.pl.varpiS 0) :=
      mul_le_mul (min_le_right _ _) ht14 ht1.le hρ₁0
    linarith only [hN4, h1]
  have hsmall2 : 24 * min μb ρ₁ * T₁.pl.t 1 +
      8 * (8 / T₁.pl.psi0 1) * (1 + 16 / T₁.pl.psi0 1) * εD / Real.sqrt (b.kapC * T₁.pl.base.A0) ≤
        0.0002 := by
    linarith only [hbud3, mul_le_mul_of_nonneg_right (min_le_left μb ρ₁) ht1.le]
  obtain ⟨tv, htv1, htv2, hhab⟩ :=
    base_hab_ring g Pr hW Kop hK χ₀ hχ η Cg b p T₀ T₁ Λ₁ hT₀g cstar hrun0
    hB1g hb01 hreg1 hag hdrive0 hSland hSwpos εD hεD0 hE hbud5 ρ₁ (min μb ρ₁) ρ₁ hρℓ hμ0 hρ₁0
    hhab_node1 hhab_mu hhab_kap hhab_X01 hpre.mu_cont hsmall1 hsmall2
  have htvIn : T₁.pl.tIn 1 < tv ∧ tv < T₁.pl.t 1 := ⟨by rw [htIn]; exact hms.1.trans htv1, htv2⟩
  obtain ⟨Rk, hKR, -⟩ := hrun1.kin_realised 1 le_rfl le_rfl
  have hσ1 : (T₁.nbg 1 (T₁.pl.t 1)).sigma b.kapC = σ₀ := by
    rw [hsigma T₁ cstar (T₁.pl.t 1) hfa (T₁.pl.t 1) ⟨ht1.le, le_rfl⟩, hA0T]
  have hmonoMs : MonotoneOn (T₁.pl.growth 1) (Icc (T₁.pl.manStart 1) (T₁.pl.t 1)) :=
    base_child_records_ring_aux_mono b T₁ Rk hKR _ _ tv _ (hhab Rk hKR).1 σ₀ hσ₀pos hσ1
      htIn hms hSwpos
  have hof0 : T₁.pl.ofSlow 0 0 = T₁.pl.manStart 1 := by unfold Tower.TowerData.ofSlow; simp
  have hms85 : T₁.pl.manStart 1 ≤ T₁.pl.ofSlow 0 (8 / 5) := by
    rw [← hof0]; exact hofmono (by norm_num)
  have hlamLow : Real.exp (T₀.pl.P 1).Λ ≤ T₁.pl.growth 1 (T₁.pl.t 1) := by
    rw [hT₀.lam1, hgain1.2 hof85]
    exact hmonoMs ⟨hms85, hof85⟩ ⟨hms.2.le, le_rfl⟩ hof85
  have hΛ : Real.exp (T₀.pl.P 1).Λ ≤ T₁.pl.growth 1 (T₁.pl.t 1) ∧
      T₁.pl.growth 1 (T₁.pl.t 1) * (T₁.pl.P 1).thetaSeed ≤ 32 * (T₁.pl.P 1).thetaPark :=
        ⟨hlamLow, hcapT⟩
  have hΛ31T : Real.exp (T₁.pl.P 1).Λ ≤ T₁.pl.growth 1 (T₁.pl.t 1) ∧
      T₁.pl.growth 1 (T₁.pl.t 1) * (T₁.pl.P 1).thetaSeed ≤ 31 * (T₁.pl.P 1).thetaPark :=
    ⟨hΛ01 ▸ hlamLow, (hcap31 T₁ cstar (T₁.pl.t 1) hfa (T₁.pl.t 1) ⟨ht1.le, le_rfl⟩).2⟩
  obtain ⟨-, ⟨CR', hCR'0, hCR'le, hH1⟩, hH2, hIL, ⟨hRhat, hmono3, hcap32⟩, hvel, hOm0, hstrain⟩ :=
    base_child_records_ring g Pr Kop hK χ₀ hχ η Cg b p T₀ T₁ Λ₁ hT₀g cstar hrun0 hB1g hb01 hreg1 hag
      hdrive0 hSland hSwpos hexc hSW3 hΛ εD hεD0 hE hbud5 tv ⟨htv1, htv2⟩ hhab
  have hstCr : (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b).stagePDE T₁ Cr 1 (T₁.pl.t 1) := by
    have h := hal.1; rwa [min_self] at h
  have hstCg : (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b).stagePDE T₁ Cg 1 (T₁.pl.t 1) :=
    stagePDEAtRing_mono T₁ Cr Cg hCrCg 1 _ hstCr
  have hsizesCr := base_sizes_ring g Pr Kop hK χ₀ hχ η Cr b p hL
    T₀ T₁ Λ₁ hT₀ cstar hrun0 hB1 hb01 hag hβ1 hΛ hstCr (hN1 ▸ hthrCr) tv hhab hRhat
  have hsizesCg := base_sizes_ring g Pr Kop hK χ₀ hχ η Cg b p hL
    T₀ T₁ Λ₁ hT₀g cstar hrun0 hB1g hb01 hag hβ1 hΛ hstCg (hN1 ▸ hN7) tv hhab hRhat
  have hLandedT : T₁.LandedR 1 := by
    have hN00 : T₁.pl.N (1 - 1) = T₁.pl.base.N0 := by unfold Tower.TowerData.N; rw [ite_eq_left rfl]
    refine ⟨?_, tv, htvIn.1, htvIn.2, fun t' ht' ↦ hRhat t' (by rw [hN00] at ht'; exact ht'),
        hmono3.1, hmono3.2.1, hmono3.2.2,
      hΛ31T.1, hΛ31T.2⟩
    rw [hN00, hN0T, htIn, zero_add]
    have h1 : p.N0⁻¹ ≤ 2 / σ₀ := by
      rw [inv_eq_one_div, div_le_div_iff₀ p.N0_pos hσ₀pos]; linarith only [hN0, hσ₀]
    have h2 : 2 / σ₀ ≤ T₁.pl.manStart 1 := by
      rw [hmsval]; exact div_le_div_of_nonneg_right hL hσ₀pos.le
    exact (h1.trans h2).trans hms.2.le
  have hρle : ρ₁ ≤ T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) * T₁.gaugeL Cb 1 := le_of_eq hρT
  have hSmanT : T₁.pl.t 1 - T₁.pl.manStart 1 ≤
      3.8 / (T₁.pl.psi0 1 * Real.sqrt (b.kapC * T₁.pl.base.A0)) := hA0T ▸ hSman
  have hNrowT : Nrow (1 / 80) ≤ T₁.pl.N 1 := hN1 ▸ (hNrow _ (by norm_num)).trans hNStar
  have hroomT : 8 * (1 + T₁.pl.base.N0 ^ 2 + g.r₀⁻¹ ^ 2) * T₁.gaugeL Cg 1 ≤ T₁.gaugeL Cε 1 := by
    rw [hN0T, hgL, hgL]; exact hN6a
  have hNAT : (T₁.pl.base.N0 + T₁.pl.base.A0 + Real.sqrt (b.kapC * T₁.pl.base.A0) + b.Gbar0 +
      g.r₀ + g.r₀⁻¹ + b.ell0⁻¹) ^ 2 ≤
      Real.log (T₁.pl.N 1) := by rw [hA0T, hN0T, hN1]; exact hNA
  have hgaugeNT : T₁.gaugeL Cε 1 ≤ T₁.pl.N 1 ^ ((1 : ℝ) / 320) := by rw [hgL, hN1]; exact hN6b
  have hcoreT : T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) * T₁.gaugeL Cg 1 ≤
      min (b.ell0 / 4) (g.R₀ / 2) := by
    rw [hN1, hbL, hgL]; exact hN6c
  have hlogT : T₁.pl.t 1 ≤ Real.log (T₁.pl.N 1) := by
    have h := hSman; rw [hψT, hmsval] at h
    rw [hN1]; linarith only [h, hN19]
  have hgform : ∀ C : ℝ → ℝ, T₁.gaugeL C 1 = Real.log (T₀.pl.N 1) ^ C (1 / 80) := fun C ↦ by
    rw [hgL]; unfold TowerData.gaugeL LayerParams.gauge
    rw [show (T₀.pl.P 1).N = T₀.pl.N 1 by simp [Tower.TowerData.N], hT₀.beta1]
  have hgpos0 : ∀ C : ℝ → ℝ, 0 ≤ T₁.gaugeL C 1 := fun C ↦
    hgform C ▸ Real.rpow_nonneg (by linarith only [hlog1]) _
  have hgmono : ∀ C C' : ℝ → ℝ, C (1 / 80) ≤ C' (1 / 80) → T₁.gaugeL C 1 ≤ T₁.gaugeL C' 1 :=
    fun C C' hCC' ↦ by rw [hgform, hgform]; exact Real.rpow_le_rpow_of_exponent_le hlog1 hCC'
  have hgEnCg : T₁.gaugeL En 1 ≤ T₁.gaugeL Cg 1 := hgmono En Cg (hEnCg _)
  have hgCbCd : T₁.gaugeL Cb 1 ≤ T₁.gaugeL Cd 1 := hgmono Cb Cd (hCbCd _)
  have hstJEn : steerSiteJetsConst g η hη (T₁.pl.P 1).M + b.Gbar0 + 1 ≤ T₁.gaugeL En 1 := by
    rw [hP, hgL]; exact hstJ
  have hstJCg : steerSiteJetsConst g η hη (T₁.pl.P 1).M + b.Gbar0 + 1 ≤ T₁.gaugeL Cg 1 :=
    hstJEn.trans hgEnCg
  have hSL320 : ∀ X : ℝ → ℝ, (∀ β : ℝ, X β ≤ Cε β) → T₁.gaugeL X 1 ≤ T₁.pl.N 1 ^ ((1 : ℝ) / 320) :=
    fun X hX ↦ (hgmono X Cε (hX _)).trans hgaugeNT
  have hSLd : ∀ X : ℝ → ℝ, (∀ β : ℝ, X β ≤ Cε β) →
      T₁.gaugeL X 1 ≤ T₁.pl.N 1 ^ ((T₁.pl.P 1).β / 4) := fun X hX ↦ by
    rw [hβ1, show ((1 : ℝ) / 80) / 4 = (1 : ℝ) / 320 by norm_num]; exact hSL320 X hX
  have hEnCε : ∀ β : ℝ, En β ≤ Cε β := fun β ↦ (hEnCg β).trans (hCgCε β)
  have hSLdG := hSLd Cg hCgCε
  have hSLdE := hSLd En hEnCε
  have hq1 := p.N0_pos
  have hq2 := p.A0_ge
  have hq3 := b.Gbar0_pos
  have hq4 := g.r₀_pos
  have hq5 : 0 ≤ g.r₀⁻¹ := inv_nonneg.2 g.r₀_pos.le
  have hq6 : 0 ≤ b.ell0⁻¹ := inv_nonneg.2 b.ell0_pos.le
  -- Partial sums of the nonnegative terms of `hNA` are at most `log N₁` after squaring.
  have hsq : ∀ a, 0 ≤ a → a ≤ p.N0 + p.A0 + σ₀ + b.Gbar0 + g.r₀ + g.r₀⁻¹ + b.ell0⁻¹ →
      a ^ 2 ≤ Real.log (T₀.pl.N 1) := fun a ha haS ↦ (pow_le_pow_left₀ ha haS 2).trans hNA
  have hSle : p.N0 + p.A0 + σ₀ + b.Gbar0 + g.r₀ + g.r₀⁻¹ + b.ell0⁻¹ ≤ Real.log (T₀.pl.N 1) :=
    (le_self_pow₀ (by linarith only [hq1, hq2, hq3, hq4, hq5, hq6, hσ₀pos]) two_ne_zero).trans hNA
  have hN0sqT : T₁.pl.base.N0 ^ 2 ≤ T₁.pl.N 1 := by
    rw [hN0T, hN1]
    exact (hsq _ hq1.le (by linarith only [hq2, hq3, hq4, hq5, hq6, hσ₀pos])).trans
      (Real.log_le_self hN1pos.le)
  have hr0log : g.r₀ ≤ Real.log (T₁.pl.N 1) := by
    rw [hN1]; linarith only [hSle, hq1, hq2, hq3, hq5, hq6, hσ₀pos]
  have hlog4T : 4 ≤ Real.log (T₁.pl.N 1) := by rw [hN1]; linarith only [h4e7]
  have hCb1 : 1 ≤ Cb (T₁.pl.P 1).β := by rw [hβ1]; exact h1Cr.trans (hCrCb _)
  have hρone : ρ₁ ≤ 1 := hpre.le_one.1
  have hρr0 : ρ₁ ≤ g.r₀ / 2 := by
    linarith only [hpre.core.trans (min_le_right _ _), g.R₀_le, g.R₀_pos]
  have hspeedCb : ∀ u ∈ Icc 0 (T₁.pl.t 1), ‖T₁.xcDot u‖ ≤ 16 * T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) *
      T₁.gaugeL Cb 1 ^ 2 :=
    base_nodes_ring_aux_speed_mu T₁ Cb ρ₁ ρ₁ (T₁.pl.t 1) hN1posT hlog4T hr0log hCb1 hρone hρr0 hρle
      (fun s hs ↦ ⟨(hconf s hs).1, (hconf s hs).2.1⟩)
  have hspeedCd : ∀ u ∈ Icc 0 (T₁.pl.t 1), ‖T₁.xcDot u‖ ≤ 16 * T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) *
      T₁.gaugeL Cd 1 ^ 2 := by
    intro u hu
    exact (hspeedCb u hu).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hgpos0 Cb) hgCbCd 2) (by positivity))
  have hvlip1T := hvlip1S T₁ cstar (T₁.pl.t 1) hfa hstCr (hN1 ▸ hNvl)
  have hbgUT := hbgUjets1S T₁ cstar (T₁.pl.t 1) hfa
  have hcurv1T := hcurv1S T₁ cstar (T₁.pl.t 1) hfa hbgUT
  have hKcurvT : Kcurv * (1 + T₁.pl.t 1) ^ 2 ≤ T₁.gaugeL (rowShareExp Cr) 1 := by
    rw [hgL]; rw [hN1] at hlogT
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [ht1])
      (by linarith only [hlogT]) 2) hKcurv0).trans hKcurvN
  have hbgJT : steerSiteJetsConst g η hη (T₁.pl.P 1).M + baseLayerSiteJetsConst g Pr b p.N0 p.A0
      (T₁.pl.P 1).M + b.Gbar0
      + 16 * T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) * T₁.gaugeL Cd 1 ^ 2 ≤ T₁.gaugeL Cr 1 := by
    rw [hP, hN1, hbL, hgL, hgL]; exact hbgJ0
  have hG1 : 1 ≤ T₁.gaugeL Cr 1 := by rw [hgL]; exact hP1
  have hbgjets1T := hbgjets1S T₁ cstar (T₁.pl.t 1) hfa hbgJT hG1 hspeedCd
  have hsigw1T := hsigw1S T₁ cstar (T₁.pl.t 1) hfa hcap1
  have hρleCd : ρ₁ ≤ T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) * T₁.gaugeL Cd 1 :=
    hρle.trans (mul_le_mul_of_nonneg_left hgCbCd (by positivity))
  have hLnode0gT := hLnode0GS ρ₁ ρ₁ ρ₁ ρ₁ T₁ cstar (T₁.pl.t 1) hfa (hN1 ▸ hthrG) hlogT
      hSLdG hN0sqT hspeedCb hρleCd
  have hLnode0eT := hLnode0ES ρ₁ ρ₁ ρ₁ ρ₁ T₁ cstar (T₁.pl.t 1) hfa (hN1 ▸ hthrE) hlogT
      hSLdE hN0sqT hspeedCb hρleCd
  obtain ⟨hstEra, hLnode1, hLgrow, hLjets1, hsite, hxcDot, hphase, hxcC, hxc0, hnode00, hnode10⟩ :=
    base_nodes_ring g Pr Kop hK χ₀ hχ η hη Cr Cb Cd Cg Cε En hCrCg hCgCε hCrCb hCbCdR hCdg1 hCdEn b
      p T₀ T₁ Λ₁ hT₀g cstar hD2 hrun0 hB1g hb01 hreg1 hag hdrive0 hβ1 hLandedT hnode2 hLnode0gT
      hlogT Nrow hNrowT EnFloor NEn NCd hNR (fun β hβ hβ' ↦ (hfloor β hβ hβ').trans (hEnCg β))
      (hN1 ▸ hNEn) (hN1 ▸ hNCd) Kcurv hcurv1T hKcurvT hbgjets1T hvlip1T hsigw1T ρ₁ ρ₁ ρ₁ hAR hρle
      hρle hsizesCr hSmanT hroomT hNAT hgaugeNT hcoreT hstJCg
  have hroomE : 8 * (1 + T₁.pl.base.N0 ^ 2 + g.r₀⁻¹ ^ 2) * T₁.gaugeL En 1 ≤ T₁.gaugeL Cε 1 := by
    exact (mul_le_mul_of_nonneg_left hgEnCg (by positivity)).trans hroomT
  have hcoreE : T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) * T₁.gaugeL En 1 ≤ min (b.ell0 / 4) (g.R₀ / 2) :=
    (mul_le_mul_of_nonneg_left hgEnCg (Real.rpow_nonneg hN1posT.le _)).trans hcoreT
  have hB1e : T₁.BaseOKRing En b := baseOKRing_exponent_irrel T₁ Cr En b hB1
  have hT₀e : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop En b p Λ₁ :=
    isBasePrefixRing_exponent_irrel T₀ _ Kop Cr En b p Λ₁ hT₀
  obtain ⟨-, -, -, hLjetsEn0, hsiteEn, -, -, -, -, -, -⟩ :=
    base_nodes_ring g Pr Kop hK χ₀ hχ η hη Cr Cb Cd En Cε En (fun β ↦ (hCrCd' β).trans (hCdEn0 β))
      hEnCε hCrCb hCbCdR hCdEn hCdEn b p T₀ T₁ Λ₁ hT₀e cstar hD2
      hrun0 hB1e hb01 hreg1 hag hdrive0 hβ1 hLandedT hnode2 hLnode0eT hlogT Nrow hNrowT EnFloor NEn'
      NCd hNR' hfloor (hN1 ▸ hNEn') (hN1 ▸ hNCd) Kcurv hcurv1T hKcurvT hbgjets1T hvlip1T hsigw1T
      ρ₁ ρ₁ ρ₁ hAR hρle hρle hsizesCr hSmanT hroomE hNAT hgaugeNT hcoreE hstJEn
  have hLjetsEn : T₁.Ljets En 1 (T₁.pl.tIn 1) (T₁.pl.t 1) := by rw [htIn]; exact hLjetsEn0
  have hGAP_G := base_exists_cell_G g Pr Kop hK χ₀ hχ η Cr b T₀ ρ₁ ρ₁ ρ₁ ρ₁ T₁ cstar (T₁.pl.t 1) hfa
  obtain ⟨εS, hεS⟩ : ∃ e : ℝ, e = max εD δDlt := ⟨_, rfl⟩
  have hεSD : εD ≤ εS := hεS ▸ le_max_left _ _
  have hεSδ : δDlt ≤ εS := hεS ▸ le_max_right _ _
  have hεS0 : 0 ≤ εS := hεD0.trans hεSD
  have hs1 : εS * T₁.pl.t 1 * 8 ≤ T₁.pl.psi0 1 * 1e-4 := by
    rcases max_cases εD δDlt with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hεS, h]; exact hbud4
    · rw [hεS, h, hψT]
      have : δDlt * T₁.pl.t 1 * 8 ≤ δDlt * (T₀.pl.manStart 1 + 4 / T₀.pl.varpiS 0) * 8 := by gcongr
      exact this.trans hδDlt1
  have hs2 : (T₁.pl.base.N0 * ρ₁) ^ 2 ≤ 1e-4 := hN0T ▸ hN5a
  have hs3 : εS * 200 ≤ 1e-10 * T₁.pl.psi0 1 ^ 2 * Real.sqrt (b.kapC * p.A0) := by
    rcases max_cases εD δDlt with ⟨h, -⟩ | ⟨h, -⟩
    · -- multiply by `X = t₁ (1 + σ₀ t₁)`, with `εD X ≤ 10⁻⁶ ψ₀²` and `σ₀ X ≥ 2·10⁶`
      rw [hεS, h]
      have hσt : 1415 ≤ σ₀ * T₁.pl.t 1 := by
        have h1 : σ₀ * T₁.pl.manStart 1 = p.firstFreeLength := by rw [hmsval]; field_simp
        linarith only [hN5b, h1, mul_le_mul_of_nonneg_left hms.2.le hσ₀pos.le]
      have h5 := hbud5; rw [hA0T] at h5
      have hprod : (2e6 : ℝ) ≤ σ₀ * (T₁.pl.t 1 * (1 + σ₀ * T₁.pl.t 1)) := by
        nlinarith only [hσt]
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < T₁.pl.t 1 * (1 + σ₀ * T₁.pl.t 1))
      calc εD * 200 * (T₁.pl.t 1 * (1 + σ₀ * T₁.pl.t 1))
          = 200 * (εD * T₁.pl.t 1 * (1 + σ₀ * T₁.pl.t 1)) := by ring
        _ ≤ 200 * (T₁.pl.psi0 1 ^ 2 * 1e-6) := by gcongr
        _ = 1e-10 * T₁.pl.psi0 1 ^ 2 * 2e6 := by ring
        _ ≤ 1e-10 * T₁.pl.psi0 1 ^ 2 * (σ₀ * (T₁.pl.t 1 * (1 + σ₀ * T₁.pl.t 1))) := by gcongr
        _ = _ := by ring
    · rw [hεS, h, hψT]; exact hδDlt2
  have hslot := base_slotbox_ring g Pr Kop hK χ₀ hχ η Cg b p hnorm T₀ T₁ Λ₁ hT₀g cstar hrun0 hB1g
      hb01 hag hdrive0 εS (1e-4) ρ₁ ⟨hεS0, by norm_num, hρ₁0, hs1, le_rfl, hs2, hs3⟩
      (fun s hs ↦ (hE s hs).trans hεSD) (fun t ht ↦ (hDlt T₁ cstar (T₁.pl.t 1) hfa t ht).trans hεSδ)
      hGAP_G (fun s hs ↦ (hF2 s hs).2) (fun s hs ↦ (hpre.node0 s hs).2)
  have hgaugeCR' : ∀ C : ℝ → ℝ, 1 ≤ C (1 / 80) → 2 * CR' ≤ (T₁.pl.P 1).gauge (C (1 / 80)) :=
    fun C hC ↦ by
    rw [show (T₁.pl.P 1).gauge (C (1 / 80)) = T₁.gaugeL C 1 by
      unfold TowerData.gaugeL; rw [hβ1], hgform]
    linarith only [hCR'le, h4e7, Real.self_le_rpow_of_one_le hlog1 hC]
  have hAb : T₁.pl.Abandoned 0 (T₁.pl.t 1) (T₁.pl.t 1) := by
    refine ⟨fun u hu ↦ ?_⟩
    have hu1 : u = T₁.pl.t 1 := le_antisymm hu.2 hu.1
    rw [hu1]
    obtain ⟨hv, hrpos⟩ := hSvert
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = T₁.pl.xiN 1 (T₁.pl.t 1) 1 := ⟨_, rfl⟩
    rw [← hr] at hv hrpos
    have h0 : T₁.pl.xiN 1 (T₁.pl.t 1) 0 = 0 := by rw [hv]; simp [e]
    have hz1 : T₁.pl.zc 1 (T₁.pl.t 1) = (r : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Tower.TowerData.zc, h0, ← hr]
    have htd : T₁.pl.tauTilt 0 (T₁.pl.t 1) = T₁.pl.delta 0 (T₁.pl.t 1) := by
      unfold Tower.TowerData.tauTilt Tower.TowerData.delta
      rw [hz1, map_mul, Complex.conj_ofReal,
        show T₁.pl.zc 0 (T₁.pl.t 1) * ((r : ℂ) * (starRingEnd ℂ) Complex.I) =
          (T₁.pl.zc 0 (T₁.pl.t 1) * (starRingEnd ℂ) Complex.I) * (r : ℂ) by ring,
        Complex.arg_mul_ofReal _ hrpos]
    rw [htd]
    obtain ⟨hd1, hd2⟩ := hSdelta
    change 0 ≤ _ ∧ _ ≤ 0.312 * T₁.pl.psi0 1
    constructor <;> linarith only [hd1, hd2, hψpos]
  have hNA6T : (T₁.pl.base.N0 + T₁.pl.base.A0 + Real.sqrt (b.kapC * T₁.pl.base.A0) +
      b.Gbar0 + g.r₀ + g.r₀⁻¹) ^ 2 ≤ Real.log (T₁.pl.N 1) := by
    rw [hA0T, hN0T, hN1]
    exact hsq _ (by linarith only [hq1, hq2, hq3, hq4, hq5, hσ₀pos]) (by linarith only [hq6])
  have hNA3T : (T₁.pl.base.N0 + T₁.pl.base.A0 + Real.sqrt (b.kapC * T₁.pl.base.A0)) ^ 2 ≤
      Real.log (T₁.pl.N 1) := by
    rw [hA0T, hN0T, hN1]
    exact hsq _ (by linarith only [hq1, hq2, hσ₀pos]) (by linarith only [hq3, hq4, hq5, hq6])
  have hfreeT : T₁.pl.base.firstFreeLength / Real.sqrt (b.kapC * T₁.pl.base.A0) ≤
      Real.log (T₁.pl.N 1) := by
    rw [hL1T, hA0T, hN1]
    have h1 : p.firstFreeLength / σ₀ ≤ p.firstFreeLength :=
      div_le_self p.firstFreeLength_pos.le (by linarith only [hσ300])
    linarith only [h1, hL1le, h4e7]
  obtain ⟨hchild, hpde, habs, hjets, h139, hfreeB, hsmallB⟩ :=
    hbuilt Cr Cg Cε hC1r hCrCg hCgCε Nrow NStar
    (fun β ↦ max (thr4RingOf g Kop hK Pr Cr χ₀ hχ β) (thr4RingOf g Kop hK Pr Cg χ₀ hχ β)) KcB hKcB
    (fun β ↦ le_max_left _ _) (fun β ↦ le_max_right _ _) hrowsCr p hnorm hN0 hN0r T₀ T₁ cstar
    (by rw [hT₀.lam1]; exact hT₀g) hrun0 hB1g hb01 hreg1 hβ1 hSland hSgpos hSW3 hSslow hΛ31T CR'
      hCR'0 (hgaugeCR' Cg hCg1) hH1 hH2 hIL tv htvIn
    hRhat hmono3 hcap32 hvel hOm0 hAb hhab hstEra hsizesCr hsizesCg hLnode1 hLjets1 hsite hnode10
      (hN1 ▸ hNSB) hNrowT (hN1 ▸ hNabs) (hN1 ▸ hNexp) hNA6T hfreeT
  have hDfn : Tower.TowerData.landingFn flatScheme 0 (fun _ ↦ T₁.pl) cstar.D = 0 := by
    unfold Tower.TowerData.landingFn; rw [dite_eq_left ⟨cstar.lo, cstar.le⟩]; exact hSland
  have hdtot1 : T₁.dTot 0 (T₁.pl.t 1) ≤ T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) * T₁.gaugeL Cg 1 :=
    (hsite _ ⟨ht1.le, le_rfl⟩).2.2.1
  have hψhalf : |derivWithin T₁.pl.ψ (Icc 0 (T₁.pl.t 1)) (T₁.pl.t 1)| ≤ 1 / 2 := by
    obtain ⟨hSD, -, ⟨hdiff, -⟩, -, -⟩ := hdrive0.1 (T₁.pl.t 1) ⟨ht1.le, le_rfl⟩
    have h := hSD.2.2.2.2.2.2.2.2 (T₁.pl.t 1) ⟨by rw [ht₀0]; exact ht1.le, le_rfl⟩
    rw [(hdiff.hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc ht1 _ ⟨ht1.le, le_rfl⟩)]
    exact h
  obtain ⟨hstate, hself, hrho, hesc⟩ :=
    base_state_ring g Pr Kop hK χ₀ hχ η Cg NStar b p hL T₁ cstar hbase1
    hB1g hβ1 hrun1 hΛ31T ⟨hSland, hSclock, hSdelta, hSW3, hSslow, hSmanT, hSgpos⟩ hDfn (hF3 hDfn)
      hpde hvel hOm0 hexc hSvert
    hNA3T hstrain (hN1 ▸ hN8) hxcC ⟨hxc0, hnode00, by rw [htIn]; exact hnode10, hnode2⟩ hdtot1
      hslowPark hψhalf
  have h911 : T₁.Ineq911At Cg b := by
    unfold TowerData.Ineq911At BaseInequalities
    rw [hβ1, hA0T, hN0T, hN1, hgL, hP]
    exact ⟨h911a, hN12⟩
  have hεJ : T₁.epsJRing Cε 0 = T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cε 1 := by
    unfold TowerData.epsJRing; rw [ite_eq_left rfl, hN1, hbL, hgL]
  have hF0 : T₁.pl.frakA 0 = 1e5 := by
    unfold Tower.TowerData.frakA Tower.TowerData.Aflat; rw [hAg0, hκA]
  have hsched : T₁.pl.psi0Sched 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0Sched Tower.TowerData.steerSched Schedule.steerR
    rw [ite_eq_left (by norm_num), Nat.sub_self, hF0]
  have hsched1 : T₁.pl.psi0Sched 1 ≤ 1 / 2 :=
    hsched ▸ Tower.base_drive_aux_psi0_small.trans (by norm_num)
  have hεJtriple : 0 ≤ T₁.epsJRing Cε 0 ∧ T₁.epsJRing Cε 0 ≤ 1e-10 ∧
      T₁.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T₁.pl.psi0Sched 1) ^ 2 := by
    rw [hεJ, hsched]
    exact ⟨mul_nonneg (Real.rpow_nonneg hN1pos.le _) (hgL Cε ▸ hgpos0 Cε), hN11a, hN11b⟩
  have hdriveAll : ∀ t' ∈ Icc (T₁.pl.t 0) (T₁.pl.t 1), Tower.StageDrive T₁.pl T₁.pl 0 t' ∧
      T₁.Lnode0 Cg 0 t' ∧ T₁.LjetsBase Cg 0 t' ∧
      T₁.dTot 0 t' ≤ T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) * T₁.gaugeL Cg 1 := by
    intro t' ht'
    rw [ht0] at ht'
    obtain ⟨hL0, hLj, hdT, -⟩ := hsite t' ht'
    exact ⟨((hF2 _ ⟨ht1.le, le_rfl⟩).1.1 t' ht').1, hL0, hLj, hdT⟩
  have hnodeRel : ‖T₁.nodeRel 1 (T₁.pl.t 1)‖ ≤ T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) * T₁.gaugeL Cd 1 ∧
      |inner ℝ (T₁.pl.xi 1 (T₁.pl.t 1)) (T₁.nodeRel 1 (T₁.pl.t 1))| ≤
          T₁.pl.N 1 ^ (-1 + T₁.betaL 1) * T₁.gaugeL Cd 1 := by
    obtain ⟨-, -, -, -, h5, -, -, -, -, h10⟩ := hconf (T₁.pl.t 1) ⟨ht1.le, le_rfl⟩
    have hNb : 0 ≤ T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) := Real.rpow_nonneg hN1posT.le _
    have hNc : 0 ≤ T₁.pl.N 1 ^ (-1 + T₁.betaL 1) := Real.rpow_nonneg hN1posT.le _
    refine ⟨(h5.trans hρle).trans (mul_le_mul_of_nonneg_left hgCbCd hNb), h10.trans ?_⟩
    have heq : T₁.pl.N 1 ^ (1 - T₁.betaL 1) * ρ₁ =
        T₁.pl.N 1 ^ (-1 + T₁.betaL 1) * T₁.gaugeL Cb 1 := by
      rw [hρT, ← mul_assoc, ← Real.rpow_add hN1posT]; congr 1; ring_nf
    rw [heq]; exact mul_le_mul_of_nonneg_left hgCbCd hNc
  have hsigfloor : ∀ s ∈ Icc (T₁.pl.t 0) (T₁.pl.t 1), (T₁.pl.N 0)⁻¹ ≤
      2 / (T₁.nbg 1 s).sigma b.kapC := by
    intro s hs
    rw [ht0] at hs
    rw [hsigma T₁ cstar (T₁.pl.t 1) hfa s hs, show T₁.pl.N 0 =
        T₁.pl.base.N0 by simp [Tower.TowerData.N], hN0T, hA0T]
    rw [inv_le_comm₀ p.N0_pos (by positivity), inv_div]
    exact hN0
  have hgaugeJ : T₁.pl.N 1 ^ (-(T₁.pl.P 1).β / 2) ≤ T₁.pl.psi0 2 * T₁.pl.gaugeJ Cg 1 := by
    have hP2 : T₁.pl.P 2 = T₀.pl.P 2 := congrFun hPall 2
    unfold Tower.TowerData.psi0 Tower.TowerData.gaugeJ
    rw [hβ1, hN1, hP2]
    exact hNpsi2
  obtain ⟨dR, hC1, hbox, hsol, -⟩ := hF4
  have hsol' : ReducedSystem.SolvesDressedRs (T₁.pl.psi0 1) dR (fun s ↦
      T₁.pl.tauTilt 0 (T₁.pl.ofSlow 0 s) / T₁.pl.psi0 1) (T₁.pl.zOf 0) 0
      (T₁.pl.slow 0 (T₁.pl.t 1)) := by
    obtain ⟨hcont, hder⟩ := hsol
    refine ⟨hcont, fun s hs ↦ ?_⟩
    have hu : T₁.pl.ofSlow 0 s ∈ Icc 0 (T₁.pl.t 1) := by
      unfold Tower.TowerData.ofSlow
      have hs1 : 0 ≤ s / T₁.pl.varpiS 0 := div_nonneg hs.1.le hϖpos.le
      have hs2 : s / T₁.pl.varpiS 0 ≤ T₁.pl.t 1 - T₁.pl.manStart 1 := by
        rw [div_le_iff₀ hϖpos]; have h := hs.2; rw [hslow] at h; linarith only [h]
      constructor <;> linarith only [hs1, hs2, hms.1]
    have hbnd := ((hF2 _ ⟨ht1.le, le_rfl⟩).1.1 _ hu).2.1
    have htilt : T₁.pl.tauTilt 0 (T₁.pl.ofSlow 0 s) = T₁.pl.ψ (T₁.pl.ofSlow 0 s) := by
      apply chain_closed_aux_base_tilt
      obtain ⟨hl, hr⟩ := abs_le.1 hbnd
      constructor <;> linarith only [hl, hr, Real.pi_gt_three, hsched1]
    simp only [htilt]; exact hder s hs
  have hN0log5 : T₁.pl.base.N0 ≤ Real.log (T₁.pl.N 1) ^ 5 := by
    have h2 : T₁.pl.base.N0 ≤ Real.log (T₁.pl.N 1) := by
      rw [hN0T, hN1]; linarith only [hSle, hq2, hq3, hq4, hq5, hq6, hσ₀pos]
    exact h2.trans (le_self_pow₀ (hN1 ▸ hlog1) (by norm_num))
  have hspeed28 : ∀ u ∈ Icc 0 (T₁.pl.t 1), ‖T₁.xcDot u‖ ≤ 16 * T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) *
      T₁.gaugeL (speedLetter En) 1 ^ 2 := by
    intro u hu
    have hgS : T₁.gaugeL Cd 1 ≤ T₁.gaugeL (speedLetter En) 1 :=
      hgmono Cd (speedLetter En) (by simp only [speedLetter]; linarith only [hCdEn0 (1 / 80)])
    exact (hxcDot u hu).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hgpos0 Cd) hgS 2) (by positivity))
  have hLnode0En : ∀ s ∈ Icc (T₁.pl.t 0) (T₁.pl.t 1), T₁.Lnode0 En 0 s :=
    fun s hs ↦ (hsiteEn s (by rw [ht0] at hs; exact hs)).1
  have hexc28 : ∀ u ∈ Icc 0 (T₁.pl.t 1), T₁.dTot 0 u ≤
      T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) * T₁.gaugeL (excLetter En) 1 := by
    intro u hu
    have hg : T₁.gaugeL Cb 1 ≤ T₁.gaugeL (excLetter En) 1 :=
      hgmono Cb (excLetter En)
        (by simp only [excLetter]; linarith only [hCbCd (1 / 80), hCdEn0 (1 / 80),
             h1Cr, hCrCb (1 / 80)])
    exact ((hconf u hu).2.2.1.trans hρle).trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have hψval : T₁.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 Layer.LayerParams.psi0; rw [hB1.steer1, hB1.units1, hκA]
  have hψge : (6e-3 : ℝ) ≤ T₁.pl.psi0 1 := by
    rw [hψval]
    have ha : (3 / 10 : ℝ) ≤ 0.45 / Real.sqrt 2 := by cega
    have hb : (1 / 50 : ℝ) ≤ (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by cega
    calc (6e-3 : ℝ) = 3 / 10 * (1 / 50) := by norm_num
      _ ≤ _ := mul_le_mul ha hb (by norm_num) (by positivity)
  have hpsiGamma : ∀ m, 1 ≤ m → m ≤ 1 → 0 < T₁.pl.psi0 m ∧ T₁.pl.psi0 m ≤ 1 / 100 ∧
      (T₁.pl.P m).gammaStar ≤ Real.log (T₁.pl.N m) ^ (8 / (T₁.pl.P m).β + 4) := by
    intro m hm1 hm2
    obtain rfl : m = 1 := le_antisymm hm2 hm1
    refine ⟨hψpos, hpre.psi0_le, ?_⟩
    have hγ : (T₁.pl.P 1).gammaStar = 10 / T₁.pl.psi0 1 := rfl
    have hlogT : 1 ≤ Real.log (T₁.pl.N 1) := by rw [hN1]; exact hlog1
    rw [hγ, hβ1, div_le_iff₀ hψpos]
    calc (10 : ℝ) ≤ 4e7 * 6e-3 := by norm_num
      _ ≤ Real.log (T₁.pl.N 1) * T₁.pl.psi0 1 :=
        mul_le_mul (hN1 ▸ h4e7) hψge (by norm_num) (by linarith only [hlogT])
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hlogT (by norm_num)) hψpos.le
  have hh1Cr : ∀ m, 1 ≤ m → m ≤ 1 → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T₁.pl.P m).gauge (Cr (T₁.pl.P m).β) ∧
      T₁.pl.H1m m C (T₁.pl.t m) ∧ T₁.pl.H1m m (1.05 * C) (T₁.pl.t 1) := by
    intro m hm1 hm2
    obtain rfl : m = 1 := le_antisymm hm2 hm1
    refine ⟨CR', hCR'0, hβ1 ▸ hgaugeCR' Cr h1Cr, hH1, fun s hs u hu ↦ ?_⟩
    have hg : 0 ≤ CR' * T₁.pl.growth 1 u := mul_nonneg hCR'0.le (hcap32 u ⟨hs.1.trans hu.1, hu.2⟩).1
    calc ‖T₁.pl.Rhat 1 u s‖ * T₁.pl.growth 1 s ≤ CR' * T₁.pl.growth 1 u := hH1 s hs u hu
      _ ≤ 1.05 * CR' * T₁.pl.growth 1 u := by linarith only [hg]
  refine ⟨T₁, by rw [hN0T, hpN0], by rw [hA0T, hpA0], ?_, hβ1, hΛeq, hΛ31T,
      by rw [hN1]; exact hLlog, T₁.pl.base.A0_ge, h139, hrho,
    base_exists_ring_aux_records_rho _ _ hκA hrho, hN0log5, hSmanT⟩
  unfold BaseFactsRing
  exact ⟨hB1g, h911, hstate, hrun1.usesK, by rw [hβ1, hN1]; exact hNStar, hchild, hfreeB, hsmallB,
      hself, hreg1, habs, hεJtriple, hjets,
    hesc, ⟨cstar, hrun1⟩, hdriveAll, hnodeRel, hH2,
      (hdriveAll _ ⟨by rw [ht0]; exact ht1.le, le_rfl⟩).2.2.1, hsigfloor,
    ⟨hLgrow, hLjetsEn, hgaugeJ, hspeed28, hphase, hexc28, hpsiGamma, hh1Cr, hLnode0En⟩, hslot,
      ⟨dR, εR, ηR, hεR.1, hεR.2, hηR.1, hηR.2, hC1, hbox, hsol'⟩⟩

end EulerBlowup.Ring.Tower
