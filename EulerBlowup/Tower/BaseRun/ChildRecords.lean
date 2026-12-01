/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.StageStep.NextStage.RecipeRow.Antecedents
import EulerBlowup.Tower.BaseRun.Drive.CrossingWindow
import EulerBlowup.Tower.BaseRun.Reduced.DressedEquation
import EulerBlowup.Tower.BaseRun.Selection.Crossing
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Tower.BaseRun.ChildRecords.Excursion

/-!
# The clock identity and the child records

`base_child_records_ring` proves the records of the landed first layer: the amplitude window, the
H1 and H2 bounds, the interval law and the strain bound. Its inputs are the excursion bound and the
clock identity, which matches the integral of `Ω₀` with the turn of the first child direction
(`base_clock_identity_ring`), with the reads at node 1 along the run. The excursion bound
`base_excursion_ring` and the facts along a base run are in
`EulerBlowup.Tower.BaseRun.ChildRecords.Excursion`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- Every recipe of layer 1 with the tower kinematics satisfies the `L43'` hypothesis on the base
run. -/
private theorem base_alongRun_ring_s_nr_2_aux_L43 {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b) (s : ℝ)
    (hWF : (T'.nbg 1 s).WellFormed) (hmu : ContinuousOn (T'.nbg 1 s).mu (Icc (T'.pl.tIn 1) s))
    (hAflat : (T'.nbg 1 s).Aflat = T'.pl.base.A0)
    (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)) (hKin : T'.IsKinOnRing 1 s R) :
    Layer.FirstOrderHypRing R (T'.pl.N 1) := by
  have hA0 : 0 < T'.pl.base.A0 := lt_of_lt_of_le one_pos T'.pl.base.A0_ge
  have hκ : 0 < b.kapC := by
    have h : 0 < b.kapC * T'.pl.base.A0 := by rw [hB'.normalisation]; norm_num
    rcases mul_pos_iff.mp h with h1 | h1
    · exact h1.1
    · exact absurd h1.2 (not_lt.mpr hA0.le)
  have hNm : T'.pl.N 1 = (T'.pl.P 1).N := by rfl
  have hNpos : 0 < T'.pl.N 1 := by rw [hNm]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hM : 1 ≤ (T'.pl.P 1).M := by
    unfold Layer.LayerParams.M
    have : (0 : ℝ) < 1 / (T'.pl.P 1).β ^ 2 := by have := (T'.pl.P 1).β_pos; positivity
    exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 this))
  obtain ⟨had, hbd⟩ := pdeR_row4_interval_form_s_asm_2_aux_exact_smooth hWF (T'.pl.P 1) hκ.ne'
      hM R hKin.exact
  exact ⟨hWF, hκ, by rw [hAflat]; exact hA0, hNpos, hM, had.continuousOn, hbd.continuousOn, hmu⟩

/-- Application of the growing facts on a base run: amplitude window with factor 32 and the phase
regime for every recipe of layer 1. -/
theorem base_alongRun_ring_s_nr_2_aux_H1apply (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg Cd : ℝ → ℝ)
    (b : RingBaseParams g)
    (T₀ : TowerData g b.kapC Pr) (Kc : Layer.S4Const) (KX : ℝ)
    (hH1 : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → T'.RunRegular 0 t₁ →
      (T'.pl.P 1).gammaStar * (T'.pl.P 1).ell ≤ Layer.ell0Ring g (T'.pl.P 1).gammaStar Kc.CX →
      t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      ∀ (ρ' : ℝ), 0 ≤ ρ' → 4 * ρ' ≤ g.R₀ →
      (∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ' ∧ T'.dTot 0 u ≤ ρ' ∧ ‖T'.node 1 u‖ ≤ ρ' ∧
        ‖T'.nodeRel 1 u‖ ≤ ρ' ∧
        |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ') →
      Tower.BaseDrive T₀.pl T'.pl t₁ →
            (∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u → T'.pl.childC 0 u ≤ 5.5) →
      (∀ u ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 u)) (T'.pl.xiN 0 u) - 1| ≤ 1e-4) →
      ∀ (εD : ℝ), 0 ≤ εD →
      (∀ s ∈ Icc 0 t₁,
        ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
          (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
            (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) →
      εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6 →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁, 0 ≤ T'.pl.ψ u ∧ T'.pl.ψ u ≤ 1.35 * T'.pl.psi0 1) →
      (∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R → ∀ u ∈ Icc 0 s, ‖R.Xt u‖ ≤ KX) →
      ∀ (dR : ReducedSystem.Dressing), dR.IsC1 → dR.InRealizedBigBox →
      (T'.pl.manStart 1 ≤ t₁ → ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
            T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
        (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁)) →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv) →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁,
            (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
              overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
        T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u) →
      c.D ≤ rbD2 →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.slow 0 t₁ ≤ sv + c.D) →
      ∀ (μbar : ℝ), 0 ≤ μbar → μbar * t₁ ≤ 1e-4 →
            (∀ s ∈ Icc 0 t₁, ∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ μbar) →
      (∀ s ∈ Icc 0 t₁, (T'.nbg 1 s).sigma b.kapC = Real.sqrt (b.kapC * T'.pl.base.A0)) →
      T'.pl.varpiS 0 = T'.pl.psi0 1 * Real.sqrt (b.kapC * T'.pl.base.A0) → T'.pl.levelScale 0 = 1 →
      (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
            32 * (T'.pl.P 1).thetaPark) →
      (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, 0 < R.growth u) →
      ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
        Layer.FirstOrderHypRing R (T'.pl.N 1) →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ s' ∈ Icc 0 s, ∀ u ∈ Icc 0 s, s' ≤ u → ‖R.Rhat u s'‖ * R.growth s' ≤ Kc.CR' * R.growth u)
    (hphase : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
            (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → T'.RunRegular 0 t₁ →
      (T'.pl.P 1).gammaStar * (T'.pl.P 1).ell ≤ Layer.ell0Ring g (T'.pl.P 1).gammaStar Kc.CX →
      t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      ∀ (ρ' : ℝ), 0 ≤ ρ' → 4 * ρ' ≤ g.R₀ →
      (∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ' ∧ T'.dTot 0 u ≤ ρ' ∧ ‖T'.node 1 u‖ ≤ ρ' ∧
            ‖T'.nodeRel 1 u‖ ≤ ρ' ∧
        |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ') →
      Tower.BaseDrive T₀.pl T'.pl t₁ →
            (∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u → T'.pl.childC 0 u ≤ 5.5) →
      (∀ u ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 u)) (T'.pl.xiN 0 u) - 1| ≤ 1e-4) →
      ∀ (εD : ℝ), 0 ≤ εD →
      (∀ s ∈ Icc 0 t₁,
        ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
          (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
            (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) →
      εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6 →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁, 0 ≤ T'.pl.ψ u ∧ T'.pl.ψ u ≤ 1.35 * T'.pl.psi0 1) →
      (∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R → ∀ u ∈ Icc 0 s, ‖R.Xt u‖ ≤ KX) →
      ∀ (dR : ReducedSystem.Dressing), dR.IsC1 → dR.InRealizedBigBox →
      (T'.pl.manStart 1 ≤ t₁ → ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
            T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
        (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁)) →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv) →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁,
            (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
              overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
        T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u) →
      c.D ≤ rbD2 →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.slow 0 t₁ ≤ sv + c.D) →
      ∀ (μbar : ℝ), 0 ≤ μbar → μbar * t₁ ≤ 1e-4 →
            (∀ s ∈ Icc 0 t₁, ∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ μbar) →
      (∀ s ∈ Icc 0 t₁, (T'.nbg 1 s).sigma b.kapC = Real.sqrt (b.kapC * T'.pl.base.A0)) →
      T'.pl.varpiS 0 = T'.pl.psi0 1 * Real.sqrt (b.kapC * T'.pl.base.A0) → T'.pl.levelScale 0 = 1 →
      (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
            32 * (T'.pl.P 1).thetaPark) →
      (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, 0 < R.growth u) →
      ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
        Layer.FirstOrderHypRing R (T'.pl.N 1) →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, Layer.PhaseRegimeRing g (R.X u) (T'.pl.P 1).M (T'.pl.P 1).gammaStar Kc.CX
            ((T'.pl.P 1).gammaStar * (T'.pl.P 1).ell))
    (hH2 : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
            (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → T'.RunRegular 0 t₁ →
      (T'.pl.P 1).gammaStar * (T'.pl.P 1).ell ≤ Layer.ell0Ring g (T'.pl.P 1).gammaStar Kc.CX →
      t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      ∀ (ρ' : ℝ), 0 ≤ ρ' → 4 * ρ' ≤ g.R₀ →
      (∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ' ∧ T'.dTot 0 u ≤ ρ' ∧ ‖T'.node 1 u‖ ≤ ρ' ∧
            ‖T'.nodeRel 1 u‖ ≤ ρ' ∧
        |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ') →
      Tower.BaseDrive T₀.pl T'.pl t₁ →
            (∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u → T'.pl.childC 0 u ≤ 5.5) →
      (∀ u ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 u)) (T'.pl.xiN 0 u) - 1| ≤ 1e-4) →
      ∀ (εD : ℝ), 0 ≤ εD →
      (∀ s ∈ Icc 0 t₁,
        ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
          (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
            (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) →
      εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6 →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁, 0 ≤ T'.pl.ψ u ∧ T'.pl.ψ u ≤ 1.35 * T'.pl.psi0 1) →
      (∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R → ∀ u ∈ Icc 0 s, ‖R.Xt u‖ ≤ KX) →
      ∀ (dR : ReducedSystem.Dressing), dR.IsC1 → dR.InRealizedBigBox →
      (T'.pl.manStart 1 ≤ t₁ → ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
            T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
        (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁)) →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv) →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁,
            (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
              overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
        T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u) →
      c.D ≤ rbD2 →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.slow 0 t₁ ≤ sv + c.D) →
      ∀ (μbar : ℝ), 0 ≤ μbar → μbar * t₁ ≤ 1e-4 →
            (∀ s ∈ Icc 0 t₁, ∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ μbar) →
      (∀ s ∈ Icc 0 t₁, (T'.nbg 1 s).sigma b.kapC = Real.sqrt (b.kapC * T'.pl.base.A0)) →
      T'.pl.varpiS 0 = T'.pl.psi0 1 * Real.sqrt (b.kapC * T'.pl.base.A0) → T'.pl.levelScale 0 = 1 →
      (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
            32 * (T'.pl.P 1).thetaPark) →
      (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, 0 < R.growth u) →
      ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
        Layer.FirstOrderHypRing R (T'.pl.N 1) →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        (∀ s' ∈ Icc 0 s, ∀ u ∈ Icc 0 s, ‖R.Phi u s'‖ ≤ (T'.pl.P 1).gammaStar) ∧
          (∀ u ∈ Icc 0 s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN u‖ ∧
            ‖R.xiN u‖ ≤ 6.5 / (T'.pl.P 1).psi0))
    (hsvc : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1) →
      ∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
        overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv)
    (hCpost : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
        (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1) →
      ∀ u ∈ Icc (T'.pl.manStart 1) t₁,
        (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
            overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
        T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u)
    (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
            (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (hreg : T'.RunRegular 0 t₁)
    (hellCX : (T'.pl.P 1).gammaStar * (T'.pl.P 1).ell ≤
            Layer.ell0Ring g (T'.pl.P 1).gammaStar Kc.CX)
    (ht₁ : t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0)
    (hagm : Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1))) (hcD : c.D ≤ rbD2)
    (hF : T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁
      (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
      (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1)
            (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1))
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hcore : ρ ≤ min (b.ell0 / 4) (g.R₀ / 2))
    (hconf : ∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ ∧ T'.dTot 0 u ≤ ρ ∧ ‖T'.node 1 u‖ ≤ ρ ∧
            ‖T'.nodeRel 1 u‖ ≤ ρ ∧
      |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ)
    (hdrive : Tower.BaseDrive T₀.pl T'.pl t₁) (hcap : ∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u →
          T'.pl.childC 0 u ≤ 5.5)
    (hlev : ∀ u ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 u)) (T'.pl.xiN 0 u) - 1| ≤ 1e-4)
    (hexc : ∀ u ∈ Icc (T'.pl.manStart 1) t₁, 0 ≤ T'.pl.ψ u ∧ T'.pl.ψ u ≤ 1.35 * T'.pl.psi0 1)
    (hKX : ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
          T'.IsKinOnRing 1 s R → ∀ u ∈ Icc 0 s, ‖R.Xt u‖ ≤ KX)
    (dR : ReducedSystem.Dressing) (hdR : dR.IsC1) (hRB : dR.InRealizedBigBox)
    (hsol : T'.pl.manStart 1 ≤ t₁ →
          ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
            T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
      (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁))
    (μδ : ℝ) (hμδ0 : 0 ≤ μδ) (hμδ4 : μδ * t₁ ≤ 1e-4)
    (hmu : ∀ s ∈ Icc 0 t₁, ∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ μδ)
    (hls1 : T'.pl.levelScale 0 = 1)
    (hAW : (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
          32 * (T'.pl.P 1).thetaPark) ∧
      (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
          T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
          Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, 0 < R.growth u))
    (hNbg : ∀ s ∈ Ioc 0 t₁, (T'.nbg 1 s).WellFormed ∧
          ContinuousOn (T'.nbg 1 s).mu (Icc (T'.pl.tIn 1) s)) :
    (∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
          T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
          Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
      ∀ s' ∈ Icc 0 s, ∀ u ∈ Icc 0 s, s' ≤ u → ‖R.Rhat u s'‖ * R.growth s' ≤ Kc.CR' * R.growth u) ∧
    (∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
          T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
          Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
      (∀ s' ∈ Icc 0 s, ∀ u ∈ Icc 0 s, ‖R.Phi u s'‖ ≤ (T'.pl.P 1).gammaStar) ∧
          (∀ u ∈ Icc 0 s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN u‖ ∧
            ‖R.xiN u‖ ≤ 6.5 / (T'.pl.P 1).psi0)) ∧
    (∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
          T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
          Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
      ∀ u ∈ Icc 0 s, 0 < R.growth u) ∧
    (∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
          T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
          Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
      ∀ u ∈ Icc 0 s, 0 ≤ R.growth u ∧ R.growth u * (T'.pl.P 1).thetaSeed ≤
          32 * (T'.pl.P 1).thetaPark) ∧
    (∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
          T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
          Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
      ∀ u ∈ Icc 0 s, Layer.PhaseRegimeRing g (R.X u) (T'.pl.P 1).M (T'.pl.P 1).gammaStar Kc.CX
          ((T'.pl.P 1).gammaStar * (T'.pl.P 1).ell)) := by
  have htIn : T'.pl.tIn 1 = 0 := hB'.t_zero
  have hρℓ' : ρ ≤ b.ell0 / 4 := hcore.trans (min_le_left _ _)
  have hρR : 4 * ρ ≤ g.R₀ := by linarith [b.ell0_pos, b.ell0_le]
  have hsig := base_alongRun_ring_s_nr_2_aux_sigma Kop hK χ₀ hχ η Cg b T₀ T' c t₁ hrun hB'
  have hσ : ∀ s ∈ Icc 0 t₁, (T'.nbg 1 s).sigma b.kapC = Real.sqrt (b.kapC * T'.pl.base.A0) :=
    fun s hs ↦ (hsig s (by rw [htIn]; exact hs.1)).2
  have hϖ : T'.pl.varpiS 0 = T'.pl.psi0 1 * Real.sqrt (b.kapC * T'.pl.base.A0) := by
    unfold Tower.TowerData.varpiS; rw [chain_drive_man_budget_aux_Agrad0]
  have hL43 : ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
      T'.IsKinOnRing 1 s R →
      Layer.FirstOrderHypRing R (T'.pl.N 1) := fun s hs R hKin ↦
    base_alongRun_ring_s_nr_2_aux_L43 Cg b T' hB' s (hNbg s hs).1 (hNbg s hs).2
      (hsig s (by rw [htIn]; exact hs.1.le)).1 R hKin
  have hgr : ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
      T'.IsKinOnRing 1 s R →
      ∀ u ∈ Icc 0 s, R.growth u = T'.pl.growth 1 u := by
    intro s hs R hKin u hu
    have htin : T'.pl.tIn 1 ∈ Icc (T'.pl.tIn 1) s := ⟨le_rfl, by rw [htIn]; exact hs.1.le⟩
    have hu' : u ∈ Icc (T'.pl.tIn 1) s := ⟨by rw [htIn]; exact hu.1, hu.2⟩
    change R.growth u = T'.pl.Rhat 1 u (T'.pl.tIn 1) (e 0) 0
    rw [← hKin.Rtil_eq _ htin u hu']
    exact (chainR_burnin_aux_rtil R u).symm
  have hland1 : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.slow 0 t₁ ≤ sv + c.D :=
    fun sv hsv hbef hat ↦ hF.slowLand sv ⟨hsv, hbef, hat⟩
  obtain ⟨_, _, εD, -, -, hEdef, -, -, hεD0, -, -, -, -, -, -, hsmallD⟩ := hF.pre.budget
  have H1 := hH1 T' c t₁ hrun hB' hreg hellCX ht₁ hagm ρ hρ0 hρR hconf hdrive hcap hlev εD hεD0
      hEdef hsmallD hexc hKX dR hdR hRB hsol
    (hsvc T' c t₁ hF) (hCpost T' c t₁ hF) hcD hland1 μδ hμδ0 hμδ4 hmu hσ hϖ hls1 hAW.1 hAW.2
  have HP := hphase T' c t₁ hrun hB' hreg hellCX ht₁ hagm ρ hρ0 hρR hconf hdrive hcap hlev εD hεD0
      hEdef hsmallD hexc hKX dR hdR hRB hsol
    (hsvc T' c t₁ hF) (hCpost T' c t₁ hF) hcD hland1 μδ hμδ0 hμδ4 hmu hσ hϖ hls1 hAW.1 hAW.2
  have H2 := hH2 T' c t₁ hrun hB' hreg hellCX ht₁ hagm ρ hρ0 hρR hconf hdrive hcap hlev εD hεD0
      hEdef hsmallD hexc hKX dR hdR hRB hsol
    (hsvc T' c t₁ hF) (hCpost T' c t₁ hF) hcD hland1 μδ hμδ0 hμδ4 hmu hσ hϖ hls1 hAW.1 hAW.2
  refine ⟨fun s hs R hKin huL ↦ H1 s hs R hKin (hL43 s hs R hKin) huL,
    fun s hs R hKin huL ↦ H2 s hs R hKin (hL43 s hs R hKin) huL,
    fun s hs R hKin huL ↦ hAW.2 s ⟨hs.1.le, hs.2⟩ R hKin huL,
    fun s hs R hKin _ u hu ↦ ?_,
    fun s hs R hKin huL ↦ HP s hs R hKin (hL43 s hs R hKin) huL⟩
  rw [hgr s hs R hKin u hu]
  exact hAW.1 u ⟨hu.1, hu.2.trans hs.2⟩

/-- The base phase at node 1 grows at most like `K (4/r₀) ρ² s` from 0. -/
private theorem base_alongRun_ring_s_nr_2_aux_node1_phaseK {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : TowerData g κc Pr)
    (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η) (τ t' ρ : ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hkin : T.NodeKinematics 0 τ) (hst : T.SteerAlongRun η τ) (ht0 : T.pl.t 0 = 0)
    (ht' : t' ∈ Icc 0 τ)
    (hψ : ∀ s ∈ Icc 0 τ, HasDerivWithinAt T.pl.ψ (deriv T.pl.ψ s) (Icc 0 τ) s ∧
      |deriv T.pl.ψ s| ≤ K)
    (hfront : ∀ s ∈ Icc 0 t', inner ℝ (Layer.frameE2 (T.pl.ψ s)) (T.pl.uL 0 s (T.nodeRel 1 s)) = 0)
    (hF : ∀ s ∈ Icc 0 t', ‖T.xc s‖ ≤ ρ ∧ ‖T.nodeRel 1 s‖ ≤ ρ) (hρ : ρ ≤ g.R₀ / 2)
    (hx0 : T.xc 0 = 0) (hn0 : T.node 1 0 = 0) :
    ∀ s ∈ Icc 0 t', |inner ℝ (T.pl.xiN 0 s) (T.node 1 s - T.xc s) + T.basePhaseOff s| ≤
      K * (4 / g.r₀) * ρ ^ 2 * s := by
  have hsub : Icc 0 t' ⊆ Icc 0 τ := Icc_subset_Icc le_rfl ht'.2
  have hR := g.R₀_le
  have hr := g.r₀_pos
  have hxiN : ∀ u, T.pl.xiN 0 u = Layer.frameE2 (T.pl.ψ u) := fun u ↦ by simp [Tower.TowerData.xiN]
  have hψc : ContinuousOn T.pl.ψ (Icc 0 τ) := fun u hu ↦ (hψ u hu).1.continuousWithinAt
  have hfc : ContinuousOn (fun u ↦ inner ℝ (T.pl.xiN 0 u) (T.xcDot u)) (Icc 0 τ) := by
    have h1 : ContinuousOn (fun u ↦ Layer.frameE2 (T.pl.ψ u)) (Icc 0 τ) := by
      have hfe : Continuous (fun φ : ℝ ↦ Layer.frameE2 φ) := by
        unfold Layer.frameE2
        exact (Real.continuous_sin.neg.smul continuous_const).add
            (Real.continuous_cos.smul continuous_const)
      exact hfe.comp_continuousOn hψc
    have h2 : ContinuousOn (fun u ↦ inner ℝ (Layer.frameE2 (T.pl.ψ u)) (T.xcDot u)) (Icc 0 τ) :=
      h1.inner (𝕜 := ℝ) hkin.centre_cont
    exact h2.congr fun u _ ↦ by simp only [hxiN]
  have hc0d : ∀ s ∈ Icc 0 τ,
      HasDerivWithinAt (fun u ↦ ∫ x in (0 : ℝ)..u, inner ℝ (T.pl.xiN 0 x) (T.xcDot x))
      (inner ℝ (T.pl.xiN 0 s) (T.xcDot s)) (Icc 0 τ) s := by
    intro s hs
    have hint : IntervalIntegrable (fun u ↦ inner ℝ (T.pl.xiN 0 u) (T.xcDot u))
        MeasureTheory.volume 0 s :=
      (hfc.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
    have : Fact (s ∈ Icc (0 : ℝ) τ) := ⟨hs⟩
    have hmeas : StronglyMeasurableAtFilter (fun u ↦
        inner ℝ (T.pl.xiN 0 u) (T.xcDot u)) (𝓝[Icc 0 τ] s)
        MeasureTheory.volume :=
      hfc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas (hfc s hs)
  have hrate : ∀ s ∈ Icc 0 t', HasDerivWithinAt
      (fun u ↦ inner ℝ (Layer.frameE2 (T.pl.ψ u)) (T.node 1 u - T.xc u) + T.basePhaseOff u)
      (inner ℝ (Layer.frameE2 (T.pl.ψ s)) (ReducedSystem.vSt g η T.xc T.pl.ψ s (T.node 1 s) -
        (deriv T.pl.ψ s) • Frame.rotJ (T.node 1 s - T.xc s))) (Icc 0 t') s ∧
      |inner ℝ (Layer.frameE2 (T.pl.ψ s)) (ReducedSystem.vSt g η T.xc T.pl.ψ s (T.node 1 s) -
        (deriv T.pl.ψ s) • Frame.rotJ (T.node 1 s - T.xc s))| ≤ K * (4 / g.r₀) * ρ ^ 2 := by
    intro s hs
    have hsτ : s ∈ Icc 0 τ := hsub hs
    obtain ⟨hxcρ, hnρ⟩ := hF s hs
    have hxcs : ‖T.xc s‖ ≤ g.r₀ / 2 := by linarith
    have hzs : ‖T.node 1 s - T.xc s‖ ≤ g.R₀ / 2 := hnρ.trans hρ
    have hn :=
      hkin.nodes 1 (by omega) s
          ⟨by change T.pl.t (1 - 1) ≤
               s; rw [show (1 : ℕ) - 1 = 0 from rfl, ht0]; exact hs.1, hsτ.2⟩ hs.1
    have hV : T.Vlt 1 s (T.nodeRel 1 s) = ReducedSystem.vSt g η T.xc T.pl.ψ s (T.node 1 s) +
        T.pl.uL 0 s (T.nodeRel 1 s) := by
      have h1 : T.Vlt 1 s (T.nodeRel 1 s) = T.vStS s (T.nodeRel 1 s) +
          T.pl.uL 0 s (T.nodeRel 1 s) := by
        simp [TowerData.Vlt]
      rw [h1, TowerData.vStS, (hst.2 s hsτ).1]
      congr 2
      simp [TowerData.nodeRel]
    have hsubn : Icc 0 t' ⊆ Icc (T.pl.tIn 1) τ := by
      change Icc 0 t' ⊆ Icc (T.pl.t (1 - 1)) τ
      rw [show (1 : ℕ) - 1 = 0 from rfl, ht0]; exact hsub
    have hz : HasDerivWithinAt (T.node 1) (ReducedSystem.vSt g η T.xc T.pl.ψ s (T.node 1 s) +
        T.pl.uL 0 s (T.nodeRel 1 s))
        (Icc 0 t') s := by rw [← hV]; exact hn.mono hsubn
    have hxc := (base_alongRun_ring_s_tr_5_aux_xcDot T 0 τ hkin s hsτ).mono hsub
    have hc : HasDerivWithinAt T.basePhaseOff (inner ℝ (Layer.frameE2 (T.pl.ψ s)) (T.xcDot s))
        (Icc 0 t') s := by
      have h := hc0d s hsτ
      rw [hxiN] at h
      exact h.mono hsub
    have hP := base_alongRun_ring_s_tr_5_aux_phase_rate g η hη T.pl.ψ T.basePhaseOff T.xc
        (T.node 1) (Icc 0 t') s
      (T.xcDot s) (T.pl.uL 0 s (T.nodeRel 1 s)) ((hψ s hsτ).1.mono hsub) hxc hz hc
        (hfront s hs) hxcs hzs
    refine ⟨hP.1, hP.2.trans ?_⟩
    have h4 : 0 ≤ 4 / g.r₀ := by positivity
    calc 4 / g.r₀ * |deriv T.pl.ψ s| * ‖T.node 1 s - T.xc s‖ ^ 2 ≤ 4 / g.r₀ * K * ρ ^ 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (hψ s hsτ).2 h4) _ (by positivity)
              (mul_nonneg h4 hK)
          exact pow_le_pow_left₀ (norm_nonneg _) hnρ 2
      _ = K * (4 / g.r₀) * ρ ^ 2 := by ring
  have h0 : inner ℝ (Layer.frameE2 (T.pl.ψ 0)) (T.node 1 0 - T.xc 0) + T.basePhaseOff 0 = 0 := by
    rw [hn0, hx0, sub_zero, inner_zero_right, zero_add]
    simp [TowerData.basePhaseOff]
  have hlin := base_alongRun_ring_s_tr_5_aux_lin_bound
    (fun u ↦ inner ℝ (Layer.frameE2 (T.pl.ψ u)) (T.node 1 u - T.xc u) + T.basePhaseOff u)
    (fun s ↦ inner ℝ (Layer.frameE2 (T.pl.ψ s)) (ReducedSystem.vSt g η T.xc T.pl.ψ s (T.node 1 s) -
        (deriv T.pl.ψ s) • Frame.rotJ (T.node 1 s - T.xc s))) t' (K * (4 / g.r₀) * ρ ^ 2)
    (fun u hu ↦ (hrate u hu).1) (fun u hu ↦ (hrate u hu).2) h0
  intro s hs
  rw [hxiN]
  exact hlin s hs

/-- Reads at node 1 along the run: the base phase at node 1 is at most `N₀ K (4/r₀)(ρ_c + ρ_n)² u`,
the stretching rate is continuous and the buoyancy is `C¹`. -/
theorem base_alongRun_ring_s_nr_2_aux_node1reads {g : RingGeom} {Pr : Profiles} (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b)
    (t' : ℝ) (ht' : 0 < t') (hkin : T'.NodeKinematics 0 t') (hst : T'.SteerAlongRun η t')
    (K ΩB ρc ρn ρ1 φb : ℝ) (hK0 : 0 ≤ K) (hΩB : 0 ≤ ΩB) (hρc0 : 0 ≤ ρc) (hρn0 : 0 ≤ ρn)
    (hρ1 : ρ1 ≤ b.ell0 / 4) (hρcn : ρc + ρn ≤ g.R₀ / 2)
    (hdψ : ∀ s ∈ Icc 0 t', DifferentiableAt ℝ T'.pl.ψ s)
    (hψK : ∀ s ∈ Icc 0 t', |deriv T'.pl.ψ s| ≤ K)
    (hOm : ∀ s ∈ Icc 0 t', |T'.pl.Om0 s| ≤ ΩB)
    (hxc : ∀ s ∈ Icc 0 t', ‖T'.xc s‖ ≤ ρc) (hnode : ∀ s ∈ Icc 0 t', ‖T'.node 1 s‖ ≤ ρ1)
    (hnR : ∀ s ∈ Icc 0 t', ‖T'.nodeRel 1 s‖ ≤ ρn)
    (hph : ∀ s ∈ Icc 0 t', |T'.pl.base.N0 *
      (inner ℝ (T'.pl.xiN 0 s) (T'.node 1 s - T'.xc s) + T'.basePhaseOff s)| ≤ φb)
    (hGamC1 : ContDiffOn ℝ 1 (fun u ↦ T'.GamFlat 1 u (T'.nodeRel 1 u)) (Icc 0 t')) :
    (∀ u ∈ Icc 0 t',
      |(T'.nbg 1 t').mu u| ≤ 2 *
          (K * ((g.r₀ + ρc) / (g.r₀ / 4)) * ρn + 8 / 7 * ΩB * (φb / T'.pl.base.N0)) / g.r₀ ∧
      |(T'.nbg 1 t').imu u| ≤ 2 *
          (K * ((g.r₀ + ρc) / (g.r₀ / 4)) * ρn + 8 / 7 * ΩB * (φb / T'.pl.base.N0)) / g.r₀ * u ∧
      |(T'.nbg 1 t').kappaC u / b.kapC - 1| ≤
        (T'.pl.base.A0 / T'.pl.base.N0 * φb) / b.Gbar0 * (1 + 5.1 * (ρ1 / g.r₀)) +
          5.1 * (ρ1 / g.r₀) ∧
      |T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 u) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u)| ≤
        T'.pl.base.N0 * (K * (4 / g.r₀) * (ρc + ρn) ^ 2 * u)) ∧
    ContinuousOn (T'.nbg 1 t').mu (Icc 0 t') ∧
    ContDiffOn ℝ 1 (fun u ↦ (T'.nbg 1 t').kappaC u) (Icc 0 t') := by
  have hr := g.r₀_pos
  have hR := g.R₀_pos
  have hRr := g.R₀_le
  have hℓR := b.ell0_le
  have hN0 := T'.pl.base.N0_pos
  have hA0 : 0 < T'.pl.base.A0 := lt_of_lt_of_le one_pos T'.pl.base.A0_ge
  have ht0 : T'.pl.t 0 = 0 := hB'.t_zero
  have htIn : T'.pl.tIn 1 = 0 := ht0
  have hx0 : T'.xc 0 = 0 := hB'.xc_zero
  have hn0 : T'.node 1 0 = 0 := by
    have h := hkin.insert 1 le_rfl le_rfl (by rw [htIn]; exact ht'.le)
    rw [htIn, hx0] at h; exact h
  have hρ1R : ρ1 ≤ g.R₀ / 2 := by linarith [b.ell0_pos]
  have hρ1r : ρ1 ≤ g.r₀ / 8 := by linarith
  have hρcr : ρc ≤ g.r₀ / 2 := by linarith
  have hρnR : ρn ≤ g.R₀ / 2 := by linarith
  have hnrel : ∀ u, T'.nodeRel 1 u = T'.node 1 u - T'.xc u := fun u ↦ rfl
  have hnode' : ∀ u, T'.node 1 u = T'.xc u + T'.nodeRel 1 u := fun u ↦ by rw [hnrel]; abel
  have hX : ∀ u ∈ Icc 0 t', |inner ℝ (T'.pl.xiN 0 u) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u| ≤
      φb / T'.pl.base.N0 := by
    intro u hu
    have h := hph u hu
    rw [abs_mul, abs_of_pos hN0] at h
    rw [le_div_iff₀ hN0]; linarith
  have hL0 : ∀ u ∈ Icc 0 t', inner ℝ (T'.pl.xiN 0 u) (T'.pl.uL 0 u (T'.nodeRel 1 u)) = 0 ∧
      ‖T'.pl.uL 0 u (T'.nodeRel 1 u)‖ ≤ 8 / 7 * ΩB * (φb / T'.pl.base.N0) := by
    intro u hu
    have h := base_alongRun_ring_s_unq_3_aux_layer0_at T' Cg b hB' u hu.1 (T'.node 1 u)
        ((hnode u hu).trans hρ1)
      ((hnode u hu).trans hρ1r)
    rw [← hnrel] at h
    refine ⟨h.1, h.2.trans ?_⟩
    have h1 : |T'.pl.Om0 u| ≤ ΩB := hOm u hu
    have h2 := hX u hu
    rw [← hnrel] at h2
    have h3 : 0 ≤ |inner ℝ (T'.pl.xiN 0 u) (T'.nodeRel 1 u) + T'.basePhaseOff u| := abs_nonneg _
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 h3 (by positivity)
  have hVst : ∀ u ∈ Icc 0 t', ‖T'.vStS u (T'.nodeRel 1 u)‖ ≤
      K * ((g.r₀ + ρc) / (g.r₀ / 4)) * ρn := by
    intro u hu
    have hxcs : ‖T'.xc u‖ ≤ g.r₀ / 2 := (hxc u hu).trans hρcr
    have hws : ‖T'.nodeRel 1 u‖ ≤ g.R₀ / 2 := (hnR u hu).trans hρnR
    obtain ⟨hform, -, -, -⟩ := ReducedSystem.vSt_eq_rotation_near_node g η hη T'.xc T'.pl.ψ u hxcs
    obtain ⟨-, -, hrc, hrad4, hradeq⟩ :=
      ReducedSystem.pd_PsiSt_near_node g η hη T'.xc T'.pl.ψ u hxcs
    have e1 : T'.vStS u (T'.nodeRel 1 u) =
        ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.xc u + T'.nodeRel 1 u) := by
      rw [TowerData.vStS, (hst.2 u hu).1]
    rw [e1, hform _ hws, norm_smul, ReducedSystem.norm_rotJ, Real.norm_eq_abs, abs_mul]
    have hden : g.r₀ / 4 ≤ g.rc T'.xc u + (T'.nodeRel 1 u) 1 := by grind
    have hden0 : 0 < g.rc T'.xc u + (T'.nodeRel 1 u) 1 := lt_of_lt_of_le (by positivity) hden
    have hnum : g.rc T'.xc u ≤ g.r₀ + ρc := by
      have h1 : |(T'.xc u) 1| ≤ ‖T'.xc u‖ := by
        have := PiLp.norm_apply_le (T'.xc u) 1; rwa [Real.norm_eq_abs] at this
      have h2 := (abs_le.mp h1).2
      have : g.rc T'.xc u = g.r₀ + (T'.xc u) 1 := by rfl
      rw [this]; linarith [hxc u hu]
    have hrc0 : 0 ≤ g.rc T'.xc u := le_trans (by positivity) hrc
    have hfac : |g.rc T'.xc u / (g.rc T'.xc u + (T'.nodeRel 1 u) 1)| ≤
        (g.r₀ + ρc) / (g.r₀ / 4) := by
      rw [abs_of_nonneg (div_nonneg hrc0 hden0.le)]
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    exact mul_le_mul (mul_le_mul (hψK u hu) hfac (abs_nonneg _) hK0) (hnR u hu) (norm_nonneg _)
        (by positivity)
  have hW : ∀ u ∈ Icc 0 t', ‖T'.Vlt 1 u (T'.nodeRel 1 u)‖ ≤ K * ((g.r₀ + ρc) / (g.r₀ / 4)) * ρn +
      8 / 7 * ΩB * (φb / T'.pl.base.N0) := by
    intro u hu
    have h1 : T'.Vlt 1 u (T'.nodeRel 1 u) = T'.vStS u (T'.nodeRel 1 u) +
        T'.pl.uL 0 u (T'.nodeRel 1 u) := by
      simp [TowerData.Vlt]
    rw [h1]
    exact (norm_add_le _ _).trans (add_le_add (hVst u hu) (hL0 u hu).2)
  obtain ⟨hmu, hmuc⟩ := base_alongRun_ring_s_tr_5_aux_node1_mu T' t' ρ1 _ hkin ht0 ht' hnode hρ1R hW
  have hκ : b.kapC = 2 * b.Gbar0 / g.r₀ ^ 3 := rfl
  have hGam : ∀ u ∈ Icc 0 t', T'.GamFlat 1 u (T'.nodeRel 1 u) =
      b.Gbar0 + T'.pl.θL 0 u (T'.nodeRel 1 u) := by
    intro u hu
    unfold TowerData.GamFlat TowerData.GamBarS
    rw [Finset.sum_range_one, ← hnode' u, hB'.GamBar_eq]
    change b.Gbar0 * b.η ‖T'.node 1 u‖ + _ = _
    rw [b.η_one _ ((hnode u hu).trans hρ1R), mul_one]
  have hθ : ∀ u ∈ Icc 0 t', |T'.pl.θL 0 u (T'.nodeRel 1 u)| ≤
      T'.pl.base.A0 / T'.pl.base.N0 * φb := by
    intro u hu
    have hl := (hB'.layer0 u hu.1).1 (T'.node 1 u)
    rw [← hnrel] at hl
    rw [hl]
    beta_reduce
    have hf : Pr.f (b.ell0⁻¹ • T'.node 1 u) = 1 := by
      apply Pr.hf.eq_one
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr b.ell0_pos)]
      rw [inv_mul_le_iff₀ b.ell0_pos]; linarith [hnode u hu, b.ell0_pos]
    rw [hf, mul_one, abs_mul]
    have hΘ : |T'.pl.base.Theta0| = T'.pl.base.A0 / T'.pl.base.N0 := by
      unfold Tower.BaseParams.Theta0; rw [abs_neg, abs_of_pos (div_pos hA0 hN0)]
    rw [hΘ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Real.abs_sin_le_abs).trans ?_
    have := hph u hu
    rwa [← hnrel] at this
  obtain ⟨hkap, hkapC1⟩ := base_alongRun_ring_s_tr_5_aux_node1_kappa T' t' ρ1 b.Gbar0
      (T'.pl.base.A0 / T'.pl.base.N0 * φb)
    (fun u ↦ T'.pl.θL 0 u (T'.nodeRel 1 u)) hkin ht0 hnode hρ1R b.Gbar0_pos hκ hGam hθ hGamC1
  have hψ' : ∀ s ∈ Icc 0 t', HasDerivWithinAt T'.pl.ψ (deriv T'.pl.ψ s) (Icc 0 t') s ∧
      |deriv T'.pl.ψ s| ≤ K :=
    fun s hs ↦ ⟨(hdψ s hs).hasDerivAt.hasDerivWithinAt, hψK s hs⟩
  have hfront : ∀ s ∈ Icc 0 t',
      inner ℝ (Layer.frameE2 (T'.pl.ψ s)) (T'.pl.uL 0 s (T'.nodeRel 1 s)) = 0 := by
    intro s hs
    have e : T'.pl.xiN 0 s = Layer.frameE2 (T'.pl.ψ s) := by
      unfold Tower.TowerData.xiN; rw [ite_eq_left rfl]
    rw [← e]; exact (hL0 s hs).1
  have hF : ∀ s ∈ Icc 0 t', ‖T'.xc s‖ ≤ ρc + ρn ∧ ‖T'.nodeRel 1 s‖ ≤ ρc + ρn :=
    fun s hs ↦ ⟨(hxc s hs).trans (by linarith), (hnR s hs).trans (by linarith)⟩
  have hphase := base_alongRun_ring_s_nr_2_aux_node1_phaseK T' η hη t' t' (ρc + ρn) K hK0 hkin hst
      ht0 ⟨ht'.le, le_rfl⟩ hψ' hfront hF
    hρcn hx0 hn0
  refine ⟨fun u hu ↦ ⟨(hmu u hu).2.2.2.1, (hmu u hu).2.2.2.2, (hkap u hu).2, ?_⟩, hmuc, hkapC1⟩
  rw [abs_mul, abs_of_pos hN0]
  exact mul_le_mul_of_nonneg_left (hphase u hu) hN0.le

/-- With node 1 within `ℓ₀/4`, the swirl beneath layer 1 read at node 1 is `C¹` in time. -/
theorem base_alongRun_ring_s_nr_2_aux_GamC1 {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b) (t' : ℝ) (ht' : 0 < t')
    (hkin : T'.NodeKinematics 0 t')
    (hψ : ContDiffOn ℝ 1 T'.pl.ψ (Icc 0 t'))
    (ρ1 : ℝ) (hρ1 : ρ1 ≤ b.ell0 / 4) (hnode : ∀ s ∈ Icc 0 t', ‖T'.node 1 s‖ ≤ ρ1) :
    ContDiffOn ℝ 1 (fun u ↦ T'.GamFlat 1 u (T'.nodeRel 1 u)) (Icc 0 t') := by
  have hℓR := b.ell0_le
  have ht0 : T'.pl.t 0 = 0 := hB'.t_zero
  have htIn : T'.pl.tIn 1 = 0 := ht0
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) t') := uniqueDiffOn_Icc ht'
  have hρ1R : ρ1 ≤ g.R₀ / 2 := by linarith [b.ell0_pos]
  have hnrel : ∀ u, T'.nodeRel 1 u = T'.node 1 u - T'.xc u := fun u ↦ rfl
  have hnode' : ∀ u, T'.node 1 u = T'.xc u + T'.nodeRel 1 u := fun u ↦ by rw [hnrel]; abel
  have hxiN : ∀ u, T'.pl.xiN 0 u = Layer.frameE2 (T'.pl.ψ u) := fun u ↦ by
    simp [Tower.TowerData.xiN]
  have hGam : ∀ u ∈ Icc 0 t', T'.GamFlat 1 u (T'.nodeRel 1 u) =
      b.Gbar0 + T'.pl.θL 0 u (T'.nodeRel 1 u) := by
    intro u hu
    unfold TowerData.GamFlat TowerData.GamBarS
    rw [Finset.sum_range_one, ← hnode' u, hB'.GamBar_eq]
    change b.Gbar0 * b.η ‖T'.node 1 u‖ + _ = _
    rw [b.η_one _ ((hnode u hu).trans hρ1R), mul_one]
  have hθ : ∀ u ∈ Icc 0 t', T'.pl.θL 0 u (T'.nodeRel 1 u) =
      T'.pl.base.Theta0 * Real.sin
        (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 u) (T'.nodeRel 1 u) + T'.basePhaseOff u)) := by
    intro u hu
    have hl := (hB'.layer0 u hu.1).1 (T'.node 1 u)
    rw [← hnrel] at hl
    rw [hl]
    beta_reduce
    have hf : Pr.f (b.ell0⁻¹ • T'.node 1 u) = 1 := by
      apply Pr.hf.eq_one
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr b.ell0_pos)]
      rw [inv_mul_le_iff₀ b.ell0_pos]; linarith [hnode u hu, b.ell0_pos]
    rw [hf, mul_one, hnrel]
  have hfe : ContDiff ℝ 1 (fun φ : ℝ ↦ Layer.frameE2 φ) := by
    unfold Layer.frameE2
    exact (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)
  have hxi : ContDiffOn ℝ 1 (fun u ↦ Layer.frameE2 (T'.pl.ψ u)) (Icc 0 t') := hfe.comp_contDiffOn hψ
  have hn1 : ContDiffOn ℝ 1 (T'.node 1) (Icc 0 t') := by
    have h := hkin.nodes_C1 1 (by omega)
    rw [htIn] at h
    exact h
  have hxcD : ∀ s ∈ Icc 0 t', HasDerivWithinAt T'.xc (T'.xcDot s) (Icc 0 t') s :=
    base_alongRun_ring_s_tr_5_aux_xcDot T' 0 t' hkin
  have hxc : ContDiffOn ℝ 1 T'.xc (Icc 0 t') :=
    (contDiffOn_one_iff_derivWithin hU).2
      ⟨fun s hs ↦ (hxcD s hs).differentiableWithinAt, hkin.centre_cont.congr fun s hs ↦
        (hxcD s hs).derivWithin (hU s hs)⟩
  have hfc : ContinuousOn (fun u ↦ inner ℝ (T'.pl.xiN 0 u) (T'.xcDot u)) (Icc 0 t') := by
    have h2 : ContinuousOn (fun u ↦ inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.xcDot u)) (Icc 0 t') :=
      hxi.continuousOn.inner (𝕜 := ℝ) hkin.centre_cont
    exact h2.congr fun u _ ↦ by simp only [hxiN]
  have hoffD : ∀ s ∈ Icc 0 t',
      HasDerivWithinAt T'.basePhaseOff (inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) (Icc 0 t') s := by
    intro s hs
    have hint : IntervalIntegrable (fun u ↦ inner ℝ (T'.pl.xiN 0 u) (T'.xcDot u))
        MeasureTheory.volume 0 s :=
      (hfc.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
    have : Fact (s ∈ Icc (0 : ℝ) t') := ⟨hs⟩
    have hmeas : StronglyMeasurableAtFilter (fun u ↦ inner ℝ (T'.pl.xiN 0 u) (T'.xcDot u))
        (𝓝[Icc 0 t'] s)
        MeasureTheory.volume :=
      hfc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas (hfc s hs)
  have hoff : ContDiffOn ℝ 1 T'.basePhaseOff (Icc 0 t') :=
    (contDiffOn_one_iff_derivWithin hU).2
      ⟨fun s hs ↦ (hoffD s hs).differentiableWithinAt, hfc.congr fun s hs ↦
        (hoffD s hs).derivWithin (hU s hs)⟩
  have hin : ContDiffOn ℝ 1 (fun u ↦
      inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.node 1 u - T'.xc u)) (Icc 0 t') :=
    hxi.inner (𝕜 := ℝ) (hn1.sub hxc)
  have hF : ContDiffOn ℝ 1 (fun u ↦ b.Gbar0 + T'.pl.base.Theta0 *
      Real.sin (T'.pl.base.N0 *
        (inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u))) (Icc
        0 t') :=
    contDiffOn_const.add (contDiffOn_const.mul
      (Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul (hin.add hoff))))
  refine hF.congr fun u hu ↦ ?_
  rw [hGam u hu, hθ u hu, hxiN u, hnrel]

/-- The clock identity of the base stage: `∫_s^u Ω₀` matches the turn
`⟪e₂(ψ), ξ₁⟫(u) - ⟪e₂(ψ), ξ₁⟫(s)` of the first child direction up to
`(ε_D + 3.3 √(κ_c A₀) ε_L) B_ξ (u - s)`. -/
private theorem base_clock_identity_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (p : Tower.BaseParams) (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (T : TowerData g b.kapC Pr) (c : ControlMember flatScheme)
    (hB : T.BaseOKRing Cg b) (hrun : T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop
      T 0 c (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev)
    (hreg : T.RunRegular 0 (T.pl.t 1)) (hdrive : Tower.BaseDrive T₀.pl T.pl (T.pl.t 1))
    (hψnn : ∀ u ∈ Icc 0 (T.pl.t 1), 0 ≤ T.pl.ψ u ∧ T.pl.ψ u ≤ Real.pi)
    (εD Bξ εL : ℝ) (hεD : 0 ≤ εD) (hBξ1 : 1 ≤ Bξ) (hεL : 0 ≤ εL)
    (hE : ∀ s ∈ Icc 0 (T.pl.t 1),
      ‖(T.nbg 1 (T.pl.t 1)).D s - ((deriv T.pl.ψ s) • Evolution.Jop +
        (T.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T.pl.ψ s)))
          (perp (frameE2 (T.pl.ψ s))))‖ ≤ εD)
    (hξ : ∀ s ∈ Icc 0 (T.pl.t 1), ‖T.pl.xiN 1 s‖ ≤ Bξ)
    (hlev : ∀ s ∈ Icc 0 (T.pl.t 1), |inner ℝ (perp (T.pl.xiN 1 s)) (T.pl.xiN 0 s) - 1| ≤ εL) :
    (∀ u ∈ Icc 0 (T.pl.t 1), 0 ≤ T.pl.Om0 u) ∧
    inner ℝ (frameE2 (T.pl.ψ 0)) (T.pl.xiN 1 0) = 0 ∧
    ∀ s ∈ Icc 0 (T.pl.t 1), ∀ u ∈ Icc 0 (T.pl.t 1), s ≤ u →
      |(∫ τ in s..u, T.pl.Om0 τ) -
          (inner ℝ (frameE2 (T.pl.ψ u)) (T.pl.xiN 1 u) -
            inner ℝ (frameE2 (T.pl.ψ s)) (T.pl.xiN 1 s))| ≤
        (εD + 3.3 * Real.sqrt (b.kapC * T.pl.base.A0) * εL) * Bξ * (u - s) := by
  have ht₀ : T₀.pl.t 0 = 0 := hT₀.t_zero
  have hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1 := by
    have h := hrun.tD_gt; rw [ht₀] at h; exact h
  have ht1 : 0 < T.pl.t 1 := hms.1.trans hms.2
  have hpr : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev
      (T.pl.t 1) :=
    isPartialRun_of_isStageRun_ring Kop hK χ₀ hχ η b T₀ T 0 c (1 / 80) (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev hrun
      (by rw [ht₀]) (by change 0 ≤ T₀.pl.t 0; rw [ht₀]) (fun i hi j hj _ ↦ by grind)
      (T.pl.t 1) ⟨by rw [ht₀]; exact ht1.le, le_rfl⟩
  have hdiff : ∀ s ∈ Icc 0 (T.pl.t 1), DifferentiableAt ℝ T.pl.ψ s := by
    intro s hs
    have hends := hrun.smooth_ends
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0, ← ht₀]; exact hends.1
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1]; exact hends.2.1
    exact ((hrun.smooth).differentiableOn (by simp) s hs).differentiableAt (Icc_mem_nhds h0 h1)
  exact base_growing_Phi_ring_s_root_1_aux_clock g Pr Kop hK χ₀ hχ η Cg b T₀ T c
      (T.pl.t 1) ht1 hB hpr
    hreg hdiff (fun s hs ↦ (hdrive.1 s hs).2.2.2.1) hψnn εD Bξ εL hεD hBξ1 hεL hE hξ hlev

/-- Numerical bound `n ≤ 6.5/ψ₀` on the stretch from the clock identity bounds. -/
private theorem base_child_records_ring_aux_stretchnum (α β ψ0 dct εL n : ℝ) (hψpos : 0 < ψ0)
    (hψsmall : ψ0 ≤ 1 / 100)
    (hdct : dct ≤ 1 / 100) (hεL : εL ≤ 1 / 100) (hn0 : 0 ≤ n) (hn : n ^ 2 = α ^ 2 + β ^ 2)
    (hαup : α ≤ 5.7 / ψ0 + dct) (hαlo : -dct ≤ α) (hβ : |β| ≤ 1 + εL) : n ≤ 6.5 / ψ0 := by
  have h57 : 0 ≤ 5.7 / ψ0 := div_nonneg (by norm_num) hψpos.le
  have hα2 : α ^ 2 ≤ (5.7 / ψ0 + 1 / 100) ^ 2 := by nlinarith
  have hβ2 : β ^ 2 ≤ (1 + 1 / 100) ^ 2 := by
    rw [← sq_abs β]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have h200 : (100 : ℝ) ≤ 1 / ψ0 := by rw [le_div_iff₀ hψpos]; nlinarith
  have hy2 : (100 : ℝ) * 100 ≤ (1 / ψ0) * (1 / ψ0) :=
    mul_le_mul h200 h200 (by norm_num) (by linarith)
  have e1 : 5.7 / ψ0 = 5.7 * (1 / ψ0) := by ring
  have e2 : 6.5 / ψ0 = 6.5 * (1 / ψ0) := by ring
  rw [e1] at hα2
  have hn2 : n ^ 2 ≤ (6.5 / ψ0) ^ 2 := by rw [hn, e2]; nlinarith
  have h65 : 0 ≤ 6.5 / ψ0 := div_nonneg (by norm_num) hψpos.le
  exact (pow_le_pow_iff_left₀ hn0 h65 two_ne_zero).1 hn2

/-- From the cocycle property and the bounds before and after the manoeuvre, the amplitude
propagator satisfies the `H1` bound with constant `e² C`. -/
private theorem base_child_records_ring_aux_H1 (Rh : ℝ → ℝ → (R2 →L[ℝ] R2)) (G : ℝ → ℝ)
    (s' ms t1 C : ℝ)
    (hs'pos : 0 < s') (hs'ms : s' ≤ ms) (hC1 : 1 ≤ C)
    (hRfree_norm : ∀ u ∈ Icc 0 ms, ∀ s ∈ Icc 0 u, u - s ≤ s' → ‖Rh u s‖ ≤ Real.exp 2)
    (hGmonoF : ∀ s ∈ Icc 0 ms, ∀ u ∈ Icc s ms, G s ≤ G u) (hGposF : ∀ u ∈ Icc 0 ms, 0 < G u)
    (h44 : ∀ s ∈ Icc s' t1, ∀ u ∈ Icc s t1, ‖Rh u s‖ * G s ≤ C * G u ∧ 0 < G u)
    (hcoc : ∀ s ∈ Icc 0 t1, ∀ τ ∈ Icc 0 t1, ∀ u ∈ Icc 0 t1, Rh u s = (Rh u τ).comp (Rh τ s)) :
    ∀ s ∈ Icc 0 t1, ∀ u ∈ Icc s t1, ‖Rh u s‖ * G s ≤ Real.exp 2 * C * G u := by
  have he2' : 1 ≤ Real.exp 2 := Real.one_le_exp_iff.2 (by norm_num)
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  intro s hs u hu
  have hu0 : 0 ≤ u := hs.1.trans hu.1
  rcases le_or_gt s' s with h1 | h1
  · obtain ⟨h, hGu⟩ := h44 s ⟨h1, hs.2⟩ u hu
    calc ‖Rh u s‖ * G s ≤ C * G u := h
      _ ≤ Real.exp 2 * C * G u := by cas
  · rcases le_or_gt u s' with h2 | h2
    · have hums : u ≤ ms := h2.trans hs'ms
      have hR := hRfree_norm u ⟨hu0, hums⟩ s ⟨hs.1, hu.1⟩ (by linarith [hs.1])
      have hG := hGmonoF s ⟨hs.1, hu.1.trans hums⟩ u ⟨hu.1, hums⟩
      have hGs : 0 < G s := hGposF s ⟨hs.1, hu.1.trans hums⟩
      have hGu : 0 < G u := hGposF u ⟨hu0, hums⟩
      calc ‖Rh u s‖ * G s ≤ Real.exp 2 * G u := mul_le_mul hR hG hGs.le (by positivity)
        _ ≤ Real.exp 2 * C * G u := by cas
    · have hs'I : s' ∈ Icc 0 t1 := ⟨hs'pos.le, h2.le.trans hu.2⟩
      rw [hcoc s ⟨hs.1, hu.1.trans hu.2⟩ s' hs'I u ⟨hu0, hu.2⟩]
      obtain ⟨h44', _⟩ := h44 s' ⟨le_rfl, hs'I.2⟩ u ⟨h2.le, hu.2⟩
      have hR := hRfree_norm s' ⟨hs'pos.le, hs'ms⟩ s ⟨hs.1, h1.le⟩ (by linarith [hs.1])
      have hG := hGmonoF s ⟨hs.1, h1.le.trans hs'ms⟩ s' ⟨h1.le, hs'ms⟩
      have hGs : 0 ≤ G s := (hGposF s ⟨hs.1, h1.le.trans hs'ms⟩).le
      calc ‖(Rh u s').comp (Rh s' s)‖ * G s ≤ ‖Rh u s'‖ * ‖Rh s' s‖ * G s :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) hGs
        _ ≤ ‖Rh u s'‖ * Real.exp 2 * G s' := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hR hG hGs (by positivity)) (norm_nonneg _)
        _ = Real.exp 2 * (‖Rh u s'‖ * G s') := by ring
        _ ≤ Real.exp 2 * (C * G u) := mul_le_mul_of_nonneg_left h44' (by positivity)
        _ = Real.exp 2 * C * G u := by ring

/-- With the growth condition and positive drive after the manoeuvre start, the growth of layer 1
increases up to landing. -/
theorem base_child_records_ring_aux_mono {g : RingGeom} {Pr : Profiles} (b : RingBaseParams g)
    (T : TowerData g b.kapC Pr)
    (R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1)))
    (hKR : T.IsKinOnRing 1 (T.pl.t 1) R)
    (ψ0 ρ tv th : ℝ) (hab : Layer.HabRing R ψ0 ρ tv (T.pl.t 1) th)
    (σ₀ : ℝ) (hσpos : 0 < σ₀) (hBσ : (T.nbg 1 (T.pl.t 1)).sigma b.kapC = σ₀)
    (htIn : T.pl.tIn 1 = 0)
    (hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1)
    (hwpos : ∀ u ∈ Ico (T.pl.manStart 1) (T.pl.t 1), 0 < T.pl.whatD 1 u) :
    MonotoneOn (T.pl.growth 1) (Icc (T.pl.manStart 1) (T.pl.t 1)) := by
  have ht1 : 0 < T.pl.t 1 := by linarith
  have hBtIn : (T.nbg 1 (T.pl.t 1)).tIn = 0 := htIn
  have hBτ : (T.nbg 1 (T.pl.t 1)).τ = T.pl.t 1 := rfl
  have hμc := hab.mu_cont
  have hRhat : ∀ s ∈ Icc 0 (T.pl.t 1), ∀ u ∈ Icc 0 (T.pl.t 1), R.Rtil u s = T.pl.Rhat 1 u s :=
    fun s hs u hu ↦
    hKR.Rtil_eq s (by rw [htIn]; exact hs) u (by rw [htIn]; exact hu)
  have hwhatD : ∀ u ∈ Icc 0 (T.pl.t 1), R.whatDc u = T.pl.whatD 1 u := by
    intro u hu
    rw [← (Layer.Rtil_design R u).2]
    change R.Rtil u (T.pl.tIn 1) (e 0) 1 = T.pl.Rhat 1 u (T.pl.tIn 1) (e 0) 1
    rw [hRhat (T.pl.tIn 1) (by rw [htIn]; exact ⟨le_rfl, ht1.le⟩) u hu]
  have hprop := Layer.Rtil_prop R hμc
  have htInmem : (T.nbg 1 (T.pl.t 1)).tIn ∈ Icc (T.nbg 1 (T.pl.t 1)).tIn (T.nbg 1 (T.pl.t 1)).τ :=
    ⟨le_rfl, by rw [hBtIn, hBτ]; exact ht1.le⟩
  have hY : ∀ τ ∈ Icc 0 (T.pl.t 1),
      HasDerivWithinAt (fun τ ↦ R.Rtil τ (T.nbg 1 (T.pl.t 1)).tIn (e 0))
      ((((T.nbg 1 (T.pl.t 1)).sigma b.kapC • Layer.ampGen (R.ac τ) (R.bc τ)))
        (R.Rtil τ (T.nbg 1 (T.pl.t 1)).tIn (e 0)))
      (Icc 0 (T.pl.t 1)) τ := by
    intro τ hτ
    have hτ' : τ ∈ Icc (T.nbg 1 (T.pl.t 1)).tIn (T.nbg 1 (T.pl.t 1)).τ := by
      rw [hBtIn, hBτ]; exact hτ
    have h := (hprop.eqn _ htInmem τ hτ').clm_apply (hasDerivWithinAt_const τ _ (e 0 : R2))
    simp only [map_zero, add_zero, ContinuousLinearMap.comp_apply] at h
    rw [hBtIn, hBτ] at h
    rw [hBtIn]; exact h
  have hgr : ∀ y ∈ Icc 0 (T.pl.t 1), T.pl.growth 1 y =
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ) (R.Rtil y (T.nbg 1 (T.pl.t 1)).tIn (e 0)) := by
    intro y hy
    change T.pl.Rhat 1 y (T.pl.tIn 1) (e 0) 0 = R.Rtil y (T.pl.tIn 1) (e 0) 0
    rw [hRhat (T.pl.tIn 1) (by rw [htIn]; exact ⟨le_rfl, ht1.le⟩) y hy]
  have hG : ∀ τ ∈ Icc 0 (T.pl.t 1), HasDerivWithinAt (fun τ ↦ T.pl.growth 1 τ)
      (σ₀ * (R.ac τ * T.pl.whatD 1 τ)) (Icc 0 (T.pl.t 1)) τ := by
    intro τ hτ
    have h :=
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hY τ hτ))
    have h' := h.congr (fun y hy ↦ hgr y hy) (hgr τ hτ)
    refine h'.congr_deriv ?_
    change (((T.nbg 1 (T.pl.t 1)).sigma b.kapC • Layer.ampGen (R.ac τ) (R.bc τ))
        (R.Rtil τ (T.nbg 1 (T.pl.t 1)).tIn (e 0))) 0 = _
    rw [FunLike.coe_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
        (Layer.ampGen_opNorm_apply_aux _ _ _).1,
      (Layer.Rtil_design R τ).2, hwhatD τ hτ, hBσ]
  have hsub : Icc (T.pl.manStart 1) (T.pl.t 1) ⊆ Icc 0 (T.pl.t 1) := Icc_subset_Icc hms.1.le le_rfl
  have hcont : ContinuousOn (T.pl.growth 1) (Icc (T.pl.manStart 1) (T.pl.t 1)) := fun τ hτ ↦
    ((hG τ (hsub hτ)).continuousWithinAt).mono hsub
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont
    (f' := fun τ ↦ σ₀ * (R.ac τ * T.pl.whatD 1 τ)) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    have hint : Ioo (T.pl.manStart 1) (T.pl.t 1) ⊆ Icc 0 (T.pl.t 1) :=
      fun y hy ↦ hsub ⟨hy.1.le, hy.2.le⟩
    rw [interior_Icc]
    exact (hG x (hsub ⟨hx.1.le, hx.2.le⟩)).mono hint
  · intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Icc (T.nbg 1 (T.pl.t 1)).tIn (T.nbg 1 (T.pl.t 1)).τ := by
      rw [hBtIn, hBτ]; exact ⟨hms.1.le.trans hx.1.le, hx.2.le⟩
    exact mul_nonneg hσpos.le (mul_nonneg (hab.a_pos x hx').le (hwpos x ⟨hx.1.le, hx.2⟩).le)

/-- From the clock identity: the kinematic propagator of layer 1 is at most `10/ψ₀`, its wave vector
at most `6.5/ψ₀`, and its strain at most `2.2 + 5.7/ψ₀`. -/
private theorem base_child_records_ring_aux_clockflow (g : RingGeom) (Pr : Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (T₀ T : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K Cg b p Λ₁)
    (c : ControlMember flatScheme)
    (hrun : T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev)
    (hB : T.BaseOKRing Cg b) (hreg : T.RunRegular 0 (T.pl.t 1))
    (hag : Evolution.RunsAgreeUpTo T₀ T 0 (T₀.pl.manStart 1))
    (hdrive : Tower.BaseDrive T₀.pl T.pl (T.pl.t 1))
    (hexc : ∀ u ∈ Icc (T.pl.manStart 1) (T.pl.t 1), 0 ≤ T.pl.ψ u ∧ T.pl.ψ u ≤ 1.35 * T.pl.psi0 1)
    (hW3 : T.pl.psi0 1 * ‖T.pl.xiN 1 (T.pl.t 1)‖ ∈ Icc (3.2 : ℝ) 5.7)
    (εD : ℝ) (hεD : 0 ≤ εD)
    (hE : ∀ s ∈ Icc 0 (T.pl.t 1),
      ‖(T.nbg 1 (T.pl.t 1)).D s - ((deriv T.pl.ψ s) • Evolution.Jop +
        (T.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T.pl.ψ s)))
          (perp (frameE2 (T.pl.ψ s))))‖ ≤ εD)
    (hsmallD : εD * T.pl.t 1 * (1 + Real.sqrt (b.kapC * T.pl.base.A0) * T.pl.t 1) ≤
      T.pl.psi0 1 ^ 2 * 1e-6) :
    (∀ s ∈ Icc 0 (T.pl.t 1), ∀ u ∈ Icc 0 (T.pl.t 1), ‖T.pl.Phi 1 u s‖ ≤ 10 / T.pl.psi0 1) ∧
    (∀ u ∈ Icc 0 (T.pl.t 1), ‖T.pl.xiN 1 u‖ ≤ 6.5 / T.pl.psi0 1) ∧
    T.pl.strain 1 (T.pl.tIn 1) (T.pl.t 1) ≤ 2.2 + 5.7 / T.pl.psi0 1 := by
  have ht₀0 : T₀.pl.t 0 = 0 := hT₀.t_zero
  have ht0 : T.pl.t 0 = 0 := hB.t_zero
  have htIn : T.pl.tIn 1 = 0 := by change T.pl.t 0 = 0; exact ht0
  have htIn₀ : T₀.pl.tIn 1 = 0 := by change T₀.pl.t 0 = 0; exact ht₀0
  have hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1 := by
    have h := hrun.tD_gt; rw [ht₀0] at h; exact h
  have ht1 : 0 < T.pl.t 1 := hms.1.trans hms.2
  have hagpl := hag.1
  have hmsEq : T₀.pl.manStart 1 = T.pl.manStart 1 := hagpl.2.2.2 (Or.inl le_rfl)
  have hκA : b.kapC * T.pl.base.A0 = 1e5 := hB.normalisation
  have hψ' : T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hB.steer1, hB.units1, hκA]
  have hψpos : 0 < T.pl.psi0 1 := by rw [hψ']; positivity
  have hψsmall : T.pl.psi0 1 ≤ 1 / 100 := by rw [hψ']; exact base_drive_aux_psi0_small
  set σ₀ := Real.sqrt (b.kapC * T.pl.base.A0)
  set s' := 2 / σ₀
  have hψd : ∀ u ∈ Icc 0 (T.pl.t 1), DifferentiableAt ℝ T.pl.ψ u :=
    fun u hu ↦ (hdrive.1 u hu).2.2.1.1
  have hhi : ∀ u ∈ Icc 0 (T.pl.t 1), ‖T.pl.xiN 1 u‖ ≤ 8 / T.pl.psi0 1 :=
    fun u hu ↦ (hdrive.1 u hu).2.2.2.2.2
  have hψfree : ∀ u ∈ Icc 0 (T.pl.manStart 1), T.pl.ψ u = 0 := fun u hu ↦
    hB.free_window u ⟨hu.1, by rw [← hB.manStart1]; exact hu.2⟩
  have hψnn : ∀ u ∈ Icc 0 (T.pl.t 1), 0 ≤ T.pl.ψ u ∧ T.pl.ψ u ≤ Real.pi := by
    intro u hu
    rcases le_or_gt u (T.pl.manStart 1) with h | h
    · rw [hψfree u ⟨hu.1, h⟩]; exact ⟨le_rfl, Real.pi_pos.le⟩
    · obtain ⟨h1, h2⟩ := hexc u ⟨h.le, hu.2⟩
      exact ⟨h1, by nlinarith [Real.pi_gt_three]⟩
  obtain ⟨R, hKR, -⟩ := hrun.kin_realised 1 le_rfl le_rfl
  have hBtIn : (T.nbg 1 (T.pl.t 1)).tIn = 0 := htIn
  have hBτ : (T.nbg 1 (T.pl.t 1)).τ = T.pl.t 1 := rfl
  have hpr : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev (T.pl.t 1) :=
    isPartialRun_of_isStageRun_ring K hK χ₀ hχ η b T₀ T 0 c (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev
      hrun (by rw [ht₀0])
      htIn₀.symm.le
      (fun i hi j hj _ ↦ by grind)
      (T.pl.t 1) ⟨by rw [ht₀0]; exact ht1.le, le_rfl⟩
  have hxiN1_0 : T.pl.xiN 1 0 = T₀.pl.xiN 1 0 := by
    have hX := (hagpl.2.2.1 1 le_rfl le_rfl 0 ⟨by rw [htIn₀], by rw [hmsEq]; exact hms.1.le⟩).1
    unfold Tower.TowerData.xiN
    rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero]
    have hX' : T.pl.X 1 0 = T₀.pl.X 1 0 := (funext hX).symm
    rw [hX']
  have hxiN0_0 : T.pl.xiN 0 0 = T₀.pl.xiN 0 0 := by
    unfold Tower.TowerData.xiN
    rw [ite_eq_left rfl, ite_eq_left rfl, hagpl.1 0 (by rw [hmsEq]; exact hms.1.le)]
  have hlev0 : inner ℝ (perp (T.pl.xiN 1 (T₀.pl.t 0))) (T.pl.xiN 0 (T₀.pl.t 0)) = 1 := by
    rw [ht₀0, hxiN1_0, hxiN0_0]; exact (hT₀.frozen 0 ⟨le_rfl, hT₀.manStart_pos.le⟩).1
  obtain ⟨Bξ, hBξ⟩ : ∃ x : ℝ, x = 8 / T.pl.psi0 1 := ⟨_, rfl⟩
  have hBξ0 : 0 ≤ Bξ := by rw [hBξ]; exact div_nonneg (by norm_num) hψpos.le
  have hBξ1 : 1 ≤ Bξ := by rw [hBξ, le_div_iff₀ hψpos]; linarith [hψsmall]
  have hhiB : ∀ s ∈ Icc 0 (T.pl.t 1), ‖T.pl.xiN 1 s‖ ≤ Bξ := fun s hs ↦ by rw [hBξ]; exact hhi s hs
  have hlev := base_drive_level_ring Cg b K hK χ₀ hχ η T₀ T c (1 / 80) (T.pl.t 1) hpr hB hreg
      hlev0 εD Bξ hBξ0
    (fun s hs ↦ hE s (by rw [ht₀0] at hs; exact hs)) (fun s hs ↦
      hhiB s (by rw [ht₀0] at hs; exact hs))
  obtain ⟨εL, hεL⟩ : ∃ x : ℝ, x = εD * Bξ * T.pl.t 1 := ⟨_, rfl⟩
  have hεL0 : 0 ≤ εL := by rw [hεL]; exact mul_nonneg (mul_nonneg hεD hBξ0) ht1.le
  have hlev' : ∀ s ∈ Icc 0 (T.pl.t 1), |inner ℝ (perp (T.pl.xiN 1 s)) (T.pl.xiN 0 s) - 1| ≤ εL := by
    intro s hs
    have h := hlev s (by rw [ht₀0]; exact hs)
    rw [ht₀0, sub_zero] at h
    exact h.trans (by rw [hεL]; exact mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hεD hBξ0))
  obtain ⟨hΩ0, hα0, hint⟩ :=
    base_clock_identity_ring g Pr K hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ T c hB hrun hreg hdrive hψnn
    εD Bξ εL hεD hBξ1 hεL0 hE hhiB hlev'
  obtain ⟨δc, hδc⟩ : ∃ x : ℝ, x = (εD + 3.3 * Real.sqrt (b.kapC * T.pl.base.A0) * εL) * Bξ :=
    ⟨_, rfl⟩
  have hδc0 : 0 ≤ δc := by
    rw [hδc]
    exact mul_nonneg (add_nonneg hεD
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hεL0)) hBξ0
  have hδsmall : δc * T.pl.t 1 ≤ 1 / 100 ∧ εL ≤ 1 / 100 ∧
      εD * T.pl.t 1 ≤ T.pl.psi0 1 ^ 2 * 1e-6 := by
    have h := base_growing_Phi_ring_s_root_1_aux_small εD (T.pl.t 1)
        (Real.sqrt (b.kapC * T.pl.base.A0)) (T.pl.psi0 1) hεD ht1.le
      (Real.sqrt_nonneg _) hψpos hψsmall hsmallD
    rw [hδc, hεL, hBξ]; exact h
  have hαle : ∀ u ∈ Icc 0 (T.pl.t 1), inner ℝ (frameE2 (T.pl.ψ u)) (T.pl.xiN 1 u) ≤ Bξ := by
    intro u hu
    have h := abs_real_inner_le_norm (frameE2 (T.pl.ψ u)) (T.pl.xiN 1 u)
    rw [BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2, one_mul] at h
    exact ((le_abs_self _).trans h).trans (hhiB u hu)
  have hαge : ∀ u ∈ Icc 0 (T.pl.t 1), -(δc * T.pl.t 1) ≤
      inner ℝ (frameE2 (T.pl.ψ u)) (T.pl.xiN 1 u) := by
    intro u hu
    have h := hint 0 ⟨le_rfl, ht1.le⟩ u hu hu.1
    have hnn : 0 ≤ ∫ τ in (0 : ℝ)..u, T.pl.Om0 τ :=
      intervalIntegral.integral_nonneg hu.1 fun x hx ↦ hΩ0 x ⟨hx.1, hx.2.trans hu.2⟩
    rw [hα0, sub_zero, abs_le] at h
    have : δc * (u - 0) ≤ δc * T.pl.t 1 := by
      rw [sub_zero]; exact mul_le_mul_of_nonneg_left hu.2 hδc0
    rw [hδc] at this ⊢; linarith [h.2]
  have hclock : ∀ s ∈ Icc 0 (T.pl.t 1), ∀ u ∈ Icc 0 (T.pl.t 1), |∫ τ in s..u, T.pl.Om0 τ| ≤
      Bξ + 2 * (δc * T.pl.t 1) := by
    have key : ∀ s ∈ Icc 0 (T.pl.t 1), ∀ u ∈ Icc 0 (T.pl.t 1), s ≤ u → |∫ τ in s..u, T.pl.Om0 τ| ≤
        Bξ + 2 * (δc * T.pl.t 1) := by
      intro s hs u hu hsu
      have h := hint s hs u hu hsu
      have hnn : 0 ≤ ∫ τ in s..u, T.pl.Om0 τ :=
        intervalIntegral.integral_nonneg hsu fun x hx ↦ hΩ0 x ⟨hs.1.trans hx.1, hx.2.trans hu.2⟩
      rw [abs_of_nonneg hnn]
      rw [abs_le, ← hδc] at h
      have hus : δc * (u - s) ≤ δc * T.pl.t 1 :=
        mul_le_mul_of_nonneg_left (by linarith [hs.1, hu.2]) hδc0
      have h1 := hαle u hu; have h2 := hαge s hs
      linarith [h.2]
    intro s hs u hu
    rcases le_total s u with hsu | hus
    · exact key s hs u hu hsu
    · rw [intervalIntegral.integral_symm, abs_neg]; exact key u hu s hs hus
  have hΩc : ContinuousOn T.pl.Om0 (Icc 0 (T.pl.t 1)) := by
    have hψc : ContinuousOn T.pl.ψ (Icc 0 (T.pl.t 1)) := hrun.smooth.continuousOn
    have hfun : T.pl.Om0 = fun t' ↦ b.kapC * T.pl.base.A0 * ∫ τ in (0 : ℝ)..t',
        Real.sin (T.pl.ψ τ) := rfl
    rw [hfun]
    have hint : IntegrableOn (fun τ ↦ Real.sin (T.pl.ψ τ)) (uIcc 0 (T.pl.t 1)) volume := by
      rw [uIcc_of_le ht1.le]
      exact (Real.continuous_sin.comp_continuousOn hψc).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
    rw [uIcc_of_le ht1.le] at hprim
    exact continuousOn_const.mul hprim
  have hflow : ∀ s ∈ Icc 0 (T.pl.t 1), ∀ u ∈ Icc 0 (T.pl.t 1), ‖T.pl.Phi 1 u s‖ ≤
      10 / T.pl.psi0 1 := by
    intro s hs u hu
    have hsB : s ∈ Icc (T.nbg 1 (T.pl.t 1)).tIn (T.nbg 1 (T.pl.t 1)).τ := by
      rw [hBtIn, hBτ]; exact hs
    set Er : ℝ → (R2 →L[ℝ] R2) :=
      fun τ ↦ (T.nbg 1 (T.pl.t 1)).D τ - ((deriv T.pl.ψ τ) • Evolution.Jop +
        (T.pl.Om0 τ) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T.pl.ψ τ)))
          (perp (frameE2 (T.pl.ψ τ)))) with hEr
    have hFm0 : 0 ≤ Bξ + 2 * (δc * T.pl.t 1) :=
      add_nonneg hBξ0 (mul_nonneg zero_le_two (mul_nonneg hδc0 ht1.le))
    have hb := base_growing_Phi_ring_s_root_1_aux_flowpert (Φ := fun τ ↦ R.Phi τ s)
        (Er := Er) Evolution.Jop
      Evolution.Cof_deriv_along_aux_Jop_apply s hs hψd hΩc (R.flow.init s hsB) εD
        (Bξ + 2 * (δc * T.pl.t 1)) hεD hFm0
      (fun τ hτ ↦ hE τ hτ) (fun τ hτ ↦ hclock s hs τ hτ) (fun τ hτ ↦ by
        have h := R.flow.eqn s hsB τ (by rw [hBtIn, hBτ]; exact hτ)
        rw [hBtIn, hBτ] at h
        refine h.congr_deriv ?_
        congr 1
        simp only [hEr]; abel) u hu
    have hPhiu : R.Phi u s = T.pl.Phi 1 u s :=
      hKR.Phi_eq s (by rw [htIn]; exact hs) u (by rw [htIn]; exact hu)
    have hb' : ‖T.pl.Phi 1 u s‖ ≤ (2 + |∫ τ in s..u, T.pl.Om0 τ|) *
        Real.exp (2 * εD * (1 + (Bξ + 2 * (δc * T.pl.t 1))) ^ 2 * (T.pl.t 1 - 0)) := by
      simpa only [hPhiu] using hb
    refine hb'.trans ?_
    have hF := hclock s hs u hu
    have hF0 : 0 ≤ |∫ τ in s..u, T.pl.Om0 τ| := abs_nonneg _
    have h := base_growing_Phi_ring_s_root_1_aux_flownum εD (T.pl.t 1) (T.pl.psi0 1) (δc * T.pl.t 1)
        |∫ τ in s..u, T.pl.Om0 τ|
      hεD ht1.le hψpos hψsmall hδsmall.1 hδsmall.2.2 hF0 (by rw [hBξ] at hF; exact hF)
    rw [hBξ]; exact h
  have hstretch : ∀ u ∈ Icc 0 (T.pl.t 1), ‖T.pl.xiN 1 u‖ ≤ 6.5 / T.pl.psi0 1 := by
    intro u hu
    have hsq := Tower.flow_shear_aux_norm_sq (T.pl.xiN 1 u) (T.pl.ψ u)
    have hxi0 : T.pl.xiN 0 u = frameE2 (T.pl.ψ u) := by
      unfold Tower.TowerData.xiN; rw [ite_eq_left rfl]
    have hlevβ : inner ℝ (perp (T.pl.xiN 1 u)) (T.pl.xiN 0 u) =
        -inner ℝ (perp (frameE2 (T.pl.ψ u))) (T.pl.xiN 1 u) := by
      rw [hxi0, inner_perp_left, real_inner_comm]
    have hβb : |inner ℝ (perp (frameE2 (T.pl.ψ u))) (T.pl.xiN 1 u)| ≤ 1 + εL := by
      have h := hlev' u hu
      rw [hlevβ] at h
      rw [← abs_neg]
      have := abs_sub_abs_le_abs_sub (-inner ℝ (perp (frameE2 (T.pl.ψ u))) (T.pl.xiN 1 u)) 1
      rw [abs_one] at this; linarith
    have hαt1 : |inner ℝ (frameE2 (T.pl.ψ (T.pl.t 1))) (T.pl.xiN 1 (T.pl.t 1))| ≤
        5.7 / T.pl.psi0 1 := by
      have h := abs_real_inner_le_norm (frameE2 (T.pl.ψ (T.pl.t 1))) (T.pl.xiN 1 (T.pl.t 1))
      rw [BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2, one_mul] at h
      refine h.trans ?_
      rw [le_div_iff₀ hψpos, mul_comm]; exact hW3.2
    have hαup : inner ℝ (frameE2 (T.pl.ψ u)) (T.pl.xiN 1 u) ≤ 5.7 / T.pl.psi0 1 +
        δc * T.pl.t 1 := by
      have h := hint u hu (T.pl.t 1) ⟨ht1.le, le_rfl⟩ hu.2
      have hnn : 0 ≤ ∫ τ in u..T.pl.t 1, T.pl.Om0 τ :=
        intervalIntegral.integral_nonneg hu.2 fun x hx ↦ hΩ0 x ⟨hu.1.trans hx.1, hx.2⟩
      rw [abs_le] at h
      have hus : δc * (T.pl.t 1 - u) ≤ δc * T.pl.t 1 :=
        mul_le_mul_of_nonneg_left (by linarith [hu.1]) hδc0
      rw [hδc] at hus
      have := (le_abs_self _).trans hαt1
      rw [hδc]; linarith [h.1]
    have hαlo : -(δc * T.pl.t 1) ≤ inner ℝ (frameE2 (T.pl.ψ u)) (T.pl.xiN 1 u) := hαge u hu
    exact base_child_records_ring_aux_stretchnum _ _ (T.pl.psi0 1) (δc * T.pl.t 1) εL ‖T.pl.xiN 1
        u‖ hψpos hψsmall
      hδsmall.1 hδsmall.2.1 (norm_nonneg _) hsq hαup hαlo hβb
  have hstrainB : T.pl.strain 1 (T.pl.tIn 1) (T.pl.t 1) ≤ 2.2 + 5.7 / T.pl.psi0 1 := by
    unfold Tower.TowerData.strain
    rw [htIn]
    have heq : ∫ τ in (0 : ℝ)..T.pl.t 1, ∑ i ∈ Finset.range 1, |T.pl.Omega i τ| =
        ∫ τ in (0 : ℝ)..T.pl.t 1, T.pl.Om0 τ := by
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [uIcc_of_le ht1.le] at hτ
      simp only [Finset.range_one, Finset.sum_singleton]
      show |T.pl.Omega 0 τ| = T.pl.Om0 τ
      unfold Tower.TowerData.Omega; rw [ite_eq_left rfl]; exact abs_of_nonneg (hΩ0 τ hτ)
    rw [heq]
    have h := hint 0 ⟨le_rfl, ht1.le⟩ (T.pl.t 1) ⟨ht1.le, le_rfl⟩ ht1.le
    rw [hα0, sub_zero, abs_le, ← hδc] at h
    have hαt1 : inner ℝ (frameE2 (T.pl.ψ (T.pl.t 1))) (T.pl.xiN 1 (T.pl.t 1)) ≤
        5.7 / T.pl.psi0 1 := by
      have h1 := abs_real_inner_le_norm (frameE2 (T.pl.ψ (T.pl.t 1))) (T.pl.xiN 1 (T.pl.t 1))
      rw [BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2, one_mul] at h1
      refine ((le_abs_self _).trans h1).trans ?_
      rw [le_div_iff₀ hψpos, mul_comm]; exact hW3.2
    have h57 : 0 ≤ 5.7 / T.pl.psi0 1 := div_nonneg (by norm_num) hψpos.le
    rw [sub_zero] at h
    linarith [h.2, hδsmall.1]
  exact ⟨hflow, hstretch, hstrainB⟩

/-- Growth records of the landed first layer: an `H1` constant at most `2·10⁷`, increasing positive
growth up to landing, and the burn-in bound `‖R̂‖ ≤ e³` early on. -/
private theorem base_child_records_ring_aux_growth (g : RingGeom) (Pr : Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (T₀ T : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K Cg b p Λ₁)
    (c : ControlMember flatScheme)
    (hrun : T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev)
    (hB : T.BaseOKRing Cg b) (hbase : T.pl.base = T₀.pl.base)
    (hag : Evolution.RunsAgreeUpTo T₀ T 0 (T₀.pl.manStart 1))
    (hwpos : ∀ u ∈ Ico (T.pl.manStart 1) (T.pl.t 1), 0 < T.pl.whatD 1 u)
    (tv : ℝ)
    (hhab : ∀ R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1)),
      T.IsKinOnRing 1 (T.pl.t 1) R →
      Layer.HabRing R (T.pl.psi0 1) ((1e4 / T.pl.psi0 1) ^ 2) tv (T.pl.t 1) (T.pl.t 1) ∧
      Layer.HabSelDip R tv (T.pl.t 1) 0) :
    (∃ CR' : ℝ, 0 < CR' ∧ CR' ≤ 2e7 ∧ T.pl.H1m 1 CR' (T.pl.t 1)) ∧
    MonotoneOn (T.pl.growth 1) (Icc (T.pl.manStart 1) (T.pl.t 1)) ∧
    (∀ u ∈ Icc 0 (T.pl.t 1), 0 < T.pl.growth 1 u ∧ T.pl.growth 1 u ≤ T.pl.growth 1 (T.pl.t 1)) ∧
    (∀ t' ∈ Icc (T.pl.tIn 1) (T.pl.tIn 1 + (T.pl.base.N0)⁻¹),
      ‖T.pl.Rhat 1 t' (T.pl.tIn 1)‖ ≤ Real.exp 3) := by
  have ht₀0 : T₀.pl.t 0 = 0 := hT₀.t_zero
  have ht0 : T.pl.t 0 = 0 := hB.t_zero
  have htIn : T.pl.tIn 1 = 0 := by change T.pl.t 0 = 0; exact ht0
  have htIn₀ : T₀.pl.tIn 1 = 0 := by change T₀.pl.t 0 = 0; exact ht₀0
  have hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1 := by
    have h := hrun.tD_gt; rw [ht₀0] at h; exact h
  have ht1 : 0 < T.pl.t 1 := hms.1.trans hms.2
  have hagpl := hag.1
  have hmsEq : T₀.pl.manStart 1 = T.pl.manStart 1 := hagpl.2.2.2 (Or.inl le_rfl)
  have hbase' : T.pl.base = p := by rw [hbase, hT₀.base]
  have hκA : b.kapC * T.pl.base.A0 = 1e5 := hB.normalisation
  have hN0pos : 0 < T.pl.base.N0 := T.pl.base.N0_pos
  have hψ' : T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hB.steer1, hB.units1, hκA]
  have hψpos : 0 < T.pl.psi0 1 := by rw [hψ']; positivity
  have hψge : (0.0057 : ℝ) ≤ T.pl.psi0 1 := by rw [hψ']; exact Tower.base_child_records_aux_psi0_ge
  have hψsmall : T.pl.psi0 1 ≤ 1 / 100 := by rw [hψ']; exact base_drive_aux_psi0_small
  set σ₀ := Real.sqrt (b.kapC * T.pl.base.A0) with hσ₀
  have hσ : σ₀ = Real.sqrt 1e5 := by rw [hσ₀, hκA]
  have hσpos : 0 < σ₀ := by rw [hσ]; positivity
  have hmsval : T.pl.manStart 1 = T.pl.base.firstFreeLength / σ₀ := hB.manStart1
  have hL2 : 2 ≤ T.pl.base.firstFreeLength := by rw [hbase']; exact hT₀.two_le
  set s' := 2 / σ₀ with hs'
  have hs'pos : 0 < s' := by positivity
  have hs'ms : s' ≤ T.pl.manStart 1 := by
    rw [hmsval, hs']; exact div_le_div_of_nonneg_right hL2 hσpos.le
  have hRfree : ∀ u ∈ Icc 0 (T.pl.manStart 1), ∀ s ∈ Icc 0 (T.pl.manStart 1),
      T.pl.Rhat 1 u s = Tower.hypRot (σ₀ * (u - s)) := by
    intro u hu s hs
    have h :=
      ((hagpl.2.2.1 1 le_rfl le_rfl u ⟨by rw [htIn₀]; exact hu.1, by rw [hmsEq]; exact hu.2⟩).2 s
      ⟨by rw [htIn₀]; exact hs.1, by rw [hmsEq]; exact hs.2⟩).2
    rw [← h, hT₀.rhat_free u ⟨hu.1, by rw [hmsEq]; exact hu.2⟩ s ⟨hs.1,
        by rw [hmsEq]; exact hs.2⟩, hσ₀, hbase']
  have hGfree : ∀ u ∈ Icc 0 (T.pl.manStart 1), T.pl.growth 1 u = Real.cosh (σ₀ * u) := fun u hu ↦
    (hB.free_growth u hu).1
  have hRfree_norm : ∀ u ∈ Icc 0 (T.pl.manStart 1), ∀ s ∈ Icc 0 u, u - s ≤ s' → ‖T.pl.Rhat 1 u s‖ ≤
      Real.exp 2 := by
    intro u hu s hs hus
    rw [hRfree u hu s ⟨hs.1, hs.2.trans hu.2⟩]
    refine (Tower.base_child_records_aux_hypRot_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [abs_of_nonneg (mul_nonneg hσpos.le (by linarith [hs.2]))]
    calc σ₀ * (u - s) ≤ σ₀ * s' := mul_le_mul_of_nonneg_left hus hσpos.le
      _ = 2 := by rw [hs']; field_simp
  have hGmonoF : ∀ s ∈ Icc 0 (T.pl.manStart 1), ∀ u ∈ Icc s (T.pl.manStart 1), T.pl.growth 1 s ≤
      T.pl.growth 1 u := by
    intro s hs u hu
    rw [hGfree s hs, hGfree u ⟨hs.1.trans hu.1, hu.2⟩, Real.cosh_le_cosh,
        abs_of_nonneg (mul_nonneg hσpos.le hs.1),
      abs_of_nonneg (mul_nonneg hσpos.le (hs.1.trans hu.1))]
    exact mul_le_mul_of_nonneg_left hu.1 hσpos.le
  obtain ⟨R, hKR, -⟩ := hrun.kin_realised 1 le_rfl le_rfl
  obtain ⟨hab, hsel⟩ := hhab R hKR
  have hBtIn : (T.nbg 1 (T.pl.t 1)).tIn = 0 := htIn
  have hBτ : (T.nbg 1 (T.pl.t 1)).τ = T.pl.t 1 := rfl
  have hnode1 : T.node 1 0 = 0 := by
    have h := (hag.2.2 0 (by rw [hmsEq]; exact hms.1.le)).2.2.2 1 (by norm_num) (le_of_eq htIn₀)
    rw [← h]; exact hT₀.nodes_zero.2
  have hAflat : (T.nbg 1 (T.pl.t 1)).Aflat = T.pl.base.A0 :=
    base_reduced_ring_s_lit3_4_aux_habAflat Cg b p T hB hbase' hnode1 _ ht1.le htIn
  have hBσ : (T.nbg 1 (T.pl.t 1)).sigma b.kapC = σ₀ := by
    unfold Layer.Background.sigma; rw [hAflat]
  have hRhat : ∀ s ∈ Icc 0 (T.pl.t 1), ∀ u ∈ Icc 0 (T.pl.t 1), R.Rtil u s = T.pl.Rhat 1 u s :=
    fun s hs u hu ↦
    hKR.Rtil_eq s (by rw [htIn]; exact hs) u (by rw [htIn]; exact hu)
  have hgrowth : ∀ u ∈ Icc 0 (T.pl.t 1), R.growth u = T.pl.growth 1 u := by
    intro u hu
    rw [← (Layer.Rtil_design R u).1]
    change R.Rtil u (T.pl.tIn 1) (e 0) 0 = T.pl.Rhat 1 u (T.pl.tIn 1) (e 0) 0
    rw [hRhat (T.pl.tIn 1) (by rw [htIn]; exact ⟨le_rfl, ht1.le⟩) u hu]
  have h44 : ∀ s ∈ Icc s' (T.pl.t 1), ∀ u ∈ Icc s (T.pl.t 1),
      ‖T.pl.Rhat 1 u s‖ * T.pl.growth 1 s ≤ 30 / T.pl.psi0 1 ^ 2 * T.pl.growth 1 u ∧
      0 < T.pl.growth 1 u := by
    intro s hs u hu
    have hs0 : 0 ≤ s := hs'pos.le.trans hs.1
    have h := Layer.propagator_growth_le R (T.pl.psi0 1) _ tv (T.pl.t 1) (T.pl.t 1) 0 hab hsel s u
      (by rw [hBtIn, hBσ, zero_add]; exact hs.1) hu.1 (by rw [hBτ]; exact hu.2)
    rw [hRhat s ⟨hs0, hs.2⟩ u ⟨hs0.trans hu.1, hu.2⟩, hgrowth s ⟨hs0, hs.2⟩,
        hgrowth u ⟨hs0.trans hu.1, hu.2⟩,
      sub_zero, inv_one, mul_one] at h
    exact ⟨h.1, h.2.2⟩
  obtain ⟨-, -, hcc⟩ := hrun.kin_cont 1 le_rfl le_rfl
  have hcoc : ∀ s ∈ Icc 0 (T.pl.t 1), ∀ τ ∈ Icc 0 (T.pl.t 1), ∀ u ∈ Icc 0 (T.pl.t 1),
      T.pl.Rhat 1 u s = (T.pl.Rhat 1 u τ).comp (T.pl.Rhat 1 τ s) := by
    intro s hs τ hτ u hu
    have hI : ∀ x ∈ Icc 0 (T.pl.t 1), x ∈ Icc (T.pl.tIn 1) (T.pl.t (0 + 1)) := fun x hx ↦ by
      rw [htIn]; exact hx
    have e1 := (hcc s (hI s hs) u (hI u hu)).2.2.2
    have e2 := (hcc τ (hI τ hτ) u (hI u hu)).2.2.2
    have e3 := (hcc s (hI s hs) τ (hI τ hτ)).2.2.2
    have hunit := (hcc τ (hI τ hτ) τ (hI τ hτ)).2.2.1
    rw [e1, e2, e3]
    simp only [← ContinuousLinearMap.mul_def]
    rw [mul_assoc, ← mul_assoc (Ring.inverse _) (T.pl.Rhat 1 τ (T.pl.tIn 1)),
        Ring.inverse_mul_cancel _ hunit, one_mul]
  have he2 : Real.exp 2 ≤ 7.4 := by cega
  have hK0 : (1 : ℝ) ≤ 30 / T.pl.psi0 1 ^ 2 := by cega
  have hGposF : ∀ u ∈ Icc 0 (T.pl.manStart 1), 0 < T.pl.growth 1 u := fun u hu ↦ by
    rw [hGfree u hu]; exact Real.cosh_pos _
  have hH1 : ∃ CR' : ℝ, 0 < CR' ∧ CR' ≤ 2e7 ∧ T.pl.H1m 1 CR' (T.pl.t 1) := by
    refine ⟨Real.exp 2 * (30 / T.pl.psi0 1 ^ 2),
        mul_pos (Real.exp_pos _) (div_pos (by norm_num) (pow_pos hψpos 2)), ?_, ?_⟩
    · have h1 : 30 / T.pl.psi0 1 ^ 2 ≤ 30 / 0.0057 ^ 2 := by cega
      calc Real.exp 2 * (30 / T.pl.psi0 1 ^ 2) ≤ 7.4 * (30 / 0.0057 ^ 2) :=
            mul_le_mul he2 h1 (by positivity) (by norm_num)
        _ ≤ 2e7 := by norm_num
    · intro s hs u hu
      rw [htIn] at hs
      exact base_child_records_ring_aux_H1 (T.pl.Rhat 1) (T.pl.growth 1) s'
          (T.pl.manStart 1) (T.pl.t 1)
        (30 / T.pl.psi0 1 ^ 2) hs'pos hs'ms hK0 hRfree_norm hGmonoF hGposF h44 hcoc s hs u hu
  have hmono : MonotoneOn (T.pl.growth 1) (Icc (T.pl.manStart 1) (T.pl.t 1)) :=
    base_child_records_ring_aux_mono b T R hKR _ _ _ _ hab σ₀ hσpos hBσ htIn hms hwpos
  have hGms_pos : 0 < T.pl.growth 1 (T.pl.manStart 1) := by
    rw [hGfree _ ⟨hms.1.le, le_rfl⟩]; exact Real.cosh_pos _
  have hGle : ∀ u ∈ Icc 0 (T.pl.t 1), 0 < T.pl.growth 1 u ∧
      T.pl.growth 1 u ≤ T.pl.growth 1 (T.pl.t 1) := by
    intro u hu
    rcases le_or_gt u (T.pl.manStart 1) with h | h
    · have hmon : T.pl.growth 1 u ≤ T.pl.growth 1 (T.pl.manStart 1) :=
        hGmonoF u ⟨hu.1, h⟩ _ ⟨h, le_rfl⟩
      have h2 : T.pl.growth 1 (T.pl.manStart 1) ≤ T.pl.growth 1 (T.pl.t 1) :=
        hmono ⟨le_rfl, hms.2.le⟩ ⟨hms.2.le, le_rfl⟩ hms.2.le
      exact ⟨by rw [hGfree u ⟨hu.1, h⟩]; exact Real.cosh_pos _, hmon.trans h2⟩
    · have h1 : T.pl.growth 1 (T.pl.manStart 1) ≤ T.pl.growth 1 u :=
        hmono ⟨le_rfl, hms.2.le⟩ ⟨h.le, hu.2⟩ h.le
      have h2 : T.pl.growth 1 u ≤ T.pl.growth 1 (T.pl.t 1) :=
        hmono ⟨h.le, hu.2⟩ ⟨hms.2.le, le_rfl⟩ hu.2
      exact ⟨hGms_pos.trans_le h1, h2⟩
  have hburn : ∀ t' ∈ Icc (T.pl.tIn 1) (T.pl.tIn 1 + (T.pl.base.N0)⁻¹),
      ‖T.pl.Rhat 1 t' (T.pl.tIn 1)‖ ≤ Real.exp 3 := by
    intro t' ht'
    rw [htIn, zero_add] at ht'
    have hN0ge : σ₀ / 2 ≤ T.pl.base.N0 := by rw [hσ₀]; exact hB.N0_ge
    have hN0inv : (T.pl.base.N0)⁻¹ ≤ s' := by
      rw [hs', inv_eq_one_div, div_le_div_iff₀ hN0pos hσpos]; linarith
    have ht's : t' ≤ s' := ht'.2.trans hN0inv
    rw [htIn]
    exact (hRfree_norm t' ⟨ht'.1, ht's.trans hs'ms⟩ 0 ⟨le_rfl, ht'.1⟩ (by linarith)).trans
      (Real.exp_le_exp.2 (by norm_num))
  exact ⟨hH1, hmono, hGle, hburn⟩

/-- The records of the landed first layer: the amplitude window with factor 32, `|ψ'| ≤ 1`, the base
shear at most `3.3 √(κ_c A₀)`, the strain at most `2.2 + 5.7/ψ₀`, and the `H1`, `H2` and interval
bounds. -/
theorem base_child_records_ring (g : RingGeom) (Pr : Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (T₀ T : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K Cg b p Λ₁)
    (c : ControlMember flatScheme)
    (hrun : T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev)
    (hB : T.BaseOKRing Cg b) (hbase : T.pl.base = T₀.pl.base) (hreg : T.RunRegular 0 (T.pl.t 1))
    (hag : Evolution.RunsAgreeUpTo T₀ T 0 (T₀.pl.manStart 1))
    (hdrive : Tower.BaseDrive T₀.pl T.pl (T.pl.t 1))
    (hland : T.pl.whatD 1 (T.pl.t 1) = 0)
    (hwpos : ∀ u ∈ Ico (T.pl.manStart 1) (T.pl.t 1), 0 < T.pl.whatD 1 u)
    (hexc : ∀ u ∈ Icc (T.pl.manStart 1) (T.pl.t 1), 0 ≤ T.pl.ψ u ∧ T.pl.ψ u ≤ 1.35 * T.pl.psi0 1)
    (hW3 : T.pl.psi0 1 * ‖T.pl.xiN 1 (T.pl.t 1)‖ ∈ Icc (3.2 : ℝ) 5.7)
    (hΛ : Real.exp (T₀.pl.P 1).Λ ≤ T.pl.growth 1 (T.pl.t 1) ∧
      T.pl.growth 1 (T.pl.t 1) * (T.pl.P 1).thetaSeed ≤ 32 * (T.pl.P 1).thetaPark)
    (εD : ℝ) (hεD : 0 ≤ εD)
    (hE : ∀ s ∈ Icc 0 (T.pl.t 1),
      ‖(T.nbg 1 (T.pl.t 1)).D s - ((deriv T.pl.ψ s) • Evolution.Jop +
        (T.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T.pl.ψ s)))
          (perp (frameE2 (T.pl.ψ s))))‖ ≤ εD)
    (hsmallD : εD * T.pl.t 1 * (1 + Real.sqrt (b.kapC * T.pl.base.A0) * T.pl.t 1) ≤
      T.pl.psi0 1 ^ 2 * 1e-6)
    (tv : ℝ) (htv : T.pl.manStart 1 < tv ∧ tv < T.pl.t 1)
    (hhab : ∀ R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1)),
      T.IsKinOnRing 1 (T.pl.t 1) R →
      Layer.HabRing R (T.pl.psi0 1) ((1e4 / T.pl.psi0 1) ^ 2) tv (T.pl.t 1) (T.pl.t 1) ∧
      Layer.HabSelDip R tv (T.pl.t 1) 0) :
    (Real.exp (T.pl.P 1).Λ ≤ T.pl.growth 1 (T.pl.t 1) ∧
      T.pl.growth 1 (T.pl.t 1) * (T.pl.P 1).thetaSeed ≤ 32 * (T.pl.P 1).thetaPark) ∧
    (∃ CR' : ℝ, 0 < CR' ∧ CR' ≤ 2e7 ∧ T.pl.H1m 1 CR' (T.pl.t 1)) ∧
    T.pl.H2m 1 (T.pl.t 1) ∧ T.pl.IntervalL 1 0 (T.pl.t 1) ∧
    ((∀ t' ∈ Icc (T.pl.tIn 1) (T.pl.tIn 1 + (T.pl.base.N0)⁻¹),
      ‖T.pl.Rhat 1 t' (T.pl.tIn 1)‖ ≤ Real.exp 3) ∧
      (MonotoneOn (T.pl.growth 1) (Icc tv (T.pl.t 1)) ∧
        (∀ t' ∈ Ico tv (T.pl.t 1), 0 < T.pl.whatD 1 t') ∧
        T.pl.whatD 1 (T.pl.t 1) = 0) ∧
      ∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), 0 ≤ T.pl.growth 1 u ∧
      T.pl.growth 1 u * (T.pl.P 1).thetaSeed ≤ 32 * (T.pl.P 1).thetaPark) ∧
    (∀ u ∈ Icc 0 (T.pl.t 1), |deriv T.pl.ψ u| ≤ 1) ∧
    (∀ u ∈ Icc 0 (T.pl.t 1), |T.pl.Om0 u| ≤ 3.3 * Real.sqrt (b.kapC * T.pl.base.A0)) ∧
    T.pl.strain 1 (T.pl.tIn 1) (T.pl.t 1) ≤ 2.2 + 5.7 / T.pl.psi0 1 := by
  have ht0 : T.pl.t 0 = 0 := hB.t_zero
  have htIn : T.pl.tIn 1 = 0 := by change T.pl.t 0 = 0; exact ht0
  have hκA : b.kapC * T.pl.base.A0 = 1e5 := hB.normalisation
  have hψ' : T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hB.steer1, hB.units1, hκA]
  have hψpos : 0 < T.pl.psi0 1 := by rw [hψ']; positivity
  have hψsmall : T.pl.psi0 1 ≤ 1 / 100 := by rw [hψ']; exact base_drive_aux_psi0_small
  set σ₀ := Real.sqrt (b.kapC * T.pl.base.A0)
  set s' := 2 / σ₀
  have hrate : ∀ u ∈ Icc 0 (T.pl.t 1), |deriv T.pl.ψ u| ≤ 1 := fun u hu ↦ (hdrive.1 u hu).2.2.1.2
  have hΩ : ∀ u ∈ Icc 0 (T.pl.t 1), |T.pl.Om0 u| ≤ 3.3 * Real.sqrt (b.kapC * T.pl.base.A0) :=
    fun u hu ↦ by
    have h := (hdrive.1 u hu).2.2.2.1; rw [show (3.3 : ℝ) = 33 / 10 by norm_num]; exact h
  have hlow : ∀ u ∈ Icc 0 (T.pl.t 1), (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.pl.xiN 1 u‖ :=
    fun u hu ↦ (hdrive.1 u hu).2.2.2.2.1
  have hhi : ∀ u ∈ Icc 0 (T.pl.t 1), ‖T.pl.xiN 1 u‖ ≤ 8 / T.pl.psi0 1 :=
    fun u hu ↦ (hdrive.1 u hu).2.2.2.2.2
  have hN1 : T.pl.N 1 = (T.pl.P 1).N := by unfold Tower.TowerData.N; rw [ite_eq_right one_ne_zero]
  have hNpos : 0 < T.pl.N 1 := by rw [hN1]; exact Real.exp_pos _
  have hγ : (T.pl.P 1).gammaStar = 10 / T.pl.psi0 1 := rfl
  have hxi : ∀ u, ‖T.pl.xi 1 u‖ = T.pl.N 1 * ‖T.pl.xiN 1 u‖ := fun u ↦ by
    unfold Tower.TowerData.xi; rw [norm_smul, Real.norm_of_nonneg hNpos.le]
  obtain ⟨hH1, hmono, hGle, hburn⟩ :=
    base_child_records_ring_aux_growth g Pr K hK χ₀ hχ η Cg b p T₀ T Λ₁ hT₀ c hrun hB hbase
        hag hwpos tv hhab
  have hexpΛ : Real.exp (T.pl.P 1).Λ ≤ T.pl.growth 1 (T.pl.t 1) := by rw [hrun.lam]; exact hΛ.1
  have hΛT : Real.exp (T.pl.P 1).Λ ≤ T.pl.growth 1 (T.pl.t 1) ∧
      T.pl.growth 1 (T.pl.t 1) * (T.pl.P 1).thetaSeed ≤ 32 * (T.pl.P 1).thetaPark := ⟨hexpΛ, hΛ.2⟩
  have hseed : 0 < (T.pl.P 1).thetaSeed := (T.pl.P 1).thetaSeed_pos
  obtain ⟨hflow, hstretch, hstrainB⟩ :=
    base_child_records_ring_aux_clockflow g Pr K hK χ₀ hχ η Cg b p T₀ T Λ₁ hT₀ c hrun hB hreg hag
        hdrive hexc hW3 εD hεD hE hsmallD
  refine ⟨hΛT, hH1, ⟨?_, ?_⟩, ?_, ⟨hburn, ⟨hmono.mono (Icc_subset_Icc htv.1.le le_rfl),
    fun t' ht' ↦ hwpos t' ⟨htv.1.le.trans ht'.1, ht'.2⟩, hland⟩, ?_⟩, hrate, hΩ, hstrainB⟩
  · intro s hs u hu; rw [htIn] at hs hu; exact hflow s hs u hu
  · intro u hu; rw [htIn] at hu
    rw [hxi]
    refine ⟨?_, ?_⟩
    · have := hlow u hu; nlinarith
    · have := hstretch u hu
      calc T.pl.N 1 * ‖T.pl.xiN 1 u‖ ≤
            T.pl.N 1 * (6.5 / T.pl.psi0 1) := mul_le_mul_of_nonneg_left this hNpos.le
        _ = 6.5 * T.pl.N 1 / T.pl.psi0 1 := by ring
  · exact
      { A_window := fun u hu htu ↦ by
          have hut : u = T.pl.t 1 := le_antisymm hu.2 htu
          subst hut
          have hA : T.pl.Aflat 1 = T.pl.Agrad 1 (T.pl.t 1) := rfl
          have hA0 : 0 ≤ T.pl.Aflat 1 := by rw [hA]; unfold Tower.TowerData.Agrad; positivity
          rw [← hA]; constructor <;> linarith
        Omega_le := fun u hu htu ↦ by
          have hut : u = T.pl.t 1 := le_antisymm hu.2 htu
          subst hut
          have hΩ1 : T.pl.Omega 1 (T.pl.t 1) = 0 := by
            unfold Tower.TowerData.Omega; rw [ite_eq_right one_ne_zero, hland]; simp
          rw [hΩ1, abs_zero]; unfold Tower.TowerData.sigmaFlat; positivity
        stretch := fun u hu ↦ by
          rw [hxi, hγ, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ hNpos.le
          have h8 := hhi u hu
          have : 8 / T.pl.psi0 1 ≤ 10 / T.pl.psi0 1 :=
            div_le_div_of_nonneg_right (by norm_num) hψpos.le
          exact h8.trans this
        deform := fun u hu v hv ↦ by rw [hγ]; exact hflow u hu v hv }
  · intro u hu; rw [htIn] at hu
    obtain ⟨hg0, hgle⟩ := hGle u hu
    refine ⟨hg0.le, ?_⟩
    calc T.pl.growth 1 u * (T.pl.P 1).thetaSeed ≤ T.pl.growth 1 (T.pl.t 1) * (T.pl.P 1).thetaSeed :=
          mul_le_mul_of_nonneg_right hgle hseed.le
      _ ≤ 32 * (T.pl.P 1).thetaPark := hΛ.2

end EulerBlowup.Ring.Tower
