/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.Bootstrap
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave
import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.CovectorRates
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Tower.BaseRun.Prefix
import CAS.CEGA
import EulerBlowup.Evolution.PDE.Interface

/-!
# Level drift and the crossing window of the base run

On a base run the level drifts at most linearly (`base_drive_level_ring`), and the crossing time
and the coast rate lie in narrow windows read off the certified dressed windows
(`base_sv_window_ring`). At each time after the manoeuvre start the run is either still under tilt
or has crossed (`base_cross_dichotomy_ring`). The curvature and the flux stay bounded after the
crossing (`zOf_post_bounds`), and the base shear stays below `3.3 √(κ_c A₀)`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- Frame identity for the level: with `D = d J + Ω f^⊥⟨f, ·⟩ + E`, the derivative of the level
`⟪ξ^⊥, f⟫` along the transport reduces to the error term `⟪ξ, E f^⊥⟫`. -/
private theorem base_drive_level_ring_s_asm_1_aux_levelDeriv (ξ f : R2) (d Ω : ℝ)
    (E : R2 →L[ℝ] R2) :
    inner ℝ (perp ξ) (d • perp f) +
      inner ℝ
        (Tower.Jop
          (-(ContinuousLinearMap.adjoint
            ((d • Tower.Jop) + Ω • ContinuousLinearMap.smulRight (innerSL ℝ f) (perp f) + E) ξ))) f
      = inner ℝ ξ (E (perp f)) := by
  have hin : ∀ a b : R2, inner ℝ a b = a 0 * b 0 + a 1 * b 1 := fun a b ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Fin.sum_univ_two, dotProduct]; ring
  have hP : ∀ v : R2, (perp v) 0 = -(v 1) ∧ (perp v) 1 = v 0 := fun v ↦ by
    constructor <;> simp [perp, e]
  have hpp : ∀ a b : R2, inner ℝ (perp a) (perp b) = inner ℝ a b := fun a b ↦ by grind
  have hpl : ∀ a b : R2, inner ℝ (perp a) b = -inner ℝ a (perp b) := fun a b ↦ by grind
  have hself : ∀ a : R2, inner ℝ a (perp a) = 0 := fun a ↦ by rw [hin, (hP a).1, (hP a).2]; ring
  have hppv : ∀ a : R2, perp (perp a) = -a := fun a ↦ by
    ext i; fin_cases i <;> simp [(hP (perp a)).1, (hP (perp a)).2, (hP a).1, (hP a).2]
  set A : R2 →L[ℝ] R2 := (d • Tower.Jop) + Ω • ContinuousLinearMap.smulRight (innerSL ℝ f)
      (perp f) + E with hAdef
  have hA : ∀ y : R2, A y = d • perp y + (Ω * inner ℝ f y) • perp f + E y := fun y ↦ by
    simp only [hAdef, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, smul_smul]
  have hadj : ∀ y : R2, inner ℝ (ContinuousLinearMap.adjoint A ξ) y = inner ℝ ξ (A y) :=
    fun y ↦ ContinuousLinearMap.adjoint_inner_left _ _ _
  have e1 : inner ℝ (perp ξ) (d • perp f) = d * inner ℝ ξ f := by rw [inner_smul_right, hpp]
  have e2 : inner ℝ (Tower.Jop (-(ContinuousLinearMap.adjoint A ξ))) f = -(d * inner ℝ ξ f) +
      inner ℝ ξ (E (perp f)) := by
    rw [map_neg, BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, inner_neg_left, hpl,
        neg_neg, hadj, hA,
        hself, mul_zero, zero_smul,
      add_zero, hppv, inner_add_right, inner_smul_right, inner_neg_right]
    ring
  rw [e2, e1]; ring

/-- The level drifts at most linearly: with the node background gradient within `ε_D` of the
steering rotation plus the base shear and `|ξ₁| ≤ B_ξ`, `|⟪ξ₁^⊥, ξ₀⟫ - 1| ≤ ε_D B_ξ s`. -/
theorem base_drive_ring_s_cyl_5_aux_levelSub {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (βnext t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c βnext (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (hwf : (T'.nbg 1 t₁).WellFormed)
    (hlev0 : inner ℝ (perp (T'.pl.xiN 1 (T₀.pl.t 0))) (T'.pl.xiN 0 (T₀.pl.t 0)) = 1)
    (εD : ℝ)
    (hE : ∀ s ∈ Icc (T₀.pl.t 0) t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) :
    ∀ u ∈ Icc 0 t₁, ∀ Bξ : ℝ, 0 ≤ Bξ → (∀ s ∈ Icc 0 u, ‖T'.pl.xiN 1 s‖ ≤ Bξ) →
      ∀ s ∈ Icc 0 u, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ εD * Bξ * s := by
  obtain ⟨hA, -, -, hkt₁, -, -, -, -, -, -, -, -, hsmooth, ⟨hdiff0, hdifft₁, -⟩,
      -, -, -, hreal, -, -⟩ := id hrun
  have ht0' : T'.pl.t 0 = T₀.pl.t 0 := (hA.pl.times 0 le_rfl).1
  have ha : T₀.pl.t 0 = 0 := by rw [← ht0']; exact hB'.t_zero
  rw [ha] at hkt₁ hdiff0
  rw [ha] at hE hlev0
  intro u hu Bξ hBξ hξ
  have htIn : T'.pl.tIn 1 = 0 := by
    unfold Tower.TowerData.tIn; rw [show 1 - 1 = 0 from rfl, ht0', ha]
  rcases hkt₁.lt_or_eq with _ | h01
  swap
  · intro s hs
    have hs0 : s = 0 := le_antisymm (hs.2.trans (hu.2.trans h01.symm.le)) hs.1
    subst hs0
    rw [hlev0]; simp
  have hR1 : T'.RealisedAtRing K χ₀ 1 t₁ := hreal 1 le_rfl le_rfl
  obtain ⟨R, hKin, -⟩ := hR1
  have htr := (K1_xiN_transport_ring T' 1 t₁ R hKin hwf).1
  rw [htIn] at htr
  have hψdiff : ∀ u ∈ Icc (0 : ℝ) t₁, DifferentiableAt ℝ T'.pl.ψ u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h1 | h1
    · rw [← h1]; exact hdiff0
    rcases eq_or_lt_of_le hu.2 with h2 | h2
    · rw [h2]; exact hdifft₁
    exact ((hsmooth.differentiableOn (by simp)) u hu).differentiableAt (Icc_mem_nhds h1 h2)
  set Lf : ℝ → ℝ := fun s ↦ inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) with hLf
  have hsubU : Icc (0 : ℝ) u ⊆ Icc 0 t₁ := Icc_subset_Icc_right hu.2
  have hderiv : ∀ u' ∈ Icc (0 : ℝ) u, ∃ l : ℝ, HasDerivWithinAt Lf l (Icc 0 u) u' ∧
      |l| ≤ εD * Bξ := by
    intro u' hu'
    have hu't : u' ∈ Icc (0 : ℝ) t₁ := hsubU hu'
    set f : R2 := frameE2 (T'.pl.ψ u') with hf
    set ξ : R2 := T'.pl.xiN 1 u' with hξdef
    set d : ℝ := deriv T'.pl.ψ u' with hd
    set Dm : R2 →L[ℝ] R2 := (T'.nbg 1 t₁).D u' with hDm
    set A0 : R2 →L[ℝ] R2 := (d • Evolution.Jop) +
      (T'.pl.Om0 u') • ContinuousLinearMap.smulRight (innerSL ℝ f) (perp f) with hA0
    set E : R2 →L[ℝ] R2 := Dm - A0 with hEdef
    have hJJ : Evolution.Jop = Tower.Jop := by
      ext v i; rw [Evolution.Cof_deriv_along_aux_Jop_apply,
          BoussinesqBlowup.TowerEstimates.classM_rates_J_aux]
    have h0 : HasDerivWithinAt (T'.pl.xiN 0) (d • perp f) (Icc 0 u) u' := by
      have h := Tower.base_drive_level_aux_frameE2_hasDerivAt (hψdiff u' hu't).hasDerivAt
      have heq : T'.pl.xiN 0 = fun s ↦ frameE2 (T'.pl.ψ s) := by
        funext s; simp [Tower.TowerData.xiN]
      rw [heq]; exact h.hasDerivWithinAt
    have h1 : HasDerivWithinAt (T'.pl.xiN 1) (-(ContinuousLinearMap.adjoint Dm) ξ)
        (Icc 0 u) u' := by
      have h : HasDerivWithinAt (T'.pl.xiN 1)
          (-(ContinuousLinearMap.adjoint ((T'.nbg 1 u').D u')) (T'.pl.xiN 1 u'))
          (Icc 0 u) u' := (htr u' hu't).mono hsubU
      rw [← (K0c_nbg_clamp T' 1 t₁ u' hu't.2).1] at h
      exact h
    have hDsplit : Dm = (d • Tower.Jop) +
        (T'.pl.Om0 u') • ContinuousLinearMap.smulRight (innerSL ℝ f)
        (perp f) + E := by
      cas
    have h1p : HasDerivWithinAt (fun s ↦ perp (T'.pl.xiN 1 s))
        (Tower.Jop (-(ContinuousLinearMap.adjoint Dm ξ))) (Icc 0 u) u' := by
      have := Tower.Jop.hasFDerivAt.comp_hasDerivWithinAt u' h1
      refine (this.congr_of_eventuallyEq ?_ ?_)
      · exact Filter.Eventually.of_forall fun s ↦
            (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux _).symm
      · exact (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux _).symm
    have hprod := h1p.inner ℝ h0
    refine ⟨_, hprod, ?_⟩
    have hx0 : T'.pl.xiN 0 u' = f := by simp [Tower.TowerData.xiN, hf]
    rw [hx0, hDsplit]
    have key : inner ℝ (perp (T'.pl.xiN 1 u')) (d • perp f) +
        inner ℝ (Tower.Jop (-(ContinuousLinearMap.adjoint ((d • Tower.Jop) +
          (T'.pl.Om0 u') • ContinuousLinearMap.smulRight (innerSL ℝ f) (perp f) + E) ξ))) f =
            inner ℝ ξ (E (perp f)) :=
      base_drive_level_ring_s_asm_1_aux_levelDeriv ξ f d (T'.pl.Om0 u') E
    rw [key]
    have hEn : ‖E‖ ≤ εD := by rw [hEdef, hDm, hA0]; exact hE u' hu't
    have hfn : ‖perp f‖ = 1 := by
      rw [frame2D_facts_aux_norm_perp, hf]
      exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
    calc |inner ℝ ξ (E (perp f))| ≤ ‖ξ‖ * ‖E (perp f)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖E‖ * ‖perp f‖) := mul_le_mul_of_nonneg_left (E.le_opNorm _) (norm_nonneg _)
      _ = ‖ξ‖ * ‖E‖ := by rw [hfn, mul_one]
      _ ≤ Bξ * εD := mul_le_mul (hξ u' hu') hEn (norm_nonneg _) hBξ
      _ = εD * Bξ := mul_comm _ _
  choose! l hl using hderiv
  intro s hs
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Lf) (f' := l)
      (s := Icc (0 : ℝ) u) (C := εD * Bξ)
    (fun x hx ↦ (hl x hx).1) (fun x hx ↦ by rw [Real.norm_eq_abs]; exact (hl x hx).2)
      (convex_Icc 0 u)
    (left_mem_Icc.mpr hu.1) hs
  have hL0 : Lf 0 = 1 := hlev0
  rw [hL0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hmv
  simpa only [hLf, sub_zero] using hmv

/-- Level drift on a base run: `|⟪ξ₁^⊥, ξ₀⟫ - 1| ≤ ε_D B_ξ (s - t₀)` when the gradient error is at
most `ε_D` and `|ξ₁| ≤ B_ξ`. -/
theorem base_drive_level_ring {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (βnext t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c βnext (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev t₁) (hB' : T'.BaseOKRing Cg b)
    (hreg : T'.RunRegular 0 t₁)
    (hlev0 : inner ℝ (perp (T'.pl.xiN 1 (T₀.pl.t 0))) (T'.pl.xiN 0 (T₀.pl.t 0)) = 1)
    (εD Bξ : ℝ) (hBξ : 0 ≤ Bξ)
    (hE : ∀ s ∈ Icc (T₀.pl.t 0) t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD)
    (hξ : ∀ s ∈ Icc (T₀.pl.t 0) t₁, ‖T'.pl.xiN 1 s‖ ≤ Bξ) :
    ∀ s ∈ Icc (T₀.pl.t 0) t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤
      εD * Bξ * (s - T₀.pl.t 0) := by
  obtain ⟨hA, -, -, hkt₁, -⟩ := id hrun
  have ht0' : T'.pl.t 0 = T₀.pl.t 0 := (hA.pl.times 0 le_rfl).1
  have ha : T₀.pl.t 0 = 0 := by rw [← ht0']; exact hB'.t_zero
  have htIn : T'.pl.tIn 1 = 0 := by
    unfold Tower.TowerData.tIn; rw [show 1 - 1 = 0 from rfl, ht0', ha]
  rw [ha] at hkt₁ hξ ⊢
  rcases hkt₁.lt_or_eq with h01 | h01
  · obtain ⟨hwf, -⟩ := nbg_regular_along_run g b.kapC Pr K hK χ₀ hχ η b T₀ T' 0 c βnext _ _ t₁ hrun
        hreg 1 le_rfl le_rfl
      (by rw [htIn]; exact h01)
    intro s hs
    rw [sub_zero]
    exact base_drive_ring_s_cyl_5_aux_levelSub Cg b K hK χ₀ hχ η T₀ T' c βnext t₁ hrun hB'
        hwf hlev0 εD hE t₁
      ⟨h01.le, le_rfl⟩ Bξ hBξ hξ s hs
  · intro s hs
    rw [← h01] at hs
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0
    rw [ha] at hlev0
    rw [hlev0]; simp

/-- The crossing window of the base stage, read off the certified dressed windows: the crossing time
`s_v ∈ [1.8994, 1.9084]`, the dressed coast rate in `[1.3965, 1.4112]`, the drive ratio `V/Θ` in
`[0.2912, 0.2977]` at the crossing and at most `0.3012` before it, `C = ψ₀/tan ψ₀`, `Θ, V > 0` and
`Φ ≥ 1` at the crossing. -/
theorem base_sv_window_ring {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme)
    (hW : LandingWindowsW) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁) (hB' : T'.BaseOKRing Cg b)
    (hms : T₀.pl.manStart 1 ≤ t₁) (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (hϖ : 0 < T'.pl.varpiS 0) (hψ₀pos : 0 < T'.pl.psi0 1) (hψ₀le : T'.pl.psi0 1 ≤ 1 / 100)
    (dR : ReducedSystem.Dressing) (hdR : dR.IsC1) (εR ηR : ℝ) (hbox : dR.InAdditiveBox εR ηR)
    (hεR : εR ≤ 0.0008) (hηR : ηR ≤ 0.0002)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
      T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
      (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁))
    (hinit : T'.pl.zOf 0 0 = rsInit (T'.pl.psi0 1) 0 (T'.pl.growth 1 (T'.pl.manStart 1))
      (Real.tanh (Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1) *
        T'.pl.growth 1 (T'.pl.manStart 1)))
    (sv : ℝ) (hcr : Evolution.Crossed T' 0 sv) (hsvt : T'.pl.ofSlow 0 sv ≤ t₁) :
    sv ∈ Icc (1.8994 : ℝ) 1.9084 ∧
    ReducedSystem.dressedCoastSigma (T'.pl.psi0 1) dR sv (T'.pl.zOf 0 sv) ∈
      Icc (1.3965 : ℝ) 1.4112 ∧
    (∀ σv : ℝ, HasDerivWithinAt (fun s ↦
      overTilt (T'.pl.psi0 1) (flatControl s) (T'.pl.childC 0 (T'.pl.ofSlow 0 s))) σv
        (Iic sv) sv → σv = ReducedSystem.dressedCoastSigma (T'.pl.psi0 1) dR sv (T'.pl.zOf 0 sv)) ∧
    (T'.pl.zOf 0 sv).V / (T'.pl.zOf 0 sv).Θ ∈ Icc (0.2912 : ℝ) 0.2977 ∧
    (∀ s ∈ Icc 0 sv, (T'.pl.zOf 0 s).V / (T'.pl.zOf 0 s).Θ ≤ 0.3012) ∧
    (T'.pl.zOf 0 sv).C = T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ∧
    (0 < (T'.pl.zOf 0 sv).Θ ∧ 0 < (T'.pl.zOf 0 sv).V ∧ 1 ≤ (T'.pl.zOf 0 sv).Φ) := by
  obtain ⟨hA, -, -, hkt₁, hkms, -, -, -, -, -, -, -, -, -, -, hman, -, -, -, -⟩ := id hrun
  have hmsEq : T₀.pl.manStart 1 = T'.pl.manStart 1 := hag.1.2.2.2 (Or.inl le_rfl)
  have hms' : T'.pl.manStart 1 ≤ t₁ := by rw [← hmsEq]; exact hms
  set ψ₀ : ℝ := T'.pl.psi0 1 with hψ₀def
  have hslow_eq : ∀ t, T'.pl.slow 0 t = T'.pl.varpiS 0 * (t - T'.pl.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ s, T'.pl.ofSlow 0 s = T'.pl.manStart 1 + s / T'.pl.varpiS 0 := fun s ↦ rfl
  have hsvle : sv ≤ T'.pl.slow 0 t₁ := by
    rw [hofSlow] at hsvt; rw [hslow_eq]
    have h : sv / T'.pl.varpiS 0 ≤ t₁ - T'.pl.manStart 1 := by linarith
    rwa [div_le_iff₀ hϖ, mul_comm] at h
  obtain ⟨hsv, hcrb, hcrx⟩ := hcr
  obtain ⟨ψref, pe, C, SD, hrinit, hrefder, hexc, hCψ⟩ := hman hms'
  obtain ⟨sv', σv', hsv', hbefore, hcross, _, hpe, -⟩ := hexc
  obtain ⟨-, hrefzero⟩ := base_drive_window_ring Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun hB'
  have hCs : ∀ s ∈ Icc 0 (T'.pl.slow 0 t₁), C s = T'.pl.childC 0 (T'.pl.ofSlow 0 s) ∧
      T'.pl.ψ (T'.pl.ofSlow 0 s) = ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv' c.D sv' C s := by
    intro s hs
    have ht : T'.pl.ofSlow 0 s ∈ Icc (T'.pl.manStart 1) t₁ := by
      rw [hofSlow]; constructor
      · have := div_nonneg hs.1 hϖ.le; linarith
      · have h2 : s / T'.pl.varpiS 0 ≤ t₁ - T'.pl.manStart 1 := by
          rw [div_le_iff₀ hϖ]; rw [hslow_eq] at hs; linarith [hs.2]
        linarith
    have hsl : T'.pl.slow 0 (T'.pl.ofSlow 0 s) = s := by rw [hslow_eq, hofSlow]; field_simp; ring
    obtain ⟨h1, h2⟩ := hCψ _ ht
    rw [hsl] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2, hrefzero hms' ψref hrinit hrefder _ ht, zero_add, hpe s hs.1]
  have hzC : ∀ s, (T'.pl.zOf 0 s).C = T'.pl.childC 0 (T'.pl.ofSlow 0 s) := fun s ↦ rfl
  have hsv_eq : sv' = sv := by grind
  subst hsv_eq
  have hms0 : 0 ≤ T'.pl.manStart 1 := by
    rw [hB'.manStart1]; exact div_nonneg T'.pl.base.firstFreeLength_pos.le (Real.sqrt_nonneg _)
  have hΘ₀ : 0 < T'.pl.growth 1 (T'.pl.manStart 1) := by
    rw [(hB'.free_growth _ ⟨hms0, le_rfl⟩).1]
    exact Real.cosh_pos _
  set w : ℝ := Real.tanh (Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1) with hw
  have hw0 : 0 ≤ w := by
    rw [hw, Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg (Real.sqrt_nonneg _) hms0))
        (Real.cosh_pos _).le
  have hw1 : w ≤ 3 / 2 := by
    rw [hw, Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _)]
    have := Real.sinh_lt_cosh (Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1)
    linarith [Real.cosh_pos (Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1)]
  have hbox' : InBox ψ₀ 0 w :=
    ⟨hψ₀pos, hψ₀le, ⟨le_rfl, zero_le_one⟩, ⟨hw0, hw1⟩, by norm_num⟩
  have hsmall : dR.InAdditiveBox 0.0008 0.0002 :=
    ⟨fun s ↦ (hbox.eps1 s).trans hεR, fun s ↦ (hbox.eps2 s).trans hεR, fun s ↦
      (hbox.eps3 s).trans hεR,
      hbox.lam, fun s ↦ (hbox.eta s).trans hηR⟩
  have heps : ∀ s, |dR.ε₁ s| ≤ 0.0015 ∧ |dR.ε₂ s| ≤ 0.0015 ∧ |dR.ε₃ s| ≤ 0.0015 := fun s ↦
    ⟨(hbox.eps1 s).trans (hεR.trans (by norm_num)), (hbox.eps2 s).trans (hεR.trans (by norm_num)),
      (hbox.eps3 s).trans (hεR.trans (by norm_num))⟩
  have hΛ : ∀ s, |dR.Λ s| ≤ 0.00032 := fun s ↦ by rw [hbox.lam s, abs_zero]; norm_num
  have hηs : ∀ s, |dR.ηadd s| ≤ 0.002 := fun s ↦ (hbox.eta s).trans (hηR.trans (by norm_num))
  have hctl : ∀ s ∈ Icc 0 sv', T'.pl.ψ (T'.pl.ofSlow 0 s) / ψ₀ = flatControl s := by
    intro s hs
    rw [(hCs s ⟨hs.1, hs.2.trans hsvle⟩).2, mul_div_cancel_left₀ _ hψ₀pos.ne']
    unfold ReducedSystem.flatRealizedControl; rw [ite_eq_left hs.2]
  have hsolv : ReducedSystem.SolvesDressedRs ψ₀ dR flatControl (T'.pl.zOf 0) 0 sv' := by
    refine ⟨hsol.1.mono (Icc_subset_Icc le_rfl hsvle), fun s hs ↦ ?_⟩
    have h := hsol.2 s ⟨hs.1, hs.2.trans_le hsvle⟩
    simp only [hctl s ⟨hs.1.le, hs.2.le⟩] at h
    exact h
  have hbef' : ∀ s ∈ Ico 0 sv', overTilt ψ₀ (flatControl s) (T'.pl.zOf 0 s).C < 1 := by grind
  have hcr' : overTilt ψ₀ (flatControl sv') (T'.pl.zOf 0 sv').C = 1 := by grind
  let R : ReducedSystem.DressedPreCrossingRun ψ₀ 0 (T'.pl.growth 1 (T'.pl.manStart 1)) w
       flatControl dR :=
    ⟨T'.pl.zOf 0, sv', hΘ₀, hsv', hsolv, hinit, hbef', hcr'⟩
  obtain ⟨hsvI, hσI, hrI, hsupI⟩ := hW.dressedSmall.crossing ψ₀ 0 _ w ⟨hbox', hΘ₀⟩ dR hdR hsmall R
  obtain ⟨h1, hCv, hΘv, hVv, hΦ1, -, -, -⟩ :=
    stretch_bound_run_aux ⟨hbox', hΘ₀⟩ dR hdR heps hΛ hηs R
  refine ⟨hsvI, hσI, fun σv hσ ↦ ?_, hrI, hsupI, hCv, hΘv, hVv, hΦ1⟩
  have hder : ∀ x ∈ Ioo 0 (T'.pl.slow 0 t₁),
      HasDerivAt (fun s ↦ (T'.pl.zOf 0 s).C) ((T'.pl.zOf 0 x).Φ + dR.η x (T'.pl.zOf 0 x).C) x := by
    intro x hx
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
        x (hsol.2 x hx)
  have hηc : Continuous (fun q : ℝ × ℝ ↦ dR.η q.1 q.2) := by
    unfold ReducedSystem.Dressing.η
    exact ((hdR.2.2.2.1.continuous.comp continuous_fst).mul continuous_snd).add
      (hdR.2.2.2.2.continuous.comp continuous_fst)
  have hgc : ContinuousOn (fun s ↦ (T'.pl.zOf 0 s).Φ + dR.η s (T'.pl.zOf 0 s).C)
      (Icc 0 (T'.pl.slow 0 t₁)) := by
    have hΦ : ContinuousOn (fun s ↦ (T'.pl.zOf 0 s).Φ) (Icc 0 (T'.pl.slow 0 t₁)) :=
      (continuous_apply 1).comp_continuousOn hsol.1
    have hC0 : ContinuousOn (fun s ↦ (T'.pl.zOf 0 s).C) (Icc 0 (T'.pl.slow 0 t₁)) :=
      (continuous_apply 0).comp_continuousOn hsol.1
    exact hΦ.add (hηc.comp_continuousOn (continuousOn_id.prodMk hC0))
  have hIoo : Ioo 1 sv' ⊆ Ioo 0 (T'.pl.slow 0 t₁) :=
    fun x hx ↦ ⟨by linarith [hx.1], hx.2.trans_le hsvle⟩
  have hC' : HasDerivWithinAt (fun s ↦ (T'.pl.zOf 0 s).C)
      ((T'.pl.zOf 0 sv').Φ + dR.η sv' (T'.pl.zOf 0 sv').C) (Iic sv') sv' := by
    have hmem : Ioo 1 sv' ∈ 𝓝[<] sv' := Ioo_mem_nhdsLT h1
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo 1 sv') ?_ ?_ hmem ?_
    · intro x hx; exact (hder x (hIoo hx)).differentiableAt.differentiableWithinAt
    · exact (((continuous_apply 0).comp_continuousOn hsol.1).continuousWithinAt
          ⟨hsv'.le, hsvle⟩).mono
        (hIoo.trans Ioo_subset_Icc_self)
    · have hΦc : Filter.Tendsto (fun s ↦ (T'.pl.zOf 0 s).Φ + dR.η s (T'.pl.zOf 0 s).C) (𝓝[<] sv')
          (𝓝 ((T'.pl.zOf 0 sv').Φ + dR.η sv' (T'.pl.zOf 0 sv').C)) :=
        ((hgc.continuousWithinAt ⟨hsv'.le, hsvle⟩).mono
          (hIoo.trans Ioo_subset_Icc_self)).tendsto.mono_left
          (nhdsWithin_le_of_mem hmem)
      refine hΦc.congr' ?_
      filter_upwards [hmem] with x hx
      exact ((hder x (hIoo hx)).deriv).symm
  have hβ : HasDerivWithinAt (fun s ↦
      overTilt ψ₀ (flatControl s) (T'.pl.childC 0 (T'.pl.ofSlow 0 s)))
      (((T'.pl.zOf 0 sv').Φ + dR.η sv' (T'.pl.zOf 0 sv').C) * (Real.tan ψ₀ / ψ₀))
        (Iic sv') sv' := by
    refine (hC'.mul_const (Real.tan ψ₀ / ψ₀)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1)] with s _ hs2
      have hfc : flatControl s = 1 := by
        unfold flatControl; exact ReducedSystem.flatStep_of_one_le s (le_of_lt hs2)
      rw [hfc, ← hzC]; unfold overTilt; rw [mul_one]; ring
    · have hfc : flatControl sv' = 1 := by
        unfold flatControl; exact ReducedSystem.flatStep_of_one_le sv' h1.le
      rw [hfc, ← hzC]; unfold overTilt; rw [mul_one]; ring
  have huniq : UniqueDiffWithinAt ℝ (Iic sv') sv' := uniqueDiffOn_Iic sv' sv' self_mem_Iic
  rw [UniqueDiffWithinAt.eq_deriv _ huniq hσ hβ]
  unfold ReducedSystem.dressedCoastSigma
  ring

/-- Along a partial base run the normalised wave vector of layer 1 is continuous. -/
private theorem base_cross_dichotomy_ring_aux_xiN {g : RingGeom} {Pr : Profiles}
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (βnext : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c βnext (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev t₁) :
    ContinuousOn (T'.pl.xiN 1) (Icc (T'.pl.tIn 1) t₁) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := hrun
  obtain ⟨R, hR, -⟩ := hreal 1 le_rfl le_rfl
  have hM : 1 ≤ (T'.pl.P 1).M := Evolution.reg_solOp_size_aux_M _
  have hXt : ContinuousOn R.Xt (Icc (T'.pl.tIn 1) t₁) :=
    fun t ht ↦ (R.phase.solves t ht).continuousWithinAt
  have heq : ∀ t ∈ Icc (T'.pl.tIn 1) t₁, T'.pl.xiN 1 t = Analysis.Poly.linVec (R.Xt t) := by
    intro t ht
    have hX : T'.pl.X 1 t = Analysis.Poly.eval (R.Xt t) := by
      funext x; exact (hR.X_eq t ht x).symm
    conv_rhs => rw [← Analysis.D3_1_jet_eval (T'.pl.P 1).M (R.Xt t)]
    rw [Evolution.Tower.historyOf_reads_aux_linVec_jet hM]
    simp [Tower.TowerData.xiN, hX]
  exact ((Evolution.reg_uFrPres_pkg_aux_linVec_cont _).comp_continuousOn hXt).congr heq

/-- With a nonvanishing level the child slope is continuous. -/
private theorem base_cross_dichotomy_ring_aux_childC {g : RingGeom} {Pr : Profiles}
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (βnext : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c βnext (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev t₁) (ht00 : 0 ≤ T₀.pl.t 0)
    (t : ℝ) (ht : t ∈ Icc (T₀.pl.t 0) t₁)
    (hlev : ∀ t' ∈ Icc (T₀.pl.t 0) t, inner ℝ (perp (T'.pl.xiN 1 t')) (T'.pl.xiN 0 t') ≠ 0) :
    ContinuousOn (T'.pl.childC 0) (Icc (T₀.pl.t 0) t) := by
  have hA := hrun.1
  have ht1 : T'.pl.tIn 1 = T₀.pl.t 0 := by
    change T'.pl.t 0 = T₀.pl.t 0; exact (hA.pl.times 0 le_rfl).1
  have hsub1 : Icc (T₀.pl.t 0) t ⊆ Icc (T'.pl.tIn 1) t₁ := by
    rw [ht1]; exact Icc_subset_Icc_right ht.2
  have h1 : ContinuousOn (T'.pl.xiN 1) (Icc (T₀.pl.t 0) t) :=
    (base_cross_dichotomy_ring_aux_xiN b K hK χ₀ hχ η T₀ T' βnext c t₁ hrun).mono hsub1
  have hψc : ContinuousOn T'.pl.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1.continuousOn
  have h0 : ContinuousOn (T'.pl.xiN 0) (Icc (T₀.pl.t 0) t) := by
    have hfun : T'.pl.xiN 0 = fun u ↦ frameE2 (T'.pl.ψ u) := by
      funext u; unfold Tower.TowerData.xiN; rw [ite_eq_left rfl]
    rw [hfun]
    have hF : Continuous (fun a : ℝ ↦ frameE2 a) := by unfold frameE2; fun_prop
    exact hF.comp_continuousOn (hψc.mono (Icc_subset_Icc ht00 ht.2))
  have hne : ∀ t' ∈ Icc (T₀.pl.t 0) t, T'.pl.xiN 0 t' ≠ 0 :=
    fun t' ht' h ↦ hlev t' ht' (by rw [h, inner_zero_right])
  have hn : ContinuousOn (fun t' ↦ (‖T'.pl.xiN 0 t'‖)⁻¹ • T'.pl.xiN 0 t') (Icc (T₀.pl.t 0) t) :=
    ((h0.norm.inv₀ fun t' ht' ↦ (norm_ne_zero_iff.mpr (hne t' ht')))).smul h0
  have hden : ∀ t' ∈ Icc (T₀.pl.t 0) t,
      inner ℝ (perp (T'.pl.xiN 1 t')) ((‖T'.pl.xiN 0 t'‖)⁻¹ • T'.pl.xiN 0 t') ≠ 0 := by
    intro t' ht'
    rw [inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hne t' ht'))) (hlev t' ht')
  unfold Tower.TowerData.childC
  exact ((continuousOn_const.mul (h1.inner hn)).div
    ((Tower.frame2D_facts_aux_perp_continuous.comp_continuousOn h1).inner hn) hden)

/-- With a nonvanishing level the over-tilt factor along the run is continuous in slow time. -/
private theorem base_cross_dichotomy_ring_aux_cont {g : RingGeom} {Pr : Profiles}
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (βnext : ℝ) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c βnext (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev t₁) (ht00 : 0 ≤ T₀.pl.t 0)
    (hψ : 0 < T'.pl.psi0 1) (hψ' : T'.pl.psi0 1 < Real.pi / 2) (hϖ : 0 < T'.pl.varpiS 0)
    (t : ℝ) (ht : t ∈ Icc (T'.pl.manStart 1) t₁)
    (hlev : ∀ t' ∈ Icc (T₀.pl.t 0) t, inner ℝ (perp (T'.pl.xiN 1 t')) (T'.pl.xiN 0 t') ≠ 0) :
    ContinuousOn (fun s' ↦ overTilt (T'.pl.psi0 1) (flatControl s')
      (T'.pl.childC 0 (T'.pl.ofSlow 0 s')))
      (Icc 0 (T'.pl.slow 0 t)) := by
  have hman : T₀.pl.t 0 < T'.pl.manStart 1 := hrun.2.2.2.2.1
  have hC : ContinuousOn (T'.pl.childC 0) (Icc (T₀.pl.t 0) t) :=
    base_cross_dichotomy_ring_aux_childC b K hK χ₀ hχ η T₀ T' βnext c t₁ hrun ht00 t
      ⟨hman.le.trans ht.1, ht.2⟩ hlev
  have hof : Continuous (T'.pl.ofSlow 0) := by
    unfold Tower.TowerData.ofSlow; exact continuous_const.add (continuous_id.div_const _)
  have hmaps : MapsTo (T'.pl.ofSlow 0) (Icc 0 (T'.pl.slow 0 t)) (Icc (T₀.pl.t 0) t) := by
    intro s hs
    unfold Tower.TowerData.ofSlow
    have hslow : T'.pl.slow 0 t / T'.pl.varpiS 0 = t - T'.pl.manStart (0 + 1) := by
      have hne : T'.pl.varpiS 0 ≠ 0 := hϖ.ne'
      rw [div_eq_iff hne]; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
    constructor
    · have : 0 ≤ s / T'.pl.varpiS 0 := div_nonneg hs.1 hϖ.le
      linarith
    · have : s / T'.pl.varpiS 0 ≤ T'.pl.slow 0 t / T'.pl.varpiS 0 :=
        div_le_div_of_nonneg_right hs.2 hϖ.le
      linarith
  have h1 : ContinuousOn (fun s' ↦ T'.pl.childC 0 (T'.pl.ofSlow 0 s')) (Icc 0 (T'.pl.slow 0 t)) :=
    hC.comp hof.continuousOn hmaps
  have h2 : Continuous (fun s' ↦ Real.tan (T'.pl.psi0 1 * flatControl s')) := by
    have hc : Continuous (fun s' ↦ T'.pl.psi0 1 * flatControl s') :=
      continuous_const.mul (by unfold flatControl; exact ReducedSystem.flatStep_contDiff.continuous)
    refine (Real.continuousOn_tan.comp_continuous hc fun s' ↦ ?_)
    have hp := ReducedSystem.flatRealizedControl_smooth_step_aux s'
    change Real.cos (T'.pl.psi0 1 * flatControl s') ≠ 0
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · have : 0 ≤ T'.pl.psi0 1 * flatStep s' := mul_nonneg hψ.le hp.1
      unfold flatControl; linarith [Real.pi_pos]
    · have : T'.pl.psi0 1 * flatStep s' ≤ T'.pl.psi0 1 := mul_le_of_le_one_right hψ.le hp.2
      unfold flatControl; linarith
  unfold overTilt
  exact (h1.mul h2.continuousOn).div_const _

/-- Dichotomy for the base run: at each time after the manoeuvre start, either the run is still
under tilt, or it has crossed before that time. -/
theorem base_cross_dichotomy_ring {g : RingGeom} {Pr : Profiles} (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (βnext t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c βnext (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev t₁) (ht00 : 0 ≤ T₀.pl.t 0)
    (hψ : 0 < T'.pl.psi0 1) (hψ' : T'.pl.psi0 1 < Real.pi / 2) (hϖ : 0 < T'.pl.varpiS 0)
    (t : ℝ) (ht : t ∈ Icc (T'.pl.manStart 1) t₁)
    (hlev : ∀ t' ∈ Icc (T₀.pl.t 0) t, inner ℝ (perp (T'.pl.xiN 1 t')) (T'.pl.xiN 0 t') ≠ 0) :
    (∀ s' ∈ Icc 0 (T'.pl.slow 0 t),
      overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) < 1) ∨
    (∃ sv : ℝ, Evolution.Crossed T' 0 sv ∧ T'.pl.ofSlow 0 sv ≤ t) := by
  set gβ : ℝ → ℝ := fun s' ↦
      overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) with hgβ
  have hcont := base_cross_dichotomy_ring_aux_cont b K hK χ₀ hχ η T₀ T' βnext c t₁ hrun ht00 hψ
      hψ' hϖ t ht hlev
  by_cases hall : ∀ s' ∈ Icc 0 (T'.pl.slow 0 t), gβ s' < 1
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨s₁, hs₁, hge⟩ := hall
  have hS0 : 0 ≤ T'.pl.slow 0 t := by grind
  have hg0 : gβ 0 = 0 := by
    simp only [hgβ, overTilt, flatControl, ReducedSystem.flatStep_of_nonpos 0 le_rfl, mul_zero,
        Real.tan_zero, zero_div]
  have h0mem : (0 : ℝ) ∈ Icc 0 (T'.pl.slow 0 t) := ⟨le_rfl, hS0⟩
  have hcw := hcont 0 h0mem
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨δ, hδ, hδ'⟩ := hcw (1 / 2) (by norm_num)
  have hsmall : ∀ s' ∈ Icc 0 (T'.pl.slow 0 t), s' < δ → gβ s' < 1 := by
    intro s' hs' hlt
    have h := hδ' hs' (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs'.1]; exact hlt)
    change dist (gβ s') (gβ 0) < 1 / 2 at h
    rw [Real.dist_eq, hg0, sub_zero] at h
    linarith [le_abs_self (gβ s')]
  have hs₁δ : δ ≤ s₁ := by grind
  obtain ⟨sv, hsv, hroot, hbefore⟩ :=
    Kit.first_root_of_sign_change (fun s' ↦ 1 - gβ s') (δ / 2) (T'.pl.slow 0 t)
    (by positivity) ((continuousOn_const.sub hcont).mono (Icc_subset_Icc_left (by positivity)))
    (fun D hD hDle ↦ by
      have hD' : D ∈ Icc 0 (T'.pl.slow 0 t) := ⟨hD.le, by linarith [hs₁.2]⟩
      linarith [hsmall D hD' (by linarith)])
    ⟨s₁, ⟨by linarith, hs₁.2⟩, by linarith⟩
  refine ⟨sv, ⟨by linarith [hsv.1], fun s' hs' ↦ ?_, by linarith⟩, ?_⟩
  · rcases eq_or_lt_of_le hs'.1 with h | h
    · rw [← h]; change gβ 0 < 1; rw [hg0]; norm_num
    · have := hbefore s' h hs'.2; change gβ s' < 1; linarith
  · unfold Tower.TowerData.ofSlow
    have hslow : T'.pl.slow 0 t / T'.pl.varpiS 0 = t - T'.pl.manStart (0 + 1) := by
      have hne : T'.pl.varpiS 0 ≠ 0 := hϖ.ne'
      rw [div_eq_iff hne]; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
    have : sv / T'.pl.varpiS 0 ≤ T'.pl.slow 0 t / T'.pl.varpiS 0 :=
      div_le_div_of_nonneg_right hsv.2 hϖ.le
    change T'.pl.manStart (0 + 1) + sv / T'.pl.varpiS 0 ≤ t
    linarith

/-- With the base conditions the steering angle is differentiable on `[0, t₁]`. -/
theorem base_drive_ring_s_cyl_5_aux_psiDiff {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (βnext t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c βnext (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) :
    ∀ s ∈ Icc 0 t₁, DifferentiableAt ℝ T'.pl.ψ s := by
  obtain ⟨hA, -, -, _, _, -, -, -, -, -, -, _, hsmooth,
      ⟨hdiff0, hdifft₁, hder0⟩, -, -, -, -, -, -⟩ := id hrun
  have ht0' : T'.pl.t 0 = T₀.pl.t 0 := (hA.pl.times 0 le_rfl).1
  have ha : T₀.pl.t 0 = 0 := by rw [← ht0']; exact hB'.t_zero
  rw [ha] at hdiff0
  intro u hu
  rcases eq_or_lt_of_le hu.1 with h1 | h1
  · rw [← h1]; exact hdiff0
  rcases eq_or_lt_of_le hu.2 with h2 | h2
  · rw [h2]; exact hdifft₁
  exact ((hsmooth.differentiableOn (by simp)) u hu).differentiableAt (Icc_mem_nhds h1 h2)

/-- Before the manoeuvre start the child slope vanishes. -/
theorem base_drive_ring_s_cyl_5_aux_lowC_window {g : RingGeom} {Pr : Profiles} {Cg : ℝ → ℝ}
    {b : RingBaseParams g}
    (T₀ T' : TowerData g b.kapC Pr) (t₁ : ℝ) (hB₀ : T₀.BaseOKRing Cg b) (hB' : T'.BaseOKRing Cg b)
    (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (hfw₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T₀.pl.X 1 t' x = x 0) ∧ T₀.pl.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1) :
    ∀ u ∈ Icc 0 t₁, u < T'.pl.manStart 1 → T'.pl.childC 0 u = 0 := by
  intro u hu hlt
  have hmsEq : T₀.pl.manStart 1 = T'.pl.manStart 1 := hag.1.2.2.2 (Or.inl le_rfl)
  have hum : u ≤ T₀.pl.manStart 1 := by rw [hmsEq]; exact hlt.le
  obtain ⟨_, hC0, -⟩ := hfw₀ u ⟨hu.1, hum⟩
  have hψeq : T'.pl.ψ u = T₀.pl.ψ u := (hag.1.1 u hum).symm
  have htI0 : T₀.pl.tIn 1 = 0 := by change T₀.pl.t 0 = 0; exact hB₀.t_zero
  have hXeq : T'.pl.X 1 u = T₀.pl.X 1 u := by
    funext x
    exact ((hag.1.2.2.1 1 le_rfl le_rfl u ⟨by rw [htI0]; exact hu.1, hum⟩).1 x).symm
  have hxi1 : T'.pl.xiN 1 u = T₀.pl.xiN 1 u := by
    unfold Tower.TowerData.xiN; rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero, hXeq]
  have hxi0 : T'.pl.xiN 0 u = T₀.pl.xiN 0 u := by
    unfold Tower.TowerData.xiN; rw [ite_eq_left rfl, ite_eq_left rfl, hψeq]
  have hψ' := (base_drive_ring_s_cyl_5_aux_scalars T' hB').1
  have hψT := (base_drive_ring_s_cyl_5_aux_scalars T₀ hB₀).1
  unfold Tower.TowerData.childC at hC0 ⊢
  rw [hxi1, hxi0, hψ', ← hψT]; exact hC0

/-- If the run stays under tilt only up to slow time `2.1`, it ends before `manStart + 3.75/ϖ₀`. -/
theorem base_drive_ring_s_cyl_5_aux_horizon375 {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (βnext t₁ : ℝ)
    (hB₀ : T₀.BaseOKRing Cg b)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c βnext (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (hms : T₀.pl.manStart 1 ≤ t₁)
    (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (hov : ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20)
    (hlevne : ∀ t' ∈ Icc (T₀.pl.t 0) t₁, inner ℝ (perp (T'.pl.xiN 1 t')) (T'.pl.xiN 0 t') ≠ 0)
    (hcross : ∀ s ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ s →
      (∀ s' ∈ Icc 0 (T'.pl.slow 0 s),
        overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) < 1) →
      T'.pl.slow 0 s ≤ 2.1) :
    t₁ ≤ T'.pl.manStart 1 + 3.75 / T'.pl.varpiS 0 := by
  obtain ⟨hψ₀', hϖ', -, -, hms'0, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψ : 0 < T'.pl.psi0 1 := by rw [hψ₀']; positivity
  have hψ' : T'.pl.psi0 1 < Real.pi / 2 := by
    have h1 := Tower.base_drive_aux_psi0_small
    rw [hψ₀']; linarith [Real.pi_gt_three]
  have hϖ : 0 < T'.pl.varpiS 0 := by rw [hϖ']; positivity
  have ht₀ : T₀.pl.t 0 = 0 := hB₀.t_zero
  have hmsEq : T₀.pl.manStart 1 = T'.pl.manStart 1 := hag.1.2.2.2 (Or.inl le_rfl)
  have hms' : T'.pl.manStart 1 ≤ t₁ := by rw [← hmsEq]; exact hms
  have hms_pos : 0 < T'.pl.manStart 1 := by
    rw [hms'0]; exact div_pos T'.pl.base.firstFreeLength_pos (Real.sqrt_pos.2 (by norm_num))
  have ht₁0 : 0 ≤ t₁ := hms_pos.le.trans hms'
  have hslow_eq : ∀ u, T'.pl.slow 0 u = T'.pl.varpiS 0 * (u - T'.pl.manStart (0 + 1)) := fun u ↦ by
    rfl
  have hso : ∀ s, T'.pl.slow 0 (T'.pl.ofSlow 0 s) = s := fun s ↦ by
    rw [hslow_eq]; unfold Tower.TowerData.ofSlow; field_simp; ring
  have hofs_ge : ∀ s, 0 ≤ s → T'.pl.manStart 1 ≤ T'.pl.ofSlow 0 s := fun s hs ↦ by
    unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs hϖ.le)
  have hslow_mono : ∀ a b', a ≤ b' → T'.pl.slow 0 a ≤ T'.pl.slow 0 b' := fun a b' hab ↦ by
    rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have hofs_le : ∀ s, s ≤ T'.pl.slow 0 t₁ → T'.pl.ofSlow 0 s ≤ t₁ := fun s hs ↦ by
    have h1 : T'.pl.ofSlow 0 s ≤ T'.pl.ofSlow 0 (T'.pl.slow 0 t₁) := by
      unfold Tower.TowerData.ofSlow; have := div_le_div_of_nonneg_right hs hϖ.le; linarith
    have h2 : T'.pl.ofSlow 0 (T'.pl.slow 0 t₁) = t₁ := by grind
    rw [h2] at h1; exact h1
  suffices hS : T'.pl.slow 0 t₁ ≤ 3.75 by
    have ht : t₁ = T'.pl.manStart 1 + T'.pl.slow 0 t₁ / T'.pl.varpiS 0 := by cas
    rw [ht]
    have := div_le_div_of_nonneg_right hS hϖ.le
    linarith
  rcases base_cross_dichotomy_ring b K hK χ₀ hχ η T₀ T' c βnext t₁ hrun (by rw [ht₀]) hψ hψ' hϖ
      t₁ ⟨hms', le_rfl⟩
      hlevne with hall | ⟨sv, hsv, hsvt⟩
  · have := hcross t₁ ⟨ht₁0, le_rfl⟩ hms' hall; linarith
  · have hD : c.D ≤ 1.60 := c.le
    have hov' := hov sv hsv
    have hsvS : sv ≤ T'.pl.slow 0 t₁ := by have := hslow_mono _ _ hsvt; rwa [hso] at this
    have hsv21 : sv ≤ 2.1 := by
      by_contra h
      push Not at h
      have hm0 : (0 : ℝ) ≤ (sv + 2.1) / 2 := by linarith [hsv.1]
      have hmS : (sv + 2.1) / 2 ≤ T'.pl.slow 0 t₁ := by linarith
      have hsm : T'.pl.ofSlow 0 ((sv + 2.1) / 2) ∈ Icc 0 t₁ :=
        ⟨hms_pos.le.trans (hofs_ge _ hm0), hofs_le _ hmS⟩
      have h21 := hcross _ hsm (hofs_ge _ hm0) (fun s' hs' ↦ hsv.2.1 s' ⟨hs'.1, by grind⟩)
      rw [hso] at h21; linarith
    linarith

/-- The first child direction has norm at most `B / ψ₀` when the level is within `ε` of one and the
child curvature is at most `Cm` in size. -/
theorem norm_xiN_one_le_of_level {g : RingGeom} {Pr : Profiles} {Cg : ℝ → ℝ} {b : RingBaseParams g}
    (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b) (s ε Cm B : ℝ)
    (hε : ε < 1) (hB0 : 0 ≤ B)
    (hεB : (1 + ε) ^ 2 * ((1 / 100) ^ 2 + Cm ^ 2) ≤ B ^ 2)
    (hL : |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ ε) (hC : |T'.pl.childC 0 s| ≤ Cm) :
    ‖T'.pl.xiN 1 s‖ ≤ B / T'.pl.psi0 1 := by
  obtain ⟨hψ₀', -, -, -, -, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψpos : 0 < T'.pl.psi0 1 := by rw [hψ₀']; positivity
  have hψsmall : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψ₀']; exact Tower.base_drive_aux_psi0_small
  set Lv : ℝ := inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) with hLv
  rw [abs_le] at hL
  have hL0 : 0 < Lv := by linarith
  have hn0 : ‖T'.pl.xiN 0 s‖ = 1 := by
    unfold Tower.TowerData.xiN
    rw [ite_eq_left rfl]
    exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hCform : T'.pl.childC 0 s = T'.pl.psi0 1 * inner ℝ (T'.pl.xiN 1 s) (T'.pl.xiN 0 s) / Lv := by
    unfold Tower.TowerData.childC; rw [hn0, inv_one, one_smul]
  have hinner : inner ℝ (T'.pl.xiN 1 s) (T'.pl.xiN 0 s) = T'.pl.childC 0 s * Lv / T'.pl.psi0 1 := by
    grind
  have hsq : ‖T'.pl.xiN 1 s‖ ^ 2 = Lv ^ 2 * (1 + (T'.pl.childC 0 s / T'.pl.psi0 1) ^ 2) := by
    have h := Tower.base_drive_aux_norm_sq (T'.pl.xiN 1 s) (T'.pl.ψ s)
    have he : T'.pl.xiN 0 s = frameE2 (T'.pl.ψ s) := by
      unfold Tower.TowerData.xiN; rw [ite_eq_left rfl]
    rw [← he, hinner, ← hLv] at h
    rw [h]; field_simp; ring
  have hψ2 : T'.pl.psi0 1 ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hψpos.le hψsmall 2
  have hb : ‖T'.pl.xiN 1 s‖ ^ 2 ≤ (B / T'.pl.psi0 1) ^ 2 := by
    rw [hsq, div_pow, div_pow]
    have hC2 : T'.pl.childC 0 s ^ 2 ≤ Cm ^ 2 := by
      have h7 := abs_le.1 hC
      exact sq_le_sq' h7.1 h7.2
    have hL2 : Lv ^ 2 ≤ (1 + ε) ^ 2 := pow_le_pow_left₀ hL0.le (by linarith) 2
    have hψne : (0 : ℝ) < T'.pl.psi0 1 ^ 2 := by positivity
    rw [show Lv ^ 2 * (1 + T'.pl.childC 0 s ^ 2 / T'.pl.psi0 1 ^ 2) =
        Lv ^ 2 * (T'.pl.psi0 1 ^ 2 + T'.pl.childC 0 s ^ 2) / T'.pl.psi0 1 ^ 2 by field_simp,
      div_le_div_iff_of_pos_right hψne]
    calc Lv ^ 2 * (T'.pl.psi0 1 ^ 2 + T'.pl.childC 0 s ^ 2) ≤
          (1 + ε) ^ 2 * ((1 / 100) ^ 2 + Cm ^ 2) :=
          mul_le_mul hL2 (add_le_add hψ2 hC2) (by positivity) (by positivity)
      _ ≤ B ^ 2 := hεB
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg hB0 hψpos.le) two_ne_zero).1 hb

/-- Bootstrap for the stretch: `|ξ₁| ≤ 8/ψ₀` and `|⟪ξ₁^⊥, ξ₀⟫ - 1| ≤ ε_D (8/ψ₀) s` along the run. -/
theorem base_drive_ring_s_cyl_5_aux_stretchBoot {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (βnext t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c βnext (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (εD : ℝ) (hεD : 0 ≤ εD) (hsmall : εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-4)
    (hC0 : |T'.pl.childC 0 0| ≤ 7)
    (hCstep : ∀ u ∈ Icc 0 t₁, (∀ s ∈ Icc 0 u, ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1) →
      ∀ s ∈ Icc 0 u, |T'.pl.childC 0 s| ≤ 7)
    (hLevB : ∀ u ∈ Icc 0 t₁, ∀ Bξ : ℝ, 0 ≤ Bξ → (∀ s ∈ Icc 0 u, ‖T'.pl.xiN 1 s‖ ≤ Bξ) →
      ∀ s ∈ Icc 0 u, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ εD * Bξ * s) :
    ∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1 ∧
      |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ εD * (8 / T'.pl.psi0 1) * s := by
  obtain ⟨hψ₀', -, -, -, -, htIn'⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψpos : 0 < T'.pl.psi0 1 := by rw [hψ₀']; positivity
  set Bξ : ℝ := 8 / T'.pl.psi0 1 with hBξ
  have hBξ0 : 0 ≤ Bξ := by positivity
  have hsmall' : ∀ s ∈ Icc 0 t₁, εD * Bξ * s ≤ 1e-3 := by
    intro s hs
    have h1 : εD * Bξ * s ≤ εD * Bξ * t₁ := mul_le_mul_of_nonneg_left hs.2 (by positivity)
    have h2 : εD * Bξ * t₁ ≤ 1e-3 := by
      rw [hBξ, show εD * (8 / T'.pl.psi0 1) * t₁ =
          (εD * t₁ * 8) / T'.pl.psi0 1 by ring, div_le_iff₀ hψpos]
      linarith
    exact h1.trans h2
  set f : ℝ → ℝ := fun s ↦ ‖T'.pl.xiN 1 s‖
  have hcontX : ContinuousOn (T'.pl.xiN 1) (Icc 0 t₁) := by
    have h := base_cross_dichotomy_ring_aux_xiN b K hK χ₀ hχ η T₀ T' βnext c t₁ hrun
    rwa [htIn'] at h
  have hcont : ContinuousOn f (Icc 0 t₁) := hcontX.norm
  have hstep : ∀ u ∈ Icc 0 t₁, (∀ s ∈ Icc 0 u, f s ≤ Bξ) → ∀ s ∈ Icc 0 u, f s ≤
      7.5 / T'.pl.psi0 1 := by
    intro u hu hB s hs
    have hs' : s ∈ Icc 0 t₁ := ⟨hs.1, hs.2.trans hu.2⟩
    have hl := hLevB u hu Bξ hBξ0 hB s hs
    exact norm_xiN_one_le_of_level T' hB' s 1e-3 7 7.5 (by norm_num) (by norm_num) (by norm_num)
        (hl.trans (hsmall' s hs'))
      (hCstep u hu hB s hs)
  by_cases ht₁ : t₁ < 0
  · intro s hs; exact absurd (hs.1.trans hs.2) (not_le.2 ht₁)
  push Not at ht₁
  set S : Set ℝ := {u | ∀ s ∈ Icc 0 t₁, f (min s u) ≤ Bξ} with hS
  have hSB : ∀ u ∈ Icc 0 t₁, u ∈ S → ∀ s ∈ Icc 0 u, f s ≤ Bξ := by grind
  have hclosed : IsClosed (S ∩ Icc 0 t₁) := by
    have hrepr : S ∩ Icc 0 t₁ = ⋂ s ∈ Icc (0 : ℝ) t₁,
        (Icc 0 t₁ ∩ (fun u ↦ f (min s u)) ⁻¹' Iic Bξ) := by
      ext u; simp only [hS, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩ s hs; exact ⟨h2, h1 s hs⟩
      · intro h
        have h0 : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht₁⟩
        exact ⟨fun s hs ↦ (h s hs).2, (h 0 h0).1⟩
    rw [hrepr]
    refine isClosed_biInter fun s hs ↦ ?_
    have hc : ContinuousOn (fun u ↦ f (min s u)) (Icc 0 t₁) :=
      hcont.comp (continuous_const.min continuous_id).continuousOn
        (fun u hu ↦ ⟨le_min hs.1 hu.1, (min_le_right s u).trans hu.2⟩)
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0S : (0 : ℝ) ∈ S := by
    intro s hs
    rw [min_eq_right hs.1]
    have h00 : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht₁⟩
    have hl := hLevB 0 h00 (f 0) (norm_nonneg _) (fun s' hs' ↦ by grind) 0 ⟨le_rfl, le_rfl⟩
    rw [mul_zero] at hl
    have hb := norm_xiN_one_le_of_level T' hB' 0 1e-3 7 7.5 (by norm_num) (by norm_num)
        (by norm_num) (hl.trans (by norm_num)) hC0
    have : 7.5 / T'.pl.psi0 1 ≤ Bξ := by
      rw [hBξ]; exact div_le_div_of_nonneg_right (by norm_num) hψpos.le
    exact hb.trans this
  have hopen : ∀ x ∈ S ∩ Ico 0 t₁, S ∈ 𝓝[>] x := by
    rintro x ⟨hxS, hx⟩
    have hx' : x ∈ Icc 0 t₁ := ⟨hx.1, hx.2.le⟩
    have hB := hSB x hx' hxS
    have hfx : f x < Bξ := by
      have := hstep x hx' hB x ⟨hx.1, le_rfl⟩
      have : 7.5 / T'.pl.psi0 1 < Bξ := by
        rw [hBξ]; exact div_lt_div_of_pos_right (by norm_num) hψpos
      linarith
    have hcx : ContinuousWithinAt f (Icc 0 t₁) x := hcont x hx'
    have hev : ∀ᶠ u in 𝓝[Icc 0 t₁] x, f u < Bξ := hcx (Iio_mem_nhds hfx)
    have hev' : ∀ᶠ u in 𝓝[>] x, u ∈ Icc 0 t₁ ∧ f u < Bξ := by
      have hsubI : Ioo x t₁ ⊆ Icc 0 t₁ := fun u hu ↦ ⟨hx.1.trans hu.1.le, hu.2.le⟩
      have h3 : ∀ᶠ u in 𝓝[Ioo x t₁] x, f u < Bξ := hev.filter_mono (nhdsWithin_mono _ hsubI)
      have h4 : 𝓝[>] x = 𝓝[Ioo x t₁] x := (nhdsWithin_Ioo_eq_nhdsGT hx.2).symm
      rw [h4]
      filter_upwards [h3, self_mem_nhdsWithin] with u hu hu'
      exact ⟨⟨hx.1.trans hu'.1.le, hu'.2.le⟩, hu⟩
    obtain ⟨δ, hδ, hδprop⟩ : ∃ δ > 0, ∀ u, x < u → u < x + δ → u ∈ Icc 0 t₁ ∧ f u < Bξ := by
      rcases (mem_nhdsGT_iff_exists_Ioo_subset.1 hev') with ⟨y, hy, hsub⟩
      exact ⟨y - x, by linarith [mem_Ioi.1 hy], fun u h1 h2 ↦
          hsub (show u ∈ Ioo x y from ⟨h1, by linarith⟩)⟩
    have hIoo : Ioo x (x + δ) ⊆ S := by
      intro u hu s hs
      by_cases hsx : s ≤ x
      · have : min s u = s := min_eq_left (hsx.trans hu.1.le)
        rw [this]; exact hB s ⟨hs.1, hsx⟩
      · push Not at hsx
        have hm1 : x < min s u := lt_min hsx hu.1
        have hm2 : min s u < x + δ := (min_le_right s u).trans_lt hu.2
        exact ((hδprop _ hm1 hm2).2).le
    exact mem_of_superset (Ioo_mem_nhdsGT (by linarith)) hIoo
  have hall := hclosed.Icc_subset_of_forall_mem_nhdsWithin h0S hopen
  intro s hs
  have ht₁S : t₁ ∈ S := hall ⟨ht₁, le_rfl⟩
  have hB := hSB t₁ ⟨ht₁, le_rfl⟩ ht₁S
  exact ⟨hB s hs, hLevB t₁ ⟨ht₁, le_rfl⟩ Bξ hBξ0 hB s hs⟩

/-- Before the crossing the reduced run stays in the envelope `0 ≤ Φ ≤ 1.0015 σ` and
`-0.01 σ ≤ C ≤ 1.0015 σ²/2 + 0.01 σ`. -/
theorem base_drive_ring_s_cyl_5_aux_preEnv {g : RingGeom} {Pr : Profiles} {Cg : ℝ → ℝ}
    {b : RingBaseParams g}
    (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b) (t₁ : ℝ)
    (dR : ReducedSystem.Dressing) (sv : ℝ)
    (heps : ∀ r, |dR.ε₁ r| ≤ 0.0015 ∧ |dR.ε₂ r| ≤ 0.0015 ∧ |dR.ε₃ r| ≤ 0.0015)
    (hΛ : ∀ r, |dR.Λ r| ≤ 0.00032)
    (hηd : ∀ r, |dR.ηadd r| ≤ 0.002)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
      T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
      (T'.pl.zOf 0) 0
      (T'.pl.slow 0 t₁))
    (hflat : ∀ σ ∈ Icc 0 (min (T'.pl.slow 0 t₁) sv),
      T'.pl.ψ (T'.pl.ofSlow 0 σ) / T'.pl.psi0 1 = flatControl σ)
    {w : ℝ} (hinit : T'.pl.zOf 0 0 = rsInit (T'.pl.psi0 1) 0 (T'.pl.growth 1 (T'.pl.manStart 1))
      (w * T'.pl.growth 1 (T'.pl.manStart 1)))
    (T : ℝ) (hT0 : 0 < T) (hT4 : T ≤ 4) (hTle : T ≤ min (T'.pl.slow 0 t₁) sv) :
    ∀ σ ∈ Icc 0 T, (0 ≤ (T'.pl.zOf 0 σ).Φ ∧ (T'.pl.zOf 0 σ).Φ ≤ 1.0015 * σ) ∧
      -0.01 * σ ≤ (T'.pl.zOf 0 σ).C ∧ (T'.pl.zOf 0 σ).C ≤ 1.0015 * σ ^ 2 / 2 + 0.01 * σ := by
  obtain ⟨hψ₀', -, -, -, -, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψpos : 0 < T'.pl.psi0 1 := by rw [hψ₀']; positivity
  have hψsmall : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψ₀']; exact Tower.base_drive_aux_psi0_small
  have hTS : T ≤ T'.pl.slow 0 t₁ := hTle.trans (min_le_left _ _)
  have hgc : ContinuousOn (T'.pl.zOf 0) (Icc 0 T) := hsol.1.mono (Icc_subset_Icc le_rfl hTS)
  have hgd : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (T'.pl.zOf 0)
      (ReducedSystem.dressedRsField (T'.pl.psi0 1) dR t (flatControl t) (T'.pl.zOf 0 t)) t := by
    intro t ht
    have h := hsol.2 t ⟨ht.1, ht.2.trans_le hTS⟩
    have hp := hflat t ⟨ht.1.le, ht.2.le.trans hTle⟩
    simp only [hp] at h
    exact h
  have hc₀ : 0 ≤ T'.pl.psi0 1 * 0 ∧ T'.pl.psi0 1 * 0 ≤ 1 / 100 := by constructor <;> simp
  obtain ⟨-, -, -, henv⟩ :=
    ReducedSystem.flat_preCrossingRun_exists_dressed_core_aux hψpos hψsmall hc₀ heps hΛ hηd hT0
        hT4 hinit hgc hgd
  intro σ hσ
  obtain ⟨h1, h2, h3, h4⟩ := henv σ hσ
  refine ⟨⟨h1, h2⟩, ?_, ?_⟩
  · simpa using h3
  · simpa using h4

/-- The child slope stays at most `3/5` after the manoeuvre start up to slow time 1. -/
theorem base_drive_ring_s_cyl_5_aux_coast {g : RingGeom} {Pr : Profiles} {Cg : ℝ → ℝ}
    {b : RingBaseParams g}
    (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b) (t₁ : ℝ)
    (dR : ReducedSystem.Dressing) (sv : ℝ)
    (heps : ∀ r, |dR.ε₁ r| ≤ 0.0015 ∧ |dR.ε₂ r| ≤ 0.0015 ∧ |dR.ε₃ r| ≤ 0.0015)
    (hΛ : ∀ r, |dR.Λ r| ≤ 0.00032)
    (hηd : ∀ r, |dR.ηadd r| ≤ 0.002)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
      T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
      (T'.pl.zOf 0) 0
      (T'.pl.slow 0 t₁))
    (hflat : ∀ σ ∈ Icc 0 (min (T'.pl.slow 0 t₁) sv),
      T'.pl.ψ (T'.pl.ofSlow 0 σ) / T'.pl.psi0 1 = flatControl σ)
    {w : ℝ} (hinit : T'.pl.zOf 0 0 = rsInit (T'.pl.psi0 1) 0 (T'.pl.growth 1 (T'.pl.manStart 1))
      (w * T'.pl.growth 1 (T'.pl.manStart 1)))
    (hsv1 : sv ≤ T'.pl.slow 0 t₁ → 1 ≤ sv) :
    ∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u → T'.pl.slow 0 u ≤ 1 → T'.pl.childC 0 u ≤ 3 / 5 := by
  intro u hu hmsu hslow1
  obtain ⟨-, hϖ', -, -, -, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hϖ : 0 < T'.pl.varpiS 0 := by rw [hϖ']; positivity
  have hslow_eq : ∀ t, T'.pl.slow 0 t = T'.pl.varpiS 0 * (t - T'.pl.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ s, T'.pl.ofSlow 0 s = T'.pl.manStart 1 + s / T'.pl.varpiS 0 := fun s ↦ rfl
  have hslow_le : T'.pl.slow 0 u ≤ T'.pl.slow 0 t₁ :=
    mul_le_mul_of_nonneg_left (by linarith [hu.2]) hϖ.le
  have hS0 : 0 ≤ T'.pl.slow 0 u := mul_nonneg hϖ.le (by linarith)
  have hinv : T'.pl.ofSlow 0 (T'.pl.slow 0 u) = u := by rw [hofSlow, hslow_eq]; field_simp; ring
  have hzC : ∀ s, (T'.pl.zOf 0 s).C = T'.pl.childC 0 (T'.pl.ofSlow 0 s) := fun s ↦ rfl
  set σ : ℝ := T'.pl.slow 0 u
  have hσsv : σ ≤ sv := by grind
  rw [← hinv, ← hzC]
  rcases eq_or_lt_of_le hS0 with h0 | hpos
  · rw [← h0, hinit]; simp [rsInit, St.C]; norm_num
  · have henv := base_drive_ring_s_cyl_5_aux_preEnv T' hB' t₁ dR sv heps hΛ hηd hsol hflat hinit σ
        hpos (by linarith)
      (le_min hslow_le hσsv) σ ⟨hS0, le_rfl⟩
    nlinarith [henv.2.2, hS0, hslow1]

/-- At a crossing with coast rate at most `1.4112`, `Φ ≤ 1.4136`. -/
private theorem base_drive_ring_s_cyl_5_aux_PhiSv {g : RingGeom} {Pr : Profiles}
    {b : RingBaseParams g}
    (T' : TowerData g b.kapC Pr) (hψpos : 0 < T'.pl.psi0 1) (hψsmall : T'.pl.psi0 1 ≤ 1 / 100)
    (dR : ReducedSystem.Dressing) (sv : ℝ)
    (hΛ : ∀ r, |dR.Λ r| ≤ 0.00032) (hηd : ∀ r, |dR.ηadd r| ≤ 0.002)
    (hCsv : (T'.pl.zOf 0 sv).C = T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1))
    (hσt : ReducedSystem.dressedCoastSigma (T'.pl.psi0 1) dR sv (T'.pl.zOf 0 sv) ≤ 1.4112) :
    (T'.pl.zOf 0 sv).Φ ≤ 1.4136 := by
  have htanpos : 0 < Real.tan (T'.pl.psi0 1) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hψpos (by linarith [Real.pi_gt_three])
  set m : ℝ := T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) with hm
  have hCv0 : 0 < m := div_pos hψpos htanpos
  have htan1 : T'.pl.psi0 1 ≤ Real.tan (T'.pl.psi0 1) :=
    (Real.lt_tan (x := T'.pl.psi0 1) hψpos (by linarith [Real.pi_gt_three])).le
  have hCv1 : m ≤ 1 := by rw [hm, div_le_one htanpos]; exact htan1
  unfold ReducedSystem.dressedCoastSigma ReducedSystem.Dressing.η at hσt
  rw [hCsv] at hσt
  have hΛ1 := abs_le.1 (hΛ sv)
  have hη1 := abs_le.1 (hηd sv)
  have hΛm : -0.00032 ≤ dR.Λ sv * m := by nlinarith
  set q : ℝ := (T'.pl.zOf 0 sv).Φ + (dR.Λ sv * m + dR.ηadd sv) with hq
  by_cases hq0 : 0 ≤ q
  · have h2 : q ≤ q * Real.tan (T'.pl.psi0 1) / T'.pl.psi0 1 := by
      rw [le_div_iff₀ hψpos]; exact mul_le_mul_of_nonneg_left htan1 hq0
    have h1 : q ≤ 1.4112 := h2.trans hσt
    rw [hq] at h1
    linarith [hη1.1]
  · push Not at hq0
    rw [hq] at hq0
    linarith [hη1.1]

/-- Curvature and flux bounds after the crossing, given the a priori bound `|C| ≤ 7` on a stretch of
length at most `ℓ`. -/
private theorem zOf_post_bounds_of_abs_le {g : RingGeom} {Pr : Profiles} {b : RingBaseParams g}
    (T' : TowerData g b.kapC Pr) (hψpos : 0 < T'.pl.psi0 1) (hψsmall : T'.pl.psi0 1 ≤ 1 / 100)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (dR : ReducedSystem.Dressing) (sv σv : ℝ)
    (heps : ∀ r, |dR.ε₁ r| ≤ 0.0015 ∧ |dR.ε₂ r| ≤ 0.0015 ∧ |dR.ε₃ r| ≤ 0.0015)
    (hΛ : ∀ r, |dR.Λ r| ≤ 0.00032)
    (hηd : ∀ r, |dR.ηadd r| ≤ 0.002) (hsv : 0 < sv)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
      T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
      (T'.pl.zOf 0) 0
      (T'.pl.slow 0 t₁))
    (hctl : ∀ σ ∈ Icc 0 (T'.pl.slow 0 t₁), T'.pl.ψ (T'.pl.ofSlow 0 σ) =
      T'.pl.psi0 1 * ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv (fun s' ↦
        T'.pl.childC 0 (T'.pl.ofSlow 0 s')) σ)
    (hσv : σv ∈ Icc (1.3965 : ℝ) 1.4112)
    (hCsv : (T'.pl.zOf 0 sv).C = T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1))
    (hΦsv1 : 1 ≤ (T'.pl.zOf 0 sv).Φ)
    (hσt : ReducedSystem.dressedCoastSigma (T'.pl.psi0 1) dR sv (T'.pl.zOf 0 sv) ≤ 1.4112)
    (ℓ Cmax Φmax : ℝ) (hCmax : 1 + 1.4179 * ℓ + 0.6765 * ℓ ^ 2 ≤ Cmax)
    (hΦmax : 1.4136 + 1.353 * ℓ ≤ Φmax)
    (Sg : ℝ) (hSg : Sg ∈ Icc sv (T'.pl.slow 0 t₁)) (hΔ : Sg - sv ≤ ℓ)
    (hcap7 : ∀ s ∈ Icc sv Sg, |(T'.pl.zOf 0 s).C| ≤ 7) :
    ∀ s ∈ Icc sv Sg, (T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ (T'.pl.zOf 0 s).C ∧
      (T'.pl.zOf 0 s).C ≤ Cmax) ∧
      (1 ≤ (T'.pl.zOf 0 s).Φ ∧ (T'.pl.zOf 0 s).Φ ≤ Φmax) := by
  have htanpos : 0 < Real.tan (T'.pl.psi0 1) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hψpos (by linarith [Real.pi_gt_three])
  have hCv0 : 0 < T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) := div_pos hψpos htanpos
  have hCv1 : T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ 1 := by
    rw [div_le_one htanpos]
    have := Real.lt_tan (x := T'.pl.psi0 1) hψpos (by linarith [Real.pi_gt_three]); linarith
  have hD : 0 < c.D ∧ c.D ≤ 1.60 := ⟨c.pos, by have := c.le; simpa [Tower.flatScheme] using this⟩
  have hΦsv2 : (T'.pl.zOf 0 sv).Φ ≤ 1.4136 :=
    base_drive_ring_s_cyl_5_aux_PhiSv T' hψpos hψsmall dR sv hΛ hηd hCsv hσt
  intro s hs
  rcases eq_or_lt_of_le hSg.1 with hEq | hlt
  · have : s = sv := le_antisymm (hEq ▸ hs.2) hs.1
    rw [this]
    exact ⟨⟨by rw [hCsv], by rw [hCsv]; nlinarith [sq_nonneg ℓ]⟩, ⟨hΦsv1, by linarith⟩⟩
  have hyc : ContinuousOn (T'.pl.zOf 0) (Icc sv Sg) := hsol.1.mono (Icc_subset_Icc hsv.le hSg.2)
  have hyd : ∀ r ∈ Ioo sv Sg, HasDerivAt (T'.pl.zOf 0)
      (ReducedSystem.dressedRsField (T'.pl.psi0 1) dR r
        (ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv (fun s' ↦
          T'.pl.childC 0 (T'.pl.ofSlow 0 s')) r) (T'.pl.zOf 0 r)) r := by
    intro r hr
    have h := hsol.2 r ⟨hsv.trans hr.1, hr.2.trans_le hSg.2⟩
    have e : T'.pl.ψ (T'.pl.ofSlow 0 r) / T'.pl.psi0 1 =
        ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv (fun s' ↦
          T'.pl.childC 0 (T'.pl.ofSlow 0 s')) r := by
      grind
    simp only [e] at h
    exact h
  have hCfun : ∀ r ∈ Icc sv Sg, (fun s' ↦ T'.pl.childC 0 (T'.pl.ofSlow 0 s')) r =
      (T'.pl.zOf 0 r).C := fun r _ ↦ rfl
  have hmon := Tower.dressed_post_monotone (T'.pl.psi0 1) σv c.D sv Sg hψpos (by linarith)
      (by linarith [hσv.1]) dR heps hΛ hηd
    (T'.pl.zOf 0 sv) (by rw [hCsv]; exact hCv0) (by rw [hCsv]; exact hCv1) hΦsv1
      (T'.pl.zOf 0) rfl hyc
    (fun s' ↦ T'.pl.childC 0 (T'.pl.ofSlow 0 s')) hCfun hyd
  have hfloor : ∀ r ∈ Icc sv Sg, T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ (T'.pl.zOf 0 r).C :=
    fun r hr ↦ hCsv ▸ (hmon r hr).1
  have hcapL := Tower.dressed_post_cap (T'.pl.psi0 1) σv c.D sv Sg hψpos (by linarith)
      ⟨by linarith [hσv.1], hσv.2⟩ hD hsv hlt dR
    heps hΛ hηd (T'.pl.zOf 0) hyc (fun s' ↦ T'.pl.childC 0 (T'.pl.ofSlow 0 s')) hCfun
      hyd hfloor hcap7
  obtain ⟨hΦ3, h3⟩ := hcapL s hs
  rw [hCsv] at h3
  have hd0 : 0 ≤ s - sv := by linarith [hs.1]
  have hd1 : s - sv ≤ ℓ := by linarith [hs.2]
  have hp1 : ((T'.pl.zOf 0 sv).Φ + 0.0043) * (s - sv) ≤ 1.4179 * ℓ :=
    mul_le_mul (by linarith) hd1 hd0 (by norm_num)
  have hp2 : (s - sv) ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hd0 hd1 2
  refine ⟨⟨hfloor s hs, by nlinarith [hCv1, hp1, hp2, h3]⟩, ?_, ?_⟩
  · linarith [(hmon s hs).2]
  · have : 1.353 * (s - sv) ≤ 1.353 * ℓ := by nlinarith
    linarith

/-- Curvature and flux bounds on the whole post-crossing stretch, with the a priori bound `|C| ≤ 7`
obtained by continuity. -/
theorem zOf_post_bounds {g : RingGeom} {Pr : Profiles} {b : RingBaseParams g}
    (T' : TowerData g b.kapC Pr) (hψpos : 0 < T'.pl.psi0 1) (hψsmall : T'.pl.psi0 1 ≤ 1 / 100)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (dR : ReducedSystem.Dressing) (sv σv : ℝ)
    (heps : ∀ r, |dR.ε₁ r| ≤ 0.0015 ∧ |dR.ε₂ r| ≤ 0.0015 ∧ |dR.ε₃ r| ≤ 0.0015)
    (hΛ : ∀ r, |dR.Λ r| ≤ 0.00032)
    (hηd : ∀ r, |dR.ηadd r| ≤ 0.002) (hsv : 0 < sv)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
      T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
      (T'.pl.zOf 0) 0
      (T'.pl.slow 0 t₁))
    (hctl : ∀ σ ∈ Icc 0 (T'.pl.slow 0 t₁), T'.pl.ψ (T'.pl.ofSlow 0 σ) =
      T'.pl.psi0 1 * ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv (fun s' ↦
        T'.pl.childC 0 (T'.pl.ofSlow 0 s')) σ)
    (hσv : σv ∈ Icc (1.3965 : ℝ) 1.4112)
    (hCsv : (T'.pl.zOf 0 sv).C = T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1))
    (hΦsv1 : 1 ≤ (T'.pl.zOf 0 sv).Φ)
    (hσt : ReducedSystem.dressedCoastSigma (T'.pl.psi0 1) dR sv (T'.pl.zOf 0 sv) ≤ 1.4112)
    (ℓ Cmax Φmax : ℝ) (hCmax : 1 + 1.4179 * ℓ + 0.6765 * ℓ ^ 2 ≤ Cmax)
    (hΦmax : 1.4136 + 1.353 * ℓ ≤ Φmax)
    (hC7 : Cmax ≤ 6.97) (hsvS : sv ≤ T'.pl.slow 0 t₁) (hΔ : T'.pl.slow 0 t₁ - sv ≤ ℓ) :
    ∀ s ∈ Icc sv (T'.pl.slow 0 t₁), (T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ (T'.pl.zOf 0 s).C ∧
      (T'.pl.zOf 0 s).C ≤ Cmax) ∧
      (1 ≤ (T'.pl.zOf 0 s).Φ ∧ (T'.pl.zOf 0 s).Φ ≤ Φmax) := by
  have htanpos : 0 < Real.tan (T'.pl.psi0 1) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hψpos (by linarith [Real.pi_gt_three])
  have hCv0 : 0 < T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) := div_pos hψpos htanpos
  have hCv1 : T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ 1 := by
    rw [div_le_one htanpos]
    have := Real.lt_tan (x := T'.pl.psi0 1) hψpos (by linarith [Real.pi_gt_three]); linarith
  set S : ℝ := T'.pl.slow 0 t₁
  set f : ℝ → ℝ := fun σ ↦ (T'.pl.zOf 0 σ).C with hf
  have hcont : ContinuousOn f (Icc sv S) :=
    ((continuous_apply 0).comp_continuousOn hsol.1).mono (Icc_subset_Icc hsv.le le_rfl)
  have hstepΦ : ∀ x ∈ Icc sv S, x - sv ≤ ℓ → (∀ s ∈ Icc sv x, |f s| ≤ 7) →
      ∀ s ∈ Icc sv x, (T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ (T'.pl.zOf 0 s).C ∧
        (T'.pl.zOf 0 s).C ≤ Cmax) ∧
        (1 ≤ (T'.pl.zOf 0 s).Φ ∧ (T'.pl.zOf 0 s).Φ ≤ Φmax) :=
    fun x hx hxΔ h7 ↦ zOf_post_bounds_of_abs_le T' hψpos hψsmall c t₁ dR sv σv heps hΛ hηd hsv
      hsol hctl hσv hCsv
      hΦsv1 hσt ℓ Cmax Φmax hCmax hΦmax x hx hxΔ h7
  have hstep : ∀ x ∈ Icc sv S, x - sv ≤ ℓ → (∀ s ∈ Icc sv x, |f s| ≤ 7) →
      ∀ s ∈ Icc sv x, T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ f s ∧ f s ≤ Cmax :=
    fun x hx hxΔ h7 s hs ↦ (hstepΦ x hx hxΔ h7 s hs).1
  set Sset : Set ℝ := {x | ∀ s ∈ Icc sv S, |f (min s x)| ≤ 7} with hSset
  have hSB : ∀ x ∈ Icc sv S, x ∈ Sset → ∀ s ∈ Icc sv x, |f s| ≤ 7 := by
    intro x hx hxS s hs
    have := hxS s ⟨hs.1, hs.2.trans hx.2⟩
    rwa [min_eq_left hs.2] at this
  have hclosed : IsClosed (Sset ∩ Icc sv S) := by
    have hrepr : Sset ∩ Icc sv S = ⋂ s ∈ Icc sv S,
        (Icc sv S ∩ (fun x ↦ |f (min s x)|) ⁻¹' Iic 7) := by
      ext x; simp only [hSset, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩ s hs; exact ⟨h2, h1 s hs⟩
      · intro h
        have h0 : sv ∈ Icc sv S := ⟨le_rfl, hsvS⟩
        exact ⟨fun s hs ↦ (h s hs).2, (h sv h0).1⟩
    rw [hrepr]
    refine isClosed_biInter fun s hs ↦ ?_
    have hc : ContinuousOn (fun x ↦ |f (min s x)|) (Icc sv S) :=
      (hcont.comp (continuous_const.min continuous_id).continuousOn
        (fun x hx ↦ ⟨le_min hs.1 (And.left hx), (min_le_right s x).trans (And.right hx)⟩)).abs
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsvS' : sv ∈ Sset := by
    intro s hs
    rw [min_eq_right hs.1, hf]
    change |(T'.pl.zOf 0 sv).C| ≤ 7
    rw [hCsv, abs_of_pos hCv0]; linarith
  have hopen : ∀ x ∈ Sset ∩ Ico sv S, Sset ∈ 𝓝[>] x := by
    rintro x ⟨hxS, hx⟩
    have hx' : x ∈ Icc sv S := ⟨hx.1, hx.2.le⟩
    have hB := hSB x hx' hxS
    have hgood : ∀ s ∈ Icc sv x, |f s| ≤ 6.97 := by
      intro s hs
      obtain ⟨h1, h2⟩ := hstep x hx' (by linarith [hx.2]) hB s hs
      rw [abs_le]; constructor <;> linarith
    have hfx : |f x| < 7 := lt_of_le_of_lt (hgood x ⟨hx.1, le_rfl⟩) (by norm_num)
    have hcx : ContinuousWithinAt (fun y ↦ |f y|) (Icc sv S) x := (hcont x hx').abs
    have hev : ∀ᶠ u in 𝓝[Icc sv S] x, |f u| < 7 := hcx (Iio_mem_nhds hfx)
    have hev' : ∀ᶠ u in 𝓝[>] x, u ∈ Icc sv S ∧ |f u| < 7 := by
      have hsubI : Ioo x S ⊆ Icc sv S := fun u hu ↦ ⟨hx.1.trans hu.1.le, hu.2.le⟩
      have h3 : ∀ᶠ u in 𝓝[Ioo x S] x, |f u| < 7 := hev.filter_mono (nhdsWithin_mono _ hsubI)
      have h4 : 𝓝[>] x = 𝓝[Ioo x S] x := (nhdsWithin_Ioo_eq_nhdsGT hx.2).symm
      rw [h4]
      filter_upwards [h3, self_mem_nhdsWithin] with u hu hu'
      exact ⟨hsubI hu', hu⟩
    obtain ⟨δ, hδ, hδprop⟩ : ∃ δ > 0, ∀ u, x < u → u < x + δ → u ∈ Icc sv S ∧ |f u| < 7 := by
      rcases (mem_nhdsGT_iff_exists_Ioo_subset.1 hev') with ⟨y, hy, hsub⟩
      exact ⟨y - x, by linarith [mem_Ioi.1 hy], fun u h1 h2 ↦
          hsub (show u ∈ Ioo x y from ⟨h1, by linarith⟩)⟩
    have hIoo : Ioo x (x + δ) ⊆ Sset := by
      intro u hu s hs
      by_cases hsx : s ≤ x
      · have : min s u = s := min_eq_left (hsx.trans hu.1.le)
        rw [this]; exact hB s ⟨hs.1, hsx⟩
      · push Not at hsx
        have hm1 : x < min s u := lt_min hsx hu.1
        have hm2 : min s u < x + δ := (min_le_right s u).trans_lt hu.2
        exact ((hδprop _ hm1 hm2).2).le
    exact mem_of_superset (Ioo_mem_nhdsGT (by linarith)) hIoo
  have hall := hclosed.Icc_subset_of_forall_mem_nhdsWithin hsvS' hopen
  have hS7 := hSB S ⟨hsvS, le_rfl⟩ (hall ⟨hsvS, le_rfl⟩)
  exact hstepΦ S ⟨hsvS, le_rfl⟩ hΔ hS7

/-- The realized flat control along the base run agrees with an extended one, which has derivative
at most 25 in size. -/
theorem base_dpsi_of_small_ring_s_cyl_5_aux_key {g : RingGeom} {Pr : Profiles}
    {b : RingBaseParams g}
    (T' : TowerData g b.kapC Pr) (hψpos : 0 < T'.pl.psi0 1) (hψsmall : T'.pl.psi0 1 ≤ 1 / 100)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ) (dR : ReducedSystem.Dressing) (sv σv : ℝ)
    (hdR : dR.IsC1)
    (hΛ : ∀ r, |dR.Λ r| ≤ 0.00032) (hηd : ∀ r, |dR.ηadd r| ≤ 0.002) (hsv : 0 < sv)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
      T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
      (T'.pl.zOf 0) 0
      (T'.pl.slow 0 t₁))
    (hZ : 0.007029 ≤ flatZ)
    (hXc : sv ≤ T'.pl.slow 0 t₁ → 1 ≤ sv ∧ (T'.pl.zOf 0 sv).C =
      T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ∧
      σv ∈ Icc (1.3965 : ℝ) 1.4112 ∧
      ∀ s ∈ Icc sv (T'.pl.slow 0 t₁), T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ (T'.pl.zOf 0 s).C ∧
      (T'.pl.zOf 0 s).C ≤ 6.97 ∧
        1 ≤ (T'.pl.zOf 0 s).Φ ∧ (T'.pl.zOf 0 s).Φ ≤ 4.3)
    (Cf gC Cext : ℝ → ℝ) (σv' : ℝ) (hCf : Cf = fun s' ↦ T'.pl.childC 0 (T'.pl.ofSlow 0 s'))
    (hg : gC = fun s ↦ (T'.pl.zOf 0 s).Φ + dR.η s (T'.pl.zOf 0 s).C)
    (hCext : Cext = fun s ↦ if s ≤ T'.pl.slow 0 t₁ then Cf s else
      max (T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1)) (Cf (T'.pl.slow 0 t₁) + gC (T'.pl.slow 0 t₁) *
          (s - T'.pl.slow 0 t₁)))
    (hσv' : σv' = if T'.pl.slow 0 t₁ < sv then 0 else σv) :
    (∀ σ, σ ≤ T'.pl.slow 0 t₁ → ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv' c.D sv Cext σ =
      ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv Cf σ) ∧
    ∀ σ ∈ Icc 0 (T'.pl.slow 0 t₁), ∃ p' : ℝ,
          HasDerivAt (ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv' c.D sv Cext) p' σ ∧
          |p'| ≤ 25 := by
  set S : ℝ := T'.pl.slow 0 t₁
  set m : ℝ := T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1)
  have htanpos : 0 < Real.tan (T'.pl.psi0 1) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hψpos (by linarith [Real.pi_gt_three])
  have hmpos : 0 < m := div_pos hψpos htanpos
  have hD : 1 / 5 ≤ c.D ∧ c.D ≤ 1.60 := by
    have h1 := c.lo; have h2 := c.le
    rw [Tower.flatScheme.u0_eq] at h1; rw [Tower.flatScheme.Dhi_eq] at h2
    exact ⟨by norm_num at h1 ⊢; linarith, h2⟩
  have hD' : 0 < c.D ∧ c.D ≤ 1.60 := ⟨by linarith [hD.1], hD.2⟩
  have hzC : ∀ s, (T'.pl.zOf 0 s).C = Cf s := fun s ↦ by subst hCf; rfl
  have hCext_le : ∀ s, s ≤ S → Cext s = Cf s := fun s hs ↦ by rw [hCext]; simp only [ite_eq_left hs]
  have hagree : ∀ σ, σ ≤ S → ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv' c.D sv Cext σ =
      ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv Cf σ := by
    intro σ hσ
    unfold ReducedSystem.flatRealizedControl
    by_cases hsv' : σ ≤ sv
    · rw [ite_eq_left hsv', ite_eq_left hsv']
    · have hσv : σv' = σv := by rw [hσv']; exact ite_eq_right (by push Not at hsv' ⊢; linarith)
      rw [ite_eq_right hsv', ite_eq_right hsv', hσv, hCext_le σ hσ]
  refine ⟨hagree, ?_⟩
  have hCd : ∀ s ∈ Ioo 0 S, HasDerivAt (fun s' ↦ (T'.pl.zOf 0 s').C) (gC s) s := by
    intro s hs
    have h := (hasDerivAt_pi.1 (hsol.2 s hs)) 0
    rw [hg]
    refine h.congr_deriv ?_
    simp [ReducedSystem.dressedRsField, ReducedSystem.Dressing.η, St.C, St.Φ]
  have hgb : ∀ s ∈ Icc sv S, 0 < gC s ∧ |gC s| ≤ 4.31 := by
    intro s hs
    have hsvS : sv ≤ S := hs.1.trans hs.2
    obtain ⟨-, -, -, hpost⟩ := hXc hsvS
    obtain ⟨hCm, hC7, hΦ1, hΦ4⟩ := hpost s hs
    have h1 : |dR.Λ s * (T'.pl.zOf 0 s).C| ≤ 0.00032 * 6.97 := by
      rw [abs_mul]
      exact mul_le_mul (hΛ s) (abs_le.2 ⟨by linarith [hmpos], hC7⟩) (abs_nonneg _) (by norm_num)
    have h2 := abs_le.mp h1
    have h3 := abs_le.mp (hηd s)
    rw [hg]; simp only [ReducedSystem.Dressing.η]
    constructor
    · linarith [h2.1, h3.1]
    · rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have hCext_d : ∀ s ∈ Icc sv S, HasDerivAt Cext (gC s) s := by
    intro s hs
    have hs0 : 0 < s := hsv.trans_le hs.1
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · have hev : Cext =ᶠ[𝓝 s] fun s' ↦ (T'.pl.zOf 0 s').C := by
        filter_upwards [Iic_mem_nhds hlt] with s' hs'
        rw [hCext_le s' hs', hzC]
      exact (hCd s ⟨hs0, hlt⟩).congr_of_eventuallyEq hev
    · have hsvS : sv ≤ S := heq ▸ hs.1
      have hS0' : 0 < S := heq ▸ hs0
      rw [heq]
      have hxc : ContinuousWithinAt (T'.pl.zOf 0) (Icc 0 S) S := hsol.1 S ⟨hS0'.le, le_rfl⟩
      have hL : HasDerivWithinAt (fun s' ↦ (T'.pl.zOf 0 s').C) (gC S) (Iic S) S := by
        have hdiff : DifferentiableOn ℝ (fun s' ↦ (T'.pl.zOf 0 s').C) (Ioo 0 S) := fun t ht ↦
          (hCd t ht).differentiableAt.differentiableWithinAt
        have hcont : ContinuousWithinAt (fun s' ↦ (T'.pl.zOf 0 s').C) (Ioo 0 S) S :=
          (((continuous_apply 0).continuousAt).comp_continuousWithinAt hxc).mono Ioo_subset_Icc_self
        have hmem : Ioo 0 S ∈ nhdsWithin S (Iio S) := Ioo_mem_nhdsLT hS0'
        refine hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hcont hmem ?_
        obtain ⟨-, -, -, hΛc, hηc⟩ := hdR
        have hgc : ContinuousWithinAt gC (Icc 0 S) S := by
          have hC : ContinuousWithinAt (fun s' ↦ (T'.pl.zOf 0 s').C) (Icc 0 S) S :=
            ((continuous_apply 0).continuousAt).comp_continuousWithinAt hxc
          have hΦ : ContinuousWithinAt (fun s' ↦ (T'.pl.zOf 0 s').Φ) (Icc 0 S) S :=
            ((continuous_apply 1).continuousAt).comp_continuousWithinAt hxc
          rw [hg]; simp only [ReducedSystem.Dressing.η]
          exact hΦ.add (((hΛc.continuous.continuousAt).continuousWithinAt.mul hC).add
            (hηc.continuous.continuousAt).continuousWithinAt)
        have h1 : Filter.Tendsto gC (nhdsWithin S (Iio S)) (nhds (gC S)) := by
          have h2 := (hgc.mono Ioo_subset_Icc_self).tendsto
          rwa [nhdsWithin_Ioo_eq_nhdsLT hS0'] at h2
        refine h1.congr' ?_
        filter_upwards [hmem] with t ht using ((hCd t ht).deriv).symm
      have hL' : HasDerivWithinAt Cext (gC S) (Iic S) S :=
        hL.congr (fun s' hs' ↦ by rw [hCext_le s' hs', hzC]) (by rw [hCext_le S le_rfl, hzC])
      have hmS : m ≤ Cf S := by rw [← hzC]; exact ((hXc hsvS).2.2.2 S ⟨hsvS, le_rfl⟩).1
      have hgS : 0 < gC S := (hgb S ⟨hsvS, le_rfl⟩).1
      have hR0 : HasDerivAt (fun s' ↦ Cf S + gC S * (s' - S)) (gC S) S := by cas
      have hR' : HasDerivWithinAt Cext (gC S) (Ici S) S := by
        refine hR0.hasDerivWithinAt.congr (fun s' hs' ↦ ?_) ?_
        · rcases eq_or_lt_of_le (show S ≤ s' from hs') with h | h
          · rw [← h, hCext_le S le_rfl, sub_self, mul_zero, add_zero]
          · rw [hCext]; simp only [ite_eq_right (not_le.2 h)]
            exact max_eq_right (by nlinarith [hmS, hgS, h, mul_pos hgS (sub_pos.2 h)])
        · rw [hCext_le S le_rfl, sub_self, mul_zero, add_zero]
      exact (hL'.union hR').hasDerivAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  intro s hs
  rcases lt_or_ge s sv with hlt | hge
  · obtain ⟨h1, h2, h3⟩ := Tower.dressed_pre_slope (T'.pl.psi0 1) σv' c.D sv hZ Cext s hlt
    exact ⟨_, h1, by rw [abs_of_nonneg h2]; linarith⟩
  · have hsvS : sv ≤ S := hge.trans hs.2
    have hσ : σv' = σv := by rw [hσv']; exact ite_eq_right (not_lt.2 hsvS)
    obtain ⟨hsv1, -, hσI, _⟩ := hXc hsvS
    have hsI : s ∈ Icc sv S := ⟨hge, hs.2⟩
    have hCd' := hCext_d s hsI
    obtain ⟨hgpos, hgabs⟩ := hgb s hsI
    have hflo : T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ Cext s := by grind
    have hcap7 : Cext s ≤ 7 := by
      rw [hCext_le s hs.2, ← hzC s]
      exact (((hXc hsvS).2.2.2 s hsI).2.1).trans (by norm_num)
    rw [hσ]
    rcases eq_or_lt_of_le hge with heq | hlt
    · subst heq
      exact ⟨0, Tower.dressed_slope_at_cross (T'.pl.psi0 1) σv c.D sv hψpos hψsmall hD'.1 hsv1 Cext
          (gC sv) hCd' hflo,
        by norm_num⟩
    · by_cases hsD : s = sv + c.D
      · rw [hsD] at hCd' hgabs hflo ⊢
        obtain ⟨p', h1, h2⟩ := Tower.dressed_slope_at_land (T'.pl.psi0 1) σv c.D sv hψpos hψsmall hD
            Cext (gC (sv + c.D)) 4.31
          hCd' hgabs hflo
        exact ⟨p', h1, h2.trans (by norm_num)⟩
      · obtain ⟨p', h1, h2⟩ := Tower.dressed_post_slope (T'.pl.psi0 1) σv c.D sv hψpos hψsmall
            ⟨by linarith [hσI.1], by linarith [hσI.2]⟩
          hD' hZ Cext s (gC s) 4.31 hlt hsD hCd' hgabs hflo hcap7
        exact ⟨p', h1, h2.trans (by norm_num)⟩

/-- The base shear stays below `3.3 √(κ_c A₀)` on the run. -/
theorem base_drive_ring_s_cyl_5_aux_Om0 {g : RingGeom} {Pr : Profiles} {Cg : ℝ → ℝ}
    {b : RingBaseParams g}
    (T₀ T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hψ₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), T₀.pl.ψ t' = 0)
    (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (dR : ReducedSystem.Dressing) (sv σv : ℝ)
    (heps : ∀ r, |dR.ε₁ r| ≤ 0.0015 ∧ |dR.ε₂ r| ≤ 0.0015 ∧ |dR.ε₃ r| ≤ 0.0015)
    (hΛ : ∀ r, |dR.Λ r| ≤ 0.00032)
    (hηd : ∀ r, |dR.ηadd r| ≤ 0.002) (hsv : 0 < sv)
    (hsol : ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
      T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
      (T'.pl.zOf 0) 0
      (T'.pl.slow 0 t₁))
    {w : ℝ} (hinit : T'.pl.zOf 0 0 = rsInit (T'.pl.psi0 1) 0 (T'.pl.growth 1 (T'.pl.manStart 1))
      (w * T'.pl.growth 1 (T'.pl.manStart 1)))
    (hctl : ∀ σ ∈ Icc 0 (T'.pl.slow 0 t₁), T'.pl.ψ (T'.pl.ofSlow 0 σ) =
      T'.pl.psi0 1 * ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv (fun s' ↦
        T'.pl.childC 0 (T'.pl.ofSlow 0 s')) σ)
    (hflat : ∀ σ ∈ Icc 0 (min (T'.pl.slow 0 t₁) sv),
      T'.pl.ψ (T'.pl.ofSlow 0 σ) / T'.pl.psi0 1 = flatControl σ)
    (hXc : sv ≤ T'.pl.slow 0 t₁ → sv ∈ Icc (1.8994 : ℝ) 1.9084 ∧ (T'.pl.zOf 0 sv).C =
      T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ∧
      σv ∈ Icc (1.3965 : ℝ) 1.4112 ∧ 1 ≤ (T'.pl.zOf 0 sv).Φ ∧
      ReducedSystem.dressedCoastSigma (T'.pl.psi0 1) dR sv (T'.pl.zOf 0 sv) ≤ 1.4112 ∧
      T'.pl.slow 0 t₁ - sv ≤ 1.65)
    (hS21 : T'.pl.slow 0 t₁ < sv → T'.pl.slow 0 t₁ ≤ 2.1) :
    ∀ s ∈ Icc 0 t₁, |T'.pl.Om0 s| ≤ 33 / 10 * Real.sqrt (b.kapC * T'.pl.base.A0) := by
  intro s hs
  obtain ⟨hψeq, hϖeq, -, -, hmsL, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψpos : 0 < T'.pl.psi0 1 := by rw [hψeq]; positivity
  have hψsmall : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψeq]; exact Tower.base_drive_aux_psi0_small
  have hϖ : 0 < T'.pl.varpiS 0 := by rw [hϖeq]; positivity
  have hκA : b.kapC * T'.pl.base.A0 = 1e5 := hB'.normalisation
  have hσpos : 0 < Real.sqrt (b.kapC * T'.pl.base.A0) := Real.sqrt_pos.2 (by rw [hκA]; norm_num)
  have hmsEq : T₀.pl.manStart 1 = T'.pl.manStart 1 := hag.1.2.2.2 (Or.inl le_rfl)
  have hms0 : 0 ≤ T'.pl.manStart 1 := by
    rw [hmsL]; exact div_nonneg T'.pl.base.firstFreeLength_pos.le (Real.sqrt_nonneg _)
  have hψwin : ∀ t', 0 ≤ t' → t' ≤ T'.pl.manStart 1 → T'.pl.ψ t' = 0 := by
    intro t' h0 ht'
    have h := hag.1.1 t' (by rw [hmsEq]; exact ht')
    rw [hψ₀ t' ⟨h0, by rw [hmsEq]; exact ht'⟩] at h
    exact h.symm
  have hOm_win : ∀ t', 0 ≤ t' → t' ≤ T'.pl.manStart 1 → T'.pl.Om0 t' = 0 := by
    intro t' h0 h1
    unfold Tower.TowerData.Om0
    have e : ∫ τ in (0 : ℝ)..t', Real.sin (T'.pl.ψ τ) = ∫ _ in (0 : ℝ)..t', (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le h0] at hτ
      show Real.sin (T'.pl.ψ τ) = 0
      rw [hψwin τ hτ.1 (hτ.2.trans h1), Real.sin_zero]
    rw [e, intervalIntegral.integral_zero, mul_zero]
  by_cases hwin : s ≤ T'.pl.manStart 1
  · rw [hOm_win s hs.1 hwin, abs_zero]; positivity
  push Not at hwin
  have hslow_eq : ∀ t, T'.pl.slow 0 t = T'.pl.varpiS 0 * (t - T'.pl.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ s, T'.pl.ofSlow 0 s = T'.pl.manStart 1 + s / T'.pl.varpiS 0 := fun s ↦ rfl
  set S : ℝ := T'.pl.slow 0 t₁
  set σ : ℝ := T'.pl.slow 0 s with hσdef
  have hσS : σ ≤ S := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hϖ.le
  have hσpos' : 0 < σ := mul_pos hϖ (by linarith)
  have hinv : T'.pl.ofSlow 0 σ = s := by rw [hσdef, hofSlow, hslow_eq]; field_simp; ring
  have hOmΦ : T'.pl.Om0 s = Real.sqrt (b.kapC * T'.pl.base.A0) * (T'.pl.zOf 0 σ).Φ := by
    have e : (T'.pl.zOf 0 σ).Φ = (T'.pl.Om0 (T'.pl.ofSlow 0 σ) - T'.pl.Om0 (T'.pl.manStart 1)) /
        Real.sqrt (b.kapC * T'.pl.Agrad 0 (T'.pl.manStart 1)) := by rfl
    rw [e, hinv, chain_drive_man_budget_aux_Agrad0, hOm_win _ hms0 le_rfl, sub_zero,
        mul_div_cancel₀ _ hσpos.ne']
  rw [hOmΦ, abs_mul, abs_of_pos hσpos, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hσpos.le
  rcases le_or_gt σ sv with hle | hgt
  · have hσ4 : σ ≤ 2.1 := by
      rcases lt_or_ge S sv with hSlt | hsvS
      · exact hσS.trans (hS21 hSlt)
      · exact hle.trans (((hXc hsvS).1.2).trans (by norm_num))
    have henv := base_drive_ring_s_cyl_5_aux_preEnv T' hB' t₁ dR sv heps hΛ hηd hsol hflat hinit σ
        hσpos' (by linarith)
      (le_min hσS hle) σ ⟨hσpos'.le, le_rfl⟩
    obtain ⟨⟨h0, h1⟩, -, -⟩ := henv
    rw [abs_of_nonneg h0]; nlinarith
  · have hsvS : sv ≤ S := hgt.le.trans hσS
    obtain ⟨hsv19, hCsv, hσI, hΦsv1, hσt, hΔ⟩ := hXc hsvS
    have hsv1 : 1 ≤ sv := by linarith [hsv19.1]
    have hD' : 0 < c.D ∧ c.D ≤ 1.60 := ⟨c.pos, by have := c.le; simpa [Tower.flatScheme] using this⟩
    have hΦsv2 : (T'.pl.zOf 0 sv).Φ ≤ 1.4136 :=
      base_drive_ring_s_cyl_5_aux_PhiSv T' hψpos hψsmall dR sv hΛ hηd hCsv hσt
    have hcapΦ := zOf_post_bounds T' hψpos hψsmall c t₁ dR sv σv heps hΛ hηd hsv hsol
        hctl hσI hCsv hΦsv1
      hσt 1.65 5.5 3.7 (by norm_num) (by norm_num) (by norm_num) hsvS hΔ
    have hσlt : sv < S := hgt.trans_le hσS
    have hyc : ContinuousOn (T'.pl.zOf 0) (Icc sv S) := hsol.1.mono (Icc_subset_Icc hsv.le le_rfl)
    have hyd : ∀ r ∈ Ioo sv S, HasDerivAt (T'.pl.zOf 0)
        (ReducedSystem.dressedRsField (T'.pl.psi0 1) dR r
          (ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv (fun s' ↦
            T'.pl.childC 0 (T'.pl.ofSlow 0 s')) r) (T'.pl.zOf 0 r)) r := by
      intro r hr
      have h := hsol.2 r ⟨hsv.trans hr.1, hr.2⟩
      have e : T'.pl.ψ (T'.pl.ofSlow 0 r) / T'.pl.psi0 1 =
          ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv (fun s' ↦
            T'.pl.childC 0 (T'.pl.ofSlow 0 s')) r := by
        rw [hctl r ⟨(hsv.trans hr.1).le, hr.2.le⟩, mul_div_cancel_left₀ _ hψpos.ne']
      simp only [e] at h
      exact h
    have hclock := Tower.dressed_post_clock (T'.pl.psi0 1) σv c.D sv S hψpos hψsmall
        ⟨by linarith [hσI.1], hσI.2⟩ hD' hsv1 hσlt dR
      heps hΛ hηd (T'.pl.zOf 0) hyc (fun s' ↦ T'.pl.childC 0 (T'.pl.ofSlow 0 s')) (fun _ _ ↦ rfl)
        hyd hCsv ⟨hΦsv1, by linarith⟩
      (fun r hr ↦ ((hcapΦ r hr).1.2).trans (by norm_num)) σ ⟨hgt.le, hσS⟩
    have hΦ1 := ((hcapΦ σ ⟨hgt.le, hσS⟩).2).1
    rw [abs_of_nonneg (by linarith)]
    linarith

end EulerBlowup.Ring.Tower
