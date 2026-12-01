/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Evolution.StageLaws.LocalStepCore.Repack
import BoussinesqBlowup.Original.Kit.Bootstrap
import BoussinesqBlowup.Original.Layer.Propagator
import BoussinesqBlowup.Original.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.Original.StageStep.NextStage.ChildLayer.Hypotheses
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.CovectorRates

public import BoussinesqBlowup.Original.Tower.Gluing
import BoussinesqBlowup.Original.TowerData.Base
import BoussinesqBlowup.Original.TowerData.Threshold
import CAS.CEGA
public import BoussinesqBlowup.Original.Evolution.StageLaws.Laws
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The base tower and its reduced equation

Builds the base of the tower, the temperature `baseTheta0`, the background `baseBg`, the first layer
`baseP1` and its kinematics `baseKin`, whose amplitude propagator is the hyperbolic rotation
`hypRot`, and assembles them into `baseTower`. On a base run the base layer feels no strain
(`base_drive_Strue_zero`, from `BoussinesqBlowup.Evolution.StageLaws.LocalStepCore.Repack`) and the
cross level stays `1` (`base_drive_level`), so the base stage follows the reduced equation with the
flat control (`base_reduced`). It also defines the drive records `BaseDrive`, reaches the crossing
under the undressed windows (`base_sv_window`) and splits every base run into one that has crossed
and one that has not (`base_cross_dichotomy`).
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- The step facts of the base stage, the shared core `StepFactsCore` of the step facts at stage
`0`. -/
abbrev BaseStepFacts {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (βnext : ℝ)
    (c : ControlMember flatScheme) (t₀ : ℝ) (Γ : Evolution.Tower.StepConsts 0) : Prop :=
  Evolution.Tower.StepFactsCore T T' 0 βnext c t₀ Γ

/-- The drive records of a base run up to `t₁`: the stage drive, the stirrer angle and speed bounds,
the base vorticity at most `3.3 sqrt (κ A0)`, the child's wave vector length in
`[1/sqrt 2, 8/psi0 1]`, and an end within slow time `4` of the manoeuvre start. -/
@[expose] def BaseDrive {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr) (t₁ : ℝ) : Prop :=
  (∀ s ∈ Icc 0 t₁, StageDrive T₀ T' 0 s ∧ |T'.ψ s| ≤ 1 / 4 + 2 * T'.psi0Sched 1 ∧
    (DifferentiableAt ℝ T'.ψ s ∧ |deriv T'.ψ s| ≤ 1) ∧
    |T'.Om0 s| ≤ 33 / 10 * Real.sqrt (κ * T'.base.A0) ∧
    ((2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.xiN 1 s‖ ∧ ‖T'.xiN 1 s‖ ≤ 8 / T'.psi0 1)) ∧
  t₁ ≤ T'.manStart 1 + 4 / T'.varpiS 0

/-- The hyperbolic rotation `cosh a · id + sinh a · ampGen 1 1`, the amplitude propagator of a layer
growing freely at a constant rate. -/
@[expose] def hypRot (a : ℝ) : R2 →L[ℝ] R2 :=
  Real.cosh a • ContinuousLinearMap.id ℝ R2 + Real.sinh a • ampGen 1 1

/-- The base temperature at rest, `Theta0 sin (N0 x_1) χ0 (x)`. -/
@[expose] def baseTheta0 (b : BaseParams) (Pr : Profiles) (x : R2) : ℝ :=
  b.Theta0 * Real.sin (inner ℝ (b.N0 • frameE2 0) x) * Pr.χ0 (rot (-0) x)

/-- The background of layer 1 in the base tower: no stirrer, no velocity and no vorticity, and the
base temperature at rest. -/
@[expose] def baseBg (b : BaseParams) (Pr : Profiles) (τ : ℝ) : Background :=
  ⟨0, τ, fun _ ↦ 0, fun _ _ ↦ 0, fun _ x ↦ baseTheta0 b Pr x, fun _ _ ↦ 0, 0, 0, Or.inl rfl⟩

/-- The parameters of layer 1: `β = 1/80`, `Λ = 0`, the base steering `0.45 / sqrt 2` and units
`κ A0`. -/
@[expose] def baseP1 (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) : LayerParams :=
  ⟨1 / 80, 0, 0.45 / Real.sqrt 2, κ * b.A0, by norm_num, le_rfl,
    mul_pos hκ (lt_of_lt_of_le one_pos b.A0_ge)⟩

/-- Truncated transport by the zero velocity is zero. -/
theorem baseKin_phase_aux_truncField_zero (k l : ℕ) (t : ℝ) (G : Analysis.Poly l) :
    Analysis.truncField k l (fun (_ : ℝ) (_ : R2) ↦ (0 : R2)) t G = 0 := by
  have hv : ∀ (m : Fin 2) (p q : ℕ), Analysis.vjet (fun _ : R2 ↦ (0 : R2)) m p q = 0 := by
    intro m p q
    unfold Analysis.vjet Analysis.mixedPartial
    have : (fun _ : R2 ↦ (0 : R2) m) = fun _ ↦ (0 : ℝ) := by funext _; rfl
    rw [this, Analysis.iterPartial_zero]
  have ht : ∀ (m : Fin 2) (p q : ℕ), Analysis.truncJet k (fun _ : R2 ↦ (0 : R2)) m p q = 0 := by
    intro m p q; unfold Analysis.truncJet; rw [hv]; simp
  funext ij
  unfold Analysis.truncField Analysis.Poly.ofFn
  simp [ht]

/-- On the base background the initial phase datum, constant in time, is a transported phase. -/
theorem baseKin_phase (b : BaseParams) (Pr : Profiles) (τ : ℝ) (M : ℕ) :
    IsTransportedPhase (baseBg b Pr τ) M (fun _ ↦ phaseDatum (baseBg b Pr τ) M) := by
  refine ⟨fun t _ ↦ ?_, rfl⟩
  have h0 : Analysis.truncField M M (baseBg b Pr τ).U t (phaseDatum (baseBg b Pr τ) M) = 0 :=
    baseKin_phase_aux_truncField_zero M M t _
  rw [h0]
  exact hasDerivWithinAt_const _ _ _

/-- On the base background the identity is the linear propagator. -/
theorem baseKin_flow (b : BaseParams) (Pr : Profiles) (τ : ℝ) :
    IsLinPropagator (fun t ↦ (baseBg b Pr τ).D t) (Icc 0 τ) (fun _ _ ↦
      ContinuousLinearMap.id ℝ R2) := by
  refine ⟨fun _ _ ↦ rfl, fun s _ t _ ↦ ?_⟩
  have hD : (baseBg b Pr τ).D t = 0 := by
    change fderiv ℝ (fun _ : R2 ↦ (0 : R2)) 0 = 0
    exact fderiv_const_apply _
  rw [hD, ContinuousLinearMap.zero_comp]
  exact hasDerivWithinAt_const _ _ _

/-- Rotation by `-0` is the identity. -/
private theorem baseKin_prop_aux_rot0 (x : R2) : rot (-0) x = x := by
  unfold rot; ext i; fin_cases i <;> simp [e]

/-- The base temperature at rest in coordinates. -/
private theorem baseKin_prop_aux_theta (b : BaseParams) (Pr : Profiles) :
    baseTheta0 b Pr = fun x ↦ b.Theta0 * Real.sin (b.N0 * x 1) * Pr.χ0 x := by
  funext x
  unfold baseTheta0
  rw [baseKin_prop_aux_rot0]
  congr 2
  simp [frameE2, e, inner_smul_left, EuclideanSpace.inner_single_left]

/-- The base background has temperature gradient `Theta0 N0 e_1` at the origin. -/
private theorem baseKin_prop_aux_G (b : BaseParams) (Pr : Profiles) (τ t : ℝ) :
    (baseBg b Pr τ).G t = (b.Theta0 * b.N0) • e 1 := by
  have hχ := Pr.hχ
  have hχ1 : Pr.χ0 0 = 1 := hχ.one_on_core 0 (by simp)
  let f : R2 → ℝ := fun x ↦ b.Theta0 * Real.sin (b.N0 * x 1)
  have h1 : HasFDerivAt (fun x : R2 ↦ x 1) (EuclideanSpace.proj (𝕜 := ℝ)
      (1 : Fin 2) : R2 →L[ℝ] ℝ) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt
  have hf : HasFDerivAt f (b.Theta0 • Real.cos (b.N0 * (0 : R2) 1) • b.N0 •
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ)) 0 :=
    ((h1.const_mul b.N0).sin).const_mul b.Theta0
  have hg : HasFDerivAt Pr.χ0 (fderiv ℝ Pr.χ0 0) 0 :=
    (hχ.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hprod := hf.mul hg
  have hf0 : f 0 = 0 := by simp [f]
  have hTh : (baseBg b Pr τ).Th t = f * Pr.χ0 := by
    change (fun x ↦ baseTheta0 b Pr x) = _; rw [baseKin_prop_aux_theta]; rfl
  have hpd : ∀ i : Fin 2, pd i ((baseBg b Pr τ).Th t) 0 = (b.Theta0 * b.N0) * (e i : R2) 1 := by
    intro i
    unfold pd; rw [hTh, hprod.fderiv]
    simp [hf0, hχ1, f]; ring
  unfold Background.G
  rw [hpd 0, hpd 1]
  ext i; fin_cases i <;> simp [e]

/-- The unit wave vector of the constant phase datum is `e_0`. -/
private theorem baseKin_prop_aux_xiN (b : BaseParams) (Pr : Profiles) (τ : ℝ) (M : ℕ)
    (hM : 1 ≤ M) (t : ℝ) :
    xiN (fun _ ↦ phaseDatum (baseBg b Pr τ) M) t = e 0 := by
  have hseed : (baseBg b Pr τ).seedDir = e 0 := by
    unfold Background.seedDir Background.e1' Background.e2'
    change frameE1 0 - (0 : ℝ) • frameE2 0 = e 0
    simp [frameE1, e]
  unfold xiN phaseDatum
  rw [hseed]
  unfold Analysis.Poly.linVec
  rw [Analysis.jet_linForm, Analysis.jet_linForm]
  ext i; fin_cases i <;> simp [e, hM]

/-- On the base background the amplitude coefficients are `a = b = 1` and the rate is `sqrt (κ A0)`.
-/
private theorem baseKin_prop_aux_coef (κ : ℝ) (b : BaseParams) (Pr : Profiles) (τ : ℝ) (M : ℕ)
    (hM : 1 ≤ M) (t : ℝ) :
    aCoef (baseBg b Pr τ) (fun _ ↦ phaseDatum (baseBg b Pr τ) M) t = 1 ∧
    bCoef (fun _ ↦ phaseDatum (baseBg b Pr τ) M) t = 1 ∧ (baseBg b Pr τ).sigma κ =
      Real.sqrt (κ * b.A0) := by
  have hN0 := b.N0_pos
  have hA0 : 0 < b.A0 := lt_of_lt_of_le one_pos b.A0_ge
  have hΘN : b.Theta0 * b.N0 = -b.A0 := by unfold BaseParams.Theta0; field_simp
  have hAflat : (baseBg b Pr τ).Aflat = b.A0 := by
    unfold Background.Aflat; rw [baseKin_prop_aux_G, hΘN, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos hA0]
    simp [e, PiLp.norm_single]
  refine ⟨?_, ?_, ?_⟩
  · unfold aCoef
    rw [baseKin_prop_aux_xiN b Pr τ M hM, baseKin_prop_aux_G, hΘN, hAflat]
    have h1 : inner ℝ (perp (e 0 : R2)) ((-b.A0) • (e 1 : R2)) = -b.A0 := by
      simp [perp, e, inner_smul_right]
    have h2 : ‖(e 0 : R2)‖ = 1 := by simp [e, PiLp.norm_single]
    rw [h1, h2]; field_simp
  · unfold bCoef; rw [baseKin_prop_aux_xiN b Pr τ M hM]; simp [e]
  · unfold Background.sigma; rw [hAflat]

/-- The derivative of `hypRot (σ (t - s))` in `t`. -/
theorem baseKin_prop_aux_hypRot (σ s t : ℝ) :
    HasDerivAt (fun τ' ↦ hypRot (σ * (τ' - s)))
      ((σ • ampGen 1 1).comp (hypRot (σ * (t - s)))) t := by
  have hlin : HasDerivAt (fun τ' : ℝ ↦ σ * (τ' - s)) σ t := by cas
  have hc := (Real.hasDerivAt_cosh _).comp t hlin
  have hs := (Real.hasDerivAt_sinh _).comp t hlin
  have h := (hc.smul_const (ContinuousLinearMap.id ℝ R2)).add (hs.smul_const (ampGen 1 1))
  refine h.congr_deriv ?_
  ext v i
  fin_cases i <;> simp [hypRot, ampGen, e] <;> ring

/-- On the base background the hyperbolic rotations `hypRot (sqrt (κ A0) (t - s))` are the amplitude
propagator. -/
theorem baseKin_prop (κ : ℝ) (b : BaseParams) (Pr : Profiles) (τ : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    IsLinPropagator (fun t ↦ (baseBg b Pr τ).sigma κ •
        ampGen (aCoef (baseBg b Pr τ) (fun _ ↦ phaseDatum (baseBg b Pr τ) M) t)
          (bCoef (fun _ ↦ phaseDatum (baseBg b Pr τ) M) t))
      (Icc 0 τ) (fun t s ↦ hypRot (Real.sqrt (κ * b.A0) * (t - s))) := by
  refine ⟨fun s _ ↦ ?_, fun s _ t _ ↦ ?_⟩
  · show hypRot (Real.sqrt (κ * b.A0) * (s - s)) = ContinuousLinearMap.id ℝ R2
    rw [sub_self, mul_zero]; ext v i; fin_cases i <;> simp [hypRot]
  · obtain ⟨ha, hb, hσ⟩ := baseKin_prop_aux_coef κ b Pr τ M hM t
    rw [ha, hb, hσ]
    exact (baseKin_prop_aux_hypRot _ s t).hasDerivWithinAt

/-- The kinematic recipe of layer 1 on the base background: constant phase, identity Jacobian and
hyperbolic amplitude propagator. -/
@[expose] def baseKin (κ : ℝ) (b : BaseParams) (Pr : Profiles) (τ : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    RecipeKin κ M (baseBg b Pr τ) :=
  ⟨fun _ ↦ phaseDatum (baseBg b Pr τ) M, fun _ _ ↦ ContinuousLinearMap.id ℝ R2,
    fun t s ↦ hypRot (Real.sqrt (κ * b.A0) * (t - s)), baseKin_phase b Pr τ M, baseKin_flow b Pr τ,
    baseKin_prop κ b Pr τ M hM⟩

/-- Layer 1 has phase degree at least `1`. -/
theorem baseP1_M_pos (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) : 1 ≤ (baseP1 κ b hκ).M := by
  unfold LayerParams.M baseP1; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by norm_num)).ne'

/-- The base tower: the base parameters, layer 1 with the free growth recipe, no stirring, and the
manoeuvre of layer 1 starting at `L1free / sqrt (κ A0)`. It is the starting point of the base
family. -/
@[expose] def baseTower (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles) : TowerData κ Pr :=
  { base := b
    P := fun _ ↦ baseP1 κ b hκ
    t := fun m ↦ if m = 0 then 0 else b.firstFreeLength / Real.sqrt (κ * b.A0) + 1
    manStart := fun _ ↦ b.firstFreeLength / Real.sqrt (κ * b.A0)
    ψ := fun _ ↦ 0
    Dsel := fun _ ↦ 0
    θL := fun m t x ↦ if m = 0 then baseTheta0 b Pr x else
      thetaLayer Pr (baseP1 κ b hκ)
          (baseKin κ b Pr (b.firstFreeLength / Real.sqrt (κ * b.A0)) (baseP1 κ b hκ).M
            (baseP1_M_pos κ b hκ))
        b.N0 t x
    omL := fun m t x ↦ if m = 0 then 0 else
      omegaLayer Pr (baseP1 κ b hκ)
          (baseKin κ b Pr (b.firstFreeLength / Real.sqrt (κ * b.A0)) (baseP1 κ b hκ).M
            (baseP1_M_pos κ b hκ))
        b.N0 t x
    uL := fun m t x ↦ if m = 0 then 0 else
      uLayer Pr (baseP1 κ b hκ)
          (baseKin κ b Pr (b.firstFreeLength / Real.sqrt (κ * b.A0)) (baseP1 κ b hκ).M
          (baseP1_M_pos κ b hκ))
        b.N0 t x
    X :=
      fun _ t x ↦
          (baseKin κ b Pr (b.firstFreeLength / Real.sqrt (κ * b.A0)) (baseP1 κ b hκ).M
            (baseP1_M_pos κ b hκ)).X t x
    Phi := fun _ _ _ ↦ ContinuousLinearMap.id ℝ R2
    Rhat := fun _ t s ↦ hypRot (Real.sqrt (κ * b.A0) * (t - s)) }

/-- The background gradient of the base layer is the stirrer rotation `ψ' J`. -/
theorem base_drive_Strue_zero_aux_Dlt {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (t' : ℝ) :
    T'.Dlt 0 t' = (deriv T'.ψ t') • Jop := by
  have hU : (T'.bg 0 t').U t' = T'.uSt t' := by
    funext x; simp [TowerData.bg, TowerData.Ult]
  unfold TowerData.Dlt Background.D
  rw [hU]
  exact TowerEstimates.TowerData.steering_site_gradient T' t'

/-- The background gradient of layer 1 is the stirrer rotation plus the base shear
`Om0 e₂'(ψ) ⊗ e₂'(ψ)^⊥`. -/
theorem base_drive_level_aux_D {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr)
    (hB' : T'.BaseOK) (t t₁ : ℝ)
    (ht0 : 0 ≤ t) (ht : t ≤ t₁) :
    (T'.bg 1 t₁).D t = (deriv T'.ψ t) • Jop +
      (T'.Om0 t) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.ψ t)))
        (perp (frameE2 (T'.ψ t))) := by
  have hSJ := TowerEstimates.TowerData.siteJets_base T' hB' (fun _ ↦ 0) rfl t ht0
  have hvel := hSJ.vel
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hvel
  have hΩ : T'.Omega 0 t = T'.Om0 t := by simp [TowerData.Omega]
  have hxi : ‖T'.xi 0 t‖⁻¹ • T'.xi 0 t = frameE2 (T'.ψ t) := by
    have hn : ‖frameE2 (T'.ψ t)‖ = 1 := TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
    have hN0 : 0 < T'.base.N0 := T'.base.N0_pos
    simp only [TowerData.xi, TowerData.N, TowerData.xiN, ite_true, norm_smul, Real.norm_eq_abs,
        abs_of_pos hN0, hn, mul_one,
      smul_smul, inv_mul_cancel₀ hN0.ne', one_smul]
  have hU : (T'.bg 1 t₁).U t = fun x ↦ T'.uSt t x + T'.uL 0 t x := by
    funext x; simp [TowerData.bg, TowerData.Ult, min_eq_left ht]
  unfold Background.D
  rw [hU]
  have h1 : DifferentiableAt ℝ (T'.uSt t) 0 := by
    have h := TowerEstimates.TowerData.steering_site_gradient T' t
    by_contra hnd
    rw [fderiv_zero_of_not_differentiableAt hnd] at h
    exact hnd (by
      have hev : T'.uSt t =ᶠ[nhds 0] ⇑((deriv T'.ψ t) • Jop) := by
        filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
        rw [smul_apply, TowerData.uSt,
            TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
      exact (((deriv T'.ψ t) • Jop).differentiableAt).congr_of_eventuallyEq hev)
  rw [show (fun x ↦ T'.uSt t x + T'.uL 0 t x) = T'.uSt t + T'.uL 0 t from rfl,
      fderiv_add h1 hSJ.diffu,
    TowerEstimates.TowerData.steering_site_gradient T' t, hvel, hΩ, hxi]

/-- The derivative of `frameE2 (ψ t)` is `ψ' frameE2 (ψ t)^⊥`. -/
theorem base_drive_level_aux_frameE2_hasDerivAt {ψ : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt ψ d t) :
    HasDerivAt (fun s ↦ frameE2 (ψ s)) (d • perp (frameE2 (ψ t))) t := by
  unfold frameE2
  have hs := (Real.hasDerivAt_sin _).comp t h
  have hc := (Real.hasDerivAt_cos _).comp t h
  have h' := (hs.neg.smul_const (e 0 : R2)).add (hc.smul_const (e 1 : R2))
  refine h'.congr_deriv ?_
  ext i
  fin_cases i <;> simp [perp, e] <;> ring

/-- On a base run the cross level `⟨ξ_1^⊥, ξ_0⟩` stays equal to `1`. -/
theorem base_drive_level {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (hrun : IsPartialRun T₀ T' 0 c βnext t₁) (hB' : T'.BaseOK) :
    ∀ s ∈ Icc (T₀.t 0) t₁, inner ℝ (perp (T'.xiN 1 s)) (T'.xiN 0 s) = 1 := by
  obtain ⟨hA, -, -, hkt₁, -, -, -, -, -, hsmooth, ⟨hdiff0, hdifft₁, -⟩, -, -, hkin⟩ := id hrun
  have ht0' : T'.t 0 = T₀.t 0 := (hA.times 0 le_rfl).1
  have ha : T₀.t 0 = 0 := by rw [← ht0']; exact hB'.t_zero
  rw [ha] at hkt₁ hdiff0 ⊢
  have htIn : T'.tIn 1 = 0 := by unfold TowerData.tIn; rw [show 1 - 1 = 0 from rfl, ht0', ha]
  obtain ⟨R, hR, -⟩ := hkin 1 le_rfl le_rfl
  have hM := BoussinesqBlowup.Evolution.reg_solOp_size_aux_M (T'.P 1)
  have hseed : T'.xiN 1 0 = e 0 := by
    have h1 : T'.xiN 1 0 = Layer.xiN R.Xt 0 := by
      have hX : Analysis.Poly.eval (R.Xt 0) = T'.X 1 0 := by
        funext x; exact hR.X_eq 0 (by rw [htIn]; exact ⟨le_rfl, hkt₁⟩) x
      rw [TowerData.xiN, ite_eq_right one_ne_zero, Layer.xiN,
          TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
    have h2 : Layer.xiN R.Xt (T'.bg 1 t₁).tIn = (T'.bg 1 t₁).seedDir :=
      Layer.xiN_tIn_eq_seedDir (T'.bg 1 t₁) (T'.P 1).M hM R.Xt R.phase
    have h3 : (T'.bg 1 t₁).tIn = 0 := htIn
    rw [h3] at h2
    rw [h1, h2]
    simp [Background.seedDir, Background.e1', Background.e2', TowerData.bg, TowerData.frameAt,
        TowerData.entryXOf, frameE1]
  have hψ0 : T'.ψ 0 = 0 := hB'.rest.1
  have hL0 : inner ℝ (perp (T'.xiN 1 0)) (T'.xiN 0 0) = 1 := by
    rw [hseed]
    simp [TowerData.xiN, hψ0, frameE2, perp, e]
  rcases hkt₁.lt_or_eq with h01 | h01
  swap
  · intro s hs; rw [← h01] at hs; rw [le_antisymm hs.2 hs.1]; exact hL0
  have hwf : (T'.bg 1 t₁).WellFormed := wf_base T' hB' t₁ h01 hsmooth hdifft₁
  have htr := (WindowKit.child_sweep_band_aux_xiN_deriv T' 1 le_rfl t₁ R hR hwf).1
  rw [htIn] at htr
  have hψdiff : ∀ u ∈ Icc 0 t₁, DifferentiableAt ℝ T'.ψ u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h1 | h1
    · rw [← h1]; exact hdiff0
    rcases eq_or_lt_of_le hu.2 with h2 | h2
    · rw [h2]; exact hdifft₁
    exact ((hsmooth.differentiableOn (by simp)) u hu).differentiableAt (Icc_mem_nhds h1 h2)
  set L : ℝ → ℝ := fun s ↦ inner ℝ (perp (T'.xiN 1 s)) (T'.xiN 0 s) with hL
  have hperpCLM : ∀ v : R2, perp v = Jop v :=
    fun v ↦ (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux v).symm
  have hderiv : ∀ u ∈ Icc 0 t₁, HasDerivWithinAt L 0 (Icc 0 t₁) u := by
    intro u hu
    set f : R2 := frameE2 (T'.ψ u) with hf
    set ξ : R2 := T'.xiN 1 u with hξ
    set d : ℝ := deriv T'.ψ u
    have h0 : HasDerivWithinAt (T'.xiN 0) (d • perp f) (Icc 0 t₁) u := by
      have h := base_drive_level_aux_frameE2_hasDerivAt (hψdiff u hu).hasDerivAt
      have heq : T'.xiN 0 = fun s ↦ frameE2 (T'.ψ s) := by funext s; simp [TowerData.xiN]
      rw [heq]; exact h.hasDerivWithinAt
    have h1 := htr u hu
    rw [base_drive_level_aux_D T' hB' u t₁ hu.1 hu.2] at h1
    have h1p : HasDerivWithinAt (fun s ↦ perp (T'.xiN 1 s))
        (Jop (-(ContinuousLinearMap.adjoint ((d • Jop) + (T'.Om0 u) •
          ContinuousLinearMap.smulRight (innerSL ℝ f) (perp f)) ξ))) (Icc 0 t₁) u := by
      have := Jop.hasFDerivAt.comp_hasDerivWithinAt u h1
      refine (this.congr_of_eventuallyEq ?_ ?_)
      · exact Filter.Eventually.of_forall fun s ↦ (hperpCLM _)
      · exact hperpCLM _
    have hprod := h1p.inner ℝ h0
    refine hprod.congr_deriv ?_
    have hin : ∀ a b : R2, inner ℝ a b = a 0 * b 0 + a 1 * b 1 := fun a b ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Fin.sum_univ_two, dotProduct]; ring
    have hP : ∀ v : R2, (perp v) 0 = -(v 1) ∧ (perp v) 1 = v 0 := fun v ↦ by
      constructor <;> simp [perp, e]
    have hpp : ∀ a b : R2, inner ℝ (perp a) (perp b) = inner ℝ a b := fun a b ↦ by
      rw [hin, hin, (hP a).1, (hP a).2, (hP b).1, (hP b).2]; ring
    have hpl : ∀ a b : R2, inner ℝ (perp a) b = -inner ℝ a (perp b) := fun a b ↦ by
      rw [hin, hin, (hP a).1, (hP a).2, (hP b).1, (hP b).2]; ring
    have hself : ∀ a : R2, inner ℝ a (perp a) = 0 := fun a ↦ by rw [hin, (hP a).1, (hP a).2]; ring
    have hppv : ∀ a : R2, perp (perp a) = -a := fun a ↦ by
      ext i; fin_cases i <;> simp [(hP (perp a)).1, (hP (perp a)).2, (hP a).1, (hP a).2]
    have hx0 : T'.xiN 0 u = f := by simp [TowerData.xiN, hf]
    set A : R2 →L[ℝ] R2 := (d • Jop) + (T'.Om0 u) • ContinuousLinearMap.smulRight (innerSL ℝ f)
        (perp f) with hAdef
    have hA : ∀ y : R2, A y = d • perp y + (T'.Om0 u * inner ℝ f y) • perp f := fun y ↦ by
      simp only [hAdef, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, smul_smul]
    have hadj : ∀ y : R2, inner ℝ (ContinuousLinearMap.adjoint A ξ) y = inner ℝ ξ (A y) :=
      fun y ↦ ContinuousLinearMap.adjoint_inner_left _ _ _
    have e1 : inner ℝ (perp ξ) (d • perp f) = d * inner ℝ ξ f := by rw [inner_smul_right, hpp]
    have e2 : inner ℝ (Jop (-(ContinuousLinearMap.adjoint A ξ))) f = -(d * inner ℝ ξ f) := by
      rw [map_neg, BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, inner_neg_left, hpl,
          neg_neg, hadj, hA,
          hself, mul_zero, zero_smul,
        add_zero, hppv, inner_smul_right, inner_neg_right]
      ring
    rw [hx0, ← hξ, e1, e2]
    ring
  have hLc : ContinuousOn L (Icc 0 t₁) := fun u hu ↦ (hderiv u hu).continuousWithinAt
  intro s hs
  rcases eq_or_lt_of_le hs.1 with h0s | _
  · rw [← h0s]; exact hL0
  have hc := constant_of_has_deriv_right_zero hLc (fun x hx ↦
    (hderiv x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl))) s hs
  simp only [hL] at hc
  rw [hc]; exact hL0

/-- A base run keeps the stirrer at rest until the manoeuvre, and every reference angle that follows
the window law after it is zero. -/
theorem base_drive_window {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (hrun : IsPartialRun T₀ T' 0 c βnext t₁) (hB' : T'.BaseOK) :
    (∀ s ∈ Icc (T₀.t 0) (min t₁ (T'.manStart 1)), T'.ψ s = 0 ∧ deriv T'.ψ s = 0) ∧
    (T'.manStart 1 ≤ t₁ → ∀ ψref : ℝ → ℝ, ψref (T'.manStart 1) = T'.ψ (T'.manStart 1) →
      (∀ t' ∈ Icc (T'.manStart 1) t₁,
        HasDerivWithinAt ψref (-(T'.Strue 0 t')) (Icc (T'.manStart 1) t₁) t') →
      ∀ s ∈ Icc (T'.manStart 1) t₁, ψref s = 0) := by
  obtain ⟨hA, -, -, hkt₁, hkms, -, -, -, hwin, hsmooth,
      ⟨hdiff0, hdifft₁, hder0⟩, -, -, -⟩ := id hrun
  have ht0' : T'.t 0 = T₀.t 0 := (hA.times 0 le_rfl).1
  have ha : T₀.t 0 = 0 := by rw [← ht0']; exact hB'.t_zero
  rw [ha] at hkt₁ hkms hwin hdiff0 hder0 ⊢
  have hψ0 : T'.ψ 0 = 0 := hB'.rest.1
  set m : ℝ := min t₁ (T'.manStart 1) with hm
  have hψdiff : ∀ u ∈ Icc 0 t₁, DifferentiableAt ℝ T'.ψ u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h1 | h1
    · rw [← h1]; exact hdiff0
    rcases eq_or_lt_of_le hu.2 with h2 | h2
    · rw [h2]; exact hdifft₁
    exact ((hsmooth.differentiableOn (by simp)) u hu).differentiableAt (Icc_mem_nhds h1 h2)
  have hwin' : ∀ s ∈ Icc 0 m, T'.ψ s = 0 ∧ deriv T'.ψ s = 0 := by
    rcases hkt₁.lt_or_eq with h01 | h01
    swap
    · intro s hs
      have hm0 : m = 0 := by rw [hm, ← h01]; exact min_eq_left hkms.le
      rw [hm0] at hs
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      rw [hs0]; refine ⟨hψ0, ?_⟩; rw [hder0, base_drive_Strue_zero, neg_zero]
    have hmpos : 0 < m := lt_min h01 hkms
    have hder : ∀ s ∈ Icc 0 m, deriv T'.ψ s = 0 := by
      intro s hs
      have h1 : HasDerivWithinAt T'.ψ (deriv T'.ψ s) (Icc 0 m) s :=
        (hψdiff s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).hasDerivAt.hasDerivWithinAt
      have h2 := hwin s hs
      rw [base_drive_Strue_zero, neg_zero] at h2
      exact (uniqueDiffOn_Icc hmpos s hs).eq_deriv _ h1 h2
    have hzero : ∀ s ∈ Icc 0 m, HasDerivWithinAt T'.ψ 0 (Icc 0 m) s := by
      intro s hs
      have h :=
        (hψdiff s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).hasDerivAt.hasDerivWithinAt (s := Icc 0 m)
      rw [hder s hs] at h; exact h
    have hcont : ContinuousOn T'.ψ (Icc 0 m) := fun s hs ↦ (hzero s hs).continuousWithinAt
    intro s hs
    refine ⟨?_, hder s hs⟩
    have hc := constant_of_has_deriv_right_zero hcont (fun x hx ↦
      (hzero x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl))) s hs
    rw [hc, hψ0]
  refine ⟨hwin', fun hms ψref hinit hrefder s hs ↦ ?_⟩
  have hmsm : T'.manStart 1 ∈ Icc 0 m := ⟨hkms.le, le_min hms le_rfl⟩
  have hrefm : ψref (T'.manStart 1) = 0 := by rw [hinit, (hwin' _ hmsm).1]
  have hzero : ∀ u ∈ Icc (T'.manStart 1) t₁,
      HasDerivWithinAt ψref 0 (Icc (T'.manStart 1) t₁) u := by
    intro u hu; have h := hrefder u hu; rw [base_drive_Strue_zero, neg_zero] at h; exact h
  have hcont : ContinuousOn ψref (Icc (T'.manStart 1) t₁) :=
    fun u hu ↦ (hzero u hu).continuousWithinAt
  rcases eq_or_lt_of_le hs.1 with h | _
  · rw [← h]; exact hrefm
  have hc := constant_of_has_deriv_right_zero hcont (fun x hx ↦
    (hzero x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl))) s hs
  rw [hc, hrefm]

/-- The base wave vector is `frameE2 ψ` of length `1`, layer 1's background gradient is
`-A0 frameE2 ψ`, and the base gradient size is `A0`. -/
theorem base_reduced_aux_site {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr)
    (hB' : T'.BaseOK) (t t₁ : ℝ)
    (ht0 : 0 ≤ t) (ht : t ≤ t₁) :
    T'.xiN 0 t = frameE2 (T'.ψ t) ∧ ‖T'.xiN 0 t‖ = 1 ∧
    (T'.bg 1 t₁).G t = -(T'.base.A0 • frameE2 (T'.ψ t)) ∧ T'.Agrad 0 t = T'.base.A0 := by
  have hx : T'.xiN 0 t = frameE2 (T'.ψ t) := by simp [TowerData.xiN]
  have hn : ‖frameE2 (T'.ψ t)‖ = 1 := TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hN0 : 0 < T'.base.N0 := T'.base.N0_pos
  have hA0 : 1 ≤ T'.base.A0 := T'.base.A0_ge
  have hSJ := (TowerEstimates.TowerData.siteJets_base T' hB' (fun _ ↦ 0) rfl t ht0).theta
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hSJ
  have hTh0 : T'.Theta 0 t = T'.base.Theta0 := by simp [TowerData.Theta]
  have hxi : T'.xi 0 t = T'.base.N0 • frameE2 (T'.ψ t) := by
    simp [TowerData.xi, TowerData.N, TowerData.xiN]
  refine ⟨hx, by rw [hx, hn], ?_, ?_⟩
  · have hTh : (T'.bg 1 t₁).Th t = T'.θL 0 t := by
      funext x; simp [TowerData.bg, TowerData.Thlt, min_eq_left ht]
    unfold Background.G
    rw [hTh, hSJ, hTh0, hxi, BaseParams.Theta0, smul_smul,
        show -(T'.base.A0 / T'.base.N0) * T'.base.N0 = -T'.base.A0 by field_simp, neg_smul]
  · unfold TowerData.Agrad
    rw [hTh0, hxi, norm_smul, Real.norm_of_nonneg hN0.le, hn, mul_one, BaseParams.Theta0,
        abs_neg, abs_div,
      abs_of_pos (by linarith), abs_of_pos hN0, div_mul_cancel₀ _ hN0.ne']

/-- The coordinates of a wave vector with cross level `1` and tilt `C` against `frameE2 ψ`. -/
theorem base_reduced_aux_coords (ξ : R2) (ψ ψ₀ C : ℝ) (hψ₀ : ψ₀ ≠ 0)
    (hlev : inner ℝ (perp ξ) (frameE2 ψ) = 1) (hC : C = ψ₀ * inner ℝ ξ (frameE2 ψ)) :
    ξ 0 = Real.cos ψ - C / ψ₀ * Real.sin ψ ∧ ξ 1 = Real.sin ψ + C / ψ₀ * Real.cos ψ ∧
    ‖ξ‖ ^ 2 = 1 + (C / ψ₀) ^ 2 ∧ inner ℝ ξ (perp (frameE2 ψ)) = -1 := by
  have hin : ∀ a b : R2, inner ℝ a b = a 0 * b 0 + a 1 * b 1 := fun a b ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Fin.sum_univ_two, dotProduct]; ring
  have hP : ∀ v : R2, (perp v) 0 = -(v 1) ∧ (perp v) 1 = v 0 := fun v ↦ by
    constructor <;> simp [perp, e]
  have hf : (frameE2 ψ) 0 = -Real.sin ψ ∧ (frameE2 ψ) 1 = Real.cos ψ := by
    constructor <;> simp [frameE2, e]
  rw [hin, (hP ξ).1, (hP ξ).2, hf.1, hf.2] at hlev
  have hC' : C / ψ₀ = inner ℝ ξ (frameE2 ψ) := by rw [hC]; field_simp
  rw [hin, hf.1, hf.2] at hC'
  have hsc := Real.sin_sq_add_cos_sq ψ
  have h0 : ξ 0 = Real.cos ψ - C / ψ₀ * Real.sin ψ := by grind
  have h1 : ξ 1 = Real.sin ψ + C / ψ₀ * Real.cos ψ := by grind
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [normSq_coord, h0, h1]; linear_combination (1 + (C / ψ₀) ^ 2) * hsc
  · rw [hin, (hP _).1, (hP _).2, hf.1, hf.2]; linear_combination (-1 : ℝ) * hlev

/-- On the base stage the reduced state solves the undressed reduced equation with the flat control,
starting from `rsInit psi0 0 G (tanh (sqrt (κ A0) manStart) G)` with `G` the growth at the manoeuvre
start. -/
theorem base_reduced {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr) (hB₀ : T₀.BaseOK)
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c (1 / 80) t₁)
    (hB' : T'.BaseOK)
    (hms : T₀.manStart 1 ≤ t₁) (hag : RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1)) :
    ReducedSystem.SolvesDressedRs (T'.psi0 1) ReducedSystem.Dressing.trivial (fun s ↦
      T'.ψ (T'.ofSlow 0 s) / T'.psi0 1) (T'.zOf 0) 0
        (T'.slow 0 t₁) ∧
      T'.zOf 0 0 = rsInit (T'.psi0 1) 0 (T'.growth 1 (T'.manStart 1))
        (Real.tanh (Real.sqrt (κ * T'.base.A0) * T'.manStart 1) * T'.growth 1 (T'.manStart 1)) := by
  obtain ⟨_, _, -, hkt₁, hkms, -, -, -, hwin, hsmooth, ⟨hdiff0, hdifft₁, -⟩, -, -, hkin⟩ := id hrun
  have ht0 : T₀.t 0 = 0 := hB₀.t_zero
  have ht0' : T'.t 0 = 0 := hB'.t_zero
  rw [ht0] at hkt₁ hkms
  have hmsEq : T₀.manStart 1 = T'.manStart 1 := hag.2.2.2 (Or.inl le_rfl)
  have hms' : T'.manStart 1 ≤ t₁ := by rw [← hmsEq]; exact hms
  have htIn : T'.tIn 1 = 0 := by unfold TowerData.tIn; rw [show 1 - 1 = 0 from rfl, ht0']
  have hnormκ : κ * T'.base.A0 = 1e5 := hB'.normalisation
  have hA0 : 1 ≤ T'.base.A0 := T'.base.A0_ge
  have hκ : 0 < κ := by nlinarith
  set σ₀ : ℝ := Real.sqrt (κ * T'.base.A0) with hσ₀
  have hσ₀pos : 0 < σ₀ := Real.sqrt_pos.2 (by rw [hnormκ]; norm_num)
  have hσ₀sq : σ₀ ^ 2 = κ * T'.base.A0 := Real.sq_sqrt (by rw [hnormκ]; norm_num)
  set ψ₀ : ℝ := T'.psi0 1 with hψ₀def
  have hψ₀pos : 0 < ψ₀ := by
    rw [hψ₀def]; unfold TowerData.psi0 LayerParams.psi0
    rw [hB'.steer1, hB'.units1]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by rw [hnormκ]; norm_num) _)
  have hsite := fun t (ht : t ∈ Icc (0 : ℝ) t₁) ↦ base_reduced_aux_site T' hB' t t₁ ht.1 ht.2
  have hAg : ∀ t, 0 ≤ t → T'.Agrad 0 t = T'.base.A0 :=
    fun t ht ↦ (base_reduced_aux_site T' hB' t t ht le_rfl).2.2.2
  have hms0 : 0 ≤ (T'.manStart 1) := hkms.le
  have hϖ : T'.varpiS 0 = ψ₀ * σ₀ := by unfold TowerData.varpiS; rw [hAg (T'.manStart 1) hms0]
  have hϖpos : 0 < T'.varpiS 0 := by rw [hϖ]; exact mul_pos hψ₀pos hσ₀pos
  have hofSlow : ∀ s, T'.ofSlow 0 s = (T'.manStart 1) + s / (ψ₀ * σ₀) := fun s ↦ by
    unfold TowerData.ofSlow; rw [hϖ]
  have hslow : T'.slow 0 t₁ = ψ₀ * σ₀ * (t₁ - (T'.manStart 1)) := by
    unfold TowerData.slow; rw [hAg (T'.manStart 1) hms0]
  have hlevel : ∀ t ∈ Icc (0 : ℝ) t₁, inner ℝ (perp (T'.xiN 1 t)) (T'.xiN 0 t) = 1 := by
    have h := base_drive_level T₀ T' c (1 / 80) t₁ hrun hB'; rw [ht0] at h; exact h
  have hC : ∀ t ∈ Icc (0 : ℝ) t₁, T'.childC 0 t = ψ₀ * inner ℝ (T'.xiN 1 t) (frameE2 (T'.ψ t)) := by
    intro t ht
    obtain ⟨hx, hn, -, -⟩ := hsite t ht
    have hl := hlevel t ht
    rw [hx] at hl
    unfold TowerData.childC
    rw [← hψ₀def, hx, ← hx, hn, inv_one, one_smul, hx, hl, div_one]
  obtain ⟨hwin0, -⟩ := base_drive_window T₀ T' c (1 / 80) t₁ hrun hB'
  rw [ht0] at hwin0
  have hψwin : ∀ t ∈ Icc (0 : ℝ) (T'.manStart 1), T'.ψ t = 0 :=
    fun t ht ↦ (hwin0 t ⟨ht.1, le_min (ht.2.trans hms') ht.2⟩).1
  have hOm0ms : ∀ t ∈ Icc (0 : ℝ) (T'.manStart 1), T'.Om0 t = 0 := by
    intro t ht
    unfold TowerData.Om0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun τ hτ ↦ by
      have hτ' : τ ∈ Icc (0 : ℝ) (T'.manStart 1) := by
        rw [uIcc_of_le ht.1] at hτ; exact ⟨hτ.1, hτ.2.trans ht.2⟩
      change Real.sin (T'.ψ τ) = 0
      rw [hψwin τ hτ', Real.sin_zero])]
    simp
  obtain ⟨R, hR, -⟩ := hkin 1 le_rfl le_rfl
  have hψdiff : ∀ u ∈ Icc (0 : ℝ) t₁, DifferentiableAt ℝ T'.ψ u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h1 | h1
    · rw [← h1]; rw [ht0] at hdiff0; exact hdiff0
    rcases eq_or_lt_of_le hu.2 with h2 | h2
    · rw [h2]; exact hdifft₁
    exact ((hsmooth.differentiableOn (by simp)) u hu).differentiableAt (Icc_mem_nhds h1 h2)
  have hin : ∀ a b : R2, inner ℝ a b = a 0 * b 0 + a 1 * b 1 := fun a b ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Fin.sum_univ_two, dotProduct]; ring
  have hfn : ∀ u, ‖frameE2 (T'.ψ u)‖ = 1 :=
    fun u ↦ TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hself : ∀ u, inner ℝ (frameE2 (T'.ψ u)) (frameE2 (T'.ψ u)) = 1 := fun u ↦ by cas
  have hM := BoussinesqBlowup.Evolution.reg_solOp_size_aux_M (T'.P 1)
  have hξR : ∀ t ∈ Icc (0 : ℝ) t₁, Layer.xiN R.Xt t = T'.xiN 1 t := by
    intro t ht
    have hX : Analysis.Poly.eval (R.Xt t) = T'.X 1 t := by
      funext x; exact hR.X_eq t (by rw [htIn]; exact ht) x
    rw [TowerData.xiN, ite_eq_right one_ne_zero, Layer.xiN,
        TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
  have hseed : T'.xiN 1 0 = e 0 := by
    have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) t₁ := ⟨le_rfl, hkt₁⟩
    rw [← hξR 0 h0I]
    have h2 : Layer.xiN R.Xt (T'.bg 1 t₁).tIn = (T'.bg 1 t₁).seedDir :=
      Layer.xiN_tIn_eq_seedDir (T'.bg 1 t₁) (T'.P 1).M hM R.Xt R.phase
    have h3 : (T'.bg 1 t₁).tIn = 0 := htIn
    rw [h3] at h2; rw [h2]
    simp [Background.seedDir, Background.e1', Background.e2', TowerData.bg, TowerData.frameAt,
        TowerData.entryXOf, frameE1]
  have hψ0' : T'.ψ 0 = 0 := hB'.rest.1
  have hC0 : T'.childC 0 0 = 0 := by
    rw [hC 0 ⟨le_rfl, hkt₁⟩, hseed, hψ0']
    simp [frameE2, hin, e]
  have hAf4 : T'.Aflat4 1 = T'.base.A0 := by
    unfold TowerData.Aflat4 TowerData.Glt
    rw [htIn, (base_reduced_aux_site T' hB' 0 0 le_rfl le_rfl).2.2.1, norm_neg,
        norm_smul, hfn, mul_one,
      Real.norm_of_nonneg (by linarith)]
  have hlam0 : T'.levelScale 0 = 1 := by
    unfold TowerData.levelScale
    obtain ⟨_, hn, -, -⟩ := hsite (T'.manStart 1) ⟨hms0, hms'⟩
    have hl := hlevel (T'.manStart 1) ⟨hms0, hms'⟩
    rw [hAg (T'.manStart 1) hms0, hAf4, hn, inv_one, one_smul, hl, mul_one, div_self hσ₀pos.ne']
  have hinit : T'.childC 0 (T'.manStart 1) = 0 →
      T'.zOf 0 0 = rsInit (T'.psi0 1) 0 (T'.growth 1 (T'.manStart 1))
      (Real.tanh (Real.sqrt (κ * T'.base.A0) * T'.manStart 1) * T'.growth 1 (T'.manStart 1)) := by
    intro hCms
    obtain ⟨hg, hw⟩ := hB'.free_growth (T'.manStart 1) ⟨hms0, le_rfl⟩
    have hof0 : T'.ofSlow 0 0 = (T'.manStart 1) := by rw [hofSlow]; simp
    have hV : T'.whatD 1 (T'.manStart 1) = Real.tanh (Real.sqrt (κ * T'.base.A0) * T'.manStart 1) *
        T'.growth 1 (T'.manStart 1) := by
      rw [hw, hg, Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos _).ne']
    have hΩ : T'.Omega 0 = T'.Om0 := by funext t; simp [TowerData.Omega]
    unfold TowerData.zOf rsInit
    rw [show (0 : ℕ) + 1 = 1 from rfl, hof0, hCms, hlam0, hV, hΩ, sub_self,
        zero_div, mul_one, mul_zero]
  rcases hkt₁.lt_or_eq with h01 | h01
  swap
  · have hms00 : (T'.manStart 1) = 0 := le_antisymm (h01 ▸ hms') hms0
    have hS0 : T'.slow 0 t₁ = 0 := by rw [hslow, ← h01, hms00]; ring
    refine ⟨⟨?_, fun s hs ↦ ?_⟩, hinit (by rw [hms00]; exact hC0)⟩
    · rw [hS0, Icc_self]; exact continuousOn_singleton _ _
    · rw [hS0] at hs; exact absurd hs.1 (not_lt.2 hs.2.le)
  have hwf : (T'.bg 1 t₁).WellFormed := wf_base T' hB' t₁ h01 hsmooth hdifft₁
  have htr := (WindowKit.child_sweep_band_aux_xiN_deriv T' 1 le_rfl t₁ R hR hwf).1
  rw [htIn] at htr
  have hCd : ∀ u ∈ Icc (0 : ℝ) t₁, HasDerivWithinAt (T'.childC 0) (ψ₀ * T'.Om0 u) (Icc 0 t₁) u := by
    intro u hu
    set f : R2 := frameE2 (T'.ψ u)
    set ξ : R2 := T'.xiN 1 u
    set d : ℝ := deriv T'.ψ u
    have h1 := htr u hu
    rw [base_drive_level_aux_D T' hB' u t₁ hu.1 hu.2] at h1
    set A : R2 →L[ℝ] R2 := (d • Jop) + (T'.Om0 u) • ContinuousLinearMap.smulRight (innerSL ℝ f)
        (perp f) with hAdef
    have hA : ∀ y : R2, A y = d • perp y + (T'.Om0 u * inner ℝ f y) • perp f := fun y ↦ by
      simp only [hAdef, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply,
        BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, smul_smul]
    have hadj : ∀ y : R2, inner ℝ (ContinuousLinearMap.adjoint A ξ) y = inner ℝ ξ (A y) :=
      fun y ↦ ContinuousLinearMap.adjoint_inner_left _ _ _
    have h0 : HasDerivWithinAt (fun s ↦ frameE2 (T'.ψ s)) (d • perp f) (Icc 0 t₁) u :=
      (base_drive_level_aux_frameE2_hasDerivAt (hψdiff u hu).hasDerivAt).hasDerivWithinAt
    have hprod := (h1.inner ℝ h0).const_mul ψ₀
    refine (hprod.congr_of_mem (fun s hs ↦ hC s hs) hu).congr_deriv ?_
    obtain ⟨hx0u, -, -, -⟩ := hsite u hu
    have hlu := hlevel u hu
    rw [hx0u] at hlu
    have hperp : inner ℝ ξ (perp f) = -1 :=
      (base_reduced_aux_coords ξ (T'.ψ u) ψ₀ (T'.childC 0 u) hψ₀pos.ne' hlu (hC u hu)).2.2.2
    rw [inner_neg_left, hadj, hA, hself, mul_one, inner_add_right, inner_smul_right,
        inner_smul_right, hperp]
    ring
  have hOmd : ∀ u ∈ Ioo (0 : ℝ) t₁, HasDerivAt T'.Om0 (κ * T'.base.A0 * Real.sin (T'.ψ u)) u := by
    intro u hu
    have hcont : ContinuousOn (fun τ ↦ Real.sin (T'.ψ τ)) (Icc 0 t₁) :=
      Real.continuous_sin.comp_continuousOn hsmooth.continuousOn
    have hint : IntervalIntegrable (fun τ ↦ Real.sin (T'.ψ τ)) volume 0 u :=
      (hcont.mono (Icc_subset_Icc le_rfl hu.2.le)).intervalIntegrable_of_Icc hu.1.le
    have hca : ContinuousAt (fun τ ↦ Real.sin (T'.ψ τ)) u :=
      hcont.continuousAt (Icc_mem_nhds hu.1 hu.2)
    have hmeas : StronglyMeasurableAtFilter (fun τ ↦ Real.sin (T'.ψ τ)) (𝓝 u) volume :=
      (hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
    have h := (intervalIntegral.integral_hasDerivAt_right hint hmeas hca).const_mul (κ * T'.base.A0)
    exact h
  have hIccB : Icc (T'.bg 1 t₁).tIn (T'.bg 1 t₁).τ = Icc 0 t₁ := by
    rw [show (T'.bg 1 t₁).tIn = T'.tIn 1 from rfl, htIn]; rfl
  have hAflat : (T'.bg 1 t₁).Aflat = T'.base.A0 := by
    unfold Background.Aflat
    rw [show (T'.bg 1 t₁).tIn = T'.tIn 1 from rfl, htIn, (hsite 0 ⟨le_rfl, hkt₁⟩).2.2.1, norm_neg,
        norm_smul, hfn,
      mul_one, Real.norm_of_nonneg (by linarith)]
  have hσB : (T'.bg 1 t₁).sigma κ = σ₀ := by unfold Background.sigma; rw [hAflat]
  have hcoef : ∀ u ∈ Icc (0 : ℝ) t₁,
      R.a u = ψ₀ ^ 2 / feedDen ψ₀ (T'.childC 0 u) ∧
      R.b u = torque ψ₀ (T'.ψ u / ψ₀) (T'.childC 0 u) := by
    intro u hu
    obtain ⟨hx0u, -, hGu, -⟩ := hsite u hu
    have hlu := hlevel u hu
    rw [hx0u] at hlu
    obtain ⟨hc0, -, hnsq, -⟩ :=
      base_reduced_aux_coords (T'.xiN 1 u) (T'.ψ u) ψ₀ (T'.childC 0 u) hψ₀pos.ne' hlu (hC u hu)
    have hA00 : T'.base.A0 ≠ 0 := by linarith
    constructor
    · unfold RecipeKin.a Layer.aCoef
      rw [hξR u hu, hGu, hAflat, inner_neg_right, inner_smul_right, hlu, mul_one, neg_neg, hnsq]
      unfold feedDen
      field_simp
    · unfold RecipeKin.b Layer.bCoef
      rw [hξR u hu, hc0]
      unfold torque
      rw [mul_div_cancel₀ _ hψ₀pos.ne']
      ring
  have h0B : (0 : ℝ) ∈ Icc (T'.bg 1 t₁).tIn (T'.bg 1 t₁).τ := by rw [hIccB]; exact ⟨le_rfl, hkt₁⟩
  have hRh : ∀ u ∈ Icc (0 : ℝ) t₁, ∀ i : Fin 2, HasDerivWithinAt (fun τ ↦ (R.Rhat τ 0 (e 0)) i)
      ((σ₀ • ampGen (R.a u) (R.b u)) (R.Rhat u 0 (e 0)) i) (Icc 0 t₁) u := by
    intro u hu i
    have heq := R.prop.eqn 0 h0B u (by rw [hIccB]; exact hu)
    rw [hIccB, hσB] at heq
    have h1 := ((ContinuousLinearMap.apply ℝ R2 (e 0)).hasFDerivAt.comp_hasDerivWithinAt u heq)
    have h2 := ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt u h1)
    exact h2
  have hRhat_eq : ∀ u ∈ Icc (0 : ℝ) t₁, T'.Rhat 1 u (T'.tIn 1) = R.Rhat u 0 := by
    intro u hu
    rw [htIn]; exact (hR.Rhat_eq 0 (by rw [htIn]; exact ⟨le_rfl, hkt₁⟩) u
        (by rw [htIn]; exact hu)).symm
  have hGrd : ∀ u ∈ Icc (0 : ℝ) t₁,
      HasDerivWithinAt (T'.growth 1) (σ₀ * (R.a u * T'.whatD 1 u)) (Icc 0 t₁) u ∧
      HasDerivWithinAt (T'.whatD 1) (σ₀ * (R.b u * T'.growth 1 u)) (Icc 0 t₁) u := by
    intro u hu
    have hab := ampGen_opNorm_apply_aux (R.a u) (R.b u) (R.Rhat u 0 (e 0))
    have hcg : ∀ s ∈ Icc (0 : ℝ) t₁, T'.growth 1 s = (R.Rhat s 0 (e 0)) 0 := fun s hs ↦ by
      unfold TowerData.growth; rw [hRhat_eq s hs]
    have hcw : ∀ s ∈ Icc (0 : ℝ) t₁, T'.whatD 1 s = (R.Rhat s 0 (e 0)) 1 := fun s hs ↦ by
      unfold TowerData.whatD; rw [hRhat_eq s hs]
    constructor
    · refine ((hRh u hu 0).congr_of_mem (fun s hs ↦ hcg s hs) hu).congr_deriv ?_
      rw [show (σ₀ • ampGen (R.a u) (R.b u)) (R.Rhat u 0 (e 0)) =
          σ₀ • (ampGen (R.a u) (R.b u) (R.Rhat u 0 (e 0))) from rfl,
        PiLp.smul_apply, smul_eq_mul, hab.1, ← hcw u hu]
    · refine ((hRh u hu 1).congr_of_mem (fun s hs ↦ hcw s hs) hu).congr_deriv ?_
      rw [show (σ₀ • ampGen (R.a u) (R.b u)) (R.Rhat u 0 (e 0)) =
          σ₀ • (ampGen (R.a u) (R.b u) (R.Rhat u 0 (e 0))) from rfl,
        PiLp.smul_apply, smul_eq_mul, hab.2, ← hcg u hu]
  have hφ : ∀ s, HasDerivAt (T'.ofSlow 0) (1 / (ψ₀ * σ₀)) s := by
    intro s
    have h : HasDerivAt (fun s : ℝ ↦ (T'.manStart 1) + s / (ψ₀ * σ₀)) (1 / (ψ₀ * σ₀)) s := by
      have := ((hasDerivAt_id s).div_const (ψ₀ * σ₀)).const_add (T'.manStart 1)
      simpa using this
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hofSlow s)
  have hφmem : ∀ s ∈ Ioo (0 : ℝ) (T'.slow 0 t₁), T'.ofSlow 0 s ∈ Ioo (T'.manStart 1) t₁ := by
    intro s hs
    rw [hofSlow]
    have hϖ0 : 0 < ψ₀ * σ₀ := mul_pos hψ₀pos hσ₀pos
    constructor
    · have : 0 < s / (ψ₀ * σ₀) := div_pos hs.1 hϖ0; linarith
    · have h2 : s / (ψ₀ * σ₀) < t₁ - (T'.manStart 1) := by
        rw [div_lt_iff₀ hϖ0]; rw [hslow] at hs; linarith [hs.2]
      linarith
  have hφmemI : ∀ s ∈ Icc (0 : ℝ) (T'.slow 0 t₁), T'.ofSlow 0 s ∈ Icc (T'.manStart 1) t₁ := by
    intro s hs
    rw [hofSlow]
    have hϖ0 : 0 < ψ₀ * σ₀ := mul_pos hψ₀pos hσ₀pos
    constructor
    · have : 0 ≤ s / (ψ₀ * σ₀) := div_nonneg hs.1 hϖ0.le; linarith
    · have h2 : s / (ψ₀ * σ₀) ≤ t₁ - (T'.manStart 1) := by
        rw [div_le_iff₀ hϖ0]; rw [hslow] at hs; linarith [hs.2]
      linarith
  have hcontC : ContinuousOn (T'.childC 0) (Icc 0 t₁) := fun u hu ↦ (hCd u hu).continuousWithinAt
  have hcontΩ : ContinuousOn T'.Om0 (Icc 0 t₁) := by
    have hfun : T'.Om0 = fun t' ↦ κ * T'.base.A0 * ∫ τ in (0 : ℝ)..t', Real.sin (T'.ψ τ) := rfl
    rw [hfun]
    have hint : IntegrableOn (fun τ ↦ Real.sin (T'.ψ τ)) (uIcc 0 t₁) volume := by
      rw [uIcc_of_le hkt₁]
      exact (Real.continuous_sin.comp_continuousOn hsmooth.continuousOn).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
    rw [uIcc_of_le hkt₁] at hprim
    exact continuousOn_const.mul hprim
  have hcontG : ContinuousOn (T'.growth 1) (Icc 0 t₁) := fun u hu ↦ (hGrd u hu).1.continuousWithinAt
  have hcontW : ContinuousOn (T'.whatD 1) (Icc 0 t₁) := fun u hu ↦ (hGrd u hu).2.continuousWithinAt
  have hφc : ContinuousOn (T'.ofSlow 0) (Icc 0 (T'.slow 0 t₁)) :=
    fun s _ ↦ (hφ s).continuousAt.continuousWithinAt
  have hmaps : MapsTo (T'.ofSlow 0) (Icc 0 (T'.slow 0 t₁)) (Icc 0 t₁) :=
    fun s hs ↦ ⟨hms0.trans (hφmemI s hs).1, (hφmemI s hs).2⟩
  have hΩ : T'.Omega 0 = T'.Om0 := by funext t; simp [TowerData.Omega]
  have hz0 : ∀ s, T'.zOf 0 s 0 = T'.childC 0 (T'.ofSlow 0 s) := fun s ↦ rfl
  have hz1 : ∀ s, T'.zOf 0 s 1 = (T'.Om0 (T'.ofSlow 0 s) - T'.Om0 (T'.manStart 1)) / σ₀ :=
    fun s ↦ by
    change (T'.Omega 0 (T'.ofSlow 0 s) - T'.Omega 0 (T'.manStart (0 + 1))) /
      Real.sqrt (κ * T'.Agrad 0 (T'.manStart (0 + 1))) = _
    rw [hΩ, show (0 : ℕ) + 1 = 1 from rfl, hAg _ hms0]
  have hz2 : ∀ s, T'.zOf 0 s 2 = T'.growth 1 (T'.ofSlow 0 s) := fun s ↦ rfl
  have hz3 : ∀ s, T'.zOf 0 s 3 = ψ₀ * T'.whatD 1 (T'.ofSlow 0 s) := fun s ↦ by
    change T'.psi0 (0 + 1) * T'.levelScale 0 * T'.whatD (0 + 1) (T'.ofSlow 0 s) = _
    rw [show (0 : ℕ) + 1 = 1 from rfl, hlam0, mul_one]
  have hcont : ContinuousOn (T'.zOf 0) (Icc 0 (T'.slow 0 t₁)) := by
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · exact (hcontC.comp hφc hmaps).congr (fun s _ ↦ hz0 s)
    · exact (((hcontΩ.comp hφc hmaps).sub continuousOn_const).div_const σ₀).congr (fun s _ ↦ hz1 s)
    · exact (hcontG.comp hφc hmaps).congr (fun s _ ↦ hz2 s)
    · exact (continuousOn_const.mul (hcontW.comp hφc hmaps)).congr (fun s _ ↦ hz3 s)
  have hCms : T'.childC 0 (T'.manStart 1) = 0 := by
    rcases eq_or_lt_of_le hms0 with h0ms | _
    · rw [← h0ms]; exact hC0
    have hsubw : Icc (0 : ℝ) (T'.manStart 1) ⊆ Icc 0 t₁ := Icc_subset_Icc le_rfl hms'
    have hzero : ∀ u ∈ Icc (0 : ℝ) (T'.manStart 1),
        HasDerivWithinAt (T'.childC 0) 0 (Icc 0 (T'.manStart 1)) u := by
      intro u hu
      have h := (hCd u (hsubw hu)).mono hsubw
      rw [hOm0ms u hu, mul_zero] at h
      exact h
    have hc := constant_of_has_deriv_right_zero (hcontC.mono hsubw) (fun x hx ↦
      (hzero x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl))) (T'.manStart
          1) ⟨hms0, le_rfl⟩
    rw [hc, hC0]
  refine ⟨⟨hcont, fun s hs ↦ ?_⟩, hinit hCms⟩
  set u : ℝ := T'.ofSlow 0 s with hudef
  have huI : u ∈ Ioo (T'.manStart 1) t₁ := hφmem s hs
  have hu0 : u ∈ Ioo (0 : ℝ) t₁ := ⟨hms0.trans_lt huI.1, huI.2⟩
  have huc : u ∈ Icc (0 : ℝ) t₁ := ⟨hu0.1.le, hu0.2.le⟩
  have hnhds : Icc (0 : ℝ) t₁ ∈ 𝓝 u := Icc_mem_nhds hu0.1 hu0.2
  have dC : HasDerivAt (fun s ↦ T'.childC 0 (T'.ofSlow 0 s))
      (ψ₀ * T'.Om0 u * (1 / (ψ₀ * σ₀))) s := by
    have h := (hCd u huc).hasDerivAt hnhds; rw [hudef] at h; exact h.comp s (hφ s)
  have dΩ : HasDerivAt (fun s ↦ T'.Om0 (T'.ofSlow 0 s))
      (κ * T'.base.A0 * Real.sin (T'.ψ u) * (1 / (ψ₀ * σ₀))) s := by
    have h := hOmd u hu0; rw [hudef] at h; exact h.comp s (hφ s)
  have dG : HasDerivAt (fun s ↦ T'.growth 1 (T'.ofSlow 0 s))
      (σ₀ * (R.a u * T'.whatD 1 u) * (1 / (ψ₀ * σ₀))) s := by
    have h := (hGrd u huc).1.hasDerivAt hnhds; rw [hudef] at h; exact h.comp s (hφ s)
  have dW : HasDerivAt (fun s ↦ T'.whatD 1 (T'.ofSlow 0 s))
      (σ₀ * (R.b u * T'.growth 1 u) * (1 / (ψ₀ * σ₀))) s := by
    have h := (hGrd u huc).2.hasDerivAt hnhds; rw [hudef] at h; exact h.comp s (hφ s)
  obtain ⟨hau, hbu⟩ := hcoef u huc
  have hrs : ∀ x : St, ∀ p : ℝ, rsField ψ₀ p x 0 = x.Φ ∧ rsField ψ₀ p x 1 = Real.sin (ψ₀ * p) / ψ₀ ∧
      rsField ψ₀ p x 2 = x.V / feedDen ψ₀ x.C ∧ rsField ψ₀ p x 3 = torque ψ₀ p x.C * x.Θ :=
    fun x p ↦ ⟨rfl, rfl, rfl, rfl⟩
  have hp : ψ₀ * (T'.ψ (T'.ofSlow 0 s) / ψ₀) = T'.ψ u := by
    rw [← hudef, mul_div_cancel₀ _ hψ₀pos.ne']
  rw [ReducedSystem.dressedRsField_trivial]
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · change HasDerivAt (fun s ↦ T'.zOf 0 s 0)
        (rsField ψ₀ (T'.ψ (T'.ofSlow 0 s) / ψ₀) (T'.zOf 0 s) 0) s
    rw [(hrs _ _).1, show (T'.zOf 0 s).Φ = T'.zOf 0 s 1 from rfl, hz1, ← hudef,
        hOm0ms _ ⟨hms0, le_rfl⟩, sub_zero]
    have hv : T'.Om0 u / σ₀ = ψ₀ * T'.Om0 u * (1 / (ψ₀ * σ₀)) := by field_simp
    rw [hv]
    exact dC.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hz0 s)
  · change HasDerivAt (fun s ↦ T'.zOf 0 s 1)
        (rsField ψ₀ (T'.ψ (T'.ofSlow 0 s) / ψ₀) (T'.zOf 0 s) 1) s
    rw [(hrs _ _).2.1, hp]
    have hv : Real.sin (T'.ψ u) / ψ₀ =
        κ * T'.base.A0 * Real.sin (T'.ψ u) * (1 / (ψ₀ * σ₀)) / σ₀ := by
      rw [← hσ₀sq]; field_simp
    rw [hv]
    exact ((dΩ.sub_const (T'.Om0 (T'.manStart 1))).div_const σ₀).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ hz1 s)
  · change HasDerivAt (fun s ↦ T'.zOf 0 s 2)
        (rsField ψ₀ (T'.ψ (T'.ofSlow 0 s) / ψ₀) (T'.zOf 0 s) 2) s
    rw [(hrs _ _).2.2.1, show (T'.zOf 0 s).V = T'.zOf 0 s 3 from rfl, show (T'.zOf 0 s).C =
        T'.zOf 0 s 0 from rfl,
      hz3, hz0, ← hudef]
    have hv : ψ₀ * T'.whatD 1 u / feedDen ψ₀ (T'.childC 0 u) =
        σ₀ * (R.a u * T'.whatD 1 u) * (1 / (ψ₀ * σ₀)) := by
      rw [hau]; unfold feedDen; field_simp
    rw [hv]
    exact dG.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hz2 s)
  · change HasDerivAt (fun s ↦ T'.zOf 0 s 3)
        (rsField ψ₀ (T'.ψ (T'.ofSlow 0 s) / ψ₀) (T'.zOf 0 s) 3) s
    rw [(hrs _ _).2.2.2, show (T'.zOf 0 s).Θ = T'.zOf 0 s 2 from rfl, show (T'.zOf 0 s).C =
        T'.zOf 0 s 0 from rfl,
      hz2, hz0, ← hudef]
    have hv : torque ψ₀ (T'.ψ u / ψ₀) (T'.childC 0 u) * T'.growth 1 u =
        ψ₀ * (σ₀ * (R.b u * T'.growth 1 u) * (1 / (ψ₀ * σ₀))) := by
      rw [hbu]; field_simp
    rw [hv]
    exact (dW.const_mul ψ₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hz3 s)

/-- Under the undressed windows the base stage reaches its crossing with the slope `V / Θ` at most
`0.32` before it, `C = psi0 / tan psi0` at it, and positive `Θ`, `V` and `Φ ≥ 1` there. -/
theorem base_sv_window {κ : ℝ} {Pr : Profiles} (hW : FlatWindowsUndressed) (T₀ T' : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c (1 / 80) t₁)
    (hB' : T'.BaseOK) (hms : T₀.manStart 1 ≤ t₁) (hag : RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1))
    (hϖ : 0 < T'.varpiS 0) (hψ₀pos : 0 < T'.psi0 1) (hψ₀le : T'.psi0 1 ≤ 1 / 100)
    (sv : ℝ) (hcr : Evolution.Tower.Crossed T' 0 sv) (hsvt : T'.ofSlow 0 sv ≤ t₁) :
    sv ∈ Icc (1.90026 : ℝ) 1.90748 ∧
    coastSigma (T'.psi0 1) (T'.zOf 0 sv) ∈ Icc (1.40024 : ℝ) 1.40752 ∧
    (∀ σv : ℝ, HasDerivWithinAt (fun s ↦
      overTilt (T'.psi0 1) (flatControl s) (T'.childC 0 (T'.ofSlow 0 s))) σv (Iic sv) sv →
      σv = coastSigma (T'.psi0 1) (T'.zOf 0 sv)) ∧
    (T'.zOf 0 sv).V / (T'.zOf 0 sv).Θ ∈ Icc (0.29240 : ℝ) 0.29652 ∧
    (∀ s ∈ Icc 0 sv, (T'.zOf 0 s).V / (T'.zOf 0 s).Θ ≤ 0.32) ∧
    (T'.zOf 0 sv).C = T'.psi0 1 / Real.tan (T'.psi0 1) ∧
    (0 < (T'.zOf 0 sv).Θ ∧ 0 < (T'.zOf 0 sv).V ∧ 1 ≤ (T'.zOf 0 sv).Φ) := by
  obtain ⟨hsol, hinit⟩ := base_reduced T₀ T' hB₀ c t₁ hrun hB' hms hag
  obtain ⟨hA, -, -, hkt₁, hkms, -, -, -, -, -, -, -, hman, -⟩ := id hrun
  have hmsEq : T₀.manStart 1 = T'.manStart 1 := hag.2.2.2 (Or.inl le_rfl)
  have hms' : T'.manStart 1 ≤ t₁ := by rw [← hmsEq]; exact hms
  set ψ₀ : ℝ := T'.psi0 1 with hψ₀def
  have hslow_eq : ∀ t, T'.slow 0 t = T'.varpiS 0 * (t - T'.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ s, T'.ofSlow 0 s = T'.manStart 1 + s / T'.varpiS 0 := fun s ↦ rfl
  have hsvle : sv ≤ T'.slow 0 t₁ := by
    rw [hofSlow] at hsvt; rw [hslow_eq]
    have h : sv / T'.varpiS 0 ≤ t₁ - T'.manStart 1 := by linarith
    rwa [div_le_iff₀ hϖ, mul_comm] at h
  obtain ⟨hsv, hcrb, hcrx⟩ := hcr
  obtain ⟨-, ψref, pe, C, SD, hrinit, hrefder, hexc, hCψ⟩ := hman hms'
  obtain ⟨sv', σv', hsv', hbefore, hcross, _, hpe, -⟩ := hexc
  obtain ⟨-, hrefzero⟩ := base_drive_window T₀ T' c (1 / 80) t₁ hrun hB'
  have hCs : ∀ s ∈ Icc 0 (T'.slow 0 t₁), C s = T'.childC 0 (T'.ofSlow 0 s) ∧
      T'.ψ (T'.ofSlow 0 s) = ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv' c.D sv' C s := by
    intro s hs
    have ht : T'.ofSlow 0 s ∈ Icc (T'.manStart 1) t₁ := by
      rw [hofSlow]; constructor
      · have := div_nonneg hs.1 hϖ.le; linarith
      · have h2 : s / T'.varpiS 0 ≤ t₁ - T'.manStart 1 := by
          rw [div_le_iff₀ hϖ]; rw [hslow_eq] at hs; linarith [hs.2]
        linarith
    have hsl : T'.slow 0 (T'.ofSlow 0 s) = s := by rw [hslow_eq, hofSlow]; field_simp; ring
    obtain ⟨h1, h2⟩ := hCψ _ ht
    rw [hsl] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2, hrefzero hms' ψref hrinit hrefder _ ht, zero_add, hpe s hs.1]
  have hzC : ∀ s, T'.zOf 0 s 0 = T'.childC 0 (T'.ofSlow 0 s) := fun s ↦ rfl
  have hsv_eq : sv' = sv := by grind
  subst hsv_eq
  have hΘ₀ : 0 < T'.growth 1 (T'.manStart 1) := by
    rw [(hB'.free_growth _
        ⟨by rw [hB'.manStart1]; exact div_nonneg T'.base.firstFreeLength_pos.le
             (Real.sqrt_nonneg _),
          le_rfl⟩).1]
    exact Real.cosh_pos _
  have hms0 : 0 ≤ T'.manStart 1 := by
    rw [hB'.manStart1]; exact div_nonneg T'.base.firstFreeLength_pos.le (Real.sqrt_nonneg _)
  set w : ℝ := Real.tanh (Real.sqrt (κ * T'.base.A0) * T'.manStart 1) with hw
  have hw0 : 0 ≤ w := by
    rw [hw, Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg (Real.sqrt_nonneg _) hms0))
        (Real.cosh_pos _).le
  have hw1 : w ≤ 3 / 2 := by
    rw [hw, Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _)]
    have := Real.sinh_lt_cosh (Real.sqrt (κ * T'.base.A0) * T'.manStart 1)
    linarith [Real.cosh_pos (Real.sqrt (κ * T'.base.A0) * T'.manStart 1)]
  have hbox : InBox ψ₀ 0 w := ⟨hψ₀pos, hψ₀le, ⟨le_rfl, zero_le_one⟩, ⟨hw0, hw1⟩⟩
  obtain ⟨hd, heps, hΛ, hη⟩ := ReducedSystem.flat_preCrossingRun_exists_triv_aux
  have hctl : ∀ s ∈ Icc 0 sv', T'.ψ (T'.ofSlow 0 s) / ψ₀ = flatControl s := by
    intro s hs
    rw [(hCs s ⟨hs.1, hs.2.trans hsvle⟩).2, mul_div_cancel_left₀ _ hψ₀pos.ne']
    unfold ReducedSystem.flatRealizedControl; rw [ite_eq_left hs.2]
  have hsolv : ReducedSystem.SolvesDressedRs ψ₀ ReducedSystem.Dressing.trivial flatControl
      (T'.zOf 0) 0 sv' := by
    refine ⟨hsol.1.mono (Icc_subset_Icc le_rfl hsvle), fun s hs ↦ ?_⟩
    have h := hsol.2 s ⟨hs.1, hs.2.trans_le hsvle⟩
    simp only [hctl s ⟨hs.1.le, hs.2.le⟩] at h
    exact h
  have hbef' : ∀ s ∈ Ico 0 sv', overTilt ψ₀ (flatControl s) (T'.zOf 0 s).C < 1 := by
    intro s hs; have h := hbefore s hs; rw [(hCs s ⟨hs.1, hs.2.le.trans hsvle⟩).1] at h; exact h
  have hcr' : overTilt ψ₀ (flatControl sv') (T'.zOf 0 sv').C = 1 := by cas
  obtain ⟨hsvI, hσI, hrI⟩ := hW.crossing ψ₀ _ w ⟨hbox, hΘ₀⟩
    (⟨T'.zOf 0, sv', hΘ₀, hsv', hsolv, hinit, hbef', hcr'⟩ :
      ReducedSystem.DressedPreCrossingRun ψ₀ 0 (T'.growth 1 (T'.manStart 1)) w flatControl
        ReducedSystem.Dressing.trivial)
  have hW6 := hW.W6 ψ₀ _ w ⟨hbox, hΘ₀⟩
    (⟨T'.zOf 0, sv', hΘ₀, hsv', hsolv, hinit, hbef', hcr'⟩ :
      ReducedSystem.DressedPreCrossingRun ψ₀ 0 (T'.growth 1 (T'.manStart 1)) w flatControl
        ReducedSystem.Dressing.trivial)
  obtain ⟨h1, hCv, hΘv, hVv, hΦ1, -, -, -⟩ :=
    stretch_bound_run_aux ⟨hbox, hΘ₀⟩ ReducedSystem.Dressing.trivial hd heps hΛ hη
    (⟨T'.zOf 0, sv', hΘ₀, hsv', hsolv, hinit, hbef', hcr'⟩ :
      ReducedSystem.DressedPreCrossingRun ψ₀ 0 (T'.growth 1 (T'.manStart 1)) w flatControl
        ReducedSystem.Dressing.trivial)
  dsimp only at hsvI hσI hrI hW6 h1 hCv hΘv hVv hΦ1
  refine ⟨hsvI, hσI, fun σv hσ ↦ ?_, hrI, hW6, hCv, hΘv, hVv, hΦ1⟩
  have hder : ∀ x ∈ Ioo 0 (T'.slow 0 t₁), HasDerivAt (fun s ↦ T'.zOf 0 s 0) (T'.zOf 0 x 1) x := by
    intro x hx
    have h := hsol.2 x hx
    rw [ReducedSystem.dressedRsField_trivial, hasDerivAt_pi] at h
    have h0 := h 0
    simp only [rsField, Matrix.cons_val_zero] at h0
    exact h0
  have hIoo : Ioo 1 sv' ⊆ Ioo 0 (T'.slow 0 t₁) :=
    fun x hx ↦ ⟨by linarith [hx.1], hx.2.trans_le hsvle⟩
  have hC' : HasDerivWithinAt (fun s ↦ T'.zOf 0 s 0) (T'.zOf 0 sv' 1) (Iic sv') sv' := by
    have hmem : Ioo 1 sv' ∈ 𝓝[<] sv' := Ioo_mem_nhdsLT h1
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo 1 sv') ?_ ?_ hmem ?_
    · intro x hx; exact (hder x (hIoo hx)).differentiableAt.differentiableWithinAt
    · exact (((continuous_apply 0).comp_continuousOn hsol.1).continuousWithinAt
          ⟨hsv'.le, hsvle⟩).mono
        (hIoo.trans Ioo_subset_Icc_self)
    · have hΦc : Filter.Tendsto (fun s ↦ T'.zOf 0 s 1) (𝓝[<] sv') (𝓝 (T'.zOf 0 sv' 1)) :=
        ((((continuous_apply 1).comp_continuousOn hsol.1).continuousWithinAt ⟨hsv'.le, hsvle⟩).mono
          (hIoo.trans Ioo_subset_Icc_self)).tendsto.mono_left (nhdsWithin_le_of_mem hmem)
      refine hΦc.congr' ?_
      filter_upwards [hmem] with x hx
      exact ((hder x (hIoo hx)).deriv).symm
  have hβ : HasDerivWithinAt (fun s ↦ overTilt ψ₀ (flatControl s) (T'.childC 0 (T'.ofSlow 0 s)))
      (T'.zOf 0 sv' 1 * (Real.tan ψ₀ / ψ₀)) (Iic sv') sv' := by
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
  change T'.zOf 0 sv' 1 * (Real.tan ψ₀ / ψ₀) = T'.zOf 0 sv' 1 * Real.tan ψ₀ / ψ₀
  ring

/-- The child tilt of a base run is continuous while the cross level does not vanish. -/
theorem base_childC_continuousOn {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr) (βnext : ℝ)
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c βnext t₁)
    (ht00 : 0 ≤ T₀.t 0)
    (t : ℝ) (ht : t ∈ Icc (T₀.t 0) t₁)
    (hlev : ∀ t' ∈ Icc (T₀.t 0) t, inner ℝ (perp (T'.xiN 1 t')) (T'.xiN 0 t') ≠ 0) :
    ContinuousOn (T'.childC 0) (Icc (T₀.t 0) t) := by
  have hA := hrun.1
  have ht1 : T'.tIn 1 = T₀.t 0 := by change T'.t 0 = T₀.t 0; exact (hA.times 0 le_rfl).1
  have hsub1 : Icc (T₀.t 0) t ⊆ Icc (T'.tIn 1) t₁ := by rw [ht1]; exact Icc_subset_Icc_right ht.2
  have h1 : ContinuousOn (T'.xiN 1) (Icc (T₀.t 0) t) :=
    (Evolution.Tower.childC_continuousOn_aux_xiN T₀ T' 0 βnext c t₁ hrun 1 le_rfl le_rfl).mono hsub1
  have hψc : ContinuousOn T'.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.1.continuousOn
  have h0 : ContinuousOn (T'.xiN 0) (Icc (T₀.t 0) t) := by
    have hfun : T'.xiN 0 = fun u ↦ frameE2 (T'.ψ u) := by
      funext u; unfold TowerData.xiN; rw [ite_eq_left rfl]
    rw [hfun]
    have hF : Continuous (fun a : ℝ ↦ frameE2 a) := by unfold frameE2; fun_prop
    exact hF.comp_continuousOn (hψc.mono (Icc_subset_Icc ht00 ht.2))
  have hne : ∀ t' ∈ Icc (T₀.t 0) t, T'.xiN 0 t' ≠ 0 :=
    fun t' ht' h ↦ hlev t' ht' (by rw [h, inner_zero_right])
  have hn : ContinuousOn (fun t' ↦ (‖T'.xiN 0 t'‖)⁻¹ • T'.xiN 0 t') (Icc (T₀.t 0) t) :=
    ((h0.norm.inv₀ fun t' ht' ↦ (norm_ne_zero_iff.mpr (hne t' ht')))).smul h0
  have hden : ∀ t' ∈ Icc (T₀.t 0) t,
      inner ℝ (perp (T'.xiN 1 t')) ((‖T'.xiN 0 t'‖)⁻¹ • T'.xiN 0 t') ≠ 0 := by
    intro t' ht'
    rw [inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hne t' ht'))) (hlev t' ht')
  unfold TowerData.childC
  exact ((continuousOn_const.mul (h1.inner hn)).div
    ((Tower.frame2D_facts_aux_perp_continuous.comp_continuousOn h1).inner hn) hden)

/-- The over-tilt of a base run is continuous in slow time. -/
private theorem base_cross_dichotomy_aux_cont {κ : ℝ} {Pr : Profiles}
    (T₀ T' : TowerData κ Pr) (βnext : ℝ)
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c βnext t₁)
    (ht00 : 0 ≤ T₀.t 0)
    (hψ : 0 < T'.psi0 1) (hψ' : T'.psi0 1 < Real.pi / 2) (hϖ : 0 < T'.varpiS 0)
    (t : ℝ) (ht : t ∈ Icc (T'.manStart 1) t₁)
    (hlev : ∀ t' ∈ Icc (T₀.t 0) t, inner ℝ (perp (T'.xiN 1 t')) (T'.xiN 0 t') ≠ 0) :
    ContinuousOn (fun s' ↦ overTilt (T'.psi0 1) (flatControl s') (T'.childC 0 (T'.ofSlow 0 s')))
      (Icc 0 (T'.slow 0 t)) := by
  have hman : T₀.t 0 < T'.manStart 1 := hrun.2.2.2.2.1
  have hC : ContinuousOn (T'.childC 0) (Icc (T₀.t 0) t) :=
    base_childC_continuousOn T₀ T' βnext c t₁ hrun ht00 t ⟨hman.le.trans ht.1, ht.2⟩ hlev
  have hof : Continuous (T'.ofSlow 0) := by
    unfold TowerData.ofSlow; exact continuous_const.add (continuous_id.div_const _)
  have hmaps : MapsTo (T'.ofSlow 0) (Icc 0 (T'.slow 0 t)) (Icc (T₀.t 0) t) := by
    intro s hs
    unfold TowerData.ofSlow
    have hslow : T'.slow 0 t / T'.varpiS 0 = t - T'.manStart (0 + 1) := by
      have hne : T'.varpiS 0 ≠ 0 := hϖ.ne'
      rw [div_eq_iff hne]; unfold TowerData.slow TowerData.varpiS; ring
    constructor
    · have : 0 ≤ s / T'.varpiS 0 := div_nonneg hs.1 hϖ.le
      linarith
    · have : s / T'.varpiS 0 ≤ T'.slow 0 t / T'.varpiS 0 := div_le_div_of_nonneg_right hs.2 hϖ.le
      linarith
  have h1 : ContinuousOn (fun s' ↦ T'.childC 0 (T'.ofSlow 0 s')) (Icc 0 (T'.slow 0 t)) :=
    hC.comp hof.continuousOn hmaps
  have h2 : Continuous (fun s' ↦ Real.tan (T'.psi0 1 * flatControl s')) := by
    have hc : Continuous (fun s' ↦ T'.psi0 1 * flatControl s') :=
      continuous_const.mul (by unfold flatControl; exact ReducedSystem.flatStep_contDiff.continuous)
    refine (Real.continuousOn_tan.comp_continuous hc fun s' ↦ ?_)
    have hp := ReducedSystem.flatRealizedControl_smooth_step_aux s'
    change Real.cos (T'.psi0 1 * flatControl s') ≠ 0
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · have : 0 ≤ T'.psi0 1 * flatStep s' := mul_nonneg hψ.le hp.1
      unfold flatControl; linarith [Real.pi_pos]
    · have : T'.psi0 1 * flatStep s' ≤ T'.psi0 1 := mul_le_of_le_one_right hψ.le hp.2
      unfold flatControl; linarith
  unfold overTilt
  exact (h1.mul h2.continuousOn).div_const _

/-- A base run has either stayed below the crossing up to `t` or has crossed by `t`. -/
theorem base_cross_dichotomy {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr) (βnext : ℝ)
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c βnext t₁)
    (ht00 : 0 ≤ T₀.t 0)
    (hψ : 0 < T'.psi0 1) (hψ' : T'.psi0 1 < Real.pi / 2) (hϖ : 0 < T'.varpiS 0)
    (t : ℝ) (ht : t ∈ Icc (T'.manStart 1) t₁)
    (hlev : ∀ t' ∈ Icc (T₀.t 0) t, inner ℝ (perp (T'.xiN 1 t')) (T'.xiN 0 t') ≠ 0) :
    (∀ s' ∈ Icc 0 (T'.slow 0 t),
      overTilt (T'.psi0 1) (flatControl s') (T'.childC 0 (T'.ofSlow 0 s')) < 1) ∨
    (∃ sv : ℝ, Evolution.Tower.Crossed T' 0 sv ∧ T'.ofSlow 0 sv ≤ t) := by
  set g : ℝ → ℝ := fun s' ↦
      overTilt (T'.psi0 1) (flatControl s') (T'.childC 0 (T'.ofSlow 0 s')) with hg
  have hcont := base_cross_dichotomy_aux_cont T₀ T' βnext c t₁ hrun ht00 hψ hψ' hϖ t ht hlev
  by_cases hall : ∀ s' ∈ Icc 0 (T'.slow 0 t), g s' < 1
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨s₁, hs₁, hge⟩ := hall
  have hS0 : 0 ≤ T'.slow 0 t := by grind
  have hg0 : g 0 = 0 := by
    simp only [hg, overTilt, flatControl, ReducedSystem.flatStep_of_nonpos 0 le_rfl, mul_zero,
        Real.tan_zero, zero_div]
  have h0mem : (0 : ℝ) ∈ Icc 0 (T'.slow 0 t) := ⟨le_rfl, hS0⟩
  have hcw := hcont 0 h0mem
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨δ, hδ, hδ'⟩ := hcw (1 / 2) (by norm_num)
  have hsmall : ∀ s' ∈ Icc 0 (T'.slow 0 t), s' < δ → g s' < 1 := by
    intro s' hs' hlt
    have h := hδ' hs' (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs'.1]; exact hlt)
    change dist (g s') (g 0) < 1 / 2 at h
    rw [Real.dist_eq, hg0, sub_zero] at h
    linarith [le_abs_self (g s')]
  have hs₁δ : δ ≤ s₁ := by grind
  obtain ⟨sv, hsv, hroot, hbefore⟩ :=
    Kit.first_root_of_sign_change (fun s' ↦ 1 - g s') (δ / 2) (T'.slow 0 t)
    (by positivity) ((continuousOn_const.sub hcont).mono (Icc_subset_Icc_left (by positivity)))
    (fun D hD hDle ↦ by
      have hD' : D ∈ Icc 0 (T'.slow 0 t) := ⟨hD.le, by linarith [hs₁.2]⟩
      linarith [hsmall D hD' (by linarith)])
    ⟨s₁, ⟨by linarith, hs₁.2⟩, by linarith⟩
  refine ⟨sv, ⟨by linarith [hsv.1], fun s' hs' ↦ ?_, by linarith⟩, ?_⟩
  · rcases eq_or_lt_of_le hs'.1 with h | h
    · rw [← h]; change g 0 < 1; rw [hg0]; norm_num
    · have := hbefore s' h hs'.2; change g s' < 1; linarith
  · unfold TowerData.ofSlow
    have hslow : T'.slow 0 t / T'.varpiS 0 = t - T'.manStart (0 + 1) := by
      have hne : T'.varpiS 0 ≠ 0 := hϖ.ne'
      rw [div_eq_iff hne]; unfold TowerData.slow TowerData.varpiS; ring
    have : sv / T'.varpiS 0 ≤ T'.slow 0 t / T'.varpiS 0 := div_le_div_of_nonneg_right hsv.2 hϖ.le
    change T'.manStart (0 + 1) + sv / T'.varpiS 0 ≤ t
    linarith

/-- The scalars of the base stage: `psi0 1 = 0.45 / sqrt 2 · 1e5^(-1/3)`, the slow rate, the
scheduled tilt, the steering, the manoeuvre start and `tIn 1 = 0`. -/
theorem base_drive_aux_scalars {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (hB' : T'.BaseOK) :
    T'.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ∧
    T'.varpiS 0 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1e5 ∧
    T'.psi0Sched 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ∧
    (T'.P 1).steer = 0.45 / Real.sqrt 2 ∧
    T'.manStart 1 = T'.base.firstFreeLength / Real.sqrt 1e5 ∧ T'.tIn 1 = 0 := by
  have hκA : κ * T'.base.A0 = 1e5 := hB'.normalisation
  have hψ : T'.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold TowerData.psi0 LayerParams.psi0; rw [hB'.steer1, hB'.units1, hκA]
  refine ⟨hψ, ?_, ?_, hB'.steer1, ?_, ?_⟩
  · unfold TowerData.varpiS; rw [hψ, chain_drive_man_budget_aux_Agrad0, hκA]
  · unfold TowerData.psi0Sched TowerData.steerSched Schedule.steerR TowerData.frakA TowerData.Aflat
    rw [ite_eq_left (by norm_num), chain_drive_man_budget_aux_Agrad0, hκA]
  · rw [hB'.manStart1, hκA]
  · change T'.t 0 = 0; exact hB'.t_zero

/-- The base tilt `0.45 / sqrt 2 · 1e5^(-1/3)` is at most `1/100`. -/
theorem base_drive_aux_psi0_small : 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 100 := by
  have ha : 0.45 / Real.sqrt 2 ≤ 0.33 := by cega
  have hb : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 40 := by cega
  have h0 : 0 ≤ (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  calc 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 0.33 * (1 / 40) :=
        mul_le_mul ha hb h0 (by norm_num)
    _ ≤ 1 / 100 := by norm_num

end Tower
end BoussinesqBlowup
