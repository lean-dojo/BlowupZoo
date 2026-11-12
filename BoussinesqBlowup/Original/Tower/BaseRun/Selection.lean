/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.Propagator
import BoussinesqBlowup.Original.OverTiltProfile
import BoussinesqBlowup.Original.ReducedSystem.Dressed.Parking
import BoussinesqBlowup.Original.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.Original.StageStep.Landing.Selection.SlopeFloor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.Tower.BaseRun.Built
import CAS.CEGA

/-!
# The prefix and the selection hypothesis of the base stage

Computes the prefix of the base stage before the manoeuvre (`base_prefix`) and proves the selection
hypothesis of a base run that lands (`base_hab`).
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- The manoeuvre of the base tower starts at `L1free / sqrt (κ A0)`. -/
private theorem base_prefix_aux_ms_def (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles) :
    (baseTower κ b hκ Pr).manStart 1 = b.firstFreeLength / Real.sqrt (κ * b.A0) := rfl

/-- The base tower does not stir. -/
private theorem base_prefix_aux_psi (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles) :
    (baseTower κ b hκ Pr).ψ = fun _ ↦ 0 := rfl

/-- The base tower starts at time `0`. -/
private theorem base_prefix_aux_t0 (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles) :
    (baseTower κ b hκ Pr).t 0 = 0 := by
  rfl

/-- Layer 1 of the base tower enters at time `0`. -/
private theorem base_prefix_aux_tIn1 (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles) :
    (baseTower κ b hκ Pr).tIn 1 = 0 := base_prefix_aux_t0 κ b hκ Pr

/-- The base frequency of the base tower is `N0`. -/
private theorem base_prefix_aux_N0 (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles) :
    (baseTower κ b hκ Pr).N 0 = b.N0 := by unfold TowerData.N; simp [baseTower]

/-- The base wave vector of the base tower is vertical, `e_1`. -/
private theorem base_prefix_aux_xiN0 (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles) (t : ℝ) :
    (baseTower κ b hκ Pr).xiN 0 t = e 1 := by
  unfold TowerData.xiN; simp [baseTower, frameE2]

/-- The base wave vector of the base tower is `N0 frameE2 0`. -/
private theorem base_prefix_aux_xi0 (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles) (t : ℝ) :
    (baseTower κ b hκ Pr).xi 0 t = b.N0 • frameE2 0 := by
  rfl

/-- The phase of layer 1 in the base tower is `x_0`. -/
private theorem base_prefix_aux_X1 (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles)
    (t : ℝ) (x : R2) :
    (baseTower κ b hκ Pr).X 1 t x = x 0 := by
  have hM := baseP1_M_pos κ b hκ
  have hseed : (baseBg b Pr (b.firstFreeLength / Real.sqrt (κ * b.A0))).seedDir = e 0 := by
    unfold Background.seedDir Background.e1' Background.e2'
    change frameE1 0 - (0 : ℝ) • frameE2 0 = e 0
    simp [frameE1, e]
  change Analysis.Poly.eval (phaseDatum
      (baseBg b Pr (b.firstFreeLength / Real.sqrt (κ * b.A0))) (baseP1 κ b hκ).M) x = x 0
  unfold phaseDatum
  rw [hseed, Analysis.D3_1_eval_jet]
  unfold Analysis.taylorTrunc
  rw [Finset.sum_eq_single 1]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        Analysis.jet_linForm_aux,
        Analysis.jet_linForm_aux]
    simp [e]
  · intro i _ hi
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have : Analysis.mixedPartial j (i - j) (Analysis.linForm (e 0 : R2)) 0 = 0 := by
      rw [Analysis.jet_linForm_aux]
      have h1 : ¬ (j = 1 ∧ i - j = 0) := by omega
      have h2 : ¬ (j = 0 ∧ i - j = 1) := by omega
      simp [h1, h2]
    rw [this]; ring
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- The wave vector of layer 1 in the base tower is horizontal, `e_0`. -/
private theorem base_prefix_aux_xiN1 (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles) (t : ℝ) :
    (baseTower κ b hκ Pr).xiN 1 t = e 0 := by
  unfold TowerData.xiN
  rw [ite_eq_right (by norm_num)]
  have hfun : (baseTower κ b hκ Pr).X 1 t = fun x : R2 ↦ x 0 :=
    funext (base_prefix_aux_X1 κ b hκ Pr t)
  rw [hfun]
  have hproj : (fun x : R2 ↦ x 0) = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ) := by
    funext x; simp
  have h0 : pd 0 (fun x : R2 ↦ x 0) 0 = 1 := by
    unfold pd; rw [hproj, ContinuousLinearMap.fderiv]; simp [e]
  have h1 : pd 1 (fun x : R2 ↦ x 0) 0 = 0 := by
    unfold pd; rw [hproj, ContinuousLinearMap.fderiv]; simp [e]
  rw [h0, h1]; simp

/-- The child tilt of the base tower is zero. -/
private theorem base_prefix_aux_childC (κ : ℝ) (b : BaseParams) (hκ : 0 < κ)
    (Pr : Profiles) (t : ℝ) :
    (baseTower κ b hκ Pr).childC 0 t = 0 := by
  unfold TowerData.childC
  rw [base_prefix_aux_xiN1, base_prefix_aux_xiN0]
  simp [e, EuclideanSpace.inner_single_left]

/-- The cross level of the base tower is `1`. -/
private theorem base_prefix_aux_khat (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles) (t : ℝ) :
    inner ℝ (perp ((baseTower κ b hκ Pr).xiN 1 t)) ((baseTower κ b hκ Pr).xiN 0 t) = 1 := by
  rw [base_prefix_aux_xiN1, base_prefix_aux_xiN0]
  simp [perp, e]

/-- The base vorticity of the base tower is zero. -/
private theorem base_prefix_aux_Om0 (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles) (t : ℝ) :
    (baseTower κ b hκ Pr).Om0 t = 0 := by
  unfold TowerData.Om0; simp [baseTower]

/-- The base stream function of the base tower vanishes. -/
private theorem base_prefix_aux_basePsi (κ : ℝ) (b : BaseParams) (hκ : 0 < κ)
    (Pr : Profiles) (t : ℝ) :
    (baseTower κ b hκ Pr).basePsi t = fun _ ↦ 0 := by
  funext x; unfold TowerData.basePsi; rw [base_prefix_aux_Om0]; simp

/-- The curl of zero is zero. -/
theorem base_prefix_aux_curl_zero (x : R2) : curl2 (fun _ : R2 ↦ (0 : R2)) x = 0 := by
  unfold curl2 pd; simp

/-- The base velocity of the base tower vanishes. -/
private theorem base_prefix_aux_uL0 (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles) (t : ℝ) :
    (baseTower κ b hκ Pr).uL 0 t = fun _ ↦ 0 := by
  rfl

/-- The stirrer of the base tower has zero speed. -/
private theorem base_prefix_aux_deriv_psi (κ : ℝ) (b : BaseParams) (hκ : 0 < κ)
    (Pr : Profiles) (t : ℝ) :
    deriv (baseTower κ b hκ Pr).ψ t = 0 := by
  rw [base_prefix_aux_psi]; exact deriv_const t 0

/-- The base layer of the base tower feels no strain. -/
private theorem base_prefix_aux_Strue0 (κ : ℝ) (b : BaseParams) (hκ : 0 < κ)
    (Pr : Profiles) (t : ℝ) :
    (baseTower κ b hκ Pr).Strue 0 t = 0 := by
  have hD : (baseTower κ b hκ Pr).Dlt 0 t = 0 := by
    unfold TowerData.Dlt Background.D
    have hU : ((baseTower κ b hκ Pr).bg 0 t).U t = fun _ ↦ (0 : R2) := by
      funext x
      change (baseTower κ b hκ Pr).Ult 0 (min t t) x = 0
      unfold TowerData.Ult TowerData.uSt
      rw [base_prefix_aux_deriv_psi]; simp
    rw [hU]; exact fderiv_const_apply _
  unfold TowerData.Strue
  rw [hD, base_prefix_aux_deriv_psi]; simp

/-- `hypRot a` in coordinates. -/
theorem base_prefix_aux_hypRot_apply (a : ℝ) (v : R2) :
    hypRot a v = (Real.cosh a * v 0 + Real.sinh a * v 1) • e 0 +
      (Real.sinh a * v 0 + Real.cosh a * v 1) • e 1 := by
  ext i; fin_cases i <;> simp [hypRot, ampGen, e]; ring

/-- `hypRot a ∘ hypRot c = hypRot (a + c)`. -/
theorem base_prefix_aux_hypRot_add (a c : ℝ) : (hypRot a).comp (hypRot c) = hypRot (a + c) := by
  ext v i
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [base_prefix_aux_hypRot_apply, base_prefix_aux_hypRot_apply,
      base_prefix_aux_hypRot_apply (a + c), Real.cosh_add, Real.sinh_add]
  fin_cases i <;> simp [e] <;> ring

/-- `hypRot 0` is the identity. -/
theorem base_prefix_aux_hypRot_zero : hypRot 0 = ContinuousLinearMap.id ℝ R2 := by
  ext v i; fin_cases i <;> simp [hypRot]

/-- `hypRot a * hypRot c = hypRot (a + c)` in the ring of linear maps. -/
private theorem base_prefix_aux_hypRot_mul (a c : ℝ) : hypRot a * hypRot c = hypRot (a + c) :=
  base_prefix_aux_hypRot_add a c

/-- `hypRot a` is a unit with inverse `hypRot (-a)`. -/
private theorem base_prefix_aux_hypRot_unit (a : ℝ) : ∃ u : (R2 →L[ℝ] R2)ˣ,
    (u : R2 →L[ℝ] R2) = hypRot a ∧
    (↑u⁻¹ : R2 →L[ℝ] R2) = hypRot (-a) := by
  refine ⟨⟨hypRot a, hypRot (-a), ?_, ?_⟩, rfl, rfl⟩
  · rw [base_prefix_aux_hypRot_mul, add_neg_cancel, base_prefix_aux_hypRot_zero]; rfl
  · rw [base_prefix_aux_hypRot_mul, neg_add_cancel, base_prefix_aux_hypRot_zero]; rfl

/-- `hypRot a` is invertible. -/
theorem base_prefix_aux_hypRot_isUnit (a : ℝ) : IsUnit (hypRot a) := by
  obtain ⟨u, hu, -⟩ := base_prefix_aux_hypRot_unit a; exact ⟨u, hu⟩

/-- The inverse of `hypRot a` is `hypRot (-a)`. -/
theorem base_prefix_aux_hypRot_inverse (a : ℝ) : Ring.inverse (hypRot a) = hypRot (-a) := by
  obtain ⟨u, hu, hu'⟩ := base_prefix_aux_hypRot_unit a
  rw [← hu, Ring.inverse_unit, hu']

/-- In the base tower layer 1 grows as `cosh (sqrt (κ A0) t)` with `whatD = sinh (sqrt (κ A0) t)`.
-/
private theorem base_prefix_aux_growth (κ : ℝ) (b : BaseParams) (hκ : 0 < κ)
    (Pr : Profiles) (t : ℝ) :
    (baseTower κ b hκ Pr).growth 1 t = Real.cosh (Real.sqrt (κ * b.A0) * t) ∧
    (baseTower κ b hκ Pr).whatD 1 t = Real.sinh (Real.sqrt (κ * b.A0) * t) := by
  unfold TowerData.growth TowerData.whatD
  rw [base_prefix_aux_tIn1]
  change hypRot (Real.sqrt (κ * b.A0) * (t - 0)) (e 0) 0 = _ ∧
      hypRot (Real.sqrt (κ * b.A0) * (t - 0)) (e 0) 1 = _
  rw [sub_zero, base_prefix_aux_hypRot_apply]
  constructor <;> simp [e]

/-- In the base tower `frakAman 0 = κ A0`. -/
private theorem base_prefix_aux_frakAman (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles) :
    (baseTower κ b hκ Pr).frakAman 0 = κ * b.A0 := by
  have hN0 := b.N0_pos
  have hA0 : 0 < b.A0 := lt_of_lt_of_le one_pos b.A0_ge
  unfold TowerData.frakAman TowerData.Agrad TowerData.Theta
  rw [ite_eq_left rfl, base_prefix_aux_xi0]
  change κ * (|b.Theta0| * ‖b.N0 • frameE2 0‖) = κ * b.A0
  unfold BaseParams.Theta0
  rw [abs_neg, abs_of_pos (div_pos hA0 hN0), norm_smul, Real.norm_eq_abs, abs_of_pos hN0]
  have : ‖frameE2 (0 : ℝ)‖ = 1 := by simp [frameE2, e, PiLp.norm_single]
  rw [this]; field_simp

/-- The tilt of layer 1 in the base tower is positive and small. -/
private theorem base_prefix_aux_psi0 (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles)
    (ha1 : 1 ≤ κ * b.A0) : 0 < (baseTower κ b hκ Pr).psi0 1 ∧ (baseTower κ b hκ Pr).psi0 1 ≤ 1 := by
  have hA0 : 0 < b.A0 := lt_of_lt_of_le one_pos b.A0_ge
  have ha : 0 < κ * b.A0 := mul_pos hκ hA0
  unfold TowerData.psi0 LayerParams.psi0
  change 0 < 0.45 / Real.sqrt 2 * (κ * b.A0) ^ (-(1 / 3 : ℝ)) ∧
      0.45 / Real.sqrt 2 * (κ * b.A0) ^ (-(1 / 3 : ℝ)) ≤ 1
  have h2 : 1 ≤ Real.sqrt 2 := by norm_num
  have hc : 0 < 0.45 / Real.sqrt 2 := div_pos (by norm_num) (by linarith)
  have hc1 : 0.45 / Real.sqrt 2 ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hp : 0 < (κ * b.A0) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos ha _
  have hp1 : (κ * b.A0) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
  exact ⟨mul_pos hc hp, by nlinarith⟩

/-- A recipe transported along an equality of backgrounds keeps its kinematics and its layers. -/
private theorem base_prefix_aux_transport {κ' : ℝ} {M : ℕ} {B B' : Background} (h : B' = B)
    (R : RecipeKin κ' M B) (Pr' : Profiles)
    (p : LayerParams) (Nprev : ℝ) :
    ∃ R' : RecipeKin κ' M B', (∀ t x, R'.X t x = R.X t x) ∧ (∀ t s, R'.Phi t s = R.Phi t s) ∧
    (∀ t s, R'.Rhat t s = R.Rhat t s) ∧
      ∀ t x, thetaLayer Pr' p R' Nprev t x = thetaLayer Pr' p R Nprev t x ∧
        omegaLayer Pr' p R' Nprev t x = omegaLayer Pr' p R Nprev t x ∧ uLayer Pr' p R' Nprev t x =
          uLayer Pr' p R Nprev t x := by
  subst h
  exact ⟨R, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩

/-- The background of layer 1 in the base tower is `baseBg`. -/
private theorem base_prefix_aux_bg (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles) (τ : ℝ) :
    (baseTower κ b hκ Pr).bg 1 τ = baseBg b Pr τ := by
  have hU : ∀ t, (baseTower κ b hκ Pr).Ult 1 t = fun _ ↦ (0 : R2) := by
    intro t; funext x
    unfold TowerData.Ult TowerData.uSt
    rw [base_prefix_aux_deriv_psi, Finset.sum_range_one, base_prefix_aux_uL0]; simp
  have hTh : ∀ t, (baseTower κ b hκ Pr).Thlt 1 t = fun x ↦ baseTheta0 b Pr x := by
    intro t; funext x
    unfold TowerData.Thlt
    rw [Finset.sum_range_one]; simp [baseTower]
  have hOm : ∀ t, (baseTower κ b hκ Pr).Omlt 1 t = fun _ ↦ (0 : ℝ) := by
    intro t; funext x
    unfold TowerData.Omlt TowerData.omSt
    rw [base_prefix_aux_deriv_psi, Finset.sum_range_one]; simp [baseTower]
  have hfr : (baseTower κ b hκ Pr).frameAt 1 = 0 := by unfold TowerData.frameAt; simp
  unfold TowerData.bg baseBg
  simp only [Background.mk.injEq]
  refine ⟨base_prefix_aux_tIn1 κ b hκ Pr, trivial, ?_, ?_, ?_, ?_, hfr, ?_⟩
  · funext t; rfl
  · funext t; exact hU _
  · funext t; exact hTh _
  · funext t; exact hOm _
  · unfold TowerData.entryXOf; simp

/-- `hypRot (σ (t - s))` is jointly continuous. -/
theorem base_prefix_aux_hypRot_cont (σ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ hypRot (σ * (p.1 - p.2))) := by
  unfold hypRot
  fun_prop

/-- The base tower satisfies its base conditions, has `β = 1/80`, no stirring and the free growth of
layer 1, and is a partial run of itself up to its manoeuvre start for every hump length. -/
private theorem base_prefix_aux_main (κ : ℝ) (b : BaseParams) (hκ : 0 < κ) (Pr : Profiles)
    (hnorm : κ * b.A0 = 1e5) (hN0 : Real.sqrt (κ * b.A0) / 2 ≤ b.N0) :
    (baseTower κ b hκ Pr).BaseOK ∧ ((baseTower κ b hκ Pr).P 1).β = 1 / 80 ∧
      ((baseTower κ b hκ Pr).ψ = fun _ ↦ 0) ∧ (baseTower κ b hκ Pr).t 0 = 0 ∧
      0 < (baseTower κ b hκ Pr).manStart 1 ∧
      (∀ t' ∈ Icc 0 ((baseTower κ b hκ Pr).manStart 1),
        (∀ x, (baseTower κ b hκ Pr).X 1 t' x = x 0) ∧
        (∀ s ∈ Icc 0 ((baseTower κ b hκ Pr).manStart 1), (baseTower κ b hκ Pr).Phi 1 t' s =
          ContinuousLinearMap.id ℝ R2) ∧
        (baseTower κ b hκ Pr).growth 1 t' =
          Real.cosh (Real.sqrt (κ * (baseTower κ b hκ Pr).base.A0) * t') ∧
        (baseTower κ b hκ Pr).whatD 1 t' =
          Real.sinh (Real.sqrt (κ * (baseTower κ b hκ Pr).base.A0) * t') ∧
        (baseTower κ b hκ Pr).childC 0 t' = 0 ∧ (baseTower κ b hκ Pr).Om0 t' = 0 ∧
        inner ℝ (perp ((baseTower κ b hκ Pr).xiN 1 t')) ((baseTower κ b hκ Pr).xiN 0 t') = 1) ∧
      ∀ c : ControlMember flatScheme,
        IsPartialRun (baseTower κ b hκ Pr) (baseTower κ b hκ Pr) 0 c (1 / 80)
          ((baseTower κ b hκ Pr).manStart 1) := by
  have hA0 : 0 < b.A0 := lt_of_lt_of_le one_pos b.A0_ge
  have hσ : 0 < Real.sqrt (κ * b.A0) := Real.sqrt_pos.mpr (mul_pos hκ hA0)
  have hms : 0 < (baseTower κ b hκ Pr).manStart 1 := by
    rw [base_prefix_aux_ms_def]; exact div_pos b.firstFreeLength_pos hσ
  have ht0 := base_prefix_aux_t0 κ b hκ Pr
  have hψ := base_prefix_aux_psi κ b hκ Pr
  have hBOK : (baseTower κ b hκ Pr).BaseOK := by
    refine ⟨ht0, ?_, fun _ _ ↦ rfl, hnorm, hN0, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
    · refine ⟨rfl, ?_⟩
      rw [hψ]; exact congrFun (derivWithin_const _ (0 : ℝ)) 0
    · intro t' _ x
      rw [base_prefix_aux_xi0, hψ]
      change baseTheta0 b Pr x = _
      rfl
    · intro t' _ x
      rw [base_prefix_aux_basePsi, perpGrad_zero, base_prefix_aux_uL0]
    · intro t' _ x
      rw [base_prefix_aux_uL0, base_prefix_aux_curl_zero]
      simp [baseTower]
    · intro t' _
      exact base_prefix_aux_growth κ b hκ Pr t'
  refine ⟨hBOK, rfl, hψ, ht0, hms, fun t' _ ↦
      ⟨base_prefix_aux_X1 κ b hκ Pr t', fun _ _ ↦ rfl, (base_prefix_aux_growth κ b hκ Pr t').1,
    (base_prefix_aux_growth κ b hκ Pr t').2, base_prefix_aux_childC κ b hκ Pr t',
      base_prefix_aux_Om0 κ b hκ Pr t', base_prefix_aux_khat κ b hκ Pr t'⟩, fun c ↦ ?_⟩
  have hψ₀ := base_prefix_aux_psi0 κ b hκ Pr (by rw [hnorm]; norm_num)
  have hX0 : TowerData.entryXOf 1 = 0 := by unfold TowerData.entryXOf; simp
  refine ⟨⟨rfl, fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦
      rfl, rfl, fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩,
      fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩, rfl, ?_, by rw [ht0]; exact hms.le, by rw [ht0]; exact hms, ?_,
    fun h ↦ absurd h (by norm_num), fun _ ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (0.45 : ℝ) / Real.sqrt 2 = (baseTower κ b hκ Pr).steerSched 1
    unfold TowerData.steerSched Schedule.steerR; simp
  · rw [ht0, base_prefix_aux_childC, hX0]; simp
  · rw [base_prefix_aux_childC, hX0]; simp
  · intro t' _
    rw [base_prefix_aux_Strue0, neg_zero, hψ]
    exact hasDerivWithinAt_const _ _ _
  · rw [hψ]; exact contDiffOn_const
  · rw [hψ, ht0, base_prefix_aux_Strue0, neg_zero]
    exact ⟨differentiableAt_const _, differentiableAt_const _, deriv_const _ _⟩
  · intro m hm1 hm2
    obtain rfl : m = 1 := le_antisymm hm2 hm1
    refine ⟨continuousOn_const, ?_, fun s _ t' _ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · exact (base_prefix_aux_hypRot_cont (Real.sqrt (κ * b.A0))).continuousOn
    · change IsUnit (ContinuousLinearMap.id ℝ R2); exact isUnit_one
    · change ContinuousLinearMap.id ℝ R2 =
          (ContinuousLinearMap.id ℝ R2).comp (Ring.inverse (ContinuousLinearMap.id ℝ R2))
      rw [show ContinuousLinearMap.id ℝ R2 = (1 : R2 →L[ℝ] R2) from rfl, Ring.inverse_one]; rfl
    · exact base_prefix_aux_hypRot_isUnit _
    · change hypRot (Real.sqrt (κ * b.A0) * (t' - s)) =
        (hypRot (Real.sqrt (κ * b.A0) * (t' - (baseTower κ b hκ Pr).tIn 1))).comp
          (Ring.inverse (hypRot (Real.sqrt (κ * b.A0) * (s - (baseTower κ b hκ Pr).tIn 1))))
      rw [base_prefix_aux_hypRot_inverse, base_prefix_aux_hypRot_add]; congr 1; ring
  · intro _
    refine ⟨?_, ?_⟩
    · change κ * b.A0 = (baseTower κ b hκ Pr).frakAman 0; rw [base_prefix_aux_frakAman]
    · obtain ⟨pe, C, SD, hexc, hC0, hpe0⟩ :=
        Evolution.Tower.local_step_repack_aux_fakeExc ((baseTower κ b hκ Pr).psi0 1) 0 c.D hψ₀.1
          hψ₀.2 zero_le_one
      have hslow : ∀ t' ∈ Icc ((baseTower κ b hκ Pr).manStart 1) ((baseTower κ b hκ Pr).manStart 1),
          (baseTower κ b hκ Pr).slow 0 t' = 0 := by
        intro t' ht'
        have : t' = (baseTower κ b hκ Pr).manStart 1 := le_antisymm ht'.2 ht'.1
        rw [this]; unfold TowerData.slow; simp
      refine ⟨fun _ ↦ 0, pe, C, SD, by rw [hψ], fun t' _ ↦ ?_, hexc, fun t' ht' ↦ ⟨?_, ?_⟩⟩
      · rw [base_prefix_aux_Strue0, neg_zero]; exact hasDerivWithinAt_const _ _ _
      · rw [hslow t' ht', hC0, base_prefix_aux_childC]; ring
      · rw [hslow t' ht', hpe0, hψ]; simp
  · intro m hm1 hm2
    obtain rfl : m = 1 := le_antisymm hm2 hm1
    obtain ⟨R', hX, hPhi, hRhat, hreal⟩ :=
      base_prefix_aux_transport (base_prefix_aux_bg κ b hκ Pr ((baseTower κ b hκ Pr).manStart 1))
      (baseKin κ b Pr (b.firstFreeLength / Real.sqrt (κ * b.A0)) (baseP1 κ b hκ).M
        (baseP1_M_pos κ b hκ)) Pr
        (baseP1 κ b hκ) b.N0
    refine ⟨R', ⟨fun t' _ x ↦ ?_, fun s _ t' _ ↦ ?_, fun s _ t' _ ↦ ?_⟩, fun t' _ x ↦ ?_⟩
    · exact hX t' x
    · exact hPhi t' s
    · exact hRhat t' s
    · obtain ⟨h1, h2, h3⟩ := hreal t' x
      rw [show (baseTower κ b hκ Pr).N (1 - 1) = b.N0 from base_prefix_aux_N0 κ b hκ Pr]
      refine ⟨?_, ?_, ?_⟩
      · change _ = thetaLayer Pr (baseP1 κ b hκ) R' b.N0 t' x; rw [h1]; simp [baseTower]
      · change _ = omegaLayer Pr (baseP1 κ b hκ) R' b.N0 t' x; rw [h2]; simp [baseTower]
      · change _ = uLayer Pr (baseP1 κ b hκ) R' b.N0 t' x; rw [h3]; simp [baseTower]

/-- The prefix of the base stage: the base tower with its base conditions, free growth of layer 1 as
`cosh` and `sinh`, zero child tilt and base vorticity, cross level `1`, and a partial run of itself
up to the manoeuvre start. -/
theorem base_prefix (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (Pr : Profiles) (L : ℝ) (hL : 2 ≤ L) :
    ∃ T₀ : TowerData κ Pr, T₀ = baseTower κ (baseParamsOf κ hκ hκ' L (by linarith)) hκ Pr ∧
      T₀.base = baseParamsOf κ hκ hκ' L (by linarith) ∧ T₀.BaseOK ∧ (T₀.P 1).β = 1 / 80 ∧
      (T₀.ψ = fun _ ↦ 0) ∧ T₀.t 0 = 0 ∧ 0 < T₀.manStart 1 ∧
      (∀ t' ∈ Icc 0 (T₀.manStart 1),
        (∀ x, T₀.X 1 t' x = x 0) ∧
        (∀ s ∈ Icc 0 (T₀.manStart 1), T₀.Phi 1 t' s = ContinuousLinearMap.id ℝ R2) ∧
        T₀.growth 1 t' = Real.cosh (Real.sqrt (κ * T₀.base.A0) * t') ∧
        T₀.whatD 1 t' = Real.sinh (Real.sqrt (κ * T₀.base.A0) * t') ∧
        T₀.childC 0 t' = 0 ∧ T₀.Om0 t' = 0 ∧ inner ℝ (perp (T₀.xiN 1 t')) (T₀.xiN 0 t') = 1) ∧
      ∀ c : ControlMember flatScheme, IsPartialRun T₀ T₀ 0 c (1 / 80) (T₀.manStart 1) := by
  have hnorm : κ * (baseParamsOf κ hκ hκ' L (by linarith)).A0 = 1e5 := by
    change κ * (1e5 / κ) = 1e5; field_simp
  have hN0 : Real.sqrt (κ * (baseParamsOf κ hκ hκ' L (by linarith)).A0) / 2 ≤
      (baseParamsOf κ hκ hκ' L (by linarith)).N0 := by
    rw [hnorm]; change Real.sqrt 1e5 / 2 ≤ Real.sqrt 1e5; linarith [Real.sqrt_nonneg (1e5 : ℝ)]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    base_prefix_aux_main κ (baseParamsOf κ hκ hκ' L (by linarith)) hκ Pr hnorm hN0
  exact ⟨_, rfl, rfl, h1, h2, h3, h4, h5, h6, h7⟩

/-- The coefficients of a recipe matching layer 1 on a base run: `a = ψ0^2 / feedDen ψ0 C` and
`b = cos ψ - (C / ψ0) sin ψ`, with the growth and `whatD` of the tower. -/
private theorem base_hab_aux_reads {κ : ℝ} {Pr : Profiles} (T₀ T : TowerData κ Pr) (hB₀ : T₀.BaseOK)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (c : ControlMember flatScheme) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80)) (hB : T.BaseOK)
    (R : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1))) (hK : T.IsKinOn 1 (T.t 1) R) :
    (T.bg 1 (T.t 1)).tIn = 0 ∧ (T.bg 1 (T.t 1)).τ = T.t 1 ∧ (T.bg 1 (T.t 1)).sigma κ =
      Real.sqrt (κ * T.base.A0) ∧
    ∀ u ∈ Icc 0 (T.t 1),
      R.a u = T.psi0 1 ^ 2 / feedDen (T.psi0 1) (T.childC 0 u) ∧
      R.b u = Real.cos (T.ψ u) - T.childC 0 u / T.psi0 1 * Real.sin (T.ψ u) ∧
      R.growth u = T.growth 1 u ∧ R.whatD u = T.whatD 1 u := by
  obtain ⟨hκ, -, -, -, -⟩ := id hb
  have ht0 : T.t 0 = 0 := hB.t_zero
  have htIn : T.tIn 1 = 0 := by change T.t 0 = 0; exact ht0
  have hms : 0 < T.manStart 1 ∧ T.manStart 1 < T.t 1 := by
    have h := hrun.tD_gt; rw [hB₀.t_zero] at h; exact h
  have ht1 : 0 < T.t 1 := hms.1.trans hms.2
  have hpr : IsPartialRun T₀ T 0 c (1 / 80) (T.t 1) :=
    isPartialRun_of_isStageRun T₀ T 0 c (1 / 80) hrun (by rw [hB₀.t_zero]) (T.t 1)
      ⟨by rw [hB₀.t_zero]; exact ht1.le, le_rfl⟩
  have hψ' : T.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) :=
    (base_drive_aux_scalars T hB).1
  have hψpos : 0 < T.psi0 1 := by rw [hψ']; positivity
  have hA0 : 0 ≤ T.base.A0 := zero_le_one.trans T.base.A0_ge
  have hlevel := base_drive_level T₀ T c (1 / 80) (T.t 1) hpr hB
  have hfn0 : ‖frameE2 (T.ψ 0)‖ = 1 :=
    BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hAf4 : T.Aflat4 1 = T.base.A0 := by
    unfold TowerData.Aflat4 TowerData.Glt
    rw [htIn, (base_reduced_aux_site T hB 0 0 le_rfl le_rfl).2.2.1, norm_neg,
        norm_smul, hfn0, mul_one,
      Real.norm_of_nonneg hA0]
  have hAf : (T.bg 1 (T.t 1)).Aflat = T.Aflat4 1 := by
    simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
        Tower.TowerData.bg,
      min_self, min_eq_left (show T.tIn 1 ≤ T.t 1 by rw [htIn]; exact ht1.le)]
  refine ⟨htIn, rfl, by rw [Background.sigma, hAf, hAf4], fun u hu ↦ ?_⟩
  have huI : u ∈ Icc (T.tIn 1) (T.t 1) := by rw [htIn]; exact hu
  have hsJ : T.tIn 1 ∈ Icc (T.tIn 1) (T.t 1) := ⟨le_rfl, by rw [htIn]; exact ht1.le⟩
  obtain ⟨hx0, hn0, hG, -⟩ := base_reduced_aux_site T hB u (T.t 1) hu.1 hu.2
  have hX : Analysis.Poly.eval (R.Xt u) = T.X 1 u := by funext x; exact hK.X_eq u huI x
  have hxiN : Layer.xiN R.Xt u = T.xiN 1 u := by
    rw [Tower.TowerData.xiN, ite_eq_right one_ne_zero, Layer.xiN,
        TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
  have hRY : R.Rhat u (T.tIn 1) = T.Rhat 1 u (T.tIn 1) := hK.Rhat_eq _ hsJ _ huI
  have hL : inner ℝ (perp (T.xiN 1 u)) (T.xiN 0 u) = 1 := hlevel u (by rw [hB₀.t_zero]; exact hu)
  have hLe : inner ℝ (perp (T.xiN 1 u)) (frameE2 (T.ψ u)) = 1 := by rw [← hx0]; exact hL
  have hCform : T.childC 0 u = T.psi0 1 * inner ℝ (T.xiN 1 u) (frameE2 (T.ψ u)) := by
    unfold TowerData.childC; rw [hn0, inv_one, one_smul, hL, div_one, hx0]
  have hsq : ‖T.xiN 1 u‖ ^ 2 = 1 + (T.childC 0 u / T.psi0 1) ^ 2 := by
    rw [base_drive_aux_norm_sq (T.xiN 1 u) (T.ψ u), hLe, hCform,
        mul_div_cancel_left₀ _ hψpos.ne']; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change aCoef (T.bg 1 (T.t 1)) R.Xt u = _
    rw [aCoef, hxiN, hAf, hAf4, hsq]
    have hGeq : (T.bg 1 (T.t 1)).G u = -(T.base.A0 • frameE2 (T.ψ u)) := hG
    rw [hGeq, inner_neg_right, real_inner_smul_right, hLe, mul_one, neg_neg]
    have hA0pos : 0 < T.base.A0 := lt_of_lt_of_le one_pos T.base.A0_ge
    unfold feedDen
    field_simp
  · change bCoef R.Xt u = _
    rw [bCoef, hxiN]
    exact (base_reduced_aux_coords (T.xiN 1 u) (T.ψ u) (T.psi0 1) (T.childC 0 u)
        hψpos.ne' hLe hCform).1
  · change R.Rhat u (T.bg 1 (T.t 1)).tIn (e 0) 0 = _
    rw [show (T.bg 1 (T.t 1)).tIn = T.tIn 1 from rfl, hRY]; rfl
  · change R.Rhat u (T.bg 1 (T.t 1)).tIn (e 0) 1 = _
    rw [show (T.bg 1 (T.t 1)).tIn = T.tIn 1 from rfl, hRY]; rfl

/-- Before its manoeuvre a base run has no stirring, zero child tilt, and layer 1 growing freely
with the hyperbolic propagator. -/
private theorem base_hab_aux_free {κ : ℝ} {Pr : Profiles} (T₀ T : TowerData κ Pr) (hB₀ : T₀.BaseOK)
    (hψ₀ : T₀.ψ = fun _ ↦ 0)
    (hT₀ : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀ =
      baseTower κ (baseParamsOf κ hκ hκ' L (by linarith)) hκ Pr)
    (c : ControlMember flatScheme) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80)) (hB : T.BaseOK)
    (hbase : T.base = T₀.base)
    (hag : RunsAgreeUpTo T₀ T 0 (T₀.manStart 1)) :
    ∀ u ∈ Icc 0 (T.manStart 1), T.ψ u = 0 ∧ T.childC 0 u = 0 ∧
      T.growth 1 u = Real.cosh (Real.sqrt (κ * T.base.A0) * u) ∧
      T.whatD 1 u = Real.sinh (Real.sqrt (κ * T.base.A0) * u) ∧
      ∀ s ∈ Icc 0 (T.manStart 1), T.Rhat 1 u s = hypRot (Real.sqrt (κ * T.base.A0) * (u - s)) := by
  obtain ⟨hκ, hκ', Lfw, hL, hT⟩ := hT₀
  have htIn : T.tIn 1 = 0 := by change T.t 0 = 0; exact hB.t_zero
  have htIn₀ : T₀.tIn 1 = 0 := by change T₀.t 0 = 0; exact hB₀.t_zero
  have hms₀ : T₀.manStart 1 = T.manStart 1 := hag.2.2.2 (Or.inl le_rfl)
  have hms0 : 0 ≤ T.manStart 1 := by
    have h := hrun.tD_gt; rw [hB₀.t_zero] at h; exact h.1.le
  have hbA : κ * T.base.A0 = κ * T₀.base.A0 := by rw [hbase]
  have hψT : T.psi0 1 = T₀.psi0 1 := by
    rw [(base_drive_aux_scalars T hB).1, (base_drive_aux_scalars T₀ hB₀).1]
  have hRhat₀ : ∀ t s, T₀.Rhat 1 t s = hypRot (Real.sqrt (κ * T₀.base.A0) * (t - s)) := by
    intro t s; rw [hT]; rfl
  intro u hu
  have hu₀ : u ∈ Icc (T₀.tIn 1) (T₀.manStart 1) :=
    ⟨by rw [htIn₀]; exact hu.1, by rw [hms₀]; exact hu.2⟩
  have hkin := hag.2.2.1 1 le_rfl le_rfl u hu₀
  have hψu : T.ψ u = 0 := by
    rw [← hag.1 u (by rw [hms₀]; exact hu.2), hT]; rfl
  have hXeq : T.X 1 u = T₀.X 1 u := by funext x; exact (hkin.1 x).symm
  have hxi1 : T.xiN 1 u = T₀.xiN 1 u := by
    unfold TowerData.xiN; rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero, hXeq]
  have hxi0 : T.xiN 0 u = T₀.xiN 0 u := by
    have hψ₀u : T₀.ψ u = 0 := by rw [hψ₀]
    unfold TowerData.xiN; rw [ite_eq_left rfl, ite_eq_left rfl, hψu, hψ₀u]
  have hC : T.childC 0 u = 0 := by
    have h0 : T₀.childC 0 u = 0 := by rw [hT]; exact base_prefix_aux_childC κ _ hκ Pr u
    unfold TowerData.childC at h0 ⊢
    rw [hxi1, hxi0, hψT]; exact h0
  have hR : ∀ s ∈ Icc 0 (T.manStart 1), T.Rhat 1 u s =
      hypRot (Real.sqrt (κ * T.base.A0) * (u - s)) := by
    grind
  refine ⟨hψu, hC, ?_, ?_, hR⟩
  · unfold TowerData.growth
    rw [htIn, hR 0 ⟨le_rfl, hms0⟩, sub_zero, base_prefix_aux_hypRot_apply]; simp [e]
  · unfold TowerData.whatD
    rw [htIn, hR 0 ⟨le_rfl, hms0⟩, sub_zero, base_prefix_aux_hypRot_apply]; simp [e]

/-- `tanh x ≥ 0.96` for `x ≥ 2`. -/
theorem base_hab_aux_tanh_two (x : ℝ) (hx : 2 ≤ x) : 0.96 ≤ Real.tanh x := by
  have hmono : Real.tanh 2 ≤ Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
    have h0 : 0 ≤ Real.sinh (x - 2) := Real.sinh_nonneg_iff.2 (by linarith)
    rw [Real.sinh_sub] at h0
    linarith
  refine le_trans ?_ hmono
  have hE : (7.38 : ℝ) ≤ Real.exp 2 := by cega
  have hpos : 0 < Real.exp (2 : ℝ) := Real.exp_pos _
  have hinv : Real.exp (-(2 : ℝ)) = (Real.exp 2)⁻¹ := by rw [Real.exp_neg]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hinv, le_div_iff₀ (by positivity)]
  rw [show (Real.exp 2 + (Real.exp 2)⁻¹) / 2 =
      (Real.exp 2 * Real.exp 2 + 1) / (2 * Real.exp 2) by field_simp,
    show (Real.exp 2 - (Real.exp 2)⁻¹) / 2 =
      (Real.exp 2 * Real.exp 2 - 1) / (2 * Real.exp 2) by field_simp,
    mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hE, hpos, mul_le_mul hE hE (by norm_num) hpos.le]

/-- The torque coefficient `cos (ψ0 H) - (C / ψ0) sin (ψ0 H)` is `cos (ψ0 H) (1 - overTilt)`, with
`cos (ψ0 H) > 0`. -/
theorem base_hab_aux_torque {ψ₀ H C : ℝ} (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1 / 100) (hH : 0 ≤ H ∧ H ≤ 1) :
    Real.cos (ψ₀ * H) - C / ψ₀ * Real.sin (ψ₀ * H) = Real.cos (ψ₀ * H) * (1 - overTilt ψ₀ H C) ∧
      0 < Real.cos (ψ₀ * H) := by
  have hx0 : 0 ≤ ψ₀ * H := mul_nonneg hψ.le hH.1
  have hx1 : ψ₀ * H < Real.pi / 2 := by cega
  have hcos : 0 < Real.cos (ψ₀ * H) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  refine ⟨?_, hcos⟩
  unfold overTilt
  rw [Real.tan_eq_sin_div_cos]
  field_simp

/-- Before the crossing of a base run, `psi0 whatD ≤ 0.32 growth`, `whatD ≥ 0.63 growth`, and the
stirrer follows the step `psi0 flatStep`. -/
private theorem base_hab_aux_run {κ : ℝ} {Pr : Profiles} (hW : FlatWindowsUndressed)
    (T₀ T : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (hψ₀ : T₀.ψ = fun _ ↦ 0)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (hT₀ : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀ =
      baseTower κ (baseParamsOf κ hκ hκ' L (by linarith)) hκ Pr)
    (c : ControlMember flatScheme) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80)) (hB : T.BaseOK)
    (hbase : T.base = T₀.base)
    (hag : RunsAgreeUpTo T₀ T 0 (T₀.manStart 1))
    (sv σv : ℝ) (hcr : Evolution.Tower.Crossed T 0 sv)
    (hψeq : ∀ s ∈ Icc 0 (sv + c.D), T.ψ (T.ofSlow 0 s) =
      T.psi0 1 * ReducedSystem.flatRealizedControl (T.psi0 1) σv c.D sv (fun s' ↦
        T.childC 0 (T.ofSlow 0 s')) s)
    (hSD : T.slow 0 (T.t 1) = sv + c.D) :
    ∀ s ∈ Icc 0 sv, 0 < T.growth 1 (T.ofSlow 0 s) ∧
      T.psi0 1 * T.whatD 1 (T.ofSlow 0 s) ≤ 0.32 * T.growth 1 (T.ofSlow 0 s) ∧
      0.63 * T.growth 1 (T.ofSlow 0 s) ≤ T.whatD 1 (T.ofSlow 0 s) ∧
      T.ψ (T.ofSlow 0 s) = T.psi0 1 * flatStep s := by
  obtain ⟨hκ, hκ', Lfw, hL, hbL⟩ := id hb
  have ht0 : T.t 0 = 0 := hB.t_zero
  have htIn : T.tIn 1 = 0 := by change T.t 0 = 0; exact ht0
  have hms : 0 < T.manStart 1 ∧ T.manStart 1 < T.t 1 := by
    have h := hrun.tD_gt; rw [hB₀.t_zero] at h; exact h
  have ht1 : 0 < T.t 1 := hms.1.trans hms.2
  have hpr : IsPartialRun T₀ T 0 c (1 / 80) (T.t 1) :=
    isPartialRun_of_isStageRun T₀ T 0 c (1 / 80) hrun (by rw [hB₀.t_zero]) (T.t 1)
      ⟨by rw [hB₀.t_zero]; exact ht1.le, le_rfl⟩
  obtain ⟨hψ', hϖ', -, -, hmsL, -⟩ := base_drive_aux_scalars T hB
  have hψpos : 0 < T.psi0 1 := by rw [hψ']; positivity
  have hψle : T.psi0 1 ≤ 1 / 100 := by rw [hψ']; exact base_drive_aux_psi0_small
  have hκA : κ * T.base.A0 = 1e5 := hB.normalisation
  have hσ₀ : Real.sqrt (κ * T.base.A0) = Real.sqrt 1e5 := by rw [hκA]
  have hσpos : 0 < Real.sqrt (κ * T.base.A0) := by rw [hσ₀]; positivity
  have hϖ : 0 < T.varpiS 0 := by rw [hϖ']; positivity
  have hLeq : T.base.firstFreeLength = Lfw := by rw [hbase, hbL]; rfl
  have hmsval : T.manStart 1 = Lfw / Real.sqrt (κ * T.base.A0) := by rw [hmsL, hσ₀, hLeq]
  have hσms : 2 ≤ Real.sqrt (κ * T.base.A0) * T.manStart 1 := by
    rw [hmsval, mul_div_cancel₀ _ hσpos.ne']; exact hL
  have hms₀ : T₀.manStart 1 = T.manStart 1 := hag.2.2.2 (Or.inl le_rfl)
  have hslow : ∀ t', T.slow 0 t' = T.varpiS 0 * (t' - T.manStart 1) := fun _ ↦ rfl
  have hsof : ∀ t', T.ofSlow 0 (T.slow 0 t') = t' := fun t' ↦ by
    rw [hslow]; unfold TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hofsmono : StrictMono (T.ofSlow 0) := fun a b hab ↦ by
    unfold TowerData.ofSlow; linarith [div_lt_div_of_pos_right hab hϖ]
  obtain ⟨hsv0, hbefore, hcross⟩ := hcr
  have hD : 0 < c.D := c.pos
  have htv1 : T.ofSlow 0 sv < T.t 1 := by
    have h : T.t 1 = T.ofSlow 0 (sv + c.D) := by rw [← hSD, hsof]
    rw [h]; exact hofsmono (by linarith)
  have hfree := base_hab_aux_free T₀ T hB₀ hψ₀ hT₀ c hrun hB hbase hag
  obtain ⟨hsol, hz0⟩ := base_reduced T₀ T hB₀ c (T.t 1) hpr hB (by rw [hms₀]; exact hms.2.le) hag
  obtain ⟨-, -, -, -, hW6, -, -, -, -⟩ := base_sv_window hW T₀ T hB₀ c (T.t 1) hpr hB
    (by rw [hms₀]; exact hms.2.le) hag hϖ hψpos hψle sv ⟨hsv0, hbefore, hcross⟩ htv1.le
  have hzC : ∀ s, (T.zOf 0 s).C = T.childC 0 (T.ofSlow 0 s) := fun s ↦ rfl
  have hzΘ : ∀ s, (T.zOf 0 s).Θ = T.growth 1 (T.ofSlow 0 s) := fun s ↦ rfl
  have hzV : ∀ s, (T.zOf 0 s).V = T.psi0 1 * T.levelScale 0 * T.whatD 1 (T.ofSlow 0 s) :=
    fun s ↦ rfl
  have hlev := base_drive_level T₀ T c (1 / 80) (T.t 1) hpr hB
  have hA0 : 0 ≤ T.base.A0 := zero_le_one.trans T.base.A0_ge
  have hAf4 : T.Aflat4 1 = T.base.A0 := by
    unfold TowerData.Aflat4 TowerData.Glt
    rw [htIn, (base_reduced_aux_site T hB 0 0 le_rfl le_rfl).2.2.1, norm_neg, norm_smul,
      BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2, mul_one,
        Real.norm_of_nonneg hA0]
  have hlam : T.levelScale 0 = 1 := by
    unfold TowerData.levelScale
    obtain ⟨-, hn, -, -⟩ := base_reduced_aux_site T hB (T.manStart 1) (T.manStart 1) hms.1.le le_rfl
    rw [chain_drive_man_budget_aux_Agrad0, hAf4, hn, inv_one, one_smul,
      hlev (T.manStart 1) ⟨by rw [hB₀.t_zero]; exact hms.1.le, hms.2.le⟩, mul_one,
        div_self hσpos.ne']
  have hG0 : 0 < T.growth 1 (T.manStart 1) := by
    rw [(hfree (T.manStart 1) ⟨hms.1.le, le_rfl⟩).2.2.1]; exact Real.cosh_pos _
  have hw0 : 0 ≤ Real.tanh (Real.sqrt (κ * T.base.A0) * T.manStart 1) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) (Real.cosh_pos _).le
  have hw96 : 0.96 ≤ Real.tanh (Real.sqrt (κ * T.base.A0) * T.manStart 1) :=
    base_hab_aux_tanh_two _ hσms
  have hw1 : Real.tanh (Real.sqrt (κ * T.base.A0) * T.manStart 1) ≤ 1 := (Real.tanh_lt_one _).le
  have hbox : IsBoxPoint (T.psi0 1) 0 (T.growth 1 (T.manStart 1))
      (Real.tanh (Real.sqrt (κ * T.base.A0) * T.manStart 1)) :=
    ⟨⟨hψpos, hψle, ⟨le_rfl, zero_le_one⟩, ⟨hw0, by linarith⟩⟩, hG0⟩
  have hd1 : ReducedSystem.Dressing.trivial.IsC1 := by
    unfold ReducedSystem.Dressing.IsC1 ReducedSystem.Dressing.trivial
    exact ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩
  have hbadd : ReducedSystem.Dressing.trivial.InAdditiveBox 0 0 :=
    ⟨fun _ ↦ by change |(0 : ℝ)| ≤ 0; simp, fun _ ↦ by change |(0 : ℝ)| ≤ 0; simp, fun _ ↦ by
      change |(0 : ℝ)| ≤ 0; simp,
     fun _ ↦ rfl, fun _ ↦ by change |(0 : ℝ)| ≤ 0; simp⟩
  have heps0 : ∀ s, |ReducedSystem.Dressing.trivial.ε₁ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₂ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₃ s| ≤ 0.0015 := fun _ ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> (change |(0 : ℝ)| ≤ 0.0015; norm_num)
  have hsvD : sv ≤ sv + c.D := by linarith
  have hctl : ∀ s ∈ Icc 0 sv, T.ψ (T.ofSlow 0 s) / T.psi0 1 = flatControl s := by
    intro s hs
    rw [hψeq s ⟨hs.1, hs.2.trans hsvD⟩, mul_div_cancel_left₀ _ hψpos.ne']
    unfold ReducedSystem.flatRealizedControl; rw [ite_eq_left hs.2]
  have hsolv : ReducedSystem.SolvesDressedRs (T.psi0 1) ReducedSystem.Dressing.trivial flatControl
      (T.zOf 0) 0 sv := by
    refine ⟨hsol.1.mono (Icc_subset_Icc le_rfl (by rw [hSD]; exact hsvD)), fun s hs ↦ ?_⟩
    have h := hsol.2 s ⟨hs.1, by rw [hSD]; linarith [hs.2]⟩
    simp only at h
    rwa [hctl s ⟨hs.1.le, hs.2.le⟩] at h
  let Rpc : ReducedSystem.DressedPreCrossingRun (T.psi0 1) 0 (T.growth 1 (T.manStart 1))
      (Real.tanh (Real.sqrt (κ * T.base.A0) * T.manStart 1)) flatControl
          ReducedSystem.Dressing.trivial :=
    { x := T.zOf 0, sv := sv, Θ₀_pos := hG0, sv_pos := hsv0, solves := hsolv,
      init := hz0,
      before := fun s hs ↦ by rw [hzC]; exact hbefore s hs,
      crossing := by rw [hzC]; exact hcross }
  have hfloor := flat_dressed_slope_floor (T.psi0 1) 0 _ _ hbox
      ReducedSystem.Dressing.trivial hd1 0 0 hbadd
    (by norm_num) (by norm_num) Rpc
  have hr0 : 0.63 * T.psi0 1 ≤ (Rpc.x 0).V / (Rpc.x 0).Θ := by
    change 0.63 * T.psi0 1 ≤ (T.zOf 0 0).V / (T.zOf 0 0).Θ
    rw [hz0]
    simp only [rsInit, St.V, St.Θ, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.tail_cons, Matrix.head_cons]
    rw [show T.psi0 1 * (Real.tanh (Real.sqrt (κ * T.base.A0) * T.manStart 1) *
        T.growth 1 (T.manStart 1)) /
        T.growth 1 (T.manStart 1) =
          T.psi0 1 * Real.tanh (Real.sqrt (κ * T.base.A0) * T.manStart 1) by field_simp]
    nlinarith
  have hposz := dressedRun_pos_unique_a_aux (T.psi0 1) 0 _ _ ⟨hbox.1, hG0⟩
      ReducedSystem.Dressing.trivial hd1 heps0 Rpc
  have hx : Rpc.x = T.zOf 0 := rfl
  intro s hs
  have hGs : 0 < T.growth 1 (T.ofSlow 0 s) := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, show T.ofSlow 0 0 = T.manStart 1 by unfold TowerData.ofSlow; simp]; exact hG0
    · have := (hposz s ⟨h, hs.2⟩).1; rwa [hx, hzΘ] at this
  refine ⟨hGs, ?_, ?_, ?_⟩
  · have h6 := hW6 s hs
    rw [hzV, hzΘ, hlam, mul_one, div_le_iff₀ hGs] at h6
    exact h6
  · have hf := le_trans (le_min hr0 le_rfl) (hfloor s hs)
    rw [hx, hzV, hzΘ, hlam, mul_one, le_div_iff₀ hGs] at hf
    nlinarith
  · have := hctl s hs
    rw [div_eq_iff hψpos.ne'] at this
    rw [this, mul_comm]; rfl

/-- The amplitude hypotheses of a base run before the crossing: `whatD ≤ (0.32 / psi0) growth`,
after the ramp `whatD ≥ 0.619 growth`, and on the ramp `a ≤ 3/2`, `|b| ≤ 3/2`. -/
private theorem base_hab_aux_pre {κ : ℝ} {Pr : Profiles} (hW : FlatWindowsUndressed)
    (T₀ T : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (hψ₀ : T₀.ψ = fun _ ↦ 0)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (hT₀ : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀ =
      baseTower κ (baseParamsOf κ hκ hκ' L (by linarith)) hκ Pr)
    (c : ControlMember flatScheme) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80)) (hB : T.BaseOK)
    (hbase : T.base = T₀.base)
    (hag : RunsAgreeUpTo T₀ T 0 (T₀.manStart 1))
    (sv σv : ℝ) (hcr : Evolution.Tower.Crossed T 0 sv)
    (hψeq : ∀ s ∈ Icc 0 (sv + c.D), T.ψ (T.ofSlow 0 s) =
      T.psi0 1 * ReducedSystem.flatRealizedControl (T.psi0 1) σv c.D sv (fun s' ↦
        T.childC 0 (T.ofSlow 0 s')) s)
    (hSD : T.slow 0 (T.t 1) = sv + c.D)
    (R : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1)))
    (hreads : ∀ u ∈ Icc 0 (T.t 1),
      R.a u = T.psi0 1 ^ 2 / feedDen (T.psi0 1) (T.childC 0 u) ∧
      R.b u = Real.cos (T.ψ u) - T.childC 0 u / T.psi0 1 * Real.sin (T.ψ u) ∧
      R.growth u = T.growth 1 u ∧ R.whatD u = T.whatD 1 u) :
    (0 < T.ofSlow 0 sv ∧ T.manStart 1 < T.ofSlow 0 sv ∧ T.ofSlow 0 sv < T.t 1 ∧
      2 / Real.sqrt (κ * T.base.A0) ≤ T.manStart 1) ∧
    (∀ t ∈ Icc 0 (T.ofSlow 0 sv), 0 < R.growth t) ∧
    ((∀ t ∈ Ico 0 (T.ofSlow 0 sv), 0 < R.b t) ∧ R.b (T.ofSlow 0 sv) = 0) ∧
    (∀ t ∈ Icc 0 (T.ofSlow 0 sv), R.whatD t ≤ (0.32 / T.psi0 1) * R.growth t) ∧
    (∀ t ∈ Icc (0 + 2 / Real.sqrt (κ * T.base.A0)) (T.ofSlow 0 sv),
      0.619 * R.growth t ≤ R.whatD t) ∧
    (∀ t ∈ Icc 0 (0 + 2 / Real.sqrt (κ * T.base.A0)), R.a t ≤ 3 / 2 ∧ |R.b t| ≤ 3 / 2) := by
  obtain ⟨hκ, hκ', Lfw, hL, hbL⟩ := id hb
  have hms : 0 < T.manStart 1 ∧ T.manStart 1 < T.t 1 := by
    have h := hrun.tD_gt; rw [hB₀.t_zero] at h; exact h
  obtain ⟨hψ', hϖ', -, -, hmsL, -⟩ := base_drive_aux_scalars T hB
  have hψpos : 0 < T.psi0 1 := by rw [hψ']; positivity
  have hψle : T.psi0 1 ≤ 1 / 100 := by rw [hψ']; exact base_drive_aux_psi0_small
  have hκA : κ * T.base.A0 = 1e5 := hB.normalisation
  have hσ₀ : Real.sqrt (κ * T.base.A0) = Real.sqrt 1e5 := by rw [hκA]
  have hσpos : 0 < Real.sqrt (κ * T.base.A0) := by rw [hσ₀]; positivity
  have hϖ : 0 < T.varpiS 0 := by rw [hϖ']; positivity
  have hLeq : T.base.firstFreeLength = Lfw := by rw [hbase, hbL]; rfl
  have hmsval : T.manStart 1 = Lfw / Real.sqrt (κ * T.base.A0) := by rw [hmsL, hσ₀, hLeq]
  have hms2 : 2 / Real.sqrt (κ * T.base.A0) ≤ T.manStart 1 := by
    rw [hmsval]; exact div_le_div_of_nonneg_right hL hσpos.le
  have hslow : ∀ t', T.slow 0 t' = T.varpiS 0 * (t' - T.manStart 1) := fun _ ↦ rfl
  have hsof : ∀ t', T.ofSlow 0 (T.slow 0 t') = t' := fun t' ↦ by
    rw [hslow]; unfold TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hofsmono : StrictMono (T.ofSlow 0) := fun a b hab ↦ by
    unfold TowerData.ofSlow; linarith [div_lt_div_of_pos_right hab hϖ]
  have hrunz := base_hab_aux_run hW T₀ T hB₀ hψ₀ hb hT₀ c hrun hB hbase hag sv σv hcr hψeq hSD
  obtain ⟨hsv0, hbefore, hcross⟩ := hcr
  have hD : 0 < c.D := c.pos
  set tv := T.ofSlow 0 sv with htv
  have htvms : T.manStart 1 < tv := by
    have := hofsmono hsv0; rwa [show T.ofSlow 0 0 =
        T.manStart 1 by unfold TowerData.ofSlow; simp] at this
  have htv1 : tv < T.t 1 := by
    have h : T.t 1 = T.ofSlow 0 (sv + c.D) := by rw [← hSD, hsof]
    rw [htv, h]; exact hofsmono (by linarith)
  have htv0 : 0 < tv := hms.1.trans htvms
  have hfree := base_hab_aux_free T₀ T hB₀ hψ₀ hT₀ c hrun hB hbase hag
  have hread : ∀ t ∈ Icc (T.manStart 1) tv, T.slow 0 t ∈ Icc 0 sv ∧
      T.ofSlow 0 (T.slow 0 t) = t := by
    intro t ht
    refine ⟨⟨?_, ?_⟩, hsof t⟩
    · rw [hslow]; exact mul_nonneg hϖ.le (by linarith [ht.1])
    · by_contra hlt; push Not at hlt
      have := hofsmono hlt; rw [hsof] at this; exact absurd ht.2 (not_le.2 this)
  refine ⟨⟨htv0, htvms, htv1, hms2⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t ht
    rw [(hreads t ⟨ht.1, ht.2.trans htv1.le⟩).2.2.1]
    rcases le_or_gt t (T.manStart 1) with h | h
    · rw [(hfree t ⟨ht.1, h⟩).2.2.1]; exact Real.cosh_pos _
    · obtain ⟨hsI, hts⟩ := hread t ⟨h.le, ht.2⟩
      have := (hrunz _ hsI).1; rwa [hts] at this
  · intro t ht
    have htI : t ∈ Icc 0 (T.t 1) := ⟨ht.1, ht.2.le.trans htv1.le⟩
    rw [(hreads t htI).2.1]
    rcases le_or_gt t (T.manStart 1) with h | h
    · obtain ⟨hψ0, hC0, -⟩ := hfree t ⟨ht.1, h⟩
      rw [hψ0, hC0]; simp
    · obtain ⟨hsI, hts⟩ := hread t ⟨h.le, ht.2.le⟩
      have hslt : T.slow 0 t < sv := by grind
      have hψt : T.ψ t = T.psi0 1 * flatStep (T.slow 0 t) := by grind
      have hβ := hbefore (T.slow 0 t) ⟨hsI.1, hslt⟩
      rw [hts] at hβ
      obtain ⟨hrepr, hcos⟩ := base_hab_aux_torque (C := T.childC 0 t) hψpos hψle
        (ReducedSystem.flatRealizedControl_smooth_step_aux (T.slow 0 t))
      rw [hψt, hrepr]
      exact mul_pos hcos (by unfold flatControl at hβ; linarith)
  · have htvI : tv ∈ Icc 0 (T.t 1) := ⟨htv0.le, htv1.le⟩
    rw [(hreads tv htvI).2.1]
    have hψt : T.ψ tv = T.psi0 1 * flatStep sv := (hrunz sv ⟨hsv0.le, le_rfl⟩).2.2.2
    obtain ⟨hrepr, -⟩ := base_hab_aux_torque (C := T.childC 0 tv) hψpos hψle
      (ReducedSystem.flatRealizedControl_smooth_step_aux sv)
    rw [hψt, hrepr]
    unfold flatControl at hcross
    rw [htv, hcross, sub_self, mul_zero]
  · intro t ht
    have htI : t ∈ Icc 0 (T.t 1) := ⟨ht.1, ht.2.trans htv1.le⟩
    rw [(hreads t htI).2.2.1, (hreads t htI).2.2.2]
    rcases le_or_gt t (T.manStart 1) with h | h
    · obtain ⟨-, -, hg, hwh, -⟩ := hfree t ⟨ht.1, h⟩
      rw [hg, hwh]
      have hc : 0 < Real.cosh (Real.sqrt (κ * T.base.A0) * t) := Real.cosh_pos _
      have hth : Real.sinh (Real.sqrt (κ * T.base.A0) * t) ≤
          Real.cosh (Real.sqrt (κ * T.base.A0) * t) :=
        (Real.sinh_lt_cosh _).le
      have h32 : (1 : ℝ) ≤ 0.32 / T.psi0 1 := by rw [le_div_iff₀ hψpos]; linarith
      nlinarith
    · obtain ⟨hsI, hts⟩ := hread t ⟨h.le, ht.2⟩
      obtain ⟨hGt, h6, -, -⟩ := hrunz _ hsI
      rw [hts] at hGt h6
      rw [div_mul_eq_mul_div, le_div_iff₀ hψpos]
      linarith
  · intro t ht
    rw [zero_add] at ht
    have ht0' : 0 ≤ t := le_trans (by positivity) ht.1
    have htI : t ∈ Icc 0 (T.t 1) := ⟨ht0', ht.2.trans htv1.le⟩
    rw [(hreads t htI).2.2.1, (hreads t htI).2.2.2]
    rcases le_or_gt t (T.manStart 1) with h | h
    · obtain ⟨-, -, hg, hwh, -⟩ := hfree t ⟨ht0', h⟩
      rw [hg, hwh]
      have h2 : 2 ≤ Real.sqrt (κ * T.base.A0) * t := by
        have := mul_le_mul_of_nonneg_left ht.1 hσpos.le
        rwa [mul_div_cancel₀ _ hσpos.ne'] at this
      have hth := base_hab_aux_tanh_two _ h2
      rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos _)] at hth
      linarith [Real.cosh_pos (Real.sqrt (κ * T.base.A0) * t)]
    · obtain ⟨hsI, hts⟩ := hread t ⟨h.le, ht.2⟩
      obtain ⟨hGt, -, hf, -⟩ := hrunz _ hsI
      rw [hts] at hGt hf
      linarith
  · intro t ht
    rw [zero_add] at ht
    have htms : t ≤ T.manStart 1 := ht.2.trans hms2
    have htI : t ∈ Icc 0 (T.t 1) := ⟨ht.1, htms.trans hms.2.le⟩
    obtain ⟨hψ0, hC0, -⟩ := hfree t ⟨ht.1, htms⟩
    rw [(hreads t htI).1, (hreads t htI).2.1, hψ0, hC0]
    unfold feedDen
    simp [hψpos.ne']
    norm_num

/-- The coefficients of a matching recipe are continuous on the base stage. -/
private theorem base_hab_aux_cont {κ : ℝ} {Pr : Profiles} (T₀ T : TowerData κ Pr) (hB₀ : T₀.BaseOK)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (c : ControlMember flatScheme) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80)) (hB : T.BaseOK)
    (R : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1)))
    (hreads : ∀ u ∈ Icc 0 (T.t 1),
      R.a u = T.psi0 1 ^ 2 / feedDen (T.psi0 1) (T.childC 0 u) ∧
      R.b u = Real.cos (T.ψ u) - T.childC 0 u / T.psi0 1 * Real.sin (T.ψ u) ∧
      R.growth u = T.growth 1 u ∧ R.whatD u = T.whatD 1 u) :
    ContinuousOn R.a (Icc 0 (T.t 1)) ∧ ContinuousOn R.b (Icc 0 (T.t 1)) := by
  obtain ⟨hκ, -, -, -, -⟩ := id hb
  have hms : 0 < T.manStart 1 ∧ T.manStart 1 < T.t 1 := by
    have h := hrun.tD_gt; rw [hB₀.t_zero] at h; exact h
  have ht1 : 0 < T.t 1 := hms.1.trans hms.2
  have hpr : IsPartialRun T₀ T 0 c (1 / 80) (T.t 1) :=
    isPartialRun_of_isStageRun T₀ T 0 c (1 / 80) hrun (by rw [hB₀.t_zero]) (T.t 1)
      ⟨by rw [hB₀.t_zero]; exact ht1.le, le_rfl⟩
  have hψpos : 0 < T.psi0 1 := by rw [(base_drive_aux_scalars T hB).1]; positivity
  have hlev := base_drive_level T₀ T c (1 / 80) (T.t 1) hpr hB
  have hCc : ContinuousOn (T.childC 0) (Icc 0 (T.t 1)) := by
    have h := base_childC_continuousOn T₀ T (1 / 80) c (T.t 1) hpr (by rw [hB₀.t_zero]) (T.t 1)
      ⟨by rw [hB₀.t_zero]; exact ht1.le, le_rfl⟩ (fun t' ht' ↦ by
        rw [hlev t' ht']; exact one_ne_zero)
    rwa [hB₀.t_zero] at h
  have hψc : ContinuousOn T.ψ (Icc 0 (T.t 1)) := hrun.smooth.continuousOn
  constructor
  · have hc : ContinuousOn (fun u ↦ T.psi0 1 ^ 2 / feedDen (T.psi0 1) (T.childC 0 u))
        (Icc 0 (T.t 1)) := by
      refine continuousOn_const.div ?_ fun u _ ↦ ?_
      · unfold feedDen; exact continuousOn_const.add (hCc.pow 2)
      · unfold feedDen; positivity
    exact hc.congr fun u hu ↦ (hreads u hu).1
  · have hc : ContinuousOn (fun u ↦ Real.cos (T.ψ u) - T.childC 0 u / T.psi0 1 * Real.sin (T.ψ u))
        (Icc 0 (T.t 1)) :=
      (Real.continuous_cos.comp_continuousOn hψc).sub
        ((hCc.div_const _).mul (Real.continuous_sin.comp_continuousOn hψc))
    exact hc.congr fun u hu ↦ (hreads u hu).2.1

/-- After the crossing, with over-tilt `β ≥ 1`, the torque coefficient is nonpositive and at most
`β - 1` in size. -/
theorem base_hab_aux_bform (ψ₀ β C : ℝ) (hψ : 0 < ψ₀) (hC : 0 < C) (hβ : 1 ≤ β) :
    Real.cos (Real.arctan (ψ₀ * β / C)) - C / ψ₀ * Real.sin (Real.arctan (ψ₀ * β / C)) ≤ 0 ∧
    |Real.cos (Real.arctan (ψ₀ * β / C)) - C / ψ₀ * Real.sin (Real.arctan (ψ₀ * β / C))| ≤
        β - 1 := by
  have hs : 0 < Real.sqrt (1 + (ψ₀ * β / C) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs1 : 1 ≤ Real.sqrt (1 + (ψ₀ * β / C) ^ 2) := by cas
  have key : Real.cos (Real.arctan (ψ₀ * β / C)) - C / ψ₀ * Real.sin (Real.arctan (ψ₀ * β / C)) =
      (1 - β) / Real.sqrt (1 + (ψ₀ * β / C) ^ 2) := by
    rw [Real.cos_arctan, Real.sin_arctan]
    field_simp
  rw [key]
  refine ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le, ?_⟩
  rw [abs_div, abs_of_pos hs, abs_of_nonpos (by linarith), neg_sub, div_le_iff₀ hs]
  nlinarith

/-- At the crossing the torque coefficient vanishes. -/
theorem base_hab_aux_bcross (ψ₀ φ C : ℝ) (hcos : Real.cos φ ≠ 0) (h1 : C * Real.tan φ / ψ₀ = 1) :
    Real.cos φ - C / ψ₀ * Real.sin φ = 0 := by
  rw [← Real.tan_mul_cos hcos]
  have e : Real.cos φ - C / ψ₀ * (Real.tan φ * Real.cos φ) =
      Real.cos φ * (1 - C * Real.tan φ / ψ₀) := by ring
  rw [e, h1]; ring

/-- During the hump of the base stage the flat over-tilt stays at most `1.35`. -/
private theorem base_hab_aux_betacap {ψ₀ σv D u C Cv Φv : ℝ} (hτ : Cv * (Real.tan ψ₀ / ψ₀) = 1)
    (hτ1 : 1 ≤ Real.tan ψ₀ / ψ₀)
    (hτ2 : Real.tan ψ₀ / ψ₀ ≤ 1.0001) (hσ0 : 0 ≤ σv) (hσ1 : σv ≤ 1.40752) (hD : 0 < D)
    (hD1 : D ≤ 1.60)
    (hu0 : 0 ≤ u) (huD : u ≤ D) (hΦ1 : Φv ≤ 1.40752)
    (hCle : C ≤ Cv + (Φv + 0.0043) * u + 0.6765 * u ^ 2) :
    ReducedSystem.flatBeta ψ₀ σv D u C ≤ 1.35 := by
  obtain ⟨hH0, hH1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux (u / ReducedSystem.u0)
  obtain ⟨hH0', _⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux
      ((u - D + ReducedSystem.u0) / ReducedSystem.u0)
  have hb0 : 0 ≤ bProfile σv D u := bProfile_nonneg hσ0 hu0
  have hb1 : bProfile σv D u ≤ 4 * σv * D / 27 := bProfile_le_bhat hσ0 hD hu0 huD
  have hσD : σv * D ≤ 1.40752 * 1.60 := mul_le_mul hσ1 hD1 hD.le (by norm_num)
  have hhump : ReducedSystem.flatHump σv D u ≤ 0.334 := by
    unfold ReducedSystem.flatHump
    have h1 : bProfile σv D u * (1 - flatStep ((u - D + ReducedSystem.u0) / ReducedSystem.u0)) ≤
        4 * σv * D / 27 :=
      (mul_le_of_le_one_right hb0 (by linarith)).trans hb1
    linarith
  have hcoast : (C * Real.tan ψ₀ / ψ₀) * (1 - flatStep (u / ReducedSystem.u0)) ≤
      1.32 * (1 - flatStep (u / ReducedSystem.u0)) := by
    rcases le_or_gt ReducedSystem.u0 u with hbig | hsmall
    · have : flatStep (u / ReducedSystem.u0) =
          1 :=
            ReducedSystem.flatStep_of_one_le _
                ((one_le_div (by unfold ReducedSystem.u0; norm_num)).mpr hbig)
      rw [this]; simp
    · apply mul_le_mul_of_nonneg_right _ (by linarith)
      have hu2 : u ≤ 0.2 := by unfold ReducedSystem.u0 at hsmall; linarith
      have hp1 : (Φv + 0.0043) * u ≤ 1.41182 * 0.2 := mul_le_mul (by linarith) hu2 hu0 (by norm_num)
      have hp2 : u ^ 2 ≤ 0.2 * 0.2 := by rw [sq]; exact mul_le_mul hu2 hu2 hu0 (by norm_num)
      have hCu : C ≤ Cv + 0.31 := by linarith
      have ht0 : 0 ≤ Real.tan ψ₀ / ψ₀ := by linarith
      calc C * Real.tan ψ₀ / ψ₀ = C * (Real.tan ψ₀ / ψ₀) := by ring
        _ ≤ (Cv + 0.31) * (Real.tan ψ₀ / ψ₀) := mul_le_mul_of_nonneg_right hCu ht0
        _ = 1 + 0.31 * (Real.tan ψ₀ / ψ₀) := by rw [add_mul, hτ]
        _ ≤ 1.32 := by linarith
  have hprod := mul_le_mul_of_nonneg_right hhump hH0
  have e : ReducedSystem.flatBeta ψ₀ σv D u C =
      (C * Real.tan ψ₀ / ψ₀) * (1 - flatStep (u / ReducedSystem.u0)) +
      flatStep (u / ReducedSystem.u0) +
      ReducedSystem.flatHump σv D u * flatStep (u / ReducedSystem.u0) := by
        unfold ReducedSystem.flatBeta; ring
  rw [e]; linarith

/-- After the crossing the feed coefficient is at most `1.3 ψ0^2`. -/
private theorem base_hab_aux_acap {ψ₀ C Cv : ℝ} (hψ : 0 < ψ₀) (hCv : 0.999 ≤ Cv) (hC : Cv ≤ C) :
    ψ₀ ^ 2 / feedDen ψ₀ C ≤ 1.3 * ψ₀ ^ 2 := by
  have hCC : 0.999 * 0.999 ≤ C * C :=
    mul_le_mul (hCv.trans hC) (hCv.trans hC) (by norm_num) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hCC (sq_nonneg ψ₀)
  have h4 : 0 ≤ ψ₀ ^ 2 * ψ₀ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold feedDen
  rw [div_le_iff₀ (by positivity), sq C]
  nlinarith [sq_nonneg ψ₀, hmul, h4]

/-- The scalar inequalities of the base selection hypothesis. -/
private theorem base_hab_aux_scalars {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (hB : T.BaseOK)
    (hsig : (T.bg 1 (T.t 1)).sigma κ = Real.sqrt (κ * T.base.A0)) :
    0 < T.psi0 1 ∧ T.psi0 1 ≤ 0.01 ∧
    0 < (T.bg 1 (T.t 1)).sigma κ ∧ (T.bg 1 (T.t 1)).sigma κ = Real.sqrt (κ * T.base.A0) ∧
    (42 : ℝ) ≤ (1e4 / T.psi0 1) ^ 2 ∧
    36 * ((1e4 / T.psi0 1) ^ 2) ^ (-(1 / 2 : ℝ)) / T.psi0 1 + 0.018 * T.psi0 1 ≤
      Real.log 2 / 2 := by
  obtain ⟨hψval, -, -, -, -, -⟩ := base_drive_aux_scalars T hB
  have hψle : T.psi0 1 ≤ 1 / 100 := by rw [hψval]; exact base_drive_aux_psi0_small
  have hψpos : 0 < T.psi0 1 := by rw [hψval]; positivity
  have hκA : κ * T.base.A0 = 1e5 := hB.normalisation
  have hσpos : 0 < (T.bg 1 (T.t 1)).sigma κ := by rw [hsig, hκA]; positivity
  have hq : 1e6 ≤ 1e4 / T.psi0 1 := by rw [le_div_iff₀ hψpos]; nlinarith
  have hq0 : 0 < 1e4 / T.psi0 1 := by positivity
  have hrpow : ((1e4 / T.psi0 1) ^ 2) ^ (-(1 / 2 : ℝ)) = T.psi0 1 / 1e4 := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hq0.le, inv_div]
  refine ⟨hψpos, by linarith, hσpos, hsig, by nlinarith, ?_⟩
  rw [hrpow]
  have h1 : 36 * (T.psi0 1 / 1e4) / T.psi0 1 = 0.0036 := by field_simp; ring
  rw [h1]
  have hlog := Real.log_two_gt_d9
  nlinarith

/-- The growth of a matching recipe has derivative `σ a whatD`. -/
private theorem base_hab_aux_growth_deriv {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (hB : T.BaseOK)
    (R : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1))) (ht : 0 ≤ T.t 1) :
    ∀ τ ∈ Icc 0 (T.t 1), HasDerivWithinAt R.growth ((T.bg 1 (T.t 1)).sigma κ * (R.a τ * R.whatD τ))
      (Icc 0 (T.t 1)) τ := by
  have htIn : (T.bg 1 (T.t 1)).tIn = 0 := by change T.t 0 = 0; exact hB.t_zero
  have hτ' : (T.bg 1 (T.t 1)).τ = T.t 1 := rfl
  have hJ : Icc (T.bg 1 (T.t 1)).tIn (T.bg 1 (T.t 1)).τ = Icc 0 (T.t 1) := by rw [htIn, hτ']
  intro τ hτ
  have h0mem : (T.bg 1 (T.t 1)).tIn ∈ Icc (T.bg 1 (T.t 1)).tIn (T.bg 1 (T.t 1)).τ := by grind
  have hτmem : τ ∈ Icc (T.bg 1 (T.t 1)).tIn (T.bg 1 (T.t 1)).τ := by rw [hJ]; exact hτ
  have hY := (R.prop.eqn _ h0mem τ hτmem).clm_apply (hasDerivWithinAt_const τ _ (e 0 : R2))
  simp only [map_zero, add_zero, ContinuousLinearMap.comp_apply] at hY
  have h := ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hY)
  rw [hJ] at h
  refine h.congr_deriv ?_
  change (((T.bg 1 (T.t 1)).sigma κ • ampGen (aCoef (T.bg 1 (T.t 1)) R.Xt τ) (bCoef R.Xt τ))
    (R.Rhat τ (T.bg 1 (T.t 1)).tIn (e 0))) 0 = _
  rw [smul_apply, PiLp.smul_apply, smul_eq_mul, (ampGen_opNorm_apply_aux _ _ _).1]
  rfl

/-- After the crossing of a base run, `b ≤ 0`, `|b| ≤ 0.36` and `a ≤ 1.3 psi0^2`, with `b = 0` at
the end. -/
private theorem base_hab_aux_post_b {κ : ℝ} {Pr : Profiles} (hW : FlatWindowsUndressed)
    (T₀ T : TowerData κ Pr) (hB₀ : T₀.BaseOK)
    (c : ControlMember flatScheme) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80)) (hB : T.BaseOK)
    (hag : RunsAgreeUpTo T₀ T 0 (T₀.manStart 1))
    (hdrive : BaseDrive T₀ T (T.t 1))
    (sv σv : ℝ) (hcr : Evolution.Tower.Crossed T 0 sv)
    (hσ : HasDerivWithinAt (fun s ↦
      overTilt (T.psi0 1) (flatControl s) (T.childC 0 (T.ofSlow 0 s))) σv (Iic sv) sv)
    (hψeq : ∀ s ∈ Icc 0 (sv + c.D), T.ψ (T.ofSlow 0 s) =
      T.psi0 1 * ReducedSystem.flatRealizedControl (T.psi0 1) σv c.D sv (fun s' ↦
        T.childC 0 (T.ofSlow 0 s')) s)
    (hSD : T.slow 0 (T.t 1) = sv + c.D)
    (R : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1)))
    (hreads : ∀ u ∈ Icc 0 (T.t 1),
      R.a u = T.psi0 1 ^ 2 / feedDen (T.psi0 1) (T.childC 0 u) ∧
      R.b u = Real.cos (T.ψ u) - T.childC 0 u / T.psi0 1 * Real.sin (T.ψ u) ∧
      R.growth u = T.growth 1 u ∧ R.whatD u = T.whatD 1 u) :
    (∀ t ∈ Icc (T.ofSlow 0 sv) (T.t 1), R.b t ≤ 0 ∧ |R.b t| ≤ 0.36 ∧ R.a t ≤ 1.3 * T.psi0 1 ^ 2) ∧
    R.b (T.t 1) = 0 := by
  obtain ⟨hψval, hϖval, -, -, -, -⟩ := base_drive_aux_scalars T hB
  have hψle : T.psi0 1 ≤ 1 / 100 := by rw [hψval]; exact base_drive_aux_psi0_small
  have hψpos : 0 < T.psi0 1 := by rw [hψval]; positivity
  have hϖ : T.varpiS 0 = T.psi0 1 * Real.sqrt 1e5 := by rw [hϖval, hψval]
  have hϖpos : 0 < T.varpiS 0 := by rw [hϖ]; positivity
  have hms : 0 < T.manStart 1 ∧ T.manStart 1 < T.t 1 := by
    have h := hrun.tD_gt; rw [hB₀.t_zero] at h; exact h
  have hslow : ∀ t, T.slow 0 t = T.varpiS 0 * (t - T.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ s, T.ofSlow 0 s = T.manStart 1 + s / T.varpiS 0 := fun s ↦ rfl
  have hof_slow : ∀ t, T.ofSlow 0 (T.slow 0 t) = t := by grind
  have hslow_of : ∀ s, T.slow 0 (T.ofSlow 0 s) = s := by grind
  have hD : 0 < c.D := c.pos
  have hDle : c.D ≤ 1.60 := by have h := c.le; rw [flatScheme.Dhi_eq] at h; exact h
  have hDlo : (0.2 : ℝ) ≤ c.D := by have h := c.lo; rw [flatScheme.u0_eq] at h; exact h
  obtain ⟨hsvpos, hcrb, hcrx⟩ := hcr
  set tv := T.ofSlow 0 sv with htvdef
  have ht1 : T.t 1 = T.ofSlow 0 (sv + c.D) := by rw [← hSD, hof_slow]
  have htv_ms : T.manStart 1 < tv := by cas
  have htv_t1 : tv < T.t 1 := by
    rw [ht1, htvdef, hofSlow, hofSlow]
    have : sv / T.varpiS 0 < (sv + c.D) / T.varpiS 0 := div_lt_div_of_pos_right (by linarith) hϖpos
    linarith
  have hsl : ∀ t ∈ Icc tv (T.t 1), T.slow 0 t ∈ Icc sv (sv + c.D) ∧
      t = T.ofSlow 0 (T.slow 0 t) := by
    intro t ht
    refine ⟨⟨?_, ?_⟩, (hof_slow t).symm⟩
    · have h := ht.1; rw [htvdef, hofSlow] at h
      have h2 : sv / T.varpiS 0 ≤ t - T.manStart 1 := by linarith
      rw [div_le_iff₀ hϖpos] at h2
      rw [hslow, mul_comm]; exact h2
    · rw [← hSD, hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hϖpos.le
  have hfloor : ∀ s ∈ Icc sv (sv + c.D), T.psi0 1 / Real.tan (T.psi0 1) ≤
      T.childC 0 (T.ofSlow 0 s) ∧
      T.childC 0 (T.ofSlow 0 s) ≤ 7 := by
    intro s hs
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have hts : T.ofSlow 0 s ∈ Icc 0 (T.t 1) := by
      refine ⟨by rw [hofSlow]; linarith [hms.1, div_nonneg hs0 hϖpos.le], ?_⟩
      rw [ht1, hofSlow, hofSlow]
      have : s / T.varpiS 0 ≤ (sv + c.D) / T.varpiS 0 := div_le_div_of_nonneg_right hs.2 hϖpos.le
      linarith
    have hmsle : T.manStart 1 ≤ T.ofSlow 0 s := by rw [hofSlow]; linarith [div_nonneg hs0 hϖpos.le]
    obtain ⟨hSDr, -, -, -, -⟩ := hdrive.1 _ hts
    obtain ⟨-, -, hfl, -, hcap, -⟩ := hSDr
    exact ⟨hfl hmsle ⟨sv, ⟨hsvpos.le, by rw [hslow_of]; exact hs.1⟩, hcrx⟩, hcap hmsle⟩
  have hψpi : T.psi0 1 < π / 2 := by linarith [Real.pi_gt_three]
  obtain ⟨htan, hτ1, hτ2, -, -⟩ := ReducedSystem.flat_preCrossingRun_exists_num_aux hψpos hψle
  have hCv0 : 0 < T.psi0 1 / Real.tan (T.psi0 1) := div_pos hψpos htan
  have hτ : T.psi0 1 / Real.tan (T.psi0 1) * (Real.tan (T.psi0 1) / T.psi0 1) = 1 := by field_simp
  have htanle : Real.tan (T.psi0 1) ≤ 1.0001 * T.psi0 1 := (div_le_iff₀ hψpos).1 hτ2
  have hCvlo : 0.999 ≤ T.psi0 1 / Real.tan (T.psi0 1) := by
    rw [le_div_iff₀ htan]; linarith
  have hmsEq : T₀.manStart 1 = T.manStart 1 := hag.2.2.2 (Or.inl le_rfl)
  have hpr : IsPartialRun T₀ T 0 c (1 / 80) (T.t 1) :=
    isPartialRun_of_isStageRun T₀ T 0 c (1 / 80) hrun (by rw [hB₀.t_zero]) (T.t 1)
      ⟨by rw [hB₀.t_zero]; linarith [hms.1, hms.2], le_rfl⟩
  obtain ⟨-, hσI, hσpin, -, -, hCsv, -, -, hΦsv⟩ := base_sv_window hW T₀ T hB₀ c (T.t 1) hpr hB
    (by rw [hmsEq]; exact hms.2.le) hag hϖpos hψpos hψle sv ⟨hsvpos, hcrb, hcrx⟩ htv_t1.le
  have hσv : σv = coastSigma (T.psi0 1) (T.zOf 0 sv) := hσpin σv hσ
  have hσv0 : 0 ≤ σv := by rw [hσv]; linarith [hσI.1]
  have hσv1 : σv ≤ 1.40752 := by rw [hσv]; exact hσI.2
  have hΦsv0 : 0 ≤ (T.zOf 0 sv).Φ := by linarith
  have hΦsv' : (T.zOf 0 sv).Φ ≤ 1.40752 := by
    have h1 : (T.zOf 0 sv).Φ ≤ (T.zOf 0 sv).Φ * (Real.tan (T.psi0 1) / T.psi0 1) :=
      le_mul_of_one_le_right hΦsv0 hτ1
    have h2 : (T.zOf 0 sv).Φ * (Real.tan (T.psi0 1) / T.psi0 1) =
        coastSigma (T.psi0 1) (T.zOf 0 sv) := by
      unfold coastSigma; ring
    linarith [hσI.2]
  have hzC : ∀ s, (T.zOf 0 s).C = T.childC 0 (T.ofSlow 0 s) := fun s ↦ rfl
  obtain ⟨hsol, -⟩ := base_reduced T₀ T hB₀ c (T.t 1) hpr hB (by rw [hmsEq]; exact hms.2.le) hag
  have heps : ∀ s, |ReducedSystem.Dressing.trivial.ε₁ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₂ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₃ s| ≤ 0.0015 := fun s ↦ by
        norm_num [ReducedSystem.Dressing.trivial]
  have hΛ : ∀ s, |ReducedSystem.Dressing.trivial.Λ s| ≤ 0.00032 := fun s ↦ by
    norm_num [ReducedSystem.Dressing.trivial]
  have hη : ∀ s, |ReducedSystem.Dressing.trivial.ηadd s| ≤ 0.002 := fun s ↦ by
    norm_num [ReducedSystem.Dressing.trivial]
  have hSsub : Icc sv (sv + c.D) ⊆ Icc 0 (T.slow 0 (T.t 1)) := by
    rw [hSD]; exact Icc_subset_Icc hsvpos.le le_rfl
  have hyc : ContinuousOn (T.zOf 0) (Icc sv (sv + c.D)) := hsol.1.mono hSsub
  have hyd : ∀ s ∈ Ioo sv (sv + c.D), HasDerivAt (T.zOf 0)
      (ReducedSystem.dressedRsField (T.psi0 1) ReducedSystem.Dressing.trivial s
        (ReducedSystem.flatRealizedControl (T.psi0 1) σv c.D sv (fun s' ↦
          T.childC 0 (T.ofSlow 0 s')) s)
          (T.zOf 0 s)) s := by
    intro s hs
    have h := hsol.2 s ⟨by linarith [hs.1], by rw [hSD]; exact hs.2⟩
    have hp : T.ψ (T.ofSlow 0 s) / T.psi0 1 =
        ReducedSystem.flatRealizedControl (T.psi0 1) σv c.D sv (fun s' ↦
          T.childC 0 (T.ofSlow 0 s')) s := by
      rw [hψeq s ⟨by linarith [hs.1], hs.2.le⟩, mul_div_cancel_left₀ _ hψpos.ne']
    simp only [hp] at h
    exact h
  have hcapI := dressed_post_cap (T.psi0 1) σv c.D sv (sv + c.D) hψpos (by linarith)
      ⟨hσv0, by linarith⟩ ⟨hD, hDle⟩
    hsvpos (by linarith) ReducedSystem.Dressing.trivial heps hΛ hη (T.zOf 0) hyc (fun s' ↦
      T.childC 0 (T.ofSlow 0 s'))
    (fun s _ ↦ (hzC s).symm) hyd (fun s hs ↦ by rw [hzC]; exact (hfloor s hs).1)
    (fun s hs ↦ by rw [hzC, abs_le]; exact ⟨by linarith [(hfloor s hs).1], (hfloor s hs).2⟩)
  have hβ : ∀ s ∈ Icc sv (sv + c.D), 1 ≤
      ReducedSystem.flatBeta (T.psi0 1) σv c.D (s - sv) (T.childC 0 (T.ofSlow 0 s)) ∧
      ReducedSystem.flatBeta (T.psi0 1) σv c.D (s - sv) (T.childC 0 (T.ofSlow 0 s)) ≤ 1.35 := by
    intro s hs
    have hu0 : 0 ≤ s - sv := by linarith [hs.1]
    have huD : s - sv ≤ c.D := by linarith [hs.2]
    obtain ⟨hβ1, -, -⟩ := ReducedSystem.flat_parking_exists_beta_aux (σv := σv)
        (u := s - sv) hτ (by linarith) hσv0 hD hu0 huD
      (hfloor s hs).1
    obtain ⟨-, hCle⟩ := hcapI s hs
    rw [hCsv, hzC] at hCle
    exact ⟨hβ1, base_hab_aux_betacap hτ hτ1 hτ2 hσv0 hσv1 hD hDle hu0 huD hΦsv' hCle⟩
  have hbt : ∀ t ∈ Icc tv (T.t 1), R.b t ≤ 0 ∧ |R.b t| ≤ 0.36 ∧ R.a t ≤ 1.3 * T.psi0 1 ^ 2 := by
    intro t ht
    obtain ⟨hsI, hteq⟩ := hsl t ht
    have ht0 : t ∈ Icc 0 (T.t 1) := ⟨by linarith [ht.1, hms.1, htv_ms], ht.2⟩
    obtain ⟨ha, hb, -, -⟩ := hreads t ht0
    have hψt : T.ψ t = T.psi0 1 * ReducedSystem.flatRealizedControl (T.psi0 1) σv c.D sv (fun s' ↦
        T.childC 0 (T.ofSlow 0 s')) (T.slow 0 t) := by
      grind
    have hCt : T.childC 0 (T.ofSlow 0 (T.slow 0 t)) = T.childC 0 t := by rw [← hteq]
    have hCge : T.psi0 1 / Real.tan (T.psi0 1) ≤ T.childC 0 t := by
      rw [← hCt]; exact (hfloor _ hsI).1
    have haux : R.a t ≤ 1.3 * T.psi0 1 ^ 2 := by rw [ha]; exact base_hab_aux_acap hψpos hCvlo hCge
    rcases eq_or_lt_of_le hsI.1 with hsv' | hsv'
    · have hctl : ReducedSystem.flatRealizedControl (T.psi0 1) σv c.D sv (fun s' ↦
          T.childC 0 (T.ofSlow 0 s')) (T.slow 0 t) =
          flatControl sv := by
        rw [show T.slow 0 t = sv from hsv'.symm]
        simp only [ReducedSystem.flatRealizedControl, ite_eq_left (le_refl sv)]
      have hteq' : t = tv := by rw [hteq, ← hsv']
      obtain ⟨hst0, hst1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux sv
      have hfc : flatControl sv = flatStep sv := rfl
      have hφlo : 0 ≤ T.psi0 1 * flatControl sv := by rw [hfc]; exact mul_nonneg hψpos.le hst0
      have hφhi : T.psi0 1 * flatControl sv < π / 2 := by
        have hm := mul_le_mul hψle hst1 hst0 (by norm_num : (0 : ℝ) ≤ 1 / 100)
        rw [hfc]; linarith [Real.pi_gt_three]
      have hcos : 0 < Real.cos (T.psi0 1 * flatControl sv) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, hφhi⟩
      have hC1 : T.childC 0 t * Real.tan (T.psi0 1 * flatControl sv) / T.psi0 1 = 1 := by
        have hx := hcrx; unfold overTilt at hx; rw [hteq']; exact hx
      have hbeq : R.b t = 0 := by
        rw [hb, hψt, hctl]; exact base_hab_aux_bcross _ _ _ (ne_of_gt hcos) hC1
      rw [hbeq]; exact ⟨le_rfl, by norm_num, haux⟩
    · have hctl : ReducedSystem.flatRealizedControl (T.psi0 1) σv c.D sv (fun s' ↦
          T.childC 0 (T.ofSlow 0 s')) (T.slow 0 t) =
          ReducedSystem.flatOverTiltControl (T.psi0 1) σv c.D (T.slow 0 t - sv)
            (T.childC 0 (T.ofSlow 0 (T.slow 0 t))) := by
        simp only [ReducedSystem.flatRealizedControl,
            ite_eq_right (not_le.2 hsv'), ite_eq_left hsI.2]
      have hCpos : 0 < T.childC 0 t := lt_of_lt_of_le hCv0 hCge
      have hψt' : T.ψ t = Real.arctan
          (T.psi0 1 * ReducedSystem.flatBeta (T.psi0 1) σv c.D (T.slow 0 t - sv)
          (T.childC 0 t) /
          T.childC 0 t) := by
        rw [hψt, hctl, hCt]; unfold ReducedSystem.flatOverTiltControl; rw [← mul_div_assoc,
            mul_div_cancel_left₀ _ hψpos.ne']
      obtain ⟨hβ1, hβ2⟩ := hβ _ hsI
      rw [hCt] at hβ1 hβ2
      obtain ⟨hle0, habs⟩ := base_hab_aux_bform (T.psi0 1) _ _ hψpos hCpos hβ1
      rw [hb, hψt']
      exact ⟨hle0, habs.trans (by linarith), haux⟩
  have hbt1 : R.b (T.t 1) = 0 := by
    have ht0 : T.t 1 ∈ Icc 0 (T.t 1) := ⟨by linarith [hms.1, hms.2], le_rfl⟩
    obtain ⟨-, hb, -, -⟩ := hreads (T.t 1) ht0
    have hψt : T.ψ (T.t 1) = T.psi0 1 * ReducedSystem.flatRealizedControl (T.psi0 1) σv
        c.D sv (fun s' ↦
        T.childC 0 (T.ofSlow 0 s')) (sv + c.D) := by
      grind
    have hn : ¬ (sv + c.D ≤ sv) := by linarith
    have hctl : ReducedSystem.flatRealizedControl (T.psi0 1) σv c.D sv (fun s' ↦
        T.childC 0 (T.ofSlow 0 s')) (sv + c.D) =
        ReducedSystem.flatOverTiltControl (T.psi0 1) σv c.D c.D (T.childC 0 (T.t 1)) := by
      simp only [ReducedSystem.flatRealizedControl, ite_eq_right hn,
          ite_eq_left (le_refl (sv + c.D)),
          add_sub_cancel_left, ← ht1]
    have hβD : ReducedSystem.flatBeta (T.psi0 1) σv c.D c.D (T.childC 0 (T.t 1)) = 1 := by
      unfold ReducedSystem.flatBeta ReducedSystem.flatHump
      have h1 : flatStep (c.D / ReducedSystem.u0) = 1 :=
        ReducedSystem.flatStep_of_one_le _ ((one_le_div (by unfold ReducedSystem.u0; norm_num)).mpr
          (by unfold ReducedSystem.u0; linarith))
      have h2 : flatStep ((c.D - c.D + ReducedSystem.u0) / ReducedSystem.u0) = 1 :=
        ReducedSystem.flatStep_of_one_le _
          (by rw [sub_self, zero_add, div_self (by unfold ReducedSystem.u0; norm_num)])
      rw [h1, h2]; ring
    have hCpos : 0 < T.childC 0 (T.t 1) := by grind
    rw [hb, hψt, hctl]
    unfold ReducedSystem.flatOverTiltControl
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hψpos.ne', hβD]
    have h := (base_hab_aux_bform (T.psi0 1) 1 (T.childC 0 (T.t 1)) hψpos hCpos le_rfl).2
    rw [sub_self] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  exact ⟨hbt, hbt1⟩

/-- After the crossing of a base run the growth is positive and increasing and `whatD` stays
positive until it vanishes at `t 1`. -/
private theorem base_hab_aux_post {κ : ℝ} {Pr : Profiles} (hW : FlatWindowsUndressed)
    (T₀ T : TowerData κ Pr) (hB₀ : T₀.BaseOK)
    (c : ControlMember flatScheme) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80)) (hB : T.BaseOK)
    (hag : RunsAgreeUpTo T₀ T 0 (T₀.manStart 1))
    (hdrive : BaseDrive T₀ T (T.t 1)) (hland : T.whatD 1 (T.t 1) = 0)
    (hwpos : ∀ u ∈ Ico (T.manStart 1) (T.t 1), 0 < T.whatD 1 u)
    (sv σv : ℝ) (hcr : Evolution.Tower.Crossed T 0 sv)
    (hσ : HasDerivWithinAt (fun s ↦
      overTilt (T.psi0 1) (flatControl s) (T.childC 0 (T.ofSlow 0 s))) σv (Iic sv) sv)
    (hψeq : ∀ s ∈ Icc 0 (sv + c.D), T.ψ (T.ofSlow 0 s) =
      T.psi0 1 * ReducedSystem.flatRealizedControl (T.psi0 1) σv c.D sv (fun s' ↦
        T.childC 0 (T.ofSlow 0 s')) s)
    (hSD : T.slow 0 (T.t 1) = sv + c.D)
    (R : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1)))
    (hreads : ∀ u ∈ Icc 0 (T.t 1),
      R.a u = T.psi0 1 ^ 2 / feedDen (T.psi0 1) (T.childC 0 u) ∧
      R.b u = Real.cos (T.ψ u) - T.childC 0 u / T.psi0 1 * Real.sin (T.ψ u) ∧
      R.growth u = T.growth 1 u ∧ R.whatD u = T.whatD 1 u)
    (hsig : (T.bg 1 (T.t 1)).sigma κ = Real.sqrt (κ * T.base.A0)) :
    (∀ t ∈ Icc (T.ofSlow 0 sv) (T.t 1), R.b t ≤ 0) ∧
    (∀ t ∈ Icc (T.ofSlow 0 sv) (T.t 1), R.a t ≤ 1.3 * T.psi0 1 ^ 2 ∧ |R.b t| ≤ 0.36) ∧
    (T.bg 1 (T.t 1)).sigma κ * T.psi0 1 * (T.t 1 - T.ofSlow 0 sv) ≤ 1.60 ∧
    (∀ t ∈ Icc (T.t 1) (T.t 1), R.b t = 0) ∧
    (∀ t ∈ Icc (T.ofSlow 0 sv) (T.t 1), 0 < R.growth t) ∧
    MonotoneOn R.growth (Icc (T.ofSlow 0 sv) (T.t 1)) ∧
    (∀ t ∈ Ico (T.ofSlow 0 sv) (T.t 1), 0 < R.whatD t) ∧ R.whatD (T.t 1) = 0 := by
  obtain ⟨hbt, hbt1⟩ := base_hab_aux_post_b hW T₀ T hB₀ c hrun hB hag hdrive sv σv hcr hσ
    hψeq hSD R hreads
  obtain ⟨hψval, hϖval, -, -, -, -⟩ := base_drive_aux_scalars T hB
  have hψle : T.psi0 1 ≤ 1 / 100 := by rw [hψval]; exact base_drive_aux_psi0_small
  have hψpos : 0 < T.psi0 1 := by rw [hψval]; positivity
  have hκA : κ * T.base.A0 = 1e5 := hB.normalisation
  have hϖ : T.varpiS 0 = T.psi0 1 * Real.sqrt 1e5 := by rw [hϖval, hψval]
  have hϖpos : 0 < T.varpiS 0 := by rw [hϖ]; positivity
  have hms : 0 < T.manStart 1 ∧ T.manStart 1 < T.t 1 := by
    have h := hrun.tD_gt; rw [hB₀.t_zero] at h; exact h
  have hslow : ∀ t, T.slow 0 t = T.varpiS 0 * (t - T.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ s, T.ofSlow 0 s = T.manStart 1 + s / T.varpiS 0 := fun s ↦ rfl
  have hof_slow : ∀ t, T.ofSlow 0 (T.slow 0 t) = t := by grind
  have hDle : c.D ≤ 1.60 := by have h := c.le; rw [flatScheme.Dhi_eq] at h; exact h
  have hDlo : (0.2 : ℝ) ≤ c.D := by have h := c.lo; rw [flatScheme.u0_eq] at h; exact h
  obtain ⟨hsvpos, _, hcrx⟩ := hcr
  set tv := T.ofSlow 0 sv with htvdef
  have ht1 : T.t 1 = T.ofSlow 0 (sv + c.D) := by rw [← hSD, hof_slow]
  have htv_ms : T.manStart 1 < tv := by cas
  have htv_t1 : tv < T.t 1 := by
    rw [ht1, htvdef, hofSlow, hofSlow]
    have : sv / T.varpiS 0 < (sv + c.D) / T.varpiS 0 := div_lt_div_of_pos_right (by linarith) hϖpos
    linarith
  have hσϖ : (T.bg 1 (T.t 1)).sigma κ * T.psi0 1 = T.varpiS 0 := by rw [hsig, hκA, hϖ, mul_comm]
  have hdur : T.t 1 - tv = c.D / T.varpiS 0 := by grind
  have ht1nn : 0 ≤ T.t 1 := by linarith [hms.1, hms.2]
  have hGd := base_hab_aux_growth_deriv T hB R ht1nn
  have hσ0 : 0 ≤ (T.bg 1 (T.t 1)).sigma κ := Real.sqrt_nonneg _
  have hsub : Icc (T.manStart 1) (T.t 1) ⊆ Icc 0 (T.t 1) := Icc_subset_Icc hms.1.le le_rfl
  have hGmono : MonotoneOn R.growth (Icc (T.manStart 1) (T.t 1)) := by
    have hcont : ContinuousOn R.growth (Icc (T.manStart 1) (T.t 1)) :=
      fun τ hτ ↦ ((hGd τ (hsub hτ)).continuousWithinAt).mono hsub
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont
      (f' := fun τ ↦ (T.bg 1 (T.t 1)).sigma κ * (R.a τ * R.whatD τ)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      rw [interior_Icc]
      exact (hGd x (hsub ⟨hx.1.le, hx.2.le⟩)).mono (fun y hy ↦ hsub ⟨hy.1.le, hy.2.le⟩)
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨ha, -, -, hw⟩ := hreads x (hsub ⟨hx.1.le, hx.2.le⟩)
      have hapos : 0 ≤ R.a x := by rw [ha]; unfold feedDen; positivity
      have hwnn : 0 ≤ R.whatD x := by rw [hw]; exact (hwpos x ⟨hx.1.le, hx.2⟩).le
      exact mul_nonneg hσ0 (mul_nonneg hapos hwnn)
  have hGms : 1 ≤ R.growth (T.manStart 1) := by
    obtain ⟨-, -, hg, -⟩ := hreads (T.manStart 1) ⟨hms.1.le, hms.2.le⟩
    rw [hg, (hB.free_growth (T.manStart 1) ⟨hms.1.le, le_rfl⟩).1]
    exact Real.one_le_cosh _
  refine ⟨fun t ht ↦ (hbt t ht).1, fun t ht ↦ ⟨(hbt t ht).2.2, (hbt t ht).2.1⟩, ?_, fun t ht ↦
      ?_, fun t ht ↦ ?_,
    hGmono.mono (Icc_subset_Icc htv_ms.le le_rfl), fun t ht ↦ ?_, ?_⟩
  · have hne : (T.bg 1 (T.t 1)).sigma κ * T.psi0 1 ≠ 0 := by rw [hσϖ]; exact hϖpos.ne'
    rw [hdur, ← hσϖ, mul_comm, div_mul_cancel₀ _ hne]; exact hDle
  · have : t = T.t 1 := le_antisymm ht.2 ht.1
    rw [this]; exact hbt1
  · have h := hGmono ⟨le_rfl, hms.2.le⟩ ⟨by linarith [ht.1, htv_ms], ht.2⟩
        (by linarith [ht.1, htv_ms])
    linarith
  · obtain ⟨-, -, -, hw⟩ := hreads t ⟨by linarith [ht.1, hms.1, htv_ms], ht.2.le⟩
    rw [hw]; exact hwpos t ⟨by linarith [ht.1, htv_ms], ht.2⟩
  · obtain ⟨-, -, -, hw⟩ := hreads (T.t 1) ⟨ht1nn, le_rfl⟩
    rw [hw]; exact hland

/-- The selection hypothesis of a landed base run: there is a time `tv` inside the stage such that
every recipe matching layer 1 satisfies `Hab` and `HabSel` of chapter 07. -/
theorem base_hab {κ : ℝ} {Pr : Profiles} (hW : FlatWindowsUndressed) (T₀ T : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (hψ₀ : T₀.ψ = fun _ ↦ 0)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (hT₀ : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀ =
      baseTower κ (baseParamsOf κ hκ hκ' L (by linarith)) hκ Pr)
    (c : ControlMember flatScheme) (hrun : T₀.IsStageRun flatScheme T 0 c (1 / 80)) (hB : T.BaseOK)
    (hbase : T.base = T₀.base)
    (hag : RunsAgreeUpTo T₀ T 0 (T₀.manStart 1))
    (hdrive : BaseDrive T₀ T (T.t 1)) (hland : T.whatD 1 (T.t 1) = 0)
    (hwpos : ∀ u ∈ Ico (T.manStart 1) (T.t 1), 0 < T.whatD 1 u) :
    ∃ tv : ℝ, T.manStart 1 < tv ∧ tv < T.t 1 ∧
      ∀ R : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1)), T.IsKinOn 1 (T.t 1) R →
        Layer.Hab R (T.psi0 1) ((1e4 / T.psi0 1) ^ 2) tv (T.t 1) (T.t 1) ∧
        Layer.HabSel R tv (T.t 1) := by
  have hms : 0 < T.manStart 1 ∧ T.manStart 1 < T.t 1 := by
    have h := hrun.tD_gt; rw [hB₀.t_zero] at h; exact h
  have ht1 : 0 < T.t 1 := hms.1.trans hms.2
  have hpr : IsPartialRun T₀ T 0 c (1 / 80) (T.t 1) :=
    isPartialRun_of_isStageRun T₀ T 0 c (1 / 80) hrun (by rw [hB₀.t_zero]) (T.t 1)
      ⟨by rw [hB₀.t_zero]; exact ht1.le, le_rfl⟩
  have hϖ : 0 < T.varpiS 0 := by rw [(base_drive_aux_scalars T hB).2.1]; positivity
  obtain ⟨ψref, href0, hrefd, hexc0⟩ := hrun.manoeuvre
  obtain ⟨sv, σv, hsv0, hbefore, hcross, hσ, hpe, hSD⟩ := hexc0
  have href : ∀ s ∈ Icc (T.manStart 1) (T.t 1), ψref s = 0 :=
    (base_drive_window T₀ T c (1 / 80) (T.t 1) hpr hB).2 hms.2.le ψref href0 hrefd
  have hslow : ∀ t', T.slow 0 t' = T.varpiS 0 * (t' - T.manStart 1) := fun _ ↦ rfl
  have hsof : ∀ t', T.ofSlow 0 (T.slow 0 t') = t' := fun t' ↦ by
    rw [hslow]; unfold TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hofmono : Monotone (T.ofSlow 0) := fun a b hab ↦ by
    unfold TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hab hϖ.le]
  have hψeq : ∀ s ∈ Icc 0 (sv + c.D), T.ψ (T.ofSlow 0 s) =
      T.psi0 1 * ReducedSystem.flatRealizedControl (T.psi0 1) σv c.D sv (fun s' ↦
        T.childC 0 (T.ofSlow 0 s')) s := by
    intro s hs
    have h := hpe s hs.1
    simp only [zero_add] at h
    have hof : T.ofSlow 0 s ∈ Icc (T.manStart 1) (T.t 1) := by
      refine ⟨by unfold TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs.1 hϖ.le), ?_⟩
      have := hofmono hs.2; rwa [← hSD, hsof] at this
    rw [href _ hof, sub_zero] at h
    exact h
  have hcr : Evolution.Tower.Crossed T 0 sv := ⟨hsv0, hbefore, hcross⟩
  obtain ⟨R₀, hK₀⟩ := hrun.kin 1 le_rfl le_rfl
  obtain ⟨-, -, -, hrd₀⟩ := base_hab_aux_reads T₀ T hB₀ hb c hrun hB R₀ hK₀
  obtain ⟨⟨-, htvms, htv1, -⟩, -⟩ :=
    base_hab_aux_pre hW T₀ T hB₀ hψ₀ hb hT₀ c hrun hB hbase hag sv σv hcr hψeq hSD R₀ hrd₀
  refine ⟨T.ofSlow 0 sv, htvms, htv1, fun R hK ↦ ?_⟩
  obtain ⟨hbtIn, hbτ, hbσ, hrd⟩ := base_hab_aux_reads T₀ T hB₀ hb c hrun hB R hK
  obtain ⟨⟨htv0, -, -, hms2⟩, hGpre, ⟨hbpos, hbtv⟩, hsup, hinf, hh1'⟩ :=
    base_hab_aux_pre hW T₀ T hB₀ hψ₀ hb hT₀ c hrun hB hbase hag sv σv hcr hψeq hSD R hrd
  obtain ⟨hψpos, hψ01, hσpos, _, hρ, hsmall⟩ :=
    base_hab_aux_scalars T hB hbσ
  obtain ⟨hsign, hsize, hdur, hb0, hGpost, hmono, hwpos', hpark⟩ :=
    base_hab_aux_post hW T₀ T hB₀ c hrun hB hag hdrive hland hwpos sv σv hcr hσ hψeq hSD R hrd hbσ
  obtain ⟨hca, hcb⟩ := base_hab_aux_cont T₀ T hB₀ hb c hrun hB R hrd
  have hapos : ∀ t ∈ Icc 0 (T.t 1), 0 < R.a t ∧ R.a t ≤ 1 := by
    intro t ht
    rw [(hrd t ht).1]
    have hfd : T.psi0 1 ^ 2 ≤ feedDen (T.psi0 1) (T.childC 0 t) := by
      unfold feedDen; nlinarith [sq_nonneg (T.childC 0 t)]
    have hfdpos : 0 < feedDen (T.psi0 1) (T.childC 0 t) := lt_of_lt_of_le (by positivity) hfd
    exact ⟨div_pos (by positivity) hfdpos, (div_le_one hfdpos).2 hfd⟩
  have hint0 : ∀ f : ℝ → ℝ, (T.bg 1 (T.t 1)).sigma κ * ∫ t in T.t 1..T.t 1, f t = 0 := fun f ↦ by
    norm_num
  refine ⟨?_, ⟨hmono, hwpos', hpark⟩⟩
  exact
    { times := ⟨by rw [hbtIn]; exact htv0, htv1, le_rfl, by rw [hbτ]⟩
      burnin_le := by rw [hbtIn, hbσ, zero_add]; exact hms2.trans htvms.le
      psi0_range := ⟨hψpos, hψ01⟩
      sigma_pos := hσpos
      rho_ge := hρ
      smallness := hsmall
      cont := by rw [hbtIn, hbτ]; exact ⟨hca, hcb⟩
      a_pos := fun t ht ↦ by rw [hbtIn, hbτ] at ht; exact (hapos t ht).1
      a_le := fun t ht ↦ by rw [hbtIn, hbτ] at ht; linarith [(hapos t ht).2]
      growth_pos := fun t ht ↦ by grind
      h1_a := fun t ht ↦ by rw [hbtIn] at ht; exact (hapos t ⟨ht.1, ht.2.trans htv1.le⟩).1
      h1_b := ⟨fun t ht ↦ by rw [hbtIn] at ht; exact hbpos t ht, hbtv⟩
      h1_sup := fun t ht ↦ by rw [hbtIn] at ht; exact hsup t ht
      h1_inf := fun t ht ↦ by rw [hbtIn, hbσ] at ht; exact hinf t ht
      h1' := fun t ht ↦ by rw [hbtIn, hbσ] at ht; exact hh1' t ht
      h2_sign := hsign
      h2_size := hsize
      h2_dur := hdur
      h3_b := hb0
      h3_a := by rw [hint0]; positivity
      h4_b := by rw [hbτ, hint0]; positivity
      h4_ab := by rw [hbτ, hint0]; positivity
      h4_a := by rw [hbτ, hint0]; positivity
      h4_feed := by rw [hbτ, hint0]; positivity }

end Tower
end BoussinesqBlowup
