/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.StageStep.StepRecords.RunFacts.ParkingTime
import EulerBlowup.StageStep.GrowthTailRing.DipFloor
import EulerBlowup.StageStep.GrowthTailRing.SelectedMember
import EulerBlowup.StageStep.NextStage.NodeBackgrounds

public import EulerBlowup.Tower.BaseRun.SiteJets
import CAS.CEGA

/-!
# Kinematics and the denominator floor of the base step

`BaseStepFactsRing` is the core step facts of the local step at stage 0. Along every partial base
run near the node, layer 1 has kinematic bounds `K_X`, `γ_Φ`, `γ_R`
(`base_stepFacts_aux_kin_ring`), using that the normalised wave vector grows at most exponentially
and that undressing changes the propagator by bounded factors. Near histories whose node stays
close to the centre, the product of `dPsiC` and the curvature rate stays below `1 / 4`
(`denEps_exists`). The base frame is admissible, the crossing slope is bounded, and the base layer
velocity has gradient at most `B |Ω|` (`base_stepFacts_ring_s_asm_1_aux_v0grad`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring PDE

/-- The step facts of the base stage: the core step facts of the local step at stage 0. -/
abbrev BaseStepFactsRing {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (K : (R2 → ℝ) → R2 → R2) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T T' : TowerData g κc Pr) (b : RingBaseParams g) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (t₀ : ℝ)
    (Γ : Evolution.StepConsts 0) : Prop :=
  Evolution.StepFactsCore K χ₀ hχ T T' b 0 pn c t₀ Γ

/-- At node 1 within `ρ`, the node background of layer 1 sits at the node, its radius is at least
`r₀/2`, and its effective buoyancy is at most `2(Γ̄₀ S_η + |Θ₀|)/(r₀/2)³`. -/
private theorem base_stepFacts_aux_kin_ring_s_pot_4_aux_kappaC {g : RingGeom}
    {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b) (ρ Sη : ℝ) (hρR : 4 * ρ ≤ g.R₀)
    (hSη0 : 0 ≤ Sη) (hSη : ∀ s, 0 ≤ s → |b.η s| ≤ Sη)
    (t₁ t : ℝ) (ht : t ∈ Icc (T'.pl.tIn 1) t₁) (ht0 : 0 ≤ t) (hnode : ‖T'.node 1 t‖ ≤ ρ) :
    (T'.nbg 1 t₁).xc t = T'.node 1 t ∧ g.r₀ / 2 ≤ (T'.nbg 1 t₁).rc t ∧
      |(T'.nbg 1 t₁).kappaC t| ≤ 2 * (b.Gbar0 * Sη + |T'.pl.base.Theta0|) / (g.r₀ / 2) ^ 3 := by
  have hr := g.r₀_pos
  have hRr := g.R₀_le
  have hcl : max (min t t₁) (T'.pl.tIn 1) = t := by rw [min_eq_left ht.2, max_eq_left ht.1]
  have hmin : min t t₁ = t := min_eq_left ht.2
  have hxc : (T'.nbg 1 t₁).xc t = T'.node 1 t := by
    simp only [TowerData.nbg, hcl, sub_self, zero_smul, add_zero]
  have hTh : (T'.nbg 1 t₁).Th t 0 = T'.GamFlat 1 t (T'.nodeRel 1 t) := by
    simp only [TowerData.nbg, hmin, max_eq_left ht.1, add_zero]
  have hn1 : |T'.node 1 t 1| ≤ ρ := by
    have := PiLp.norm_apply_le (T'.node 1 t) 1
    rw [Real.norm_eq_abs] at this
    exact this.trans hnode
  have hrc : (T'.nbg 1 t₁).rc t = g.r₀ + T'.node 1 t 1 := by
    change g.rad ((T'.nbg 1 t₁).xc t) = _
    rw [hxc]; rfl
  have hrc_lo : g.r₀ / 2 ≤ (T'.nbg 1 t₁).rc t := by grind
  have hGam : (T'.nbg 1 t₁).GamC t = b.GamBar (T'.node 1 t) +
      T'.pl.θL 0 t (T'.node 1 t - T'.xc t) := by
    change (T'.nbg 1 t₁).Th t 0 = _
    rw [hTh]
    simp only [TowerData.GamFlat, TowerData.GamBarS, TowerData.nodeRel, Finset.range_one,
        Finset.sum_singleton, hB'.GamBar_eq]
    congr 1
    · congr 1; abel
  obtain ⟨hθ0, -⟩ := hB'.layer0 t ht0
  have hθ := hθ0 (T'.node 1 t)
  have hf01 := (Pr.hf.range (b.ell0⁻¹ • T'.node 1 t))
  have hGamb : |(T'.nbg 1 t₁).GamC t| ≤ b.Gbar0 * Sη + |T'.pl.base.Theta0| := by
    rw [hGam, hθ]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · simp only [RingBaseParams.GamBar, abs_mul, abs_of_pos b.Gbar0_pos]
      exact mul_le_mul_of_nonneg_left (hSη _ (norm_nonneg _)) b.Gbar0_pos.le
    · rw [abs_mul, abs_mul]
      calc |T'.pl.base.Theta0| * |Real.sin _| * |Pr.f (b.ell0⁻¹ • T'.node 1 t)|
          ≤ |T'.pl.base.Theta0| * 1 * 1 := by
            gcongr
            · exact Real.abs_sin_le_one _
            · rw [abs_of_nonneg hf01.1]; exact hf01.2
        _ = |T'.pl.base.Theta0| := by ring
  refine ⟨hxc, hrc_lo, ?_⟩
  have hrc0 : 0 < (T'.nbg 1 t₁).rc t := lt_of_lt_of_le (by positivity) hrc_lo
  change |2 * (T'.nbg 1 t₁).GamC t / (T'.nbg 1 t₁).rc t ^ 3| ≤ _
  rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num), abs_of_pos (pow_pos hrc0 3)]
  have hnum : 0 ≤ 2 * (b.Gbar0 * Sη + |T'.pl.base.Theta0|) := by
    have : 0 ≤ b.Gbar0 * Sη := mul_nonneg b.Gbar0_pos.le hSη0
    positivity
  exact div_le_div₀ hnum (by linarith [hGamb]) (by positivity)
      (pow_le_pow_left₀ (by positivity) hrc_lo 3)

/-- A linear propagator of a bounded gradient field is a cocycle. -/
private theorem base_stepFacts_aux_kin_ring_s_pot_4_aux_cocycle (A : ℝ → (R2 →L[ℝ] R2))
    (t0 t1 K : ℝ)
    (hAK : ∀ τ ∈ Icc t0 t1, ‖A τ‖ ≤ K)
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (hΦ : Layer.IsLinPropagator A (Icc t0 t1) Φ) :
    ∀ s ∈ Icc t0 t1, ∀ u ∈ Icc t0 t1, ∀ t ∈ Icc t0 t1, Φ t s = (Φ t u).comp (Φ u s) := by
  intro s hs u hu t ht
  apply ContinuousLinearMap.ext
  intro y
  set D : ℝ → R2 := fun τ ↦ Φ τ s y - Φ τ u (Φ u s y) with hDdef
  have hDY : ∀ τ ∈ Icc t0 t1, HasDerivWithinAt D (A τ (D τ)) (Icc t0 t1) τ := by
    intro τ hτ
    have h1 := (ContinuousLinearMap.apply ℝ R2 y).hasFDerivAt.comp_hasDerivWithinAt τ
        (hΦ.eqn s hs τ hτ)
    have h2 := (ContinuousLinearMap.apply ℝ R2 (Φ u s y)).hasFDerivAt.comp_hasDerivWithinAt τ
        (hΦ.eqn u hu τ hτ)
    have h3 := h1.sub h2
    refine h3.congr_deriv ?_
    simp [hDdef, map_sub]
  have hDu : D u = 0 := by simp [hDdef, hΦ.init u hu]
  have hb := BoussinesqBlowup.Evolution.linODE_norm_le_exp_mul_norm A t0 t1 K hAK D hDY u hu t ht
  rw [hDu, norm_zero, mul_zero] at hb
  have hDt : D t = 0 := norm_le_zero_iff.1 hb
  have : Φ t s y - Φ t u (Φ u s y) = 0 := hDt
  rw [sub_eq_zero] at this
  simpa using this

/-- The normalised wave vector of a recipe grows at most like `exp(K_D |t - u|)`. -/
private theorem base_stepFacts_aux_kin_ring_s_pot_4_aux_xi_from {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (hM : 1 ≤ M) (KD : ℝ)
    (hD : ∀ t ∈ Icc B.tIn B.τ, ‖B.D t‖ ≤ KD) (h0 : ∀ t ∈ Icc B.tIn B.τ, B.U t 0 = 0)
    (hd : ∀ t ∈ Icc B.tIn B.τ, DifferentiableAt ℝ (B.U t) 0) :
    ∀ u ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ,
      ‖Layer.xiN R.Xt t‖ ≤ Real.exp (KD * |t - u|) * ‖Layer.xiN R.Xt u‖ := by
  set A' : ℝ → (R2 →L[ℝ] R2) :=
    fun τ ↦ -(ContinuousLinearMap.adjoint (B.D τ) : R2 →L[ℝ] R2) with hA'
  have hxiODE : ∀ τ ∈ Icc B.tIn B.τ,
      HasDerivWithinAt (fun s ↦ Layer.xiN R.Xt s) (A' τ (Layer.xiN R.Xt τ))
      (Icc B.tIn B.τ) τ := by
    intro τ hτ
    have h := Analysis.LA6_linVec M M hM hM B.U (Icc B.tIn B.τ) h0 R.Xt R.phase.solves τ hτ
    rw [linField_jacobianAtZero_eq_neg_adjoint B.toBackground τ (hd τ hτ)] at h
    refine h.congr_deriv ?_
    simp [hA', Layer.xiN]
  have hA'K : ∀ τ ∈ Icc B.tIn B.τ, ‖A' τ‖ ≤ KD := fun τ hτ ↦ by cas
  exact BoussinesqBlowup.Evolution.linODE_norm_le_exp_mul_norm A' B.tIn B.τ KD hA'K
      (fun s ↦ Layer.xiN R.Xt s) hxiODE

/-- `‖R̂(t, s)‖ ≤ e^(K_t) ‖R̃(t, s)‖ e^(K_s)` when `|∫μ| ≤ K_t, K_s` at the two times. -/
private theorem base_stepFacts_aux_kin_ring_s_pot_4_aux_undress {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (t s Kt Ks : ℝ) (hIt : |B.imu t| ≤ Kt) (hIs : |B.imu s| ≤ Ks) :
    ‖R.Rhat t s‖ ≤ Real.exp Kt * ‖R.Rtil t s‖ * Real.exp Ks := by
  set Dm : ℝ → (R2 →L[ℝ] R2) := fun c ↦
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (c • e 1)
  have hDmul : ∀ a c, (Dm a).comp (Dm c) = Dm (a * c) :=
    fun a c ↦ base_stepFacts_aux_kin_ring_s_pot_4_aux_diag_mul a c
  have hD1 : Dm 1 = ContinuousLinearMap.id ℝ R2 := base_stepFacts_aux_kin_ring_s_pot_4_aux_diag_one
  have hRt : R.Rtil t s = (Dm (Real.exp (-B.imu t))).comp
      ((R.Rhat t s).comp (Dm (Real.exp (B.imu s)))) := rfl
  have hRh : R.Rhat t s = (Dm (Real.exp (B.imu t))).comp
      ((R.Rtil t s).comp (Dm (Real.exp (-B.imu s)))) := by
    rw [hRt, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hDmul, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, hD1,
      ContinuousLinearMap.comp_id, ← ContinuousLinearMap.comp_assoc, hDmul, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, hD1,
      ContinuousLinearMap.id_comp]
  have hexp : ∀ x K : ℝ, |x| ≤ K → max 1 |Real.exp x| ≤ Real.exp K := fun x K hx ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact max_le (Real.one_le_exp ((abs_nonneg _).trans hx))
        (Real.exp_le_exp.2 ((le_abs_self _).trans hx))
  have hd1 := (sfR_kin_s_for_2_aux_diag_norm (Real.exp (B.imu t))).trans (hexp (B.imu t) Kt hIt)
  have hIs' : |-B.imu s| ≤ Ks := by rw [abs_neg]; exact hIs
  have hd2 := (sfR_kin_s_for_2_aux_diag_norm (Real.exp (-B.imu s))).trans (hexp (-B.imu s) Ks hIs')
  rw [hRh]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul hd1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hd2 (norm_nonneg _)))
    (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq (mul_assoc _ _ _).symm)

/-- Kinematic bounds of layer 1 along base runs: there are bounds `K_X`, `γ_Φ`, `γ_R` such that
along every partial base run near the node each time has a kinematic recipe with jets at most `K_X`,
propagators and inverses at most `γ_Φ` and `γ_R`, and linear part at least `2^(-1/2)`. -/
theorem base_stepFacts_aux_kin_ring {g : RingGeom} (Pr : Profiles) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (N₀ A₀ : ℝ)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (Mb : ℕ) (KJ Tman : ℝ) (hKJ : 0 ≤ KJ) (hTman : 0 ≤ Tman) (ρ : ℝ) (hρR : 4 * ρ ≤ g.R₀) :
    ∃ KX γΦ KD CR : ℝ, 1 ≤ KX ∧ 1 ≤ γΦ ∧ 0 ≤ KD ∧ 0 < CR ∧
    ∀ (Kμ : ℝ), 0 ≤ Kμ → Kμ ≤ 1 → ∀ (b₀ : Tower.BaseParams), b₀.N0 = N₀ → b₀.A0 = A₀ →
    ∃ γR : ℝ, 1 ≤ γR ∧ γR ≤ CR * Real.exp ((101 / 100) * b₀.firstFreeLength) ∧
    ∀ (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ),
      T'.BaseOKRing Cg b → T'.pl.base = b₀ → (T'.pl.P 1).M = Mb → 0 < t₁ →
      t₁ ≤ T₀.pl.manStart 1 + Tman →
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80) (T₀.pl.P 1).Λ
        (T₀.pl.P 1).aPrev t₁ → T'.RunRegular 0 t₁ →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      T₀.pl.manStart 1 = b₀.firstFreeLength / Real.sqrt (b.kapC * b₀.A0) →
      (∀ t' ∈ Icc 0 (min t₁ (T₀.pl.manStart 1)), (∀ x, T'.pl.X 1 t' x = x 0) ∧
        (∀ s ∈ Icc 0 (min t₁ (T₀.pl.manStart 1)), T'.pl.Phi 1 t' s = ContinuousLinearMap.id ℝ R2)) →
      (∀ u ∈ Icc 0 (min t₁ (T₀.pl.manStart 1)), ∀ s ∈ Icc 0 (min t₁ (T₀.pl.manStart 1)),
        T'.pl.Rhat 1 u s = Tower.hypRot (Real.sqrt (b.kapC * b₀.A0) * (u - s))) →
      (∀ t ∈ Icc 0 t₁, DifferentiableAt ℝ T'.pl.ψ t →
        (T'.nbg 1 t₁).U t 0 = 0 ∧
        ∀ (q : Fin 2) (a b' : ℕ), a + b' ≤ Mb →
          ContDiff ℝ ∞ (fun x ↦ (T'.nbg 1 t₁).U t x q) ∧
          |Analysis.mixedPartial a b' (fun x ↦ (T'.nbg 1 t₁).U t x q) 0| ≤
              KJ * (|deriv T'.pl.ψ t| + |T'.pl.Om0 t|)) →
      (∀ t ∈ Icc 0 t₁, ‖(T'.nbg 1 t₁).G t‖ ≤ b₀.A0) →
              (1 ≤ (T'.nbg 1 t₁).Aflat ∧ (T'.nbg 1 t₁).Aflat ≤ b₀.A0) →
      (∀ t' ∈ Icc 0 t₁, ‖T'.node 1 t'‖ ≤ ρ ∧ ‖T'.nodeRel 1 t'‖ ≤ ρ) →
      (∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ Kμ ∧ |(T'.nbg 1 t₁).imu t'| ≤ Kμ * t₁) →
      ContinuousOn (T'.nbg 1 t₁).mu (Icc 0 t₁) →
      (∀ s ∈ Icc 0 t₁, (DifferentiableAt ℝ T'.pl.ψ s ∧ |deriv T'.pl.ψ s| ≤ 1) ∧
        |T'.pl.Om0 s| ≤ 33 / 10 * Real.sqrt (b.kapC * T'.pl.base.A0) ∧
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN 1 s‖ ∧ ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1)) →
      ∃ Rw : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 t₁), T'.IsKinOnRing 1 t₁ Rw ∧
        (∀ t ∈ Icc (T'.pl.tIn 1) t₁, ‖(T'.nbg 1 t₁).D t‖ ≤ KD ∧ (T'.nbg 1 t₁).U t 0 = 0 ∧
          DifferentiableAt ℝ ((T'.nbg 1 t₁).U t) 0) ∧
        ∀ t ∈ Icc (T'.pl.tIn 1) t₁,
          ‖Rw.Xt t‖ ≤ KX ∧
          (IsUnit (Rw.Phi t (T'.pl.tIn 1)) ∧ ‖Rw.Phi t (T'.pl.tIn 1)‖ ≤ γΦ ∧
            ‖Ring.inverse (Rw.Phi t (T'.pl.tIn 1))‖ ≤ γΦ) ∧
          (IsUnit (Rw.Rhat t (T'.pl.tIn 1)) ∧ ‖Rw.Rhat t (T'.pl.tIn 1)‖ ≤ γR ∧
            ‖Ring.inverse (Rw.Rhat t (T'.pl.tIn 1))‖ ≤ γR) ∧
          (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (Rw.Xt t)‖ := by
  set σ₀ : ℝ := Real.sqrt 1e5 with hσ₀
  have hσ₀0 : 0 ≤ σ₀ := Real.sqrt_nonneg _
  have hσ₀100 : 100 ≤ σ₀ := by cas
  set J : ℝ := KJ * (1 + 33 / 10 * σ₀) with hJ
  have hJ0 : 0 ≤ J := by positivity
  set KD : ℝ := 4 * J
  have hKD0 : 0 ≤ KD := by positivity
  set Kop : ℝ := 2 * ((Mb : ℝ) + 1) ^ 2 * (Mb.factorial : ℝ) ^ 2 * J with hKop
  set KX : ℝ := max 1 (Real.exp (Kop * Tman))
  set γΦ : ℝ := Real.exp (KD * Tman)
  have hγΦ1 : 1 ≤ γΦ := Real.one_le_exp (by positivity)
  obtain ⟨Cη, hCη⟩ := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn
      hη.smooth.continuous.continuousOn
  set Sη : ℝ := max Cη 0
  have hSη0 : 0 ≤ Sη := le_max_right _ _
  have hbη : ∀ s, 0 ≤ s → |b.η s| ≤ Sη := by
    intro s hs
    rw [hηb s hs]
    by_cases h1 : s / g.R₀ ≤ 1
    · have hm : s / g.R₀ ∈ Icc (-1 : ℝ) 1 := ⟨by have := div_nonneg hs g.R₀_pos.le; linarith, h1⟩
      have := hCη _ hm
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · rw [not_le] at h1
      rw [hη.zero_off _ (by rw [abs_of_nonneg (div_nonneg hs g.R₀_pos.le)]; exact h1.le), abs_zero]
      exact hSη0
  set Kκ : ℝ := 2 * (b.Gbar0 * Sη + |A₀ / N₀|) / (g.r₀ / 2) ^ 3 with hKκ
  have hKκ0 : 0 ≤ Kκ := by
    have := g.r₀_pos; have := b.Gbar0_pos; rw [hKκ]; positivity
  set KG : ℝ := max A₀ 0
  set Ka : ℝ := σ₀ * (KG * Real.exp (2 * (KD * Tman))) with hKa
  set Kb : ℝ := σ₀ * (Kκ * |b.kapC|⁻¹ * Real.exp (KD * Tman)) with hKb
  set CR : ℝ := Real.exp ((Ka + Kb + 1) * Tman + Tman) with hCR
  have hCR0 : 0 < CR := Real.exp_pos _
  refine ⟨KX, γΦ, KD, CR, le_max_left _ _, hγΦ1, hKD0, hCR0, ?_⟩
  intro Kμ hKμ hKμ1 b₀ hN0 hA0p
  set γR : ℝ := CR * Real.exp ((101 / 100) * b₀.firstFreeLength) with hγR
  have hL1 : 0 ≤ b₀.firstFreeLength := b₀.firstFreeLength_pos.le
  have hγR1 : 1 ≤ γR := by
    rw [hγR, hCR]
    have h1 : 1 ≤ Real.exp ((Ka + Kb + 1) * Tman + Tman) := Real.one_le_exp (by positivity)
    have h2 : 1 ≤ Real.exp ((101 / 100) * b₀.firstFreeLength) := Real.one_le_exp (by positivity)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  refine ⟨γR, hγR1, le_rfl, ?_⟩
  intro T₀ T' c t₁ hB' hbase hMb ht₁ ht₁T hrun _hreg hag hms hhold hholdR hjets hG hAf
      hnode hμ _ hdrive
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := id hrun
  have hreal1 : T'.RealisedAtRing K χ₀ 1 t₁ := hreal 1 le_rfl le_rfl
  obtain ⟨R, hR, -⟩ := hreal1
  refine ⟨R, hR, ?_⟩
  have htIn : T'.pl.tIn 1 = 0 := by unfold Tower.TowerData.tIn; exact hB'.t_zero
  rw [htIn]
  have hM1 : 1 ≤ (T'.pl.P 1).M := Evolution.reg_solOp_size_aux_M (T'.pl.P 1)
  have hnormκ : b.kapC * T'.pl.base.A0 = 1e5 := hB'.normalisation
  have hA0 : 1 ≤ T'.pl.base.A0 := T'.pl.base.A0_ge
  have hκ : 0 < b.kapC := by
    by_contra h
    have h' : b.kapC ≤ 0 := le_of_not_gt h
    have : b.kapC * T'.pl.base.A0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h' (by linarith)
    linarith
  have hsqrt : Real.sqrt (b.kapC * T'.pl.base.A0) = σ₀ := by rw [hnormκ]
  have hsqrtb : Real.sqrt (b.kapC * b₀.A0) = σ₀ := by rw [← hbase]; exact hsqrt
  have hΘ : |b₀.Theta0| = |A₀ / N₀| := by
    unfold Tower.BaseParams.Theta0; rw [hN0, hA0p, abs_neg]
  have hBtIn : (T'.nbg 1 t₁).tIn = 0 := htIn
  have hBτ : (T'.nbg 1 t₁).τ = t₁ := rfl
  have hIcc : Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ = Icc 0 t₁ := by rw [hBtIn, hBτ]
  set ms : ℝ := T₀.pl.manStart 1
  have hms' : ms = b₀.firstFreeLength / σ₀ := by rw [hms, hsqrtb]
  have hms0 : 0 ≤ ms := by rw [hms']; positivity
  have hσms : σ₀ * ms = b₀.firstFreeLength := by rw [hms']; field_simp
  have hmsL : ms ≤ b₀.firstFreeLength / 100 := by
    rw [hms']; exact div_le_div_of_nonneg_left hL1 (by norm_num) hσ₀100
  set u : ℝ := min ms t₁ with hudef
  have hu0 : 0 ≤ u := le_min hms0 ht₁.le
  have hut₁ : u ≤ t₁ := min_le_right _ _
  have hums : u ≤ ms := min_le_left _ _
  have huI : u ∈ Icc (0 : ℝ) t₁ := ⟨hu0, hut₁⟩
  have hlenu : t₁ - u ≤ Tman := by
    rcases le_total ms t₁ with h | h
    · rw [hudef, min_eq_left h]; linarith
    · rw [hudef, min_eq_right h]; linarith
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) t₁ := ⟨le_rfl, ht₁.le⟩
  have hIm : ∀ τ ∈ Icc (0 : ℝ) t₁, τ ≤ ms → τ ∈ Icc (0 : ℝ) (min t₁ ms) :=
    fun τ hτ hτm ↦ ⟨hτ.1, le_min hτ.2 hτm⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) (min t₁ ms) := ⟨le_rfl, le_min ht₁.le hms0⟩
  have hXfro : ∀ τ ∈ Icc (0 : ℝ) t₁, τ ≤ ms → R.Xt τ = R.Xt 0 := by
    intro τ hτ hτm
    have hXτ : T'.pl.X 1 τ = T'.pl.X 1 0 := by
      funext x; rw [(hhold τ (hIm τ hτ hτm)).1 x, (hhold 0 h0m).1 x]
    have e1 : Analysis.Poly.eval (R.Xt τ) = Analysis.Poly.eval (R.Xt 0) := by
      funext x
      have h1 := hR.X_eq τ (by rw [htIn]; exact hτ) x
      have h2 := hR.X_eq 0 (by rw [htIn]; exact h0I) x
      change R.X τ x = R.X 0 x
      rw [h1, h2, hXτ]
    rw [← Analysis.D3_1_jet_eval _ (R.Xt τ), ← Analysis.D3_1_jet_eval _ (R.Xt 0), e1]
  have hPhiHold : ∀ τ ∈ Icc (0 : ℝ) t₁, τ ≤ ms → R.Phi τ 0 = ContinuousLinearMap.id ℝ R2 ∧
      R.Phi 0 τ = ContinuousLinearMap.id ℝ R2 := by
    intro τ hτ hτm
    have hτ' : τ ∈ Icc (T'.pl.tIn 1) t₁ := by rw [htIn]; exact hτ
    have h0' : (0 : ℝ) ∈ Icc (T'.pl.tIn 1) t₁ := by rw [htIn]; exact h0I
    exact ⟨by rw [hR.Phi_eq 0 h0' τ hτ']; exact (hhold τ (hIm τ hτ hτm)).2 0 h0m,
      by rw [hR.Phi_eq τ hτ' 0 h0']; exact (hhold 0 h0m).2 τ (hIm τ hτ hτm)⟩
  have hRtilHold : ∀ τ ∈ Icc (0 : ℝ) t₁, τ ≤ ms →
      ‖R.Rtil τ 0‖ ≤ Real.exp b₀.firstFreeLength ∧ ‖R.Rtil 0 τ‖ ≤ Real.exp b₀.firstFreeLength := by
    intro τ hτ hτm
    have hτ' : τ ∈ Icc (T'.pl.tIn 1) t₁ := by rw [htIn]; exact hτ
    have h0' : (0 : ℝ) ∈ Icc (T'.pl.tIn 1) t₁ := by rw [htIn]; exact h0I
    have hστ : |σ₀ * τ| ≤ b₀.firstFreeLength := by
      rw [abs_of_nonneg (mul_nonneg hσ₀0 hτ.1)]
      rw [← hσms]
      exact mul_le_mul_of_nonneg_left hτm hσ₀0
    constructor
    · rw [hR.Rtil_eq 0 h0' τ hτ', hholdR τ (hIm τ hτ hτm) 0 h0m, hsqrtb, sub_zero]
      exact (base_child_records_aux_hypRot_norm _).trans (Real.exp_le_exp.2 hστ)
    · rw [hR.Rtil_eq τ hτ' 0 h0', hholdR 0 h0m τ (hIm τ hτ hτm), hsqrtb, zero_sub, mul_neg]
      exact (base_child_records_aux_hypRot_norm _).trans
          (Real.exp_le_exp.2 (by rw [abs_neg]; exact hστ))
  have hMb1 : 1 ≤ Mb := hMb ▸ hM1
  have hjet1 : ∀ t ∈ Icc (0 : ℝ) t₁, ∀ (q : Fin 2) (a b' : ℕ), a + b' ≤ Mb →
      |Analysis.mixedPartial a b' (fun x ↦ (T'.nbg 1 t₁).U t x q) 0| ≤ J := by
    intro t ht q a b' hab
    obtain ⟨⟨hdψ, hψ1⟩, hΩ, -, -⟩ := hdrive t ht
    rw [hsqrt] at hΩ
    refine (((hjets t ht hdψ).2 q a b' hab).2).trans ?_
    rw [hJ]
    exact mul_le_mul_of_nonneg_left (by linarith) hKJ
  have hD : ∀ t ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ, ‖(T'.nbg 1 t₁).D t‖ ≤ KD := by
    rw [hIcc]; intro t ht
    have hdψ := (hdrive t ht).1.1
    have hsm := fun q ↦ ((hjets t ht hdψ).2 q 0 0 (Nat.zero_le _)).1
    refine sfR_kin_s_tr_5_aux_Dnorm ((T'.nbg 1 t₁).U t)
      (fun q ↦ ((hsm q).differentiable (by simp)).differentiableAt) J (fun q i ↦ ?_)
    fin_cases i
    · exact hjet1 t ht q 1 0 (by omega)
    · exact hjet1 t ht q 0 1 (by omega)
  have h0 : ∀ t ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ, (T'.nbg 1 t₁).U t 0 = 0 := by grind
  have hd : ∀ t ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ,
      DifferentiableAt ℝ ((T'.nbg 1 t₁).U t) 0 := by
    rw [hIcc]; intro t ht
    have hc := fun q : Fin 2 ↦ ((hjets t ht (hdrive t ht).1.1).2 q 0 0 (Nat.zero_le _)).1
    rw [show (T'.nbg 1 t₁).U t = fun x ↦ (T'.nbg 1 t₁).U t x from rfl, differentiableAt_euclidean]
    exact fun q ↦ (hc q).differentiable (by simp) |>.differentiableAt
  have hXin : (T'.nbg 1 t₁).Xin = 0 := by simp [TowerData.nbg, Tower.TowerData.entryXOf]
  obtain ⟨hdat, -, hseedn⟩ :=
    stepFacts_suppliers_aux_phaseDatum_facts (T'.nbg 1 t₁).toBackground (T'.pl.P 1).M hM1
  have hXin' : (T'.nbg 1 t₁).toBackground.Xin = 0 := hXin
  rw [hXin'] at hdat hseedn
  norm_num at hdat hseedn
  have hxi0 : ‖Layer.xiN R.Xt (T'.nbg 1 t₁).tIn‖ = 1 := by
    rw [show (T'.nbg 1 t₁).tIn = (T'.nbg 1 t₁).toBackground.tIn from rfl,
        BoussinesqBlowup.Layer.xiN_tIn_eq_seedDir (T'.nbg 1 t₁).toBackground (T'.pl.P 1).M
          hM1 R.Xt R.phase]
    exact hseedn
  have hX0 : ‖R.Xt (T'.nbg 1 t₁).tIn‖ ≤ 1 := by
    rw [show (T'.nbg 1 t₁).tIn = (T'.nbg 1 t₁).toBackground.tIn from rfl, R.phase.datum]; exact hdat
  have hX00 : ‖R.Xt 0‖ ≤ 1 := by rw [← hBtIn]; exact hX0
  have hxi2 := base_stepFacts_aux_kin_ring_s_pot_4_aux_xi_from R hM1 KD hD h0 hd
  have hKDT : 0 ≤ KD * Tman := by positivity
  have huB : u ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ := by rw [hIcc]; exact huI
  have hxiu : Layer.xiN R.Xt u = Layer.xiN R.Xt (T'.nbg 1 t₁).tIn := by
    change Analysis.Poly.linVec (R.Xt u) = Analysis.Poly.linVec (R.Xt (T'.nbg 1 t₁).tIn)
    rw [hBtIn, hXfro u huI hums]
  have hxi : ∀ τ ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ,
      Real.exp (-(KD * Tman)) * ‖Layer.xiN R.Xt (T'.nbg 1 t₁).tIn‖ ≤ ‖Layer.xiN R.Xt τ‖ ∧
        ‖Layer.xiN R.Xt τ‖ ≤ Real.exp (KD * Tman) * ‖Layer.xiN R.Xt (T'.nbg 1 t₁).tIn‖ := by
    intro τ hτ
    have hτ' : τ ∈ Icc (0 : ℝ) t₁ := by rw [← hIcc]; exact hτ
    rcases le_total τ u with hτu | huτ
    · have e : Layer.xiN R.Xt τ = Layer.xiN R.Xt (T'.nbg 1 t₁).tIn := by
        change Analysis.Poly.linVec (R.Xt τ) = Analysis.Poly.linVec (R.Xt (T'.nbg 1 t₁).tIn)
        rw [hBtIn, hXfro τ hτ' (hτu.trans hums)]
      rw [e]
      have h1 : Real.exp (-(KD * Tman)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 : 1 ≤ Real.exp (KD * Tman) := Real.one_le_exp hKDT
      exact ⟨mul_le_of_le_one_left (norm_nonneg _) h1, le_mul_of_one_le_left (norm_nonneg _) h2⟩
    · have hd1 : |τ - u| ≤ Tman := by rw [abs_of_nonneg (by linarith)]; linarith [hτ'.2]
      have hup := hxi2 u huB τ hτ
      have hlo := hxi2 τ hτ u huB
      rw [hxiu] at hup hlo
      have hE : Real.exp (KD * |τ - u|) ≤ Real.exp (KD * Tman) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd1 hKD0)
      have hE' : Real.exp (KD * |u - τ|) ≤ Real.exp (KD * Tman) := by rw [abs_sub_comm]; exact hE
      constructor
      · have h3 : ‖Layer.xiN R.Xt (T'.nbg 1 t₁).tIn‖ ≤ Real.exp (KD * Tman) * ‖Layer.xiN R.Xt τ‖ :=
          hlo.trans (mul_le_mul_of_nonneg_right hE' (norm_nonneg _))
        rw [Real.exp_neg]
        rw [inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
      · exact hup.trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  have hGb : ∀ τ ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ, ‖(T'.nbg 1 t₁).G τ‖ ≤ KG := by grind
  have hab := sfR_kin_s_tr_5_aux_a0 R KG KD Tman hGb hAf.1
      (by rw [hxi0]; exact one_pos) hxi
  have hσ : |(T'.nbg 1 t₁).sigma b.kapC| ≤ σ₀ := by
    change |Real.sqrt (b.kapC * (T'.nbg 1 t₁).Aflat)| ≤ σ₀
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← hsqrtb]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAf.2 hκ.le)
  have ha : ∀ t ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ,
      |(T'.nbg 1 t₁).sigma b.kapC * R.ad t| ≤ Ka := by
    intro t ht
    have hex := (hR.exact t ht).1
    have hex' : R.ad t = R.a0 t := hex
    rw [abs_mul, hex', hKa]
    refine mul_le_mul hσ (((hab t ht).1).trans ?_) (abs_nonneg _) hσ₀0
    rw [hxi0, div_one]
  have hbd : ∀ t ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ,
      |(T'.nbg 1 t₁).sigma b.kapC * R.bd t| ≤ Kb := by
    intro t ht
    have hex := (hR.exact t ht).2
    have ht' : t ∈ Icc (0 : ℝ) t₁ := by rw [← hIcc]; exact ht
    have htI : t ∈ Icc (T'.pl.tIn 1) t₁ := by rw [htIn]; exact ht'
    obtain ⟨-, -, hkap⟩ := base_stepFacts_aux_kin_ring_s_pot_4_aux_kappaC Cg b T' hB' ρ Sη hρR hSη0
        hbη t₁ t htI ht'.1
      (hnode t ht').1
    rw [hbase, hΘ] at hkap
    have hbd' : R.bd t = (T'.nbg 1 t₁).kappaC t * R.b0 t / b.kapC := by
      rw [eq_div_iff hκ.ne', mul_comm]; exact hex
    have hb0 : |R.b0 t| ≤ Real.exp (KD * Tman) := by
      have := (hab t ht).2; rw [hxi0, mul_one] at this; exact this
    rw [abs_mul, hbd', abs_div, abs_mul, hKb]
    refine mul_le_mul hσ ?_ (by positivity) hσ₀0
    have hkb := mul_le_mul hkap hb0 (abs_nonneg _) hKκ0
    calc |(T'.nbg 1 t₁).kappaC t| * |R.b0 t| / |b.kapC| =
          (|(T'.nbg 1 t₁).kappaC t| * |R.b0 t|) * |b.kapC|⁻¹ :=
          div_eq_mul_inv _ _
      _ ≤ (Kκ * Real.exp (KD * Tman)) * |b.kapC|⁻¹ := mul_le_mul_of_nonneg_right hkb (by positivity)
      _ = Kκ * |b.kapC|⁻¹ * Real.exp (KD * Tman) := by ring
  have hμ' : ∀ t ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ, |(T'.nbg 1 t₁).mu t| ≤ Kμ := by
    rw [hIcc]; intro t ht; exact (hμ t ht).1
  have hgen : ∀ τ ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ,
      ‖Layer.ampGenRing ((T'.nbg 1 t₁).sigma b.kapC * R.ad τ) ((T'.nbg 1 t₁).sigma b.kapC * R.bd τ)
        ((T'.nbg 1 t₁).mu τ)‖ ≤ Ka + Kb + Kμ :=
    fun τ hτ ↦ (sfR_kin_s_for_2_aux_gen _ _ _).trans
      (add_le_add (add_le_add (ha τ hτ) (hbd τ hτ)) (hμ' τ hτ))
  have hRunit := Tower.child_kin_bounds_aux_unit _ _ _ (Ka + Kb + Kμ) hgen R.Rhat R.prop
  have hRgr := Evolution.linPropagator_opNorm_le _ _ _ (Ka + Kb + Kμ) hgen R.Rhat R.prop
  have hRco := base_stepFacts_aux_kin_ring_s_pot_4_aux_cocycle _ _ _ (Ka + Kb + Kμ)
      hgen R.Rhat R.prop
  have hPunit := Tower.child_kin_bounds_aux_unit (fun t ↦ (T'.nbg 1 t₁).D t) _ _ KD hD R.Phi R.flow
  have hPgr := Evolution.linPropagator_opNorm_le (fun t ↦ (T'.nbg 1 t₁).D t) _ _ KD hD R.Phi R.flow
  have hPco := base_stepFacts_aux_kin_ring_s_pot_4_aux_cocycle (fun t ↦ (T'.nbg 1 t₁).D t) _ _ KD
      hD R.Phi R.flow
  have h0B : (0 : ℝ) ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ := by rw [hIcc]; exact h0I
  have hKt : Kμ * t₁ ≤ ms + Tman := by
    have : Kμ * t₁ ≤ 1 * t₁ := mul_le_mul_of_nonneg_right hKμ1 ht₁.le
    linarith
  have hI : ∀ τ ∈ Icc (0 : ℝ) t₁, |(T'.nbg 1 t₁).imu τ| ≤ ms + Tman :=
    fun τ hτ ↦ ((hμ τ hτ).2).trans hKt
  have himu0 : (T'.nbg 1 t₁).imu 0 = 0 := by
    simp [Layer.NodeBackground.imu, hBtIn]
  have hI0 : |(T'.nbg 1 t₁).imu 0| ≤ 0 := by rw [himu0, abs_zero]
  set HB : ℝ := Real.exp (ms + Tman) * Real.exp b₀.firstFreeLength with hHB
  have hRhold : ∀ τ ∈ Icc (0 : ℝ) t₁, τ ≤ ms → ‖R.Rhat τ 0‖ ≤ HB ∧ ‖R.Rhat 0 τ‖ ≤ HB := by
    intro τ hτ hτm
    obtain ⟨h1, h2⟩ := hRtilHold τ hτ hτm
    have hE0 := (Real.exp_pos (ms + Tman)).le
    constructor
    · refine (base_stepFacts_aux_kin_ring_s_pot_4_aux_undress R τ 0
          (ms + Tman) 0 (hI τ hτ) hI0).trans ?_
      rw [hHB, Real.exp_zero, mul_one]; exact mul_le_mul_of_nonneg_left h1 hE0
    · refine (base_stepFacts_aux_kin_ring_s_pot_4_aux_undress R 0 τ 0
          (ms + Tman) hI0 (hI τ hτ)).trans ?_
      rw [hHB, Real.exp_zero, one_mul, mul_comm]; exact mul_le_mul_of_nonneg_left h2 hE0
  have hHBγ : Real.exp ((Ka + Kb + Kμ) * Tman) * HB ≤ γR := by
    rw [hHB, hγR, hCR, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : (Ka + Kb + Kμ) * Tman ≤ (Ka + Kb + 1) * Tman :=
      mul_le_mul_of_nonneg_right (by linarith) hTman
    linarith [hmsL, hL1]
  have hJt : ∀ t ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ, ∀ (q : Fin 2) (a b' : ℕ), a + b' ≤
      (T'.pl.P 1).M →
      |Analysis.mixedPartial a b' (fun x ↦ (T'.nbg 1 t₁).U t x q) 0| ≤ J := by
    rw [hIcc]; intro t ht q a b' hab; exact hjet1 t ht q a b' (hMb ▸ hab)
  refine ⟨fun t ht ↦ ⟨hD t (by rw [hIcc]; exact ht), h0 t (by rw [hIcc]; exact ht),
      hd t (by rw [hIcc]; exact ht)⟩, ?_⟩
  intro t ht
  have htB : t ∈ Icc (T'.nbg 1 t₁).tIn (T'.nbg 1 t₁).τ := by rw [hIcc]; exact ht
  obtain ⟨hPu, hPinv⟩ := hPunit t htB 0 h0B
  obtain ⟨hRu, hRinv⟩ := hRunit t htB 0 h0B
  have hγΦ1' : (1 : ℝ) ≤ Real.exp (KD * Tman) := Real.one_le_exp hKDT
  have hid : ‖ContinuousLinearMap.id ℝ R2‖ ≤ Real.exp (KD * Tman) :=
    ContinuousLinearMap.norm_id_le.trans hγΦ1'
  have hPhiB : ‖R.Phi t 0‖ ≤ γΦ ∧ ‖R.Phi 0 t‖ ≤ γΦ := by
    rcases le_total t u with htu | hut
    · obtain ⟨e1, e2⟩ := hPhiHold t ht (htu.trans hums)
      rw [e1, e2]; exact ⟨hid, hid⟩
    · obtain ⟨eu1, eu2⟩ := hPhiHold u huI hums
      have hd1 : |t - u| ≤ Tman := by rw [abs_of_nonneg (by linarith)]; linarith [ht.2]
      have hE : Real.exp (KD * |t - u|) ≤ γΦ :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd1 hKD0)
      have hE' : Real.exp (KD * |u - t|) ≤ γΦ := by rw [abs_sub_comm]; exact hE
      constructor
      · rw [hPco 0 h0B u huB t htB, eu1, ContinuousLinearMap.comp_id]
        exact (hPgr u huB t htB).trans hE
      · rw [hPco t htB u huB 0 h0B, eu2, ContinuousLinearMap.id_comp]
        exact (hPgr t htB u huB).trans hE'
  have hRhatB : ‖R.Rhat t 0‖ ≤ γR ∧ ‖R.Rhat 0 t‖ ≤ γR := by
    have hHB1 : HB ≤ γR := by
      have : (1 : ℝ) * HB ≤ Real.exp ((Ka + Kb + Kμ) * Tman) * HB :=
        mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity)) (by rw [hHB]; positivity)
      linarith [hHBγ]
    rcases le_total t u with htu | hut
    · obtain ⟨e1, e2⟩ := hRhold t ht (htu.trans hums)
      exact ⟨e1.trans hHB1, e2.trans hHB1⟩
    · obtain ⟨eu1, eu2⟩ := hRhold u huI hums
      have hd1 : |t - u| ≤ Tman := by rw [abs_of_nonneg (by linarith)]; linarith [ht.2]
      have hKs : 0 ≤ Ka + Kb + Kμ := by positivity
      have hE : Real.exp ((Ka + Kb + Kμ) * |t - u|) ≤ Real.exp ((Ka + Kb + Kμ) * Tman) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd1 hKs)
      have hE' : Real.exp ((Ka + Kb + Kμ) * |u - t|) ≤ Real.exp ((Ka + Kb + Kμ) * Tman) := by
        rw [abs_sub_comm]; exact hE
      have hHB0 : 0 ≤ HB := by rw [hHB]; positivity
      constructor
      · rw [hRco 0 h0B u huB t htB]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        exact (mul_le_mul ((hRgr u huB t htB).trans hE) eu1
            (norm_nonneg _) (Real.exp_pos _).le).trans hHBγ
      · rw [hRco t htB u huB 0 h0B]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖R.Rhat 0 u‖ * ‖R.Rhat u t‖ ≤ HB * Real.exp ((Ka + Kb + Kμ) * Tman) :=
              mul_le_mul eu2 ((hRgr t htB u huB).trans hE') (norm_nonneg _) hHB0
          _ = Real.exp ((Ka + Kb + Kμ) * Tman) * HB := mul_comm _ _
          _ ≤ γR := hHBγ
  refine ⟨?_, ⟨hPu, hPhiB.1, by rw [hPinv]; exact hPhiB.2⟩,
      ⟨hRu, hRhatB.1, by rw [hRinv]; exact hRhatB.2⟩, ?_⟩
  · rcases le_total t u with htu | hut
    · rw [hXfro t ht (htu.trans hums)]; exact hX00.trans (le_max_left _ _)
    · have h1 := sfR_kin_s_tr_5_aux_Xt R J Tman u hJ0 huB hJt (by rw [hBτ]; exact hlenu) t ⟨hut,
          by rw [hBτ]; exact ht.2⟩
      rw [hXfro u huI hums] at h1
      calc ‖R.Xt t‖ ≤ Real.exp (2 * (((T'.pl.P 1).M : ℝ) + 1) ^ 2 *
            (((T'.pl.P 1).M).factorial : ℝ) ^ 2 * J * Tman) * ‖R.Xt 0‖ := h1
        _ ≤ Real.exp (Kop * Tman) * 1 := by
            have e1 : (((T'.pl.P 1).M : ℕ) : ℝ) = (Mb : ℝ) := by exact_mod_cast hMb
            have e2 : ((((T'.pl.P 1).M).factorial : ℕ) : ℝ) = ((Mb.factorial : ℕ) : ℝ) := by
              rw [hMb]
            rw [e1, e2, ← hKop]; exact mul_le_mul_of_nonneg_left hX00 (Real.exp_pos _).le
        _ ≤ KX := by rw [mul_one]; exact le_max_right _ _
  · have hlv : Analysis.Poly.linVec (R.Xt t) = T'.pl.xiN 1 t :=
      (hR.xiN_eq t (by rw [htIn]; exact ht)).symm
    rw [hlv]; exact (hdrive t ht).2.2.1

/-- Bound on the background term `CdotBG` by `|ψ₀| X² ‖S - J‖ (λ + X²)/λ²`. -/
private theorem denEps_exists_s_cyl_0_aux_cdot_bound {g : RingGeom}
    (F : Evolution.Frame g) (ψ₀ lam X : ℝ)
    (hlam : 0 < lam) (hX : 0 ≤ X) (z : Evolution.E F)
    (hξ : ‖Evolution.childXi F z‖ ≤ X) (hη : ‖Evolution.parentXi F z‖ ≤ X) (S : R2 →L[ℝ] R2) :
    |Evolution.CdotBG F ψ₀ lam z Evolution.Jop S| ≤
        |ψ₀| * (X * X * ‖S - Evolution.Jop‖ * (lam + X * X) / lam ^ 2) := by
  unfold Evolution.CdotBG
  simp only
  set ξ := Evolution.childXi F z
  set η := Evolution.parentXi F z
  set Lv := max (Evolution.level F z) lam
  have hLv : lam ≤ Lv := le_max_right _ _
  have hLv0 : 0 < Lv := hlam.trans_le hLv
  have hrig := BoussinesqBlowup.Evolution.Tower.Cdot_rigid 1 ξ η (S - Evolution.Jop) 0
  have eS : ∀ v, S v = (1 : ℝ) • perp v + (S - Evolution.Jop) v := fun v ↦ by
    rw [one_smul, sub_apply, Evolution.Cof_deriv_along_aux_Jop_apply]; abel
  have eJ : ∀ v, Evolution.Jop v = (1 : ℝ) • perp v + (0 : R2 →L[ℝ] R2) v := fun v ↦ by
    rw [one_smul, Evolution.Cof_deriv_along_aux_Jop_apply, zero_apply, add_zero]
  have hNd : -inner ℝ ξ (S η) - inner ℝ (Evolution.Jop ξ) η =
      -inner ℝ ξ ((S - Evolution.Jop) η) := by
    rw [eS η, eJ ξ, hrig.1, zero_apply, inner_zero_left, sub_zero]
  have hLd : inner ℝ ξ (S (perp η)) - inner ℝ (Evolution.Jop (perp ξ)) η =
      inner ℝ ξ ((S - Evolution.Jop) (perp η)) := by
    rw [eS (perp η), eJ (perp ξ), hrig.2, zero_apply, inner_zero_left, sub_zero]
  rw [hNd, hLd]
  have hpη : ‖perp η‖ = ‖η‖ := frame2D_facts_aux_norm_perp η
  have h1 : |inner ℝ ξ ((S - Evolution.Jop) η)| ≤ X * X * ‖S - Evolution.Jop‖ := by
    calc _ ≤ ‖ξ‖ * ‖(S - Evolution.Jop) η‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖S - Evolution.Jop‖ * ‖η‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ X * (‖S - Evolution.Jop‖ * X) :=
        mul_le_mul hξ (mul_le_mul_of_nonneg_left hη (norm_nonneg _)) (by positivity) hX
      _ = X * X * ‖S - Evolution.Jop‖ := by ring
  have h2 : |inner ℝ ξ ((S - Evolution.Jop) (perp η))| ≤ X * X * ‖S - Evolution.Jop‖ := by
    calc _ ≤ ‖ξ‖ * ‖(S - Evolution.Jop) (perp η)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖S - Evolution.Jop‖ * ‖perp η‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ X * (‖S - Evolution.Jop‖ * X) := by
          rw [hpη]
          exact mul_le_mul hξ (mul_le_mul_of_nonneg_left hη (norm_nonneg _)) (by positivity) hX
      _ = X * X * ‖S - Evolution.Jop‖ := by ring
  have h3 : |inner ℝ ξ η| ≤ X * X := by
    calc _ ≤ ‖ξ‖ * ‖η‖ := abs_real_inner_le_norm _ _
      _ ≤ X * X := mul_le_mul hξ hη (norm_nonneg _) hX
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_div, abs_of_pos (pow_pos hLv0 2), div_le_div_iff₀ (pow_pos hLv0 2) (pow_pos hlam 2)]
  have hnum : |-inner ℝ ξ ((S - Evolution.Jop) η) * Lv -
      inner ℝ ξ η * inner ℝ ξ ((S - Evolution.Jop) (perp η))| ≤
      X * X * ‖S - Evolution.Jop‖ * Lv + X * X * (X * X * ‖S - Evolution.Jop‖) := by
    calc _ ≤ |-inner ℝ ξ ((S - Evolution.Jop) η) * Lv| +
          |inner ℝ ξ η * inner ℝ ξ ((S - Evolution.Jop) (perp η))| := abs_sub _ _
      _ ≤ X * X * ‖S - Evolution.Jop‖ * Lv + X * X * (X * X * ‖S - Evolution.Jop‖) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos hLv0]
          exact add_le_add (mul_le_mul_of_nonneg_right h1 hLv0.le)
              (mul_le_mul h3 h2 (abs_nonneg _) (by positivity))
  have hSJ : 0 ≤ X * X * ‖S - Evolution.Jop‖ := by positivity
  calc |-inner ℝ ξ ((S - Evolution.Jop) η) * Lv -
        inner ℝ ξ η * inner ℝ ξ ((S - Evolution.Jop) (perp η))| * lam ^ 2
      ≤ (X * X * ‖S - Evolution.Jop‖ * Lv + X * X * (X * X * ‖S - Evolution.Jop‖)) * lam ^ 2 :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
    _ ≤ X * X * ‖S - Evolution.Jop‖ * (lam + X * X) * Lv ^ 2 := by
        have e1 : X * X * ‖S - Evolution.Jop‖ * (lam + X * X) * Lv ^ 2 =
            X * X * ‖S - Evolution.Jop‖ * Lv * (lam * Lv) + X * X * (X * X * ‖S - Evolution.Jop‖) *
              Lv ^ 2 := by ring
        rw [e1, show (X * X * ‖S - Evolution.Jop‖ * Lv + X * X * (X * X * ‖S - Evolution.Jop‖)) *
            lam ^ 2 =
          X * X * ‖S - Evolution.Jop‖ * Lv * (lam * lam) + X * X * (X * X * ‖S - Evolution.Jop‖) *
            lam ^ 2 by ring]
        have hll : lam * lam ≤ lam * Lv := mul_le_mul_of_nonneg_left hLv hlam.le
        have hll2 : lam ^ 2 ≤ Lv ^ 2 := pow_le_pow_left₀ hlam.le hLv 2
        exact add_le_add (mul_le_mul_of_nonneg_left hll (mul_nonneg hSJ hLv0.le))
          (mul_le_mul_of_nonneg_left hll2 (by positivity))

/-- Denominator floor of the base step: there are `c₁, c₂ > 0` such that near histories whose node
stays within `ρ` of the centre, `|∂_C Ψ · Ċ₁| ≤ 1/4` for all phase data in the box. -/
theorem denEps_exists (g : RingGeom) (b : RingBaseParams g) (ψhi lev : ℝ) (hψhi : ψhi ≤ 1)
    (hlev : 0 < lev) (Bd : ℝ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ (R : ℝ), 0 ≤ R →
      ∀ (F : Evolution.Frame g), F.k = 0 → F.rbase = b →
      ∀ (γ c : ℝ) (r₀v : Fin (F.k + 1) → ℝ) (box : Evolution.Tower.PhaseBox), box.Valid →
      box.psiHi = ψhi →
      box.levFloor = lev →
        (∀ pd : Evolution.Tower.PhaseData, pd.InBox box → ∀ u : ℝ, ∀ C ∈ Icc box.Cfloor box.Chi,
          |Evolution.Tower.dPsiC pd u C| ≤ Bd) →
      ∀ (h : ℝ → Evolution.E F) (S : Set ℝ) (ρ r : ℝ), ρ ≤ c₁ / (1 + R) ^ 4 → r ≤ c₂ / (1 + R) ^ 4 →
        (∀ s ∈ S, ‖(h s).2.2.2.2.1 (Fin.last (F.k + 1)) - (h s).2.2.2.1‖ ≤ ρ ∧
          ‖(h s).2.2.2.1‖ ≤ 2 * ρ) →
        (∀ s ∈ S, Metric.closedBall (h s) r ⊆ Evolution.Region F R γ c r₀v) →
        ∀ s ∈ S, ∀ z ∈ Metric.closedBall (h s) r, ∀ pd : Evolution.Tower.PhaseData,
              pd.InBox box → ∀ u : ℝ,
          |Evolution.Tower.dPsiC pd u (Evolution.clampC F pd z) * Evolution.Cdot1 F pd.psi0
              pd.levFloor z| ≤ 1 / 4 := by
  classical
  have hr0 := g.r₀_pos
  obtain ⟨M, hM0, hM⟩ := denEpsK_exists_slit32_aux_vStGrad_lipU g b
  obtain ⟨Bd', hBd'⟩ : ∃ x : ℝ, x = max Bd 0 := ⟨_, rfl⟩
  have hBd'0 : 0 ≤ Bd' := by rw [hBd']; exact le_max_right _ _
  have hBdle : Bd ≤ Bd' := by rw [hBd']; exact le_max_left _ _
  obtain ⟨CA, hCA⟩ : ∃ x : ℝ, x = 4 * (lev + 4) / lev ^ 2 * M := ⟨_, rfl⟩
  have hCA0 : 0 ≤ CA := by rw [hCA]; positivity
  refine ⟨min (g.r₀ / 16) (1 / (16 * (Bd' * CA + 1))), lt_min (by positivity) (by positivity),
    min (g.r₀ / 32) (1 / (16 * (Bd' * CA + 1))), lt_min (by positivity) (by positivity), ?_⟩
  intro R hR F hk hb γ c r₀v box hbox eψ elev hBd h S ρ r hρ hr hread hmem s hs z hz pd hpd u
  obtain ⟨X, hX⟩ : ∃ x : ℝ, x = 2 * R + 1 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; linarith
  obtain ⟨A, hA⟩ : ∃ x : ℝ, x = X * X * (lev + X * X) / lev ^ 2 * M := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hR1 : 1 ≤ (1 + R) ^ 4 := one_le_pow₀ (by linarith)
  have hAR : A ≤ CA * (1 + R) ^ 4 := by
    rw [hA, hCA, hX]
    have h1 : (2 * R + 1) * (2 * R + 1) ≤ 4 * (1 + R) ^ 2 := by nlinarith
    have h2 : lev + (2 * R + 1) * (2 * R + 1) ≤ (lev + 4) * (1 + R) ^ 2 := by nlinarith
    have hl2 : 0 < lev ^ 2 := by positivity
    have h3 : (2 * R + 1) * (2 * R + 1) * (lev + (2 * R + 1) * (2 * R + 1)) ≤
        4 * (1 + R) ^ 2 * ((lev + 4) * (1 + R) ^ 2) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (2 * R + 1) * (2 * R + 1) * (lev + (2 * R + 1) * (2 * R + 1)) * M ≤
        4 * (lev + 4) * M * (1 + R) ^ 4 := by
      calc (2 * R + 1) * (2 * R + 1) * (lev + (2 * R + 1) * (2 * R + 1)) * M
          ≤ 4 * (1 + R) ^ 2 * ((lev + 4) * (1 + R) ^ 2) * M := mul_le_mul_of_nonneg_right h3 hM0
        _ = 4 * (lev + 4) * M * (1 + R) ^ 4 := by ring
    rw [show (2 * R + 1) * (2 * R + 1) * (lev + (2 * R + 1) * (2 * R + 1)) / lev ^ 2 * M =
      ((2 * R + 1) * (2 * R + 1) * (lev + (2 * R + 1) * (2 * R + 1)) * M) / lev ^ 2 by ring,
      show 4 * (lev + 4) / lev ^ 2 * M * (1 + R) ^ 4 =
        (4 * (lev + 4) * M * (1 + R) ^ 4) / lev ^ 2 by ring]
    exact div_le_div_of_nonneg_right h4 hl2.le
  have hfrac : 1 / (16 * (Bd' * CA + 1)) / (1 + R) ^ 4 ≤ 1 / (16 * (Bd' * A + 1)) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    have : Bd' * A + 1 ≤ (Bd' * CA + 1) * (1 + R) ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_left hAR hBd'0, mul_nonneg hBd'0 hCA0]
    nlinarith
  have hρ1 : ρ ≤ g.r₀ / 16 :=
    hρ.trans ((div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
    (div_le_self (by positivity) hR1))
  have hρ2 : ρ ≤ 1 / (16 * (Bd' * A + 1)) :=
    hρ.trans ((div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans hfrac)
  have hr1 : r ≤ g.r₀ / 32 :=
    hr.trans ((div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
    (div_le_self (by positivity) hR1))
  have hr2 : r ≤ 1 / (16 * (Bd' * A + 1)) :=
    hr.trans ((div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans hfrac)
  have hzR : z ∈ Evolution.Region F R γ c r₀v := hmem s hs hz
  obtain ⟨hδ₀, hxc₀⟩ := hread s hs
  have hzw : ‖z - h s‖ ≤ r := by rw [← dist_eq_norm]; exact mem_closedBall.1 hz
  obtain ⟨hxcL, hndL⟩ := denEpsK_exists_slit32_aux_coord_lip F z (h s) (Fin.last (F.k + 1))
  have hδ : ‖z.2.2.2.2.1 (Fin.last (F.k + 1)) - z.2.2.2.1‖ ≤ ρ + 2 * r := by
    have e1 : z.2.2.2.2.1 (Fin.last (F.k + 1)) - z.2.2.2.1 =
        ((h s).2.2.2.2.1 (Fin.last (F.k + 1)) - (h s).2.2.2.1) +
          ((z.2.2.2.2.1 (Fin.last (F.k + 1)) - (h s).2.2.2.2.1 (Fin.last (F.k + 1))) -
            (z.2.2.2.1 - (h s).2.2.2.1)) := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have h2 := norm_sub_le (z.2.2.2.2.1 (Fin.last (F.k + 1)) - (h s).2.2.2.2.1 (Fin.last (F.k + 1)))
        (z.2.2.2.1 - (h s).2.2.2.1)
    linarith
  have hxcn : ‖z.2.2.2.1‖ ≤ 2 * ρ + r := by
    have e1 : z.2.2.2.1 = (h s).2.2.2.1 + (z.2.2.2.1 - (h s).2.2.2.1) := by abel
    rw [e1]
    exact (norm_add_le _ _).trans (by linarith)
  have hrad : g.rad z.2.2.2.1 = g.r₀ + (z.2.2.2.1) 1 := by simp [RingGeom.rad, Ring3D.rr]
  have hxc1 : |(z.2.2.2.1) 1| ≤ 2 * ρ + r := by
    have := PiLp.norm_apply_le z.2.2.2.1 1
    rw [Real.norm_eq_abs] at this
    exact this.trans hxcn
  have hrc : g.rad z.2.2.2.1 ∈ Icc (g.r₀ / 2) (2 * g.r₀) := by
    rw [hrad]; constructor <;> linarith [abs_le.1 hxc1]
  have hrc0 : g.rad z.2.2.2.1 ≠ 0 := (show 0 < g.rad z.2.2.2.1 by linarith [hrc.1]).ne'
  have hS0 : Evolution.steerS0 F z = Evolution.Jop := by simp [Evolution.steerS0, hk]
  have hS1 : Evolution.steerS1 F z =
      Evolution.vStGrad F (g.rad z.2.2.2.1) (z.2.2.2.2.1 (Fin.last (F.k + 1)) - z.2.2.2.1) := rfl
  have hSJ : ‖Evolution.steerS1 F z - Evolution.Jop‖ ≤ M * (ρ + 2 * r) := by
    rw [hS1, ← denEpsK_exists_slit32_aux_vStGrad_zero F _ hrc0]
    exact (hM F hb _ hrc _ (hδ.trans (by linarith))).trans (mul_le_mul_of_nonneg_left hδ hM0)
  have hξX : ‖Evolution.childXi F z‖ ≤ X := by
    rw [hX]; exact ((Evolution.lawW_reg_aux_childXi F).1 _ hzR).trans (by linarith)
  have hηX : ‖Evolution.parentXi F z‖ ≤ X := by
    rw [hX]; exact (Evolution.lawW_reg_aux_parentXi F hR).1 _ hzR
  have hψ1 : |pd.psi0| ≤ 1 := by
    rw [abs_of_nonneg (hbox.psi.le.trans hpd.psi.1)]; exact hpd.psi.2.trans (eψ ▸ hψhi)
  have hlamEq : pd.levFloor = lev := by rw [← elev]; exact hpd.lev
  have hC1 : |Evolution.Cdot1 F pd.psi0 pd.levFloor z| ≤ A * (ρ + 2 * r) := by
    unfold Evolution.Cdot1
    rw [hS0, hlamEq]
    refine (denEps_exists_s_cyl_0_aux_cdot_bound F pd.psi0 lev X hlev hX0 _ hξX
        hηX (Evolution.steerS1 F z)).trans ?_
    have hXX : 0 ≤ X * X * (lev + X * X) / lev ^ 2 := by positivity
    calc |pd.psi0| * (X * X * ‖Evolution.steerS1 F z - Evolution.Jop‖ * (lev + X * X) / lev ^ 2)
        = |pd.psi0| * (X * X * (lev + X * X) / lev ^ 2 *
          ‖Evolution.steerS1 F z - Evolution.Jop‖) := by ring
      _ ≤ 1 * (X * X * (lev + X * X) / lev ^ 2 * (M * (ρ + 2 * r))) :=
          mul_le_mul hψ1 (mul_le_mul_of_nonneg_left hSJ hXX) (by positivity) zero_le_one
      _ = A * (ρ + 2 * r) := by rw [hA]; ring
  have hcl : Evolution.clampC F pd z ∈ Icc box.Cfloor box.Chi := by
    unfold Evolution.clampC
    rw [hpd.Cfloor, hpd.Chi]
    exact ⟨le_min (le_max_right _ _) hbox.CC, min_le_right _ _⟩
  have hd : |Evolution.Tower.dPsiC pd u (Evolution.clampC F pd z)| ≤ Bd' :=
    (hBd pd hpd u _ hcl).trans hBdle
  rw [abs_mul]
  have hprod : |Evolution.Tower.dPsiC pd u (Evolution.clampC F pd z)| * |Evolution.Cdot1 F pd.psi0
      pd.levFloor z| ≤
      Bd' * (A * (ρ + 2 * r)) :=
    mul_le_mul hd hC1 (abs_nonneg _) hBd'0
  have key : ∀ q : ℝ, 0 ≤ q → q * (1 / (16 * (q + 1))) ≤ 1 / 16 := fun q hq ↦ by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h16a : Bd' * A * ρ ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_left hρ2 (mul_nonneg hBd'0 hA0)).trans (key _ (mul_nonneg hBd'0 hA0))
  have h16b : Bd' * A * r ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_left hr2 (mul_nonneg hBd'0 hA0)).trans (key _ (mul_nonneg hBd'0 hA0))
  calc _ ≤ Bd' * (A * (ρ + 2 * r)) := hprod
    _ = Bd' * A * ρ + 2 * (Bd' * A * r) := by ring
    _ ≤ 1 / 16 + 2 * (1 / 16) := add_le_add h16a (by linarith)
    _ ≤ 1 / 4 := by norm_num

/-- From bounds on `R̂` and its inverse and `|∫μ| ≤ K`, the conjugated propagator and its inverse
are at most `e^K γ e^K`. -/
theorem base_stepFacts_ring_s_pot_4_aux_Rtil {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (t s γ K : ℝ) (hu : IsUnit (R.Rhat t s))
    (hn : ‖R.Rhat t s‖ ≤ γ) (hn' : ‖Ring.inverse (R.Rhat t s)‖ ≤ γ) (hIt : |B.imu t| ≤ K)
    (hIs : |B.imu s| ≤ K) :
    IsUnit (R.Rtil t s) ∧ ‖R.Rtil t s‖ ≤ Real.exp K * γ * Real.exp K ∧ ‖Ring.inverse (R.Rtil t s)‖ ≤
      Real.exp K * γ * Real.exp K := by
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans hn
  set Ri := Ring.inverse (R.Rhat t s)
  have hmul1 : R.Rhat t s * Ri = 1 := Ring.mul_inverse_cancel _ hu
  have hmul2 : Ri * R.Rhat t s = 1 := Ring.inverse_mul_cancel _ hu
  set Dm : ℝ → (R2 →L[ℝ] R2) := fun c ↦
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (c • e 1)
  have hDmul : ∀ a c, (Dm a).comp (Dm c) = Dm (a * c) :=
    fun a c ↦ base_stepFacts_aux_kin_ring_s_pot_4_aux_diag_mul a c
  have hD1 : Dm 1 = ContinuousLinearMap.id ℝ R2 := base_stepFacts_aux_kin_ring_s_pot_4_aux_diag_one
  have hRt : R.Rtil t s = (Dm (Real.exp (-B.imu t))).comp
      ((R.Rhat t s).comp (Dm (Real.exp (B.imu s)))) := rfl
  set W : R2 →L[ℝ] R2 := (Dm (Real.exp (-B.imu s))).comp (Ri.comp (Dm (Real.exp (B.imu t)))) with hW
  have key : ∀ (A B' : R2 →L[ℝ] R2) (x y : ℝ), A * B' = 1 →
      ((Dm (Real.exp (-x))).comp (A.comp (Dm (Real.exp y)))) *
        ((Dm (Real.exp (-y))).comp (B'.comp (Dm (Real.exp x)))) = 1 := by
    intro A B' x y h
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc _ _ (B'.comp _), ← ContinuousLinearMap.comp_assoc _ B' _,
        hDmul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, hD1, ContinuousLinearMap.id_comp,
        ← ContinuousLinearMap.comp_assoc A _ _,
      ← ContinuousLinearMap.mul_def A, h, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
        hDmul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, hD1]
  have h12 : R.Rtil t s * W = 1 := by rw [hRt, hW]; exact key _ _ _ _ hmul1
  have h21 : W * R.Rtil t s = 1 := by
    rw [hRt, hW]
    have := key Ri (R.Rhat t s) (B.imu s) (B.imu t) hmul2
    exact this
  have hunit : IsUnit (R.Rtil t s) := isUnit_iff_exists.2 ⟨W, h12, h21⟩
  have hinv' : Ring.inverse (R.Rtil t s) = W := by
    rw [← mul_one (Ring.inverse (R.Rtil t s)), ← h12, ← mul_assoc,
        Ring.inverse_mul_cancel _ hunit, one_mul]
  have hexp : ∀ x : ℝ, |x| ≤ K → max 1 |Real.exp x| ≤ Real.exp K := fun x hx ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact max_le (Real.one_le_exp ((abs_nonneg _).trans hx))
        (Real.exp_le_exp.2 ((le_abs_self _).trans hx))
  have hbound : ∀ (A : R2 →L[ℝ] R2) (x y : ℝ), ‖A‖ ≤ γ → |x| ≤ K → |y| ≤ K →
      ‖(Dm (Real.exp (-x))).comp (A.comp (Dm (Real.exp y)))‖ ≤ Real.exp K * γ * Real.exp K := by
    intro A x y hA hx hy
    have hd1 := (sfR_kin_s_for_2_aux_diag_norm (Real.exp (-x))).trans
        (hexp (-x) (by rw [abs_neg]; exact hx))
    have hd2 := (sfR_kin_s_for_2_aux_diag_norm (Real.exp y)).trans (hexp y hy)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul hd1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hA hd2 (norm_nonneg _) hγ0))
      (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
    ring
  refine ⟨hunit, by rw [hRt]; exact hbound _ _ _ hn hIt hIs,
      by rw [hinv', hW]; exact hbound _ _ _ hn' hIs hIt⟩

/-- The frame of the base stage is admissible when the support `γ ℓ` fits in `R₀/2`. -/
theorem base_stepFacts_ring_s_pot_4_aux_frameOK {g : RingGeom} {Pr : Profiles}
    {b : RingBaseParams g} (T₀ : TowerData g b.kapC Pr)
    (pn : LayerParams) (Te R γ c : ℝ) (r₀ : Fin (0 + 1) → ℝ) (ht0 : T₀.pl.t 0 = 0) (hTe : 0 ≤ Te)
    (hκ : 0 < b.kapC)
    (hR : 0 ≤ R) (hγ : 1 ≤ γ) (hc : 0 < c) (hr₀ : ∀ i, 0 < r₀ i)
    (hγL1 : ∀ i, 1 ≤ Evolution.γL (Evolution.frameOf T₀ b 0 pn Te) r₀ i)
    (hγLγ : ∀ i, Evolution.γL (Evolution.frameOf T₀ b 0 pn Te) r₀ i ≤ γ)
    (hN0 : 0 < T₀.pl.base.N0) (hsupp : γ * pn.ell ≤ g.R₀ / 2) (hr₀R : ∀ i, r₀ i ≤ g.R₀) :
    Evolution.FrameOK (Evolution.frameOf T₀ b 0 pn Te) b.kapC Te R γ c r₀ := by
  have htIn : ∀ m, (Evolution.frameOf T₀ b 0 pn Te).tIn m = 0 := by
    intro m
    change T₀.pl.tIn (min m (0 + 1)) = 0
    unfold Tower.TowerData.tIn
    have : min m (0 + 1) - 1 = 0 := by omega
    rw [this, ht0]
  exact
    { tIn_mem := fun m _ ↦ by rw [htIn]; exact ⟨le_rfl, hTe⟩
      tIn_mono := fun j n _ ↦ by rw [htIn, htIn]
      κ_pos := hκ
      R_nonneg := hR
      γ_one := hγ
      c_pos := hc
      radii := hr₀
      γL_one := hγL1
      γL_le := hγLγ
      N0_pos := hN0
      layer_supp := fun i ↦ by
        have hP : (Evolution.frameOf T₀ b 0 pn Te).P (i.val + 1) = pn := by rfl
        have hℓ0 : 0 ≤ pn.ell := by
          unfold LayerParams.ell
          exact (Real.rpow_pos_of_pos (by unfold LayerParams.N; exact Real.exp_pos _) _).le
        (change Evolution.γL (Evolution.frameOf T₀ b 0 pn Te) r₀ i *
            ((Evolution.frameOf T₀ b 0 pn Te).P (i.val + 1)).ell ≤
            g.R₀ / 2
         rw [hP]; exact (mul_le_mul_of_nonneg_right (hγLγ i) hℓ0).trans hsupp)
      r₀_le := hr₀R
      base_supp := b.ell0_le }

/-- Arithmetic for the support radius: `2γ' ≤ √(8εγ'²/(2ℓ))` and `√(8εγ'²/(2ℓ)) ℓ ≤ 2γ' ε` for
`ℓ ≤ ε`. -/
theorem base_stepFacts_ring_s_pot_4_aux_gamma (γ' ε ℓ : ℝ) (hγ' : 0 < γ')
    (hℓ : 0 < ℓ)
    (hle : ℓ ≤ ε) :
    2 * γ' ≤ Real.sqrt (8 * ε * γ' ^ 2 / (2 * ℓ)) ∧ Real.sqrt (8 * ε * γ' ^ 2 / (2 * ℓ)) * ℓ ≤
      2 * γ' * ε := by
  have hε : 0 < ε := by linarith
  have hq : 8 * ε * γ' ^ 2 / (2 * ℓ) = 4 * γ' ^ 2 * (ε / ℓ) := by ring
  have hεℓ : 1 ≤ ε / ℓ := by rw [le_div_iff₀ hℓ, one_mul]; exact hle
  constructor
  · rw [hq]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg γ']
  · have hsq : (Real.sqrt (8 * ε * γ' ^ 2 / (2 * ℓ)) * ℓ) ^ 2 ≤ (2 * γ' * ε) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hq]
      have e1 : 4 * γ' ^ 2 * (ε / ℓ) * ℓ ^ 2 = 4 * γ' ^ 2 * ε * ℓ := by field_simp
      rw [e1]
      calc 4 * γ' ^ 2 * ε * ℓ ≤ 4 * γ' ^ 2 * ε * ε := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (2 * γ' * ε) ^ 2 := by ring
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h

/-- For the base frame (`k = 0`) the rate weight is 1. -/
theorem base_stepFacts_ring_s_pot_4_aux_sigW {g : RingGeom}
    (F : Evolution.Frame g) (hk : F.k = 0)
    (z : Evolution.E F) : Evolution.sigW F z = 1 := by
  have hn : Evolution.parentXi F z = frameE2 z.1 := by
    unfold Evolution.parentXi; rw [dite_eq_left hk]
  have hn1 : ‖Evolution.parentXi F z‖ = 1 := by
    rw [hn]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  unfold Evolution.sigW Evolution.steerS0
  rw [dite_eq_left hk, Evolution.Cof_deriv_along_aux_Jop_apply,
      perp_perp,
      inner_neg_right,
    real_inner_self_eq_norm_sq, hn1]
  norm_num

/-- Arithmetic of the denominator floor of the base step. -/
theorem base_stepFacts_ring_s_pot_4_aux_floor
    (Kμ σb Tman L KX CR γR A0 A₀ Bψ c₁ ρv Tm γRt R D₀ cden : ℝ)
    (hKμ1 : Kμ ≤ 1) (hσb : 100 ≤ σb) (hT : 0 ≤ Tman) (hL : 0 ≤ L) (hKX : 1 ≤ KX) (hCR : 0 < CR)
    (hγR : 1 ≤ γR) (hγRle : γR ≤ CR * Real.exp ((101 / 100) * L)) (hA0 : A0 = A₀)
    (hA01 : 1 ≤ A0) (hBψ : 0 ≤ Bψ)
    (hc₁ : 0 < c₁) (hρv : 0 < ρv) (hTm : Tm = L / σb + Tman)
    (hγRt : γRt = Real.exp (Kμ * Tm) * γR * Real.exp (Kμ * Tm))
    (hR : R = 2 * max (max KX γRt) (max A0 (max Bψ 1)))
    (hD₀ : D₀ = 1 + 2 * (KX + CR + (|A₀| + 1) + Bψ + 1))
    (hcden : cden = min (c₁ / (D₀ ^ 4 * Real.exp (8 * Tman))) ρv) :
    cden * Real.exp (-8 * L) ≤ min (c₁ / (1 + R) ^ 4) ρv := by
  have hTm0 : 0 ≤ Tm := by rw [hTm]; positivity
  set X : ℝ := Real.exp (2 * Tman + (103 / 100) * L) with hX
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hKT : Kμ * Tm ≤ L / 100 + Tman := by
    have h1 : Kμ * Tm ≤ 1 * Tm := mul_le_mul_of_nonneg_right hKμ1 hTm0
    have h2 : L / σb ≤ L / 100 := div_le_div_of_nonneg_left hL (by norm_num) hσb
    rw [hTm] at h1 ⊢; linarith
  have hE : Real.exp (Kμ * Tm) ≤ Real.exp (L / 100 + Tman) := Real.exp_le_exp.2 hKT
  have hγR0 : 0 ≤ γR := zero_le_one.trans hγR
  have hγRtX : γRt ≤ CR * X := by
    rw [hγRt]
    calc Real.exp (Kμ * Tm) * γR * Real.exp (Kμ * Tm)
        ≤ Real.exp (L / 100 + Tman) * (CR * Real.exp ((101 / 100) * L)) *
          Real.exp (L / 100 + Tman) :=
          mul_le_mul (mul_le_mul hE hγRle hγR0 (Real.exp_pos _).le) hE (Real.exp_pos _).le
            (by positivity)
      _ = CR * (Real.exp (L / 100 + Tman) * Real.exp (L / 100 + Tman) *
          Real.exp ((101 / 100) * L)) := by ring
      _ = CR * X := by
          rw [← Real.exp_add, ← Real.exp_add, hX]; congr 1; congr 1; ring
  have hKX0 : 0 ≤ KX := zero_le_one.trans hKX
  have hγRt0 : 0 ≤ γRt := by rw [hγRt]; positivity
  have hmax : max (max KX γRt) (max A0 (max Bψ 1)) ≤ KX + γRt + A0 + Bψ + 1 :=
    max_le (max_le (by linarith) (by linarith))
      (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have hA0' : A0 ≤ |A₀| + 1 := by rw [hA0]; linarith [le_abs_self A₀]
  have hD₀0 : 0 < D₀ := by rw [hD₀]; positivity
  have h1R : 1 + R ≤ D₀ * X := by
    have hsum : KX + γRt + A0 + Bψ + 1 ≤ (KX + CR + (|A₀| + 1) + Bψ + 1) * X := by
      have e : (KX + CR + (|A₀| + 1) + Bψ + 1) * X = KX * X + CR * X + (|A₀| + 1) * X + Bψ * X +
          1 * X := by ring
      rw [e]
      have t1 : KX ≤ KX * X := le_mul_of_one_le_right hKX0 hX1
      have t3 : A0 ≤ (|A₀| + 1) * X := hA0'.trans (le_mul_of_one_le_right (by positivity) hX1)
      have t4 : Bψ ≤ Bψ * X := le_mul_of_one_le_right hBψ hX1
      linarith [hγRtX]
    rw [hR, hD₀]
    have : 2 * max (max KX γRt) (max A0 (max Bψ 1)) ≤
        2 * ((KX + CR + (|A₀| + 1) + Bψ + 1) * X) := by linarith
    calc 1 + 2 * max (max KX γRt) (max A0 (max Bψ 1)) ≤
          1 * X + 2 * ((KX + CR + (|A₀| + 1) + Bψ + 1) * X) := by linarith
      _ = (1 + 2 * (KX + CR + (|A₀| + 1) + Bψ + 1)) * X := by ring
  have hR0 : 0 ≤ R := by cas
  have h1R0 : 0 ≤ 1 + R := by linarith
  have hX4 : X ^ 4 ≤ Real.exp (8 * Tman) * Real.exp (8 * L) := by
    rw [hX, ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by push_cast; nlinarith [hL, hT])
  have hpow : (1 + R) ^ 4 ≤ D₀ ^ 4 * Real.exp (8 * Tman) * Real.exp (8 * L) := by
    calc (1 + R) ^ 4 ≤ (D₀ * X) ^ 4 := pow_le_pow_left₀ h1R0 h1R 4
      _ = D₀ ^ 4 * X ^ 4 := mul_pow _ _ _
      _ ≤ D₀ ^ 4 * (Real.exp (8 * Tman) * Real.exp (8 * L)) :=
        mul_le_mul_of_nonneg_left hX4 (by positivity)
      _ = D₀ ^ 4 * Real.exp (8 * Tman) * Real.exp (8 * L) := by ring
  have hpos4 : 0 < (1 + R) ^ 4 := by positivity
  have hE8 : Real.exp (-8 * L) * Real.exp (8 * L) = 1 := by rw [← Real.exp_add]; norm_num
  have hcden0 : 0 ≤ cden := by rw [hcden]; exact le_min (by positivity) hρv.le
  have hb1 : cden * Real.exp (-8 * L) ≤ c₁ / (1 + R) ^ 4 := by
    have hc : cden ≤ c₁ / (D₀ ^ 4 * Real.exp (8 * Tman)) := by rw [hcden]; exact min_le_left _ _
    rw [le_div_iff₀ hpos4]
    calc cden * Real.exp (-8 * L) * (1 + R) ^ 4
        ≤ (c₁ / (D₀ ^ 4 * Real.exp (8 * Tman))) * Real.exp (-8 * L) *
          (D₀ ^ 4 * Real.exp (8 * Tman) * Real.exp (8 * L)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le) hpow (by positivity)
            (by positivity)
      _ = c₁ * (Real.exp (-8 * L) * Real.exp (8 * L)) := by field_simp
      _ = c₁ := by rw [hE8, mul_one]
  have hb2 : cden * Real.exp (-8 * L) ≤ ρv := by
    have hc : cden ≤ ρv := by rw [hcden]; exact min_le_right _ _
    have hE1 : Real.exp (-8 * L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc cden * Real.exp (-8 * L) ≤ cden * 1 := mul_le_mul_of_nonneg_left hE1 hcden0
      _ ≤ ρv := by rw [mul_one]; exact hc
  exact le_min hb1 hb2

/-- Bound on the crossing slope `σ_v` of the over-tilt factor on the base stage. -/
theorem base_stepFacts_ring_s_pot_3_aux_S1b_slope {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (t₁ tx : ℝ) (htx : T'.pl.tIn 1 < tx)
    (htx' : tx ≤ t₁) (Rw : Layer.NodeRecipeKin κc (T'.pl.P 1).M (T'.nbg 1 t₁))
    (hRw : T'.IsKinOnRing 1 t₁ Rw) (hM1 : 1 ≤ (T'.pl.P 1).M)
    {KD KD' BC ℓ : ℝ} (hKD'1 : 1 ≤ KD') (hKD'ge : KD ≤ KD') (hℓ0 : 0 < ℓ)
    (hbg : ∀ t ∈ Icc (T'.pl.tIn 1) t₁, ‖((T'.nbg 1 t₁).toBackground).D t‖ ≤ KD ∧
      ((T'.nbg 1 t₁).toBackground).U t 0 = 0 ∧
      DifferentiableAt ℝ (((T'.nbg 1 t₁).toBackground).U t) 0)
    (hψd : DifferentiableAt ℝ T'.pl.ψ tx) (hψ1 : |deriv T'.pl.ψ tx| ≤ 1)
    (hlevt : ℓ ≤ inner ℝ (perp (T'.pl.xiN 1 tx)) (T'.pl.xiN 0 tx)) (hBCtx : ‖T'.pl.xiN 1 tx‖ ≤ BC)
    (hψ : 0 < T'.pl.psi0 1) (hψ' : T'.pl.psi0 1 ≤ 1 / 100) (hϖ : 0 < T'.pl.varpiS 0)
    (hCval : |T'.pl.childC 0 tx| ≤ 7)
    {sv σv : ℝ} (htxdef : tx = T'.pl.ofSlow 0 sv)
    (hβd : HasDerivWithinAt (fun s ↦
      overTilt (T'.pl.psi0 1) (flatControl s) (T'.pl.childC 0 (T'.pl.ofSlow 0 s))) σv (Iic sv) sv) :
    |σv| ≤ 1 * (KD' + KD') * (BC * 1 / ℓ) * (1 + BC * 1 / ℓ) / T'.pl.varpiS 0 * (4 / 3) +
        7 * (Real.exp (-4) / flatZ) * 2 := by
  have htI : tx ∈ Icc (T'.pl.tIn 1) t₁ := ⟨htx.le, htx'⟩
  have hxiN0 : ∀ s, ‖T'.pl.xiN 0 s‖ = 1 := fun s ↦ by
    unfold Tower.TowerData.xiN
    rw [ite_eq_left rfl]
    exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  obtain ⟨hDb, _, hUd⟩ := hbg tx htI
  have hU0all : ∀ s ∈ Icc ((T'.nbg 1 t₁).toBackground).tIn ((T'.nbg 1 t₁).toBackground).τ,
      ((T'.nbg 1 t₁).toBackground).U s 0 = 0 := fun s hs ↦ (hbg s hs).2.1
  have hLv := Analysis.LA6_linVec (T'.pl.P 1).M (T'.pl.P 1).M hM1 hM1 ((T'.nbg 1 t₁).toBackground).U
      (Icc ((T'.nbg 1 t₁).toBackground).tIn ((T'.nbg 1 t₁).toBackground).τ)
    hU0all Rw.Xt Rw.phase.solves tx htI
  rw [linField_jacobianAtZero_eq_neg_adjoint ((T'.nbg 1 t₁).toBackground) tx hUd] at hLv
  have hxi : ∀ u ∈ Icc (T'.pl.tIn 1) t₁, T'.pl.xiN 1 u = Analysis.Poly.linVec (Rw.Xt u) := by
    intro u hu
    have hX : T'.pl.X 1 u = Analysis.Poly.eval (Rw.Xt u) := by
      funext x; exact (hRw.X_eq u hu x).symm
    conv_rhs => rw [← Analysis.D3_1_jet_eval (T'.pl.P 1).M (Rw.Xt u)]
    rw [Evolution.Tower.historyOf_reads_aux_linVec_jet hM1]
    simp [Tower.TowerData.xiN, hX]
  have hnhds : Icc (T'.pl.tIn 1) t₁ ∈ nhdsWithin tx (Iic tx) :=
    Filter.mem_of_superset (Icc_mem_nhdsLE htx) (Icc_subset_Icc_right htx')
  have hξ : HasDerivWithinAt (T'.pl.xiN 1)
      (-(ContinuousLinearMap.adjoint (((T'.nbg 1 t₁).toBackground).D tx) (T'.pl.xiN 1 tx)))
      (Iic tx) tx := by
    have h : HasDerivWithinAt (T'.pl.xiN 1)
        (-(ContinuousLinearMap.adjoint (((T'.nbg 1 t₁).toBackground).D tx) (T'.pl.xiN 1 tx)))
        (Icc ((T'.nbg 1 t₁).toBackground).tIn ((T'.nbg 1 t₁).toBackground).τ) tx :=
      (hLv.congr (fun u hu ↦ hxi u hu) (hxi tx htI)).congr_deriv (by rw [hxi tx htI])
    exact h.mono_of_mem_nhdsWithin hnhds
  have hξ' : ‖-(ContinuousLinearMap.adjoint (((T'.nbg 1 t₁).toBackground).D tx) (T'.pl.xiN 1 tx))‖ ≤
      KD' * ‖T'.pl.xiN 1 tx‖ := by
    rw [norm_neg]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (hDb.trans hKD'ge) (norm_nonneg _)
  have hη : HasDerivWithinAt (T'.pl.xiN 0) (deriv T'.pl.ψ tx • perp (frameE2 (T'.pl.ψ tx)))
      (Iic tx) tx := by
    have h1 : HasDerivAt (fun u ↦ frameE2 (T'.pl.ψ u))
        (deriv T'.pl.ψ tx • perp (frameE2 (T'.pl.ψ tx))) tx :=
      (Evolution.Tower.Cof_deriv_along_aux_frameE2 (T'.pl.ψ tx)).scomp tx hψd.hasDerivAt
    have hfun : T'.pl.xiN 0 = fun u ↦ frameE2 (T'.pl.ψ u) := by rfl
    rw [hfun]; exact h1.hasDerivWithinAt
  have hη' : ‖deriv T'.pl.ψ tx • perp (frameE2 (T'.pl.ψ tx))‖ ≤ KD' * ‖T'.pl.xiN 0 tx‖ := by
    rw [norm_smul, Tower.stepFacts_suppliers_aux_perp_facts.2,
        BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2, hxiN0,
      Real.norm_eq_abs]
    linarith only [hψ1, hKD'1]
  obtain ⟨C', hC, hb⟩ := Tower.childC_deriv_bound (s := Iic tx) (T'.pl.psi0 1) ℓ KD' KD' hξ hη hlevt
      hℓ0 hξ' hη' hψ.le
  have hCfun : T'.pl.childC 0 = fun u ↦ T'.pl.psi0 1 * inner ℝ (T'.pl.xiN 1 u) (T'.pl.xiN 0 u) /
      inner ℝ (perp (T'.pl.xiN 1 u)) (T'.pl.xiN 0 u) := by
    funext u; unfold Tower.TowerData.childC; rw [hxiN0, inv_one, one_smul]
  have hC1 : HasDerivWithinAt (T'.pl.childC 0) C' (Iic tx) tx := by rw [hCfun]; exact hC
  have hq : ‖T'.pl.xiN 1 tx‖ * ‖T'.pl.xiN 0 tx‖ / ℓ ≤ BC * 1 / ℓ := by
    rw [hxiN0]; exact div_le_div_of_nonneg_right (by nlinarith only [hBCtx]) hℓ0.le
  have hq0 : 0 ≤ ‖T'.pl.xiN 1 tx‖ * ‖T'.pl.xiN 0 tx‖ / ℓ :=
    div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hℓ0.le
  have hKC0 : 0 ≤ 1 * (KD' + KD') * (BC * 1 / ℓ) * (1 + BC * 1 / ℓ) := by
    have : 0 ≤ BC * 1 / ℓ := hq0.trans hq
    positivity
  have hC'' : |C'| ≤ 1 * (KD' + KD') * (BC * 1 / ℓ) * (1 + BC * 1 / ℓ) := by
    refine hb.trans ?_
    have h3 : T'.pl.psi0 1 * (KD' + KD') ≤ 1 * (KD' + KD') := by
      have : T'.pl.psi0 1 ≤ 1 := hψ'.trans (by norm_num)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact mul_le_mul (mul_le_mul h3 hq hq0 (by positivity)) (by linarith) (by linarith)
      (mul_nonneg (by positivity) (hq0.trans hq))
  have hC1' : HasDerivWithinAt (T'.pl.childC 0) C' (Iic (T'.pl.manStart 1 + sv / T'.pl.varpiS 0))
      (T'.pl.manStart 1 + sv / T'.pl.varpiS 0) := by
    have e : tx = T'.pl.manStart 1 + sv / T'.pl.varpiS 0 := htxdef
    rw [← e]; exact hC1
  have hCval' : |T'.pl.childC 0 (T'.pl.manStart 1 + sv / T'.pl.varpiS 0)| ≤ 7 := by
    have e : tx = T'.pl.manStart 1 + sv / T'.pl.varpiS 0 := htxdef
    rw [← e]; exact hCval
  exact stepFacts_suppliers_aux_slope_core (C := T'.pl.childC 0) (t₀ := T'.pl.manStart 1)
      (ϖ := T'.pl.varpiS 0)
    hϖ hψ hψ' hKC0 (by norm_num : (0 : ℝ) ≤ 7) hC1' hC'' hCval' hβd

/-- Easy step facts on the base stage: insertion times before `t₁`, a continuous rate history at
most 1, and continuous steering angle, centre and nodes. -/
theorem base_stepFacts_ring_s_tr_1_aux_S3easy {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (pde : PDEIface g κc Pr)
    (K : (R2 → ℝ) → R2 → R2) (Cg : ℝ → ℝ) (b : RingBaseParams g) (T₀ T' : TowerData g κc Pr)
    (c : Tower.ControlMember Tower.flatScheme) (βn Λn an t₁ Te : ℝ) (pn : LayerParams)
    (hB₀ : T₀.BaseOKRing Cg b) (hrun : T₀.IsPartialRun pde K T' 0 c βn Λn an t₁)
    (hdrive : Tower.BaseDrive T₀.pl T'.pl t₁) (hreg : T'.RunRegular 0 t₁) :
    (∀ n, n ≤ 1 → (Evolution.frameOf T₀ b 0 pn Te).tIn n ≤ t₁) ∧
    ContinuousOn (Evolution.rateHist T') (Icc 0 t₁) ∧
    (∀ s ∈ Icc 0 t₁, |Evolution.rateHist T' s| ≤ 1) ∧
    ContinuousOn T'.pl.ψ (Icc 0 t₁) ∧ ContinuousOn T'.xc (Icc 0 t₁) ∧
    (∀ j, j ≤ 1 → ContinuousOn (fun s ↦ T'.node j (max s (T₀.pl.tIn j))) (Icc 0 t₁)) := by
  have ht0 : T₀.pl.t 0 = 0 := hB₀.t_zero
  have ht01 : T₀.pl.t 0 ≤ t₁ := hrun.2.2.2.1
  have ht1 : 0 ≤ t₁ := by rw [ht0] at ht01; exact ht01
  have hψC : ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htIn0 : ∀ j, j ≤ 1 → T₀.pl.tIn j = 0 := by
    intro j hj
    unfold Tower.TowerData.tIn
    have : j - 1 = 0 := by omega
    rw [this, ht0]
  obtain ⟨hd, -⟩ := hdrive
  refine ⟨?_, ?_, fun s hs ↦ (hd s hs).2.2.1.2, hψC.continuousOn, hreg.site.continuousOn, ?_⟩
  · intro n hn
    change T₀.pl.tIn (min n (0 + 1)) ≤ t₁
    rw [htIn0 _ (by omega)]; exact ht1
  · rcases eq_or_lt_of_le ht1 with h0 | hpos
    · rw [← h0, Set.Icc_self]; exact continuousOn_singleton _ _
    · have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) t₁) := uniqueDiffOn_Icc hpos
      have h1 : ContDiffOn ℝ (0 + 1) T'.pl.ψ (Icc 0 t₁) := by
        rw [zero_add]; exact hψC.of_le (by simp)
      have hdw : ContinuousOn (derivWithin T'.pl.ψ (Icc 0 t₁)) (Icc 0 t₁) :=
        ((contDiffOn_succ_iff_derivWithin hU).1 h1).2.2.continuousOn
      refine hdw.congr fun s hs ↦ ?_
      change deriv T'.pl.ψ s = derivWithin T'.pl.ψ (Icc 0 t₁) s
      exact ((hd s hs).2.2.1.1.derivWithin (hU s hs)).symm
  · intro j hj
    have hC := (hreg.nodes j (by omega)).continuousOn
    have htIn' : T'.pl.tIn j = 0 := by
      unfold Tower.TowerData.tIn
      have : j - 1 = 0 := by omega
      rw [this, (hrun.1.pl.times 0 le_rfl).1, ht0]
    rw [htIn'] at hC
    rw [htIn0 j hj]
    refine hC.comp (continuous_id.max continuous_const).continuousOn fun s hs ↦ ?_
    exact ⟨le_max_right _ _, max_le hs.2 ht1⟩

/-- Derivatives up to order 2 of the base stream function `A cos(N₀(⟪ξ, y⟫ + c)) f(y/ℓ₀)` are at
most `2^n · 2|A| max(1, N₀)² C_F`. -/
private theorem base_stepFacts_ring_s_asm_1_aux_Psi_jets (g : RingGeom) (b : Tower.RingBaseParams g)
    (Pr : Profiles) (N0 A : ℝ) (hN0 : 0 < N0) (ξd : R2) (he : ‖ξd‖ ≤ 1) (c' : ℝ)
    (CF : ℝ) (hCF : ∀ u : List (Fin 2), u.length ≤ 2 →
      ∀ y, |iteratedPartialDeriv u (fun y : R2 ↦ Pr.f (b.ell0⁻¹ • y)) y| ≤ CF) :
    ∀ w : List (Fin 2), w.length ≤ 2 → ∀ y : R2,
      |iteratedPartialDeriv w (fun y : R2 ↦
          A * Real.cos (N0 * (inner ℝ ξd y + c')) * Pr.f (b.ell0⁻¹ • y)) y| ≤
        2 ^ w.length * (2 * |A| * (max 1 N0) ^ 2 * CF) := by
  intro w hw y
  set ξ : R2 := N0 • ξd with hξ
  have hξn : ‖ξ‖ ≤ N0 := by
    rw [hξ, norm_smul, Real.norm_of_nonneg hN0.le]; exact mul_le_of_le_one_right hN0.le he
  have htrig : (fun y : R2 ↦ A * Real.cos (N0 * (inner ℝ ξd y + c'))) =
      fun x ↦ (-(A * Real.sin (N0 * c'))) * Real.sin (inner ℝ ξ x) + (A * Real.cos (N0 * c')) *
        Real.cos (inner ℝ ξ x) := by
    funext x
    have : N0 * (inner ℝ ξd x + c') = inner ℝ ξ x + N0 * c' := by
      rw [hξ, real_inner_smul_left]; ring
    rw [this, Real.cos_add]; ring
  have hT : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 ↦ A * Real.cos (N0 * (inner ℝ ξd y + c'))) := by
    rw [htrig]
    have hI : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ inner ℝ ξ x) := (innerSL ℝ ξ).contDiff
    exact (contDiff_const.mul (Real.contDiff_sin.comp hI)).add
        (contDiff_const.mul (Real.contDiff_cos.comp hI))
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 ↦ Pr.f (b.ell0⁻¹ • y)) :=
    Pr.hf.smooth.smooth.comp (contDiff_id.const_smul _)
  have hb := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod (Set.univ) w _ _
      (2 * |A| * (max 1 N0) ^ 2 * CF)
      (hT.of_le (by exact_mod_cast le_top))
    (hF.of_le (by exact_mod_cast le_top)) (fun u v huv x _ ↦ ?_) y (Set.mem_univ _)
  · exact hb
  have h1 : |iteratedPartialDeriv u (fun y : R2 ↦ A * Real.cos (N0 * (inner ℝ ξd y + c'))) x| ≤
      2 * |A| * (max 1 N0) ^ 2 := by
    rw [htrig]
    refine (base_velocity_siteJets_ring_s_asm_1_aux_trig_jet ξ _ _ u x).trans ?_
    have hc : |(-(A * Real.sin (N0 * c')))| + |A * Real.cos (N0 * c')| ≤ 2 * |A| := by
      rw [abs_neg, abs_mul, abs_mul]
      nlinarith [Real.abs_sin_le_one (N0 * c'), Real.abs_cos_le_one (N0 * c'), abs_nonneg A,
        abs_nonneg (Real.sin (N0 * c')), abs_nonneg (Real.cos (N0 * c'))]
    have hp : ‖ξ‖ ^ u.length ≤ (max 1 N0) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hξn.trans (le_max_right _ _)) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))
    exact mul_le_mul hc hp (by positivity) (by positivity)
  exact mul_le_mul h1 (hCF v (by omega) x) (abs_nonneg _) (by positivity)

/-- The gradient of the base layer velocity is at most `B |Ω|` uniformly in the phase and the
centre. -/
theorem base_stepFacts_ring_s_asm_1_aux_v0grad {g : RingGeom} (b : Tower.RingBaseParams g)
    (Pr : Profiles) (base : Tower.BaseParams) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Ω c : ℝ) (ξd xc y : R2), ‖ξd‖ ≤ 1 →
      ‖fderiv ℝ (vOfPsi g (b.Psi0 base Pr.f Ω (fun y ↦ inner ℝ ξd (y - xc) + c))) y‖ ≤ B * |Ω| := by
  have hr₀ := g.r₀_pos
  have hℓ := b.ell0_pos
  have hℓR := b.ell0_le
  have hRr := g.R₀_le
  have hN0 := base.N0_pos
  set F0 : R2 → ℝ := fun y ↦ Pr.f (b.ell0⁻¹ • y)
  have hF0s : ContDiff ℝ ∞ F0 := Pr.hf.smooth.smooth.comp (contDiff_id.const_smul _)
  have hF0zero : ∀ y : R2, b.ell0 < ‖y‖ → F0 y = 0 := by
    intro y hy
    change Pr.f (b.ell0⁻¹ • y) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := Pr.hf.smooth.support_subset hmem
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hℓ,
        inv_mul_lt_iff₀ hℓ, mul_one] at h1
    linarith
  have hF0c : HasCompactSupport F0 := by
    refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : R2) b.ell0) fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; push Not at hlt
    exact hy (hF0zero y hlt)
  set CF : ℝ := Analysis.cn 2 F0 with hCF
  have hCF0 : 0 ≤ CF := by rw [hCF]; unfold Analysis.cn; exact ENNReal.toReal_nonneg
  have hCFb : ∀ u : List (Fin 2), u.length ≤ 2 → ∀ y, |iteratedPartialDeriv u F0 y| ≤
      CF := fun u hu y ↦
    Analysis.abs_iterPartial_le_cn
      (Analysis.cnorm_lt_top (hF0s.of_le (by exact WithTop.coe_le_coe.mpr le_top)) hF0c).ne u hu y
  set K0 : ℝ := 2 * (g.r₀ / base.N0 ^ 2) * (max 1 base.N0) ^ 2 * CF with hK0
  refine ⟨K0 * (32 / g.r₀ + 16 / g.r₀ ^ 2), by positivity, ?_⟩
  intro Ω c ξd xc y he
  set A : ℝ := Ω / base.N0 ^ 2 * g.r₀ with hA
  have hAK : 2 * |A| * (max 1 base.N0) ^ 2 * CF = |Ω| * K0 := by
    rw [hA, hK0, abs_mul, abs_div, abs_pow, abs_of_pos hN0, abs_of_pos hr₀]; ring
  set c' : ℝ := c - inner ℝ ξd xc with hc'
  set Ψ : R2 → ℝ := b.Psi0 base Pr.f Ω (fun y ↦ inner ℝ ξd (y - xc) + c) with hΨ
  have hΨeq : Ψ = fun y : R2 ↦
      A * Real.cos (base.N0 * (inner ℝ ξd y + c')) * Pr.f (b.ell0⁻¹ • y) := by
    funext y; simp only [hΨ, Tower.RingBaseParams.Psi0, hA, hc', inner_sub_right]; ring_nf
  have hjets := base_stepFacts_ring_s_asm_1_aux_Psi_jets g b Pr base.N0 A hN0 ξd he c' CF hCFb
  have hΨs : ContDiff ℝ ∞ Ψ := by
    rw [hΨeq]
    exact ((contDiff_const.mul
        (Real.contDiff_cos.comp (contDiff_const.mul
          (((innerSL ℝ ξd).contDiff).add contDiff_const)))).mul hF0s)
  have hjet : ∀ w : List (Fin 2), w.length ≤ 2 → ∀ z : R2, |iteratedPartialDeriv w Ψ z| ≤
      2 ^ w.length * (|Ω| * K0) := by
    grind
  by_cases hy : y ∈ tsupport F0
  swap
  · have hO : IsOpen (tsupport F0)ᶜ := (isClosed_tsupport F0).isOpen_compl
    have hΨ0 : ∀ z ∈ (tsupport F0)ᶜ, Ψ z = 0 := fun z hz ↦ by
      rw [hΨeq]; change A * _ * F0 z = 0; rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    have hv0 : ∀ z ∈ (tsupport F0)ᶜ, vOfPsi g Ψ z = 0 := by
      intro z hz
      have hev : Ψ =ᶠ[𝓝 z] fun _ ↦ 0 := Filter.eventuallyEq_of_mem (hO.mem_nhds hz) hΨ0
      have hpd : ∀ i, pd i Ψ z = 0 := fun i ↦ by
        change fderiv ℝ Ψ z (e i) = 0; rw [hev.fderiv_eq]; simp
      change -((Ring3D.rr g.r₀ z)⁻¹) • perpGrad Ψ z = 0
      simp [perpGrad, hpd]
    have hev : vOfPsi g Ψ =ᶠ[𝓝 y] fun _ ↦ 0 := Filter.eventuallyEq_of_mem (hO.mem_nhds hy) hv0
    rw [hev.fderiv_eq]; simp only [fderiv_fun_const, Pi.zero_apply,
        norm_zero, ge_iff_le]; positivity
  have hts : tsupport F0 ⊆ Metric.closedBall (0 : R2) b.ell0 :=
    closure_minimal (fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra h
      push Not at h
      exact hz (hF0zero z h)) Metric.isClosed_closedBall
  have hyn : ‖y‖ ≤ b.ell0 := by have := hts hy; rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hy1 : |y 1| ≤ b.ell0 :=
    le_trans (by have := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at this) hyn
  set ry : ℝ := g.r₀ + y 1 with hry
  have hry2 : g.r₀ / 2 ≤ ry := by have := (abs_le.mp hy1).1; rw [hry]; linarith
  have hry0 : 0 < ry := by linarith
  set P1 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 with hP1
  have hP1n : ‖P1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; have := PiLp.norm_apply_le x 1; simpa [hP1] using this
  set Hh : R2 → ℝ := fun z ↦ (Ring3D.rr g.r₀ z)⁻¹
  have hlin : HasFDerivAt (fun z : R2 ↦ Ring3D.rr g.r₀ z) P1 y := (P1.hasFDerivAt).const_add g.r₀
  have hH : HasFDerivAt Hh ((-(ry ^ 2)⁻¹) • P1) y :=
    (hasDerivAt_inv (show Ring3D.rr g.r₀ y ≠ 0 from hry0.ne')).comp_hasFDerivAt y hlin
  have hpds : ∀ j : Fin 2, ContDiff ℝ ∞ (pd j Ψ) := fun j ↦ by
    unfold pd; exact (hΨs.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
  have hpdD : ∀ j : Fin 2, HasFDerivAt (pd j Ψ) (fderiv ℝ (pd j Ψ) y) y := fun j ↦
    ((hpds j).differentiable (by simp)).differentiableAt.hasFDerivAt
  set F1 : R2 →L[ℝ] ℝ := fderiv ℝ (pd 1 Ψ) y
  set F0' : R2 →L[ℝ] ℝ := fderiv ℝ (pd 0 Ψ) y
  set G : R2 → R2 := fun z ↦ perpGrad Ψ z
  set G' : R2 →L[ℝ] R2 := (-F1).smulRight (e 0) + F0'.smulRight (e 1) with hG'
  have hGd : HasFDerivAt G G' y := by
    have h := (((hpdD 1).neg).smul_const (e 0)).add ((hpdD 0).smul_const (e 1))
    exact h
  have hv_eq : vOfPsi g Ψ = fun z ↦ -(Hh z • G z) := by
    funext z; change -((Ring3D.rr g.r₀ z)⁻¹) • perpGrad Ψ z = _; rw [neg_smul]
  have hv : HasFDerivAt (vOfPsi g Ψ) (-(Hh y • G' + ((-(ry ^ 2)⁻¹) • P1).smulRight (G y))) y := by
    rw [hv_eq]; exact (hH.smul hGd).neg
  rw [hv.fderiv, norm_neg]
  have hj1 : ∀ j : Fin 2, |pd j Ψ y| ≤ 2 * (|Ω| * K0) := fun j ↦ by
    have h := hjet [j] (by simp) y
    have e1 : iteratedPartialDeriv [j] Ψ y = pd j Ψ y := rfl
    rw [e1] at h; simpa using h
  have hj2 : ∀ i j : Fin 2, |fderiv ℝ (pd j Ψ) y (e i)| ≤ 4 * (|Ω| * K0) := fun i j ↦ by
    have := hjet [i, j] (by simp) y
    have e2 : iteratedPartialDeriv [i, j] Ψ y = fderiv ℝ (pd j Ψ) y (e i) := rfl
    rw [e2] at this; norm_num at this; linarith
  have hFn : ∀ j : Fin 2, ‖fderiv ℝ (pd j Ψ) y‖ ≤ 8 * (|Ω| * K0) := fun j ↦
    (BoussinesqBlowup.norm_le_abs_apply_e_add _).trans (by linarith [hj2 0 j, hj2 1 j])
  have he0 : ‖(e 0 : R2)‖ = 1 := by simp [e]
  have he1 : ‖(e 1 : R2)‖ = 1 := by simp [e]
  have hGn : ‖G y‖ ≤ 4 * (|Ω| * K0) := by
    change ‖perpGrad Ψ y‖ ≤ _
    unfold perpGrad
    calc ‖-(pd 1 Ψ y) • (e 0 : R2) + (pd 0 Ψ y) • e 1‖ ≤ ‖-(pd 1 Ψ y) • (e 0 : R2)‖ +
          ‖(pd 0 Ψ y) • (e 1 : R2)‖ := norm_add_le _ _
      _ = |pd 1 Ψ y| + |pd 0 Ψ y| := by
        rw [norm_smul, norm_smul, he0, he1, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]; ring
      _ ≤ _ := by linarith [hj1 0, hj1 1]
  have hG'n : ‖G'‖ ≤ 16 * (|Ω| * K0) := by
    rw [hG']
    calc ‖(-F1).smulRight (e 0 : R2) + F0'.smulRight (e 1 : R2)‖ ≤ ‖(-F1).smulRight (e 0 : R2)‖ +
          ‖F0'.smulRight (e 1 : R2)‖ := norm_add_le _ _
      _ = ‖F1‖ + ‖F0'‖ := by
        rw [ContinuousLinearMap.norm_smulRight_apply,
            ContinuousLinearMap.norm_smulRight_apply, norm_neg, he0, he1]; ring
      _ ≤ _ := by linarith [hFn 1, hFn 0]
  have hHn : |Hh y| ≤ 2 / g.r₀ := by
    change |(Ring3D.rr g.r₀ y)⁻¹| ≤ _
    have : Ring3D.rr g.r₀ y = ry := rfl
    rw [this, abs_inv, abs_of_pos hry0, inv_le_comm₀ hry0 (by positivity), inv_div]; exact hry2
  have hH'n : ‖(-(ry ^ 2)⁻¹) • P1‖ ≤ 4 / g.r₀ ^ 2 := by
    rw [norm_smul, norm_neg, norm_inv, norm_pow, Real.norm_of_nonneg hry0.le]
    have h1 : (ry ^ 2)⁻¹ ≤ 4 / g.r₀ ^ 2 := by
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
      have : (g.r₀ / 2) ^ 2 ≤ ry ^ 2 := pow_le_pow_left₀ (by positivity) hry2 2
      linarith [this]
    calc (ry ^ 2)⁻¹ * ‖P1‖ ≤ 4 / g.r₀ ^ 2 * 1 := mul_le_mul h1 hP1n (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  calc ‖Hh y • G' + ((-(ry ^ 2)⁻¹) • P1).smulRight (G y)‖
      ≤ ‖Hh y • G'‖ + ‖((-(ry ^ 2)⁻¹) • P1).smulRight (G y)‖ := norm_add_le _ _
    _ = |Hh y| * ‖G'‖ + ‖(-(ry ^ 2)⁻¹) • P1‖ * ‖G y‖ := by
        rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]
    _ ≤ (2 / g.r₀) * (16 * (|Ω| * K0)) + (4 / g.r₀ ^ 2) * (4 * (|Ω| * K0)) :=
        add_le_add (mul_le_mul hHn hG'n (norm_nonneg _) (by positivity))
          (mul_le_mul hH'n hGn (norm_nonneg _) (by positivity))
    _ = K0 * (32 / g.r₀ + 16 / g.r₀ ^ 2) * |Ω| := by ring

end EulerBlowup.Ring.Tower
