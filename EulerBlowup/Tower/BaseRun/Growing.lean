/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import EulerBlowup.Layer.PolyJet
import EulerBlowup.StageStep.NextStage.NodeBackgrounds
import EulerBlowup.Tower.BaseRun.Drive.CrossingWindow
import Mathlib.Analysis.Calculus.FDeriv.WithLp

public import EulerBlowup.Tower.BaseRun.Growing.Propagator

/-!
# Growth control along a base run

`base_growingFacts_along_ring` collects the bounds on the propagator and the linear flow of layer
one with the phase regime and the bounds on the normalised wave vector over the whole run. During
the free window the steering rate, the base shear and the accumulated stretching at node 1 vanish,
so there the conjugated and the plain amplitude propagators coincide. `base_exists_cell_curv1`
gives the curvature cell of the base run. The propagator bound `base_growing_H1_ring` and the flow
bound `base_growing_Phi_ring` are in `EulerBlowup.Tower.BaseRun.Growing.Propagator`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- `‖hypRot(σ(u - s))‖ cosh(σ s) ≤ 2 cosh(σ u)` for `0 ≤ s ≤ u`. -/
private theorem base_growingFacts_along_ring_s_pot_7_aux_hypRot_cosh (σ u s : ℝ)
    (hσ : 0 ≤ σ) (hs : 0 ≤ s)
    (hsu : s ≤ u) :
    ‖Tower.hypRot (σ * (u - s))‖ * Real.cosh (σ * s) ≤ 2 * Real.cosh (σ * u) := by
  have h1 : ‖Tower.hypRot (σ * (u - s))‖ ≤ Real.exp (σ * (u - s)) := by
    have := base_child_records_aux_hypRot_norm (σ * (u - s))
    rwa [abs_of_nonneg (mul_nonneg hσ (by linarith))] at this
  have hc : 0 < Real.cosh (σ * s) := Real.cosh_pos _
  refine (mul_le_mul_of_nonneg_right h1 hc.le).trans ?_
  rw [Real.cosh_eq, Real.cosh_eq]
  have e1 : Real.exp (σ * (u - s)) * Real.exp (σ * s) = Real.exp (σ * u) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (σ * (u - s)) * Real.exp (-(σ * s)) = Real.exp (σ * u - 2 * (σ * s)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (σ * u - 2 * (σ * s)) ≤ Real.exp (σ * u) := Real.exp_le_exp.2 (by nlinarith)
  have h4 : 0 < Real.exp (-(σ * u)) := Real.exp_pos _
  nlinarith [h3, h4, e1, e2]

/-- Where `∫μ` vanishes at both times, the conjugated and the plain amplitude propagators
coincide. -/
private theorem base_growingFacts_along_ring_s_pot_7_aux_Rtil_eq {g : RingGeom} {κ : ℝ} {M : ℕ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (t s : ℝ) (ht : B.imu t = 0) (hs : B.imu s = 0) :
      R.Rtil t s = R.Rhat t s := by
  unfold Layer.NodeRecipeKin.Rtil
  rw [ht, hs, neg_zero, Real.exp_zero, base_stepFacts_aux_kin_ring_s_pot_4_aux_diag_one,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

/-- During the free window the steering rate and base shear vanish, the background of layer 1
vanishes, and node 1 stays at the origin. -/
private theorem base_growingFacts_along_ring_s_pot_7_aux_node1_free {g : RingGeom} {Pr : Profiles}
    (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (η : ℝ → ℝ) (T' : TowerData g b.kapC Pr) (t₁ : ℝ) (hB' : T'.BaseOKRing Cg b)
    (hst : T'.SteerAlongRun η t₁)
    (hNK : T'.NodeKinematics 0 t₁) (hn0 : T'.node 1 0 = 0) (m : ℝ) (hmt : m ≤ t₁)
    (hms : m ≤ T'.pl.manStart 1) :
    (∀ t ∈ Ico 0 (T'.pl.manStart 1), deriv T'.pl.ψ t = 0) ∧
    (∀ t ∈ Icc 0 (T'.pl.manStart 1), T'.pl.Om0 t = 0) ∧
    (∀ t ∈ Ico 0 (T'.pl.manStart 1), t ≤ t₁ → ∀ x, T'.Vlt 1 t x = 0) ∧
    (∀ t ∈ Icc 0 m, T'.node 1 t = 0) := by
  have hψ0 : ∀ t ∈ Icc 0 (T'.pl.manStart 1), T'.pl.ψ t = 0 :=
    fun t ht ↦ hB'.free_window t (by rw [← hB'.manStart1]; exact ht)
  have hdψ : ∀ t ∈ Ico 0 (T'.pl.manStart 1), deriv T'.pl.ψ t = 0 := by
    intro t ht
    have hW : HasDerivWithinAt T'.pl.ψ 0 (Ici t) t := by
      have hc : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ici t) t :=
        hasDerivWithinAt_const t (Ici t) 0
      refine hc.congr_of_eventuallyEq ?_ (hψ0 t ⟨ht.1, ht.2.le⟩)
      filter_upwards [inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)] with s hs
      exact hψ0 s ⟨ht.1.trans hs.1, le_of_lt hs.2⟩
    by_cases hd : DifferentiableAt ℝ T'.pl.ψ t
    · have := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)
      rw [hW.derivWithin (uniqueDiffWithinAt_Ici t)] at this
      exact this.symm
    · exact deriv_zero_of_not_differentiableAt hd
  have hOm : ∀ t ∈ Icc 0 (T'.pl.manStart 1), T'.pl.Om0 t = 0 := by
    intro t ht
    unfold Tower.TowerData.Om0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      change Real.sin (T'.pl.ψ s) = 0
      rw [hψ0 s ⟨hs.1, hs.2.trans ht.2⟩, Real.sin_zero])]
    simp
  have hV : ∀ t ∈ Ico 0 (T'.pl.manStart 1), t ≤ t₁ → ∀ x, T'.Vlt 1 t x = 0 := by
    intro t ht htt x
    have hsv : T'.vSt t = ReducedSystem.vSt g η T'.xc T'.pl.ψ t := (hst.2 t ⟨ht.1, htt⟩).1
    have hPsi : ReducedSystem.PsiSt g η T'.xc T'.pl.ψ t = fun _ ↦ (0 : ℝ) := by
      funext y; unfold ReducedSystem.PsiSt; rw [hdψ t ht]; ring
    have h1 : T'.vStS t x = 0 := by
      change T'.vSt t (T'.xc t + x) = 0
      rw [hsv]; unfold ReducedSystem.vSt; rw [hPsi];
          exact base_growingFacts_along_ring_s_pot_7_aux_vOfPsi_zero g _
    have h2 : T'.pl.uL 0 t x = 0 := by
      obtain ⟨-, hu, -⟩ := hB'.layer0 t ht.1
      have e : x = (x + T'.xc t) - T'.xc t := by abel
      rw [e, hu (x + T'.xc t)]
      have hΨ : (fun y : R2 ↦ T'.pl.Om0 t / T'.pl.base.N0 ^ 2 * g.r₀ *
          Real.cos (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 t) (y - T'.xc t) + T'.basePhaseOff t)) *
            Pr.f (b.ell0⁻¹ • y)) = fun _ ↦ (0 : ℝ) := by
        grind
      rw [hΨ]; exact base_growingFacts_along_ring_s_pot_7_aux_vOfPsi_zero g _
    change T'.vStS t x + ∑ i ∈ Finset.range 1, T'.pl.uL i t x = 0
    rw [Finset.sum_range_one, h1, h2, add_zero]
  refine ⟨hdψ, hOm, hV, ?_⟩
  have ht10 : T'.pl.tIn 1 = 0 := by
    change T'.pl.t (1 - 1) = 0; rw [show 1 - 1 = 0 from rfl]; exact hB'.t_zero
  rcases lt_or_ge m 0 with hm0 | _
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hm0)
  have hnd : ∀ t ∈ Icc 0 m,
      HasDerivWithinAt (T'.node 1) (T'.Vlt 1 t (T'.nodeRel 1 t)) (Icc (T'.pl.tIn 1) t₁) t :=
    fun t ht ↦
    hNK.nodes 1 le_rfl t (by rw [ht10]; exact ⟨ht.1, ht.2.trans hmt⟩) ht.1
  have hcont : ContinuousOn (T'.node 1) (Icc 0 m) := fun t ht ↦
    ((hnd t ht).continuousWithinAt).mono (by rw [ht10]; exact Icc_subset_Icc_right hmt)
  have hzero := constant_of_has_deriv_right_zero hcont (fun t ht ↦ by
    have h := hnd t ⟨ht.1, ht.2.le⟩
    rw [hV t ⟨ht.1, lt_of_lt_of_le ht.2 hms⟩ (ht.2.le.trans hmt)] at h
    rcases lt_or_ge t t₁ with htt | htt
    · exact h.mono_of_mem_nhdsWithin (by
        rw [ht10]; exact mem_nhdsWithin.2 ⟨Iio t₁, isOpen_Iio, htt, fun s hs ↦
            ⟨ht.1.trans hs.2, le_of_lt hs.1⟩⟩)
    · exact absurd (lt_of_lt_of_le ht.2 hmt) (not_lt.2 htt))
  intro t ht
  rw [hzero t ht, hn0]

/-- During the free window the accumulated stretching at node 1 vanishes. -/
private theorem base_growingFacts_along_ring_s_pot_7_aux_imu_free {g : RingGeom} {Pr : Profiles}
    (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (η : ℝ → ℝ) (T' : TowerData g b.kapC Pr) (t₁ : ℝ) (hB' : T'.BaseOKRing Cg b)
    (hst : T'.SteerAlongRun η t₁)
    (hNK : T'.NodeKinematics 0 t₁) (hn0 : T'.node 1 0 = 0) (s : ℝ) (hs₁ : s ≤ t₁) (m : ℝ)
    (hms : m ≤ T'.pl.manStart 1) (hmle : m ≤ s) :
    ∀ t ∈ Icc 0 m, (T'.nbg 1 s).imu t = 0 := by
  have ht10 : T'.pl.tIn 1 = 0 := by
    change T'.pl.t (1 - 1) = 0; rw [show 1 - 1 = 0 from rfl]; exact hB'.t_zero
  have hfr :=
    (base_growingFacts_along_ring_s_pot_7_aux_node1_free Cg b η T' t₁ hB' hst hNK hn0 m
        (hmle.trans hs₁) hms).2.2.2
  have hxc : ∀ σ ∈ Icc 0 m, (T'.nbg 1 s).xc σ = 0 := by
    intro σ hσ
    change T'.node 1 (max (min σ s) (T'.pl.tIn 1)) + (σ - max (min σ s) (T'.pl.tIn 1)) •
      derivWithin (T'.node 1) (Icc (T'.pl.tIn 1) s) (max (min σ s) (T'.pl.tIn 1)) = 0
    rw [ht10, min_eq_left (hσ.2.trans hmle), max_eq_left hσ.1, sub_self,
        zero_smul, add_zero, hfr σ hσ]
  have hmu : ∀ τ ∈ Ico 0 m, (T'.nbg 1 s).mu τ = 0 := by
    intro τ hτ
    have hd : HasDerivWithinAt (T'.nbg 1 s).xc 0 (Ici 0) τ := by
      have hc : HasDerivWithinAt (fun _ : ℝ ↦ (0 : R2)) 0 (Ici 0) τ :=
        hasDerivWithinAt_const τ (Ici 0) 0
      refine hc.congr_of_eventuallyEq ?_ (hxc τ ⟨hτ.1, hτ.2.le⟩)
      filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds hτ.2)] with σ hσ
      exact hxc σ ⟨hσ.1, le_of_lt hσ.2⟩
    change (nodeVel (T'.nbg 1 s).xc τ) 1 / g.rc (T'.nbg 1 s).xc τ = 0
    unfold nodeVel
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 τ hτ.1)]
    simp
  intro t ht
  change (∫ σ in (T'.nbg 1 s).toBackground.tIn..t, (T'.nbg 1 s).mu σ) = 0
  rw [show (T'.nbg 1 s).toBackground.tIn = T'.pl.tIn 1 from rfl, ht10]
  rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_]
  · simp
  · have hne : ∀ᵐ x ∂MeasureTheory.volume, x ∉
        ({t} : Set ℝ) := measure_eq_zero_iff_ae_notMem.1 (measure_singleton t)
    filter_upwards [hne] with x hx hxI
    rw [uIoc_of_le ht.1] at hxI
    have hxt : x ≠ t := hx
    exact hmu x ⟨hxI.1.le, lt_of_lt_of_le (lt_of_le_of_ne hxI.2 hxt) ht.2⟩

/-- Where `∫μ` vanishes, a factorisation of the conjugated propagator is a factorisation of the
plain one. -/
private theorem base_growingFacts_along_ring_s_pot_7_aux_undress {g : RingGeom} {κ : ℝ} {M : ℕ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (u x y : ℝ) (hx : B.imu x = 0) (hy : B.imu y = 0)
    (L : R2 →L[ℝ] R2)
    (h : R.Rtil u x = (R.Rtil u y).comp L) : R.Rhat u x = (R.Rhat u y).comp L := by
  set P0 : R2 →L[ℝ] R2 := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) with hP0
  have hD' : ∀ z : ℝ, B.imu z = 0 →
      P0 + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp (B.imu z) • e 1) =
        ContinuousLinearMap.id ℝ R2 := by
    intro z hz; rw [hz, Real.exp_zero]; exact base_stepFacts_aux_kin_ring_s_pot_4_aux_diag_one
  have hRt : ∀ z : ℝ, B.imu z = 0 →
      R.Rtil u z = (P0 + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight
        (Real.exp (-B.imu u) • e 1)).comp (R.Rhat u z) := by
    intro z hz
    unfold Layer.NodeRecipeKin.Rtil
    rw [hD' z hz, ContinuousLinearMap.comp_id]
  rw [hRt x hx, hRt y hy, ContinuousLinearMap.comp_assoc] at h
  have hinv :
      (P0 + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight
        (Real.exp (B.imu u) • e 1)).comp
      (P0 + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp (-B.imu u) • e 1)) =
        ContinuousLinearMap.id ℝ R2 := by
    rw [hP0, base_stepFacts_aux_kin_ring_s_pot_4_aux_diag_mul, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero]
    exact base_stepFacts_aux_kin_ring_s_pot_4_aux_diag_one
  have :=
    congrArg (fun Z ↦
        (P0 + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight
          (Real.exp (B.imu u) • e 1)).comp Z) h
  simp only [← ContinuousLinearMap.comp_assoc, hinv, ContinuousLinearMap.id_comp] at this
  exact this

/-- Growing facts along a base run: every recipe of layer 1 with the tower kinematics satisfies the
`H1` bound with a constant `C`, the phase regime with constant `C_X`, `‖Φ‖ ≤ γ*`, and a normalised
wave vector in `[2^(-1/2), 6.5/ψ₀]` over the whole run. -/
theorem base_growingFacts_along_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (hW : LandingWindowsW) (N₀ A₀ KX : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ CX : ℝ, 0 < CX ∧
    ∀ (p : Tower.BaseParams), p.N0 = N₀ → p.A0 = A₀ → b.kapC * p.A0 = 1e5 →
    Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0 → 3e4 ≤ p.N0 * g.r₀ →
    ∀ (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ),
      T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ →
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → T'.RunRegular 0 t₁ →
      (T'.pl.P 1).gammaStar * (T'.pl.P 1).ell ≤ Layer.ell0Ring g (T'.pl.P 1).gammaStar CX →
      t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      ∀ (ρ : ℝ), 0 ≤ ρ → 4 * ρ ≤ g.R₀ →
      (∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ ∧ T'.dTot 0 u ≤ ρ ∧ ‖T'.node 1 u‖ ≤ ρ ∧ ‖T'.nodeRel 1 u‖ ≤ ρ ∧
        |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ) →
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
        (∀ s' ∈ Icc 0 s, ∀ u ∈ Icc 0 s, s' ≤ u → ‖R.Rhat u s'‖ * R.growth s' ≤ C * R.growth u) ∧
        (∀ u ∈ Icc 0 s, Layer.PhaseRegimeRing g (R.X u) (T'.pl.P 1).M (T'.pl.P 1).gammaStar CX
            ((T'.pl.P 1).gammaStar * (T'.pl.P 1).ell)) ∧
        ((∀ s' ∈ Icc 0 s, ∀ u ∈ Icc 0 s, ‖R.Phi u s'‖ ≤ (T'.pl.P 1).gammaStar) ∧
          (∀ u ∈ Icc 0 s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN u‖ ∧
            ‖R.xiN u‖ ≤ 6.5 / (T'.pl.P 1).psi0)) := by
  obtain ⟨C₁, hC₁, hH1⟩ := base_growing_H1_ring g Pr Kop hK χ₀ hχ η Cg b hW N₀ A₀
  obtain ⟨Mfix, hMfixdef⟩ : ∃ n : ℕ, n = Nat.ceil (1 / (1 / 80 : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨K0, hK0def⟩ : ∃ K : ℝ, K =
      ((Mfix : ℝ) + 1) ^ 2 * (((Mfix : ℝ) + 1) ^ (Mfix + 2) * ((Mfix : ℝ) + 1) ^
        (Mfix + 2) * 2 ^ Mfix) :=
    ⟨_, rfl⟩
  have hK0pos : 0 < K0 := by rw [hK0def]; positivity
  have hKX1 : 0 < max KX 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨2 * C₁, by linarith only [hC₁], 2 * K0 * max KX 1, by positivity, ?_⟩
  intro p hpN0 hpA0 hnorm hN0ge hN0r T₀ Λ₁ hT₀ T' c t₁ hrun hB' hreg hℓ0 ht₁ hagm ρ hρ0 hρR hconf
      hdrive hcap hlev εD hεD hE hsmallD hexc hKX
    dR hdR hRB hsol hsvc hCpost hcD hland μbar hμ0 hμt hμb hsig hϖ hls hamp hgpos s hsO R
      hKin hL43 hread
  have hs : s ∈ Icc 0 t₁ := ⟨hsO.1.le, hsO.2⟩
  obtain ⟨hA, hβ, -, htk, -, -, -, -, -, -, -, -, _, -, hkin, -, hsteer, _, hNK, -⟩ := id hrun
  have ht00 : T₀.pl.t 0 = 0 := hT₀.baseOK.t_zero
  have ht10 : T'.pl.tIn 1 = 0 := by
    change T'.pl.t (1 - 1) = 0; rw [show 1 - 1 = 0 from rfl]; exact hB'.t_zero
  have h0t₁ : 0 ≤ t₁ := by rw [← ht00]; exact htk
  have hbase : T'.pl.base = p := by rw [← hT₀.base]; exact hA.pl.base
  have hmsEq : T'.pl.manStart 1 = T₀.pl.manStart 1 := by
    rw [hB'.manStart1, hT₀.baseOK.manStart1, hbase, hT₀.base]
  set ms := T₀.pl.manStart 1
  have hms0 : 0 < ms := hT₀.manStart_pos
  set σ₀ := Real.sqrt (b.kapC * p.A0)
  have hσ0 : 0 ≤ σ₀ := Real.sqrt_nonneg _
  have hψ0 : 0 < (T'.pl.P 1).psi0 ∧ (T'.pl.P 1).psi0 ≤ 1 := by
    have ha : (T'.pl.P 1).aPrev = 1e5 := by rw [hB'.units1, hB'.normalisation]
    have hst : (T'.pl.P 1).steer = 0.45 / Real.sqrt 2 := hB'.steer1
    unfold LayerParams.psi0
    rw [ha, hst]
    have h2 : 1 ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
    have hpow : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hpow0 : 0 < (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hst' : 0.45 / Real.sqrt 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [h2]
    exact ⟨by positivity, by
      calc 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤
            1 * 1 := mul_le_mul hst' hpow hpow0.le (by norm_num)
        _ = 1 := one_mul 1⟩
  have hγ1 : 1 ≤ (T'.pl.P 1).gammaStar := by
    unfold LayerParams.gammaStar; rw [le_div_iff₀ hψ0.1]; linarith only [hψ0.2]
  have hstr : T'.SteerAlongRun η t₁ := hsteer
  have hn0 : T'.node 1 0 = 0 := by
    have h := (hagm.2.2 0 (le_min h0t₁ hms0.le)).2.2.2 1 le_rfl
      (by rw [show T₀.pl.tIn 1 = T₀.pl.t (1 - 1) from rfl, show 1 - 1 = 0 from rfl, ht00])
    rw [← h]; exact hT₀.nodes_zero.2
  have hfree := prefix_frozen_transport g Pr Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ T' t₁ hagm
  have hIfree : ∀ u ∈ Icc 0 s, u ≤ ms → u ∈ Icc 0 (min t₁ ms) :=
    fun u hu hum ↦ ⟨hu.1, le_min (hu.2.trans hs.2) hum⟩
  have himu : ∀ u ∈ Icc 0 s, u ≤ ms → (T'.nbg 1 s).imu u = 0 := fun u hu hum ↦
    base_growingFacts_along_ring_s_pot_7_aux_imu_free Cg b η T' t₁ hB' hstr hNK hn0 s
      hs.2 (min s ms)
      (by rw [hmsEq]; exact min_le_right _ _) (min_le_left _ _) u ⟨hu.1, le_min hu.2 hum⟩
  have hera : ∀ u ∈ Icc 0 s, u ∈ Icc (T'.pl.tIn 1) s := fun u hu ↦ by rw [ht10]; exact hu
  have herat : ∀ u ∈ Icc 0 s, u ∈ Icc (T'.pl.tIn 1) t₁ := fun u hu ↦ by
    rw [ht10]; exact ⟨hu.1, hu.2.trans hs.2⟩
  have h0s : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs.1⟩
  have hRPhi : ∀ u ∈ Icc 0 s, ∀ s' ∈ Icc 0 s, R.Phi u s' = T'.pl.Phi 1 u s' := fun u hu s' hs' ↦
    hKin.Phi_eq s' (hera s' hs') u (hera u hu)
  have hRRtil : ∀ u ∈ Icc 0 s, ∀ s' ∈ Icc 0 s, R.Rtil u s' = T'.pl.Rhat 1 u s' := fun u hu s' hs' ↦
    hKin.Rtil_eq s' (hera s' hs') u (hera u hu)
  have hRhatFree : ∀ u ∈ Icc 0 s, u ≤ ms → ∀ s' ∈ Icc 0 s, s' ≤ ms →
      R.Rhat u s' = Tower.hypRot (σ₀ * (u - s')) := by
    intro u hu hum s' hs' hsm
    rw [← base_growingFacts_along_ring_s_pot_7_aux_Rtil_eq R u s' (himu u hu hum)
        (himu s' hs' hsm), hRRtil u hu s' hs']
    exact ((hfree u (hIfree u hu hum)).2.2) s' (hIfree s' hs' hsm)
  have hplPhiFree : ∀ u ∈ Icc 0 s, u ≤ ms → ∀ s' ∈ Icc 0 s, s' ≤ ms →
      T'.pl.Phi 1 u s' = ContinuousLinearMap.id ℝ R2 :=
    fun u hu hum s' hs' hsm ↦ ((hfree u (hIfree u hu hum)).2.1) s' (hIfree s' hs' hsm)
  have hplRhatFree : ∀ u ∈ Icc 0 s, u ≤ ms → ∀ s' ∈ Icc 0 s, s' ≤ ms → T'.pl.Rhat 1 u s' =
      Tower.hypRot (σ₀ * (u - s')) :=
    fun u hu hum s' hs' hsm ↦ ((hfree u (hIfree u hu hum)).2.2) s' (hIfree s' hs' hsm)
  have hcocy : ∀ x ∈ Icc 0 s, ∀ y ∈ Icc 0 s,
      IsUnit (T'.pl.Phi 1 x 0) ∧
      T'.pl.Phi 1 y x = (T'.pl.Phi 1 y 0).comp (Ring.inverse (T'.pl.Phi 1 x 0)) ∧
      IsUnit (T'.pl.Rhat 1 x 0) ∧
      T'.pl.Rhat 1 y x = (T'.pl.Rhat 1 y 0).comp (Ring.inverse (T'.pl.Rhat 1 x 0)) := by
    intro x hx y hy
    have h := (hkin 1 le_rfl le_rfl).2.2 x (herat x hx) y (herat y hy)
    rw [ht10] at h
    exact h
  have hgrowth : ∀ u ∈ Icc 0 s, R.growth u = T'.pl.growth 1 u := by
    intro u hu
    have htin : T'.pl.tIn 1 ∈ Icc 0 s := by rw [ht10]; exact h0s
    change R.growth u = T'.pl.Rhat 1 u (T'.pl.tIn 1) (e 0) 0
    rw [← hRRtil u hu _ htin]
    exact (chainR_burnin_aux_rtil R u).symm
  have hGfree : ∀ u ∈ Icc 0 s, u ≤ ms → R.growth u = Real.cosh (σ₀ * u) := by
    intro u hu hum
    rw [hgrowth u hu, (hB'.free_growth u ⟨hu.1, by rw [hmsEq]; exact hum⟩).1, hbase]
  have hGpos : ∀ u ∈ Icc 0 s, 0 < R.growth u := hgpos s hs R hKin hread
  have hGms : 0 < T'.pl.growth 1 (T'.pl.manStart 1) := by
    rw [(hB'.free_growth (T'.pl.manStart 1) ⟨by rw [hmsEq]; exact hms0.le, le_rfl⟩).1];
        exact Real.cosh_pos _
  have hH1' := hH1 p hpN0 hpA0 hnorm hN0ge hN0r T₀ Λ₁ hT₀ T' c t₁ hrun hB' hreg ht₁ hagm ρ hρ0 hρR
      hconf hdrive hcap hlev
    dR hdR hRB hsol hsvc hCpost hamp hgpos μbar hμ0 hμt hμb hsig hϖ hls hGms hcD hland s hs R
      hKin hL43 hread
  have hPhi' := base_growing_Phi_ring g Pr Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ T' c t₁
      hrun hB' hreg hagm
    hdrive εD hεD hE hsmallD hexc s hs R hKin hread
  have hMfix : (T'.pl.P 1).M = Mfix := by rw [hMfixdef]; unfold LayerParams.M; rw [hβ]
  have hstretchM : ∀ u ∈ Icc 0 s, ms < u →
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN 1 u‖ ∧ ‖T'.pl.xiN 1 u‖ ≤ 6.5 / T'.pl.psi0 1 := by
    intro u hu hum
    have hut : u ∈ Icc 0 t₁ := ⟨hu.1, hu.2.trans hs.2⟩
    obtain ⟨hSD, -, -, -, hlo, -⟩ := hdrive.1 u hut
    have hmsu : T'.pl.manStart 1 ≤ u := by rw [hmsEq]; exact hum.le
    have hClo : -1 ≤ T'.pl.childC 0 u :=
      ((hSD.2.2.2.2.2.2.1 u ⟨by rw [ht00]; exact hu.1, le_rfl⟩).2 hmsu)
    exact ⟨hlo, norm_xiN_one_le_of_level T' hB' u 1e-4 5.5 6.5 (by norm_num) (by norm_num)
        (by norm_num) (hlev u hut)
      (abs_le.2 ⟨by linarith, hcap u hut hmsu⟩)⟩
  have hmsI : ∀ u ∈ Icc 0 s, ms ≤ u → u ∈ Icc (T'.pl.manStart 1) s :=
    fun u hu hmu ↦ ⟨by rw [hmsEq]; exact hmu, hu.2⟩
  have hcancel : ∀ (A X : R2 →L[ℝ] R2), IsUnit X → ((A.comp (Ring.inverse X)).comp X) = A := by
    intro A X hX
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def (Ring.inverse X) X,
        Ring.inverse_mul_cancel _ hX,
      ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s' hs' u hu hsu
    by_cases hum : u ≤ ms
    · rw [hRhatFree u hu hum s' hs' (hsu.trans hum), hGfree s' hs' (hsu.trans hum), hGfree u hu hum]
      have h := base_growingFacts_along_ring_s_pot_7_aux_hypRot_cosh σ₀ u s' hσ0 hs'.1 hsu
      refine h.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.cosh_pos _).le hC₁) (by norm_num)
    · push Not at hum
      by_cases hsm : ms ≤ s'
      · have h := hH1' s' (hmsI s' hs' hsm) u (hmsI u hu hum.le) hsu
        refine h.trans ?_
        rw [mul_assoc]
        exact le_mul_of_one_le_left
            (mul_nonneg (by linarith only [hC₁]) (hGpos u hu).le) (by norm_num)
      · push Not at hsm
        have hmsS : ms ∈ Icc 0 s := ⟨hms0.le, hum.le.trans hu.2⟩
        have e1 : T'.pl.Rhat 1 u s' = (T'.pl.Rhat 1 u ms).comp (Tower.hypRot (σ₀ * (ms - s'))) := by
          obtain ⟨-, -, hUs', hcs'⟩ := hcocy s' hs' u hu
          obtain ⟨-, -, hUms, hcms⟩ := hcocy ms hmsS u hu
          have hfs' : T'.pl.Rhat 1 s' 0 = Tower.hypRot (σ₀ * s') := by
            rw [hplRhatFree s' hs' hsm.le 0 h0s hms0.le, sub_zero]
          have hfms : T'.pl.Rhat 1 ms 0 = Tower.hypRot (σ₀ * ms) := by
            rw [hplRhatFree ms hmsS le_rfl 0 h0s hms0.le, sub_zero]
          have P1 : (T'.pl.Rhat 1 u s').comp (Tower.hypRot (σ₀ * s')) = T'.pl.Rhat 1 u 0 := by
            rw [hcs', ← hfs']; exact hcancel _ _ hUs'
          have P2 : (T'.pl.Rhat 1 u ms).comp (Tower.hypRot (σ₀ * ms)) = T'.pl.Rhat 1 u 0 := by
            rw [hcms, ← hfms]; exact hcancel _ _ hUms
          have P3 := congrArg (fun Z ↦ Z.comp (Tower.hypRot (-(σ₀ * s')))) (P1.trans P2.symm)
          simp only [ContinuousLinearMap.comp_assoc, base_prefix_aux_hypRot_add] at P3
          rw [add_neg_cancel, base_prefix_aux_hypRot_zero, ContinuousLinearMap.comp_id] at P3
          rw [P3]; congr 2; ring
        have e2 : R.Rhat u s' = (R.Rhat u ms).comp (Tower.hypRot (σ₀ * (ms - s'))) :=
          base_growingFacts_along_ring_s_pot_7_aux_undress R u s' ms (himu s' hs' hsm.le)
            (himu ms hmsS le_rfl) _
            (by rw [hRRtil u hu s' hs', hRRtil u hu ms hmsS]; exact e1)
        have hop : ‖R.Rhat u s'‖ ≤ ‖R.Rhat u ms‖ * ‖Tower.hypRot (σ₀ * (ms - s'))‖ := by
          rw [e2]; exact ContinuousLinearMap.opNorm_comp_le _ _
        have h2 := base_growingFacts_along_ring_s_pot_7_aux_hypRot_cosh σ₀ ms s' hσ0 hs'.1 hsm.le
        have h3 := hH1' ms (hmsI ms hmsS le_rfl) u (hmsI u hu hum.le) hum.le
        rw [hGfree s' hs' hsm.le]
        rw [hGfree ms hmsS le_rfl] at h3
        have hn0 : 0 ≤ ‖R.Rhat u ms‖ := norm_nonneg _
        calc ‖R.Rhat u s'‖ * Real.cosh (σ₀ * s')
            ≤ ‖R.Rhat u ms‖ * (‖Tower.hypRot (σ₀ * (ms - s'))‖ * Real.cosh (σ₀ * s')) := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hop (Real.cosh_pos _).le
          _ ≤ ‖R.Rhat u ms‖ * (2 * Real.cosh (σ₀ * ms)) := mul_le_mul_of_nonneg_left h2 hn0
          _ = 2 * (‖R.Rhat u ms‖ * Real.cosh (σ₀ * ms)) := by ring
          _ ≤ 2 * (C₁ * R.growth u) := mul_le_mul_of_nonneg_left h3 (by norm_num)
          _ = 2 * C₁ * R.growth u := by ring
  · intro u hu
    have hNpos : 0 < (T'.pl.P 1).N := Real.exp_pos _
    have hℓpos : 0 < (T'.pl.P 1).gammaStar * (T'.pl.P 1).ell :=
      mul_pos (lt_of_lt_of_le one_pos hγ1) (Real.rpow_pos_of_pos hNpos _)
    by_cases hum : u ≤ ms
    · have hXx : ∀ x, R.X u x =
          x 0 := fun x ↦ by rw [hKin.X_eq u (hera u hu) x]; exact (hfree u (hIfree u hu hum)).1 x
      have hXfun : R.X u = fun x : R2 ↦ x 0 := funext hXx
      have hXt : R.Xt u = Analysis.jet (T'.pl.P 1).M (Analysis.linForm (e 0)) := by
        rw [← Analysis.D3_1_jet_eval _ (R.Xt u)]
        congr 1
        funext x
        change R.X u x = Analysis.linForm (e 0) x
        rw [hXx x]; simp [Analysis.linForm, e]
      have hG : ∀ ij : Analysis.Idx (T'.pl.P 1).M, ¬ ((ij.val.1 : ℕ) + ij.val.2 ≤ 1) →
          R.Xt u ij = 0 := by
        intro ij hij
        have hc : R.Xt u ij = (Analysis.jet (T'.pl.P 1).M (Analysis.linForm (e 0))).coeff
            ij.val.1 ij.val.2 := by
          rw [hXt]; unfold Analysis.Poly.coeff; rw [dite_eq_left ij.property]
        rw [hc, Analysis.jet_linForm, ite_eq_right (by omega), ite_eq_right (by omega)]
      have hgs : gradSize (R.X u) 0 = 1 := by
        rw [Layer.gradSize_X_zero R u, ← hKin.xiN_eq u (hera u hu),
          base_prefix_data_ring_aux_xiN1 T'.pl u (hfree u (hIfree u hu hum)).1]
        simp [e]
      refine ⟨⟨by rw [hXx]; rfl, ⟨R.Xt u, fun x ↦ rfl⟩, ?_, ?_, ?_, ?_⟩, hγ1,
          by positivity, hℓpos, hℓ0⟩
      · rw [hgs]
        have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        simpa using this
      · rw [hgs]; exact hγ1
      · intro j _
        have hrem : (fun x ↦ R.X u x - Analysis.taylorTrunc 1 (R.X u) x) = fun _ ↦ (0 : ℝ) := by
          funext x
          have e1 : R.X u = Analysis.Poly.eval (R.Xt u) := rfl
          rw [e1, Layer.poly_eval_sub_taylorTrunc_one]
          apply Finset.sum_eq_zero
          intro ij _
          by_cases hij : (ij.val.1 : ℕ) + ij.val.2 ≤ 1
          · rw [ite_eq_left hij, zero_mul]
          · rw [ite_eq_right hij, hG ij hij, zero_div, zero_mul]
        rw [hrem]
        exact (Evolution.cnormOn_const_le _ _ _).trans
            (by rw [abs_zero]; exact ENNReal.ofReal_le_ofReal (by positivity))
      · intro x _
        rw [hXfun]
        have hd : ∀ y : R2, fderiv ℝ (fun x : R2 ↦ x 0) y =
            (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ) :=
          fun y ↦ (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 0).fderiv
        rw [hd, hd, sub_self, norm_zero]
        positivity
    · push Not at hum
      obtain ⟨hlo, hhi⟩ := hstretchM u hu hum
      have hzero : R.X u 0 = 0 := Layer.X_apply_zero R hL43.wf u (hera u hu)
      have hgs : gradSize (R.X u) 0 = ‖T'.pl.xiN 1 u‖ := by
        rw [Layer.gradSize_X_zero R u, ← hKin.xiN_eq u (hera u hu)]
      have hℓ1 : (T'.pl.P 1).gammaStar * (T'.pl.P 1).ell ≤ 1 := hℓ0.trans (min_le_left _ _)
      have hcoef : ∀ ij : Analysis.Idx (T'.pl.P 1).M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 →
          |R.Xt u ij| ≤ max KX 1 := by
        intro ij _
        have h1 : |R.Xt u ij| ≤ ‖R.Xt u‖ := by
          rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (R.Xt u) ij
        exact h1.trans ((hKX s hsO R hKin u hu).trans (le_max_left _ _))
      obtain ⟨hnl, hdev⟩ := Layer.phaseHyp_nonlin_of_polyJet (T'.pl.P 1).M (R.Xt u) (max KX 1) _
        hKX1.le hℓpos hℓ1 hcoef
      have h65 : 6.5 / T'.pl.psi0 1 ≤ (T'.pl.P 1).gammaStar := by
        change 6.5 / (T'.pl.P 1).psi0 ≤ 10 / (T'.pl.P 1).psi0
        exact div_le_div_of_nonneg_right (by norm_num) hψ0.1.le
      refine ⟨⟨hzero, ⟨R.Xt u, fun x ↦ rfl⟩, by rw [hgs]; exact hlo,
          by rw [hgs]; exact hhi.trans h65, ?_, ?_⟩,
        hγ1, by positivity, hℓpos, hℓ0⟩
      · intro j hj
        refine (hnl j hj).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hMfix, ← hK0def]
        have hℓe : 0 ≤ ((T'.pl.P 1).gammaStar * (T'.pl.P 1).ell) ^ (max (2 - j) 0) := by positivity
        have hKA : 0 ≤ K0 * max KX 1 := mul_nonneg hK0pos.le hKX1.le
        calc K0 * max KX 1 * ((T'.pl.P 1).gammaStar * (T'.pl.P 1).ell) ^ (max (2 - j) 0)
            ≤ 2 * (K0 * max KX 1) * ((T'.pl.P 1).gammaStar * (T'.pl.P 1).ell) ^ (max (2 - j) 0) :=
              mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hKA (by norm_num)) hℓe
          _ = 2 * K0 * max KX 1 * ((T'.pl.P 1).gammaStar * (T'.pl.P 1).ell) ^
              (max (2 - j) 0) := by ring
      · intro x hx
        refine (hdev x hx).trans (le_of_eq ?_)
        rw [hMfix, ← hK0def]
  · intro s' hs' u hu
    by_cases hum : u ≤ ms
    · by_cases hsm : s' ≤ ms
      · rw [hRPhi u hu s' hs', hplPhiFree u hu hum s' hs' hsm]
        exact ContinuousLinearMap.norm_id_le.trans hγ1
      · push Not at hsm
        have hmsS : ms ∈ Icc 0 s := ⟨hms0.le, hsm.le.trans hs'.2⟩
        have e : R.Phi u s' = R.Phi ms s' := by
          rw [hRPhi u hu s' hs', hRPhi ms hmsS s' hs', (hcocy s' hs' u hu).2.1,
              (hcocy s' hs' ms hmsS).2.1,
            hplPhiFree u hu hum 0 h0s hms0.le, hplPhiFree ms hmsS le_rfl 0 h0s hms0.le]
        rw [e]; exact hPhi' s' (hmsI s' hs' hsm.le) ms (hmsI ms hmsS le_rfl)
    · push Not at hum
      have hmsS : ms ∈ Icc 0 s := ⟨hms0.le, hum.le.trans hu.2⟩
      by_cases hsm : ms ≤ s'
      · exact hPhi' s' (hmsI s' hs' hsm) u (hmsI u hu hum.le)
      · push Not at hsm
        have e : R.Phi u s' = R.Phi u ms := by
          rw [hRPhi u hu s' hs', hRPhi u hu ms hmsS, (hcocy s' hs' u hu).2.1,
              (hcocy ms hmsS u hu).2.1,
            hplPhiFree s' hs' hsm.le 0 h0s hms0.le, hplPhiFree ms hmsS le_rfl 0 h0s hms0.le]
        rw [e]; exact hPhi' ms (hmsI ms hmsS le_rfl) u (hmsI u hu hum.le)
  · intro u hu
    rw [← hKin.xiN_eq u (hera u hu)]
    by_cases hum : u ≤ ms
    · have hx : T'.pl.xiN 1 u =
          e 0 := base_prefix_data_ring_aux_xiN1 T'.pl u (hfree u (hIfree u hu hum)).1
      rw [hx]
      have he : ‖(e 0 : R2)‖ = 1 := by simp [e]
      rw [he]
      refine ⟨?_, ?_⟩
      · have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
            (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        simpa using this
      · rw [le_div_iff₀ hψ0.1]; linarith only [hψ0.2]
    · push Not at hum
      exact hstretchM u hu hum

/-- The base shear is continuous when the steering angle is. -/
private theorem base_exists_cell_curv1_s_root_1_aux_Om0_cont {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (u : ℝ)
    (hu : 0 ≤ u) (hψc : ContinuousOn T'.pl.ψ (Icc 0 u)) : ContinuousOn T'.pl.Om0 (Icc 0 u) := by
  have hfun : T'.pl.Om0 = fun t' ↦ κc * T'.pl.base.A0 * ∫ τ in (0 : ℝ)..t',
      Real.sin (T'.pl.ψ τ) := rfl
  rw [hfun]
  have hint : IntegrableOn (fun τ ↦ Real.sin (T'.pl.ψ τ)) (uIcc 0 u) volume := by
    rw [uIcc_of_le hu]
    exact (Real.continuous_sin.comp_continuousOn hψc).integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
  rw [uIcc_of_le hu] at hprim
  exact continuousOn_const.mul hprim

/-- An integrand vanishing before the manoeuvre start has `|∫_s^t Ω| ≤ B L`. -/
private theorem base_exists_cell_curv1_s_root_1_aux_intOm {Ω : ℝ → ℝ} {u ms B L : ℝ} (hB : 0 ≤ B)
    (hL : 0 ≤ L) (hms : 0 ≤ ms)
    (huL : u ≤ ms + L) (hΩc : ContinuousOn Ω (Icc 0 u)) (hΩ : ∀ τ ∈ Icc 0 u, |Ω τ| ≤ B)
    (hΩ0 : ∀ τ ∈ Icc 0 u, τ ≤ ms → Ω τ = 0) {s t : ℝ} (hs : s ∈ Icc 0 u) (ht : t ∈ Icc 0 u) :
    |∫ τ in s..t, Ω τ| ≤ B * L := by
  have hI : ∀ x ∈ Icc 0 u, ∀ y ∈ Icc 0 u, IntervalIntegrable Ω volume x y := fun x hx y hy ↦
    (hΩc.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
  have seg : ∀ a c : ℝ, a ∈ Icc 0 u → c ∈ Icc 0 u → a ≤ c → ms ≤ a →
      |∫ τ in a..c, Ω τ| ≤ B * L := by
    intro a c ha hc hac hma
    have hsub : Icc a c ⊆ Icc 0 u := Icc_subset_Icc ha.1 hc.2
    have h1 : ‖∫ τ in a..c, Ω τ‖ ≤ B * |c - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro x hx
      rw [uIoc_of_le hac] at hx
      rw [Real.norm_eq_abs]
      exact hΩ x (hsub ⟨hx.1.le, hx.2⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hac)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hc.2]) hB)
  have key : ∀ a c : ℝ, a ∈ Icc 0 u → c ∈ Icc 0 u → a ≤ c → |∫ τ in a..c, Ω τ| ≤ B * L := by
    intro a c ha hc hac
    by_cases hma : ms ≤ a
    · exact seg a c ha hc hac hma
    push Not at hma
    set m := min c ms
    have ham : a ≤ m := le_min hac hma.le
    have hmc : m ≤ c := min_le_left _ _
    have hmI : m ∈ Icc 0 u := ⟨ha.1.trans ham, hmc.trans hc.2⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI a ha m hmI) (hI m hmI c hc)]
    have h1 : ∫ τ in a..m, Ω τ = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun x hx ↦ by
        rw [uIcc_of_le ham] at hx
        exact hΩ0 x ⟨ha.1.trans hx.1, hx.2.trans (hmc.trans hc.2)⟩ (hx.2.trans (min_le_right _ _)))]
      simp
    rw [h1, zero_add]
    by_cases hcm : c ≤ ms
    · have : m = c := min_eq_left hcm
      rw [this, intervalIntegral.integral_same, abs_zero]; positivity
    · push Not at hcm
      have : m = ms := min_eq_right hcm.le
      rw [this]
      exact seg ms c ⟨hms, hcm.le.trans hc.2⟩ hc hcm.le le_rfl
  rcases le_total s t with hst | hts
  · exact key s t hs ht hst
  · rw [intervalIntegral.integral_symm, abs_neg]; exact key t s ht hs hts

/-- On the base stage, with the node background gradient within `ε_D` of the rotation plus base
shear and `ε_D u ≤ δ`, the kinematic propagator is at most `(2 + F_m) exp(2(1 + F_m)² δ)`. -/
private theorem base_exists_cell_curv1_s_root_1_aux_deform {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (u t₁ εD Fm δ : ℝ)
    (R : Layer.NodeRecipeKin κc (T'.pl.P 1).M (T'.nbg 1 u)) (htIn : T'.pl.tIn 1 = 0) (hut : u ≤ t₁)
    (hεD0 : 0 ≤ εD) (hFm0 : 0 ≤ Fm) (hψd : ∀ t ∈ Icc 0 u, DifferentiableAt ℝ T'.pl.ψ t)
    (hΩc : ContinuousOn T'.pl.Om0 (Icc 0 u))
    (hFm : ∀ s ∈ Icc 0 u, ∀ t ∈ Icc 0 u, |∫ τ in s..t, T'.pl.Om0 τ| ≤ Fm)
    (hE : ∀ s ∈ Icc 0 t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD)
    (hεu : εD * u ≤ δ) :
    ∀ s ∈ Icc (T'.nbg 1 u).tIn (T'.nbg 1 u).τ, ∀ t ∈ Icc (T'.nbg 1 u).tIn (T'.nbg 1 u).τ,
      ‖R.Phi t s‖ ≤ (2 + Fm) * Real.exp (2 * (1 + Fm) ^ 2 * δ) := by
  have hBtIn : (T'.nbg 1 u).tIn = 0 := htIn
  have hBτ : (T'.nbg 1 u).τ = u := rfl
  intro s hsB t htB
  have hs : s ∈ Icc 0 u := by rw [hBtIn, hBτ] at hsB; exact hsB
  have ht : t ∈ Icc 0 u := by rw [hBtIn, hBτ] at htB; exact htB
  set Er : ℝ → (R2 →L[ℝ] R2) := fun τ ↦ (T'.nbg 1 u).D τ - ((deriv T'.pl.ψ τ) • Evolution.Jop +
      (T'.pl.Om0 τ) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ τ)))
        (perp (frameE2 (T'.pl.ψ τ)))) with hEr
  have hErb : ∀ τ ∈ Icc 0 u, ‖Er τ‖ ≤ εD := by
    intro τ hτ
    have e : (T'.nbg 1 u).D τ = (T'.nbg 1 t₁).D τ := by
      rw [(K0c_nbg_clamp T' 1 u τ hτ.2).1, (K0c_nbg_clamp T' 1 t₁ τ (hτ.2.trans hut)).1]
    simp only [hEr, e]
    exact hE τ ⟨hτ.1, hτ.2.trans hut⟩
  have hb := base_growing_Phi_ring_s_root_1_aux_flowpert (Φ := fun τ ↦ R.Phi τ s)
      (Er := Er) Evolution.Jop
    Evolution.Cof_deriv_along_aux_Jop_apply s hs hψd hΩc (R.flow.init s hsB) εD Fm hεD0 hFm0
    hErb (fun τ hτ ↦ hFm s hs τ hτ) (fun τ hτ ↦ by
      have h := R.flow.eqn s hsB τ (by rw [hBtIn, hBτ]; exact hτ)
      rw [hBtIn, hBτ] at h
      refine h.congr_deriv ?_
      congr 1
      simp only [hEr]; abel) t ht
  refine hb.trans ?_
  have h1 : 2 + |∫ τ in s..t, T'.pl.Om0 τ| ≤ 2 + Fm := by linarith [hFm s hs t ht]
  have h2 : Real.exp (2 * εD * (1 + Fm) ^ 2 * (u - 0)) ≤ Real.exp (2 * (1 + Fm) ^ 2 * δ) := by cas
  have h3 : 0 ≤ 2 + |∫ τ in s..t, T'.pl.Om0 τ| := by positivity
  calc (2 + |∫ τ in s..t, T'.pl.Om0 τ|) * Real.exp (2 * εD * (1 + Fm) ^ 2 * (u - 0))
      ≤ (2 + |∫ τ in s..t, T'.pl.Om0 τ|) * Real.exp (2 * (1 + Fm) ^ 2 * δ) :=
        mul_le_mul_of_nonneg_left h2 h3
    _ ≤ (2 + Fm) * Real.exp (2 * (1 + Fm) ^ 2 * δ) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)

/-- Curvature cell of the base run: for every time of the run there is a recipe of layer 1 with the
tower kinematics, the `L43` hypothesis and a bound `K_curv (1 + t₁)²` on the quadratic part of its
phase. -/
theorem base_exists_cell_curv1 (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (Pbg : ℝ) (hPbg : 1 ≤ Pbg) (N₀ A₀ : ℝ) :
    ∃ Kcurv : ℝ, 0 ≤ Kcurv ∧ ∀ (p : Tower.BaseParams), p.N0 = N₀ → p.A0 = A₀ → b.kapC * p.A0 = 1e5 →
    Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0 →
    3e4 ≤ p.N0 * g.r₀ → 2 ≤ p.firstFreeLength → ∀ (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ),
      T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ →
    ∀ (μδ ρ κδ Kφ : ℝ),
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
        T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c
          t₁ μδ ρ κδ Kφ →
        (∀ u ∈ Ioc (T'.pl.tIn 1) t₁, ∀ t ∈ Icc (T'.pl.tIn 1) u,
            (∀ i : ℕ, 2 ≤ i → i ≤ (T'.pl.P 1).M → Layer.hnormV i ((T'.nbg 1 u).U t) ≤ Pbg) ∧
            (∀ (m : Fin 2) (p q : ℕ), 2 ≤ p + q → p + q ≤ (T'.pl.P 1).M →
              |Analysis.vjet ((T'.nbg 1 u).U t) m p q| ≤ Pbg)) →
        ∀ u ∈ Ioc (T'.pl.tIn 1) t₁, ∃ R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 u),
          T'.IsKinOnRing 1 u R ∧ ∃ γ P Te C₂ : ℝ, Layer.KinBoundsHypRing R γ P Te ∧
            (∀ t ∈ Icc (T'.pl.tIn 1) u, Layer.hnorm ((R.Xt t).homog 2) ≤
              C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2) ∧
            C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2 ≤ Kcurv * (1 + t₁) ^ 2 := by
  set ϖ₀ : ℝ := 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1e5
  have hϖ₀ : 0 < ϖ₀ := by positivity
  have h4ϖ : 0 ≤ 4 / ϖ₀ := div_nonneg (by norm_num) hϖ₀.le
  set Fm : ℝ := 33 / 10 * Real.sqrt 1e5 * (4 / ϖ₀)
  have hFm0 : 0 ≤ Fm := by positivity
  set γ₀ : ℝ := (2 + Fm) * Real.exp (2 * (1 + Fm) ^ 2 * 1e-10) with hγ₀def
  have hγ₀1 : 1 ≤ γ₀ := by
    have h1 : 1 ≤ Real.exp (2 * (1 + Fm) ^ 2 * 1e-10) := Real.one_le_exp (by positivity)
    have h2 : (2 : ℝ) + Fm ≤ (2 + Fm) * Real.exp (2 * (1 + Fm) ^ 2 * 1e-10) :=
      le_mul_of_one_le_right (by linarith) h1
    linarith
  set M₀ : ℕ := ⌈1 / (1 / 80 : ℝ) ^ 2⌉₊
  have hC := Classical.choose_spec (Layer.exists_hnorm_Xt_homog_le M₀)
  set C2 : ℝ := Classical.choose (Layer.exists_hnorm_Xt_homog_le M₀) 2 with hC2def
  have hC20 : 0 ≤ C2 := hC.1 2
  refine ⟨C2 * γ₀ ^ 4 * Pbg ^ 2, by positivity, ?_⟩
  intro p _ _ _ _ _ _ T₀ Λ₁ hT₀ μδ ρ κδ Kφ T' c t₁ hF hbg u hu
  have hrun := hF.pre.run
  have hreg := hF.pre.regular
  have hB' := hF.pre.baseOK
  have ht00 : T₀.pl.t 0 = 0 := hT₀.t_zero
  have hmono : MonotoneOn T₀.pl.t {i | i ≤ 0} := by norm_num
  have h01 : 0 ≤ T₀.pl.tIn 1 := by change 0 ≤ T₀.pl.t 0; rw [ht00]
  have htIn : T'.pl.tIn 1 = 0 := hB'.t_zero
  have hu0 : 0 < u := by rw [← htIn]; exact hu.1
  have hut : u ≤ t₁ := hu.2
  have hβ : (T'.pl.P 1).β = 1 / 80 := hrun.2.1
  have hMeq : (T'.pl.P 1).M = M₀ := by unfold Layer.LayerParams.M; rw [hβ]
  have hbase : T'.pl.base = p := hrun.1.pl.base.trans hT₀.base
  have hA0 : b.kapC * T'.pl.base.A0 = 1e5 := hB'.normalisation
  have hms : T'.pl.manStart 1 = p.firstFreeLength / Real.sqrt (b.kapC * p.A0) := by
    rw [hB'.manStart1, hbase]
  have hϖ : T'.pl.varpiS 0 = ϖ₀ := by
    unfold Tower.TowerData.varpiS Tower.TowerData.psi0 LayerParams.psi0
    rw [chain_drive_man_budget_aux_Agrad0, hB'.steer1, hB'.units1, hB'.normalisation]
  have hms₀ : T₀.pl.manStart 1 = T'.pl.manStart 1 := by rw [hT₀.manStart, hms]
  have hms0 : 0 ≤ T'.pl.manStart 1 := by rw [← hms₀]; exact hT₀.manStart_pos.le
  have huL : u ≤ T'.pl.manStart 1 + 4 / ϖ₀ := by
    have h := hF.pre.horizon; rw [hϖ] at h; exact hut.trans h
  have hψ0 : ∀ τ, 0 ≤ τ → τ ≤ T'.pl.manStart 1 → T'.pl.ψ τ = 0 := fun τ h0 h ↦
    ((hF.pre.agree.1).1 τ (by rw [hms₀]; exact h)).symm.trans
      (hT₀.psi_zero τ ⟨h0, by rw [hms₀]; exact h⟩).1
  have hΩ0 : ∀ τ ∈ Icc 0 u, τ ≤ T'.pl.manStart 1 → T'.pl.Om0 τ = 0 := by
    intro τ hτ hτm
    change b.kapC * T'.pl.base.A0 * ∫ x in (0 : ℝ)..τ, Real.sin (T'.pl.ψ x) = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun x hx ↦ by
      rw [uIcc_of_le hτ.1] at hx
      change Real.sin (T'.pl.ψ x) = 0
      rw [hψ0 x hx.1 (hx.2.trans hτm), Real.sin_zero])]
    simp
  have hdiff : DifferentiableAt ℝ T'.pl.ψ u := (hF.dpsi_le u ⟨hu0.le, hut⟩).1
  have hrunu : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev u := by
    exact Tower.isPartialRun_restrict Kop hK χ₀ hχ η T₀ T' b 0 c t₁ u hrun
      hmono h01 ⟨by rw [ht00]; exact hu0.le, hut⟩ hdiff
  have hregu : T'.RunRegular 0 u := hreg.mono hut
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsmooth, -, -, -, -, hreal, -, -⟩ := id hrunu
  obtain ⟨R, hKin, -⟩ := hreal 1 le_rfl le_rfl
  have hwf : (T'.nbg 1 u).WellFormed :=
    (nbg_regular_along_run g b.kapC Pr Kop hK χ₀ hχ η b T₀ T' 0 c (1 / 80) _ _ u hrunu hregu
      1 le_rfl le_rfl hu.1).1
  have hBtIn : (T'.nbg 1 u).tIn = 0 := htIn
  have hBτ : (T'.nbg 1 u).τ = u := rfl
  obtain ⟨μbar, κbar, εD, -, -, hE, -, -, hεD0, -, -, -, -, -, -, hεD5⟩ := hF.pre.budget
  have hψd : ∀ t ∈ Icc 0 u, DifferentiableAt ℝ T'.pl.ψ t :=
    fun t ht ↦ (hF.dpsi_le t ⟨ht.1, ht.2.trans hut⟩).1
  have hΩc : ContinuousOn T'.pl.Om0 (Icc 0 u) :=
    base_exists_cell_curv1_s_root_1_aux_Om0_cont T' u hu0.le hsmooth.continuousOn
  have hΩb : ∀ τ ∈ Icc 0 u, |T'.pl.Om0 τ| ≤ 33 / 10 * Real.sqrt 1e5 := fun τ hτ ↦ by
    have h := hF.om0_le τ ⟨hτ.1, hτ.2.trans hut⟩; rw [hA0] at h; exact h
  have hFm : ∀ s ∈ Icc 0 u, ∀ t ∈ Icc 0 u, |∫ τ in s..t, T'.pl.Om0 τ| ≤ Fm := fun s hs t ht ↦
    base_exists_cell_curv1_s_root_1_aux_intOm (by positivity) h4ϖ hms0 huL hΩc hΩb hΩ0 hs ht
  have hεu : εD * u ≤ 1e-10 := by
    have hψ0 := hF.pre.psi0_pos
    have hψ1 := hF.pre.psi0_le
    have hσ : 0 ≤ Real.sqrt (b.kapC * T'.pl.base.A0) * t₁ :=
      mul_nonneg (Real.sqrt_nonneg _) (hu0.le.trans hut)
    have h1 : εD * u ≤ εD * t₁ := mul_le_mul_of_nonneg_left hut hεD0
    have h2 : εD * t₁ ≤ εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) :=
      le_mul_of_one_le_right (mul_nonneg hεD0 (hu0.le.trans hut)) (by linarith)
    have hsq : T'.pl.psi0 1 ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hψ0.le hψ1 2
    linarith [hεD5]
  have hdef : ∀ s ∈ Icc (T'.nbg 1 u).tIn (T'.nbg 1 u).τ, ∀ t ∈ Icc (T'.nbg 1 u).tIn (T'.nbg 1 u).τ,
      ‖R.Phi t s‖ ≤ γ₀ :=
    base_exists_cell_curv1_s_root_1_aux_deform T' u t₁ εD Fm 1e-10 R htIn hut hεD0 hFm0
      hψd hΩc hFm hE hεu
  have hL43 : Layer.KinBoundsHypRing R γ₀ Pbg t₁ :=
    { wf := hwf, deform := hdef, one_le_γ := hγ₀1,
      gauge := fun t ht ↦ (hbg u hu t (by rw [hBtIn, hBτ] at ht; rw [htIn]; exact ht)).1,
      gaugeJet := fun t ht ↦ (hbg u hu t (by rw [hBtIn, hBτ] at ht; rw [htIn]; exact ht)).2,
      one_le_P := hPbg,
      era := by change u - T'.pl.tIn 1 ≤ t₁; rw [htIn]; linarith }
  have hM2 : 2 ≤ (T'.pl.P 1).M :=
    row12_Ljets_ring_aux_M2 (T'.pl.P 1) (by rw [hβ]; norm_num) (by rw [hβ])
  have hC' := Classical.choose_spec (Layer.exists_hnorm_Xt_homog_le (T'.pl.P 1).M)
  refine ⟨R, hKin, γ₀, Pbg, t₁, Classical.choose (Layer.exists_hnorm_Xt_homog_le (T'.pl.P 1).M) 2,
      hL43, fun t ht ↦ ?_, ?_⟩
  · have h := hC'.2 b.kapC g (T'.nbg 1 u) R γ₀ Pbg t₁ hL43 t ht 2 hM2
    rw [show (2 : ℕ) ^ 2 = 4 from rfl] at h
    exact h
  · rw [hMeq, hC2def]; exact le_of_eq (by ring)

end EulerBlowup.Ring.Tower
