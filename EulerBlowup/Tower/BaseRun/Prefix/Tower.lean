/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import EulerBlowup.Layer.Stage.LayerForce
import EulerBlowup.TowerData.CentreWeight
import Mathlib.Analysis.Calculus.FDeriv.WithLp

public import EulerBlowup.Tower.BaseRun.RunFacts
import CAS.CEGA

/-!
# The prefix tower and its smoothness

The prefix of the base stage is a tower with layer parameters `prefixP1`, background `prefixBg` and
the kinematic recipe `prefixKin`, whose propagator is the hyperbolic rotation
`hypRot(√(κ_c A₀)(t - s))` (`prefixKin_prop`). The prefix tower is a base prefix
(`base_prefix_data_ring_aux_isPrefix`), its base layer fields do not depend on the gain `Λ₁`, and
above a frequency threshold its layer has the smoothness facts `PrefixSmoothFacts`
(`prefixSmoothFacts_ring`). The joint smoothness facts are stated as `PrefixJointFacts`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- Parameters of the first layer of the prefix: `β = 1/80`, gain `Λ₁`, steering `0.45/√2` and units
`κ_c A₀ = 10⁵`. -/
@[expose] def prefixP1 {g : RingGeom} (b : RingBaseParams g) (p : Tower.BaseParams) (Λ₁ : ℝ)
    (hnorm : b.kapC * p.A0 = 1e5) :
    Layer.LayerParams :=
  ⟨1 / 80, Λ₁, 0.45 / Real.sqrt 2, b.kapC * p.A0, by norm_num, le_rfl, by rw [hnorm]; norm_num⟩

/-- Background of the prefix: on `[0, L1free/√(κ_c A₀)]` there is no steering, velocity or
vorticity, the swirl is `Γ̄ + Gam0`, and the point stays at the origin. -/
@[expose]
def prefixBg {g : RingGeom} (Pr : Profiles) (b : RingBaseParams g) (p : Tower.BaseParams) :
    Layer.NodeBackground g :=
  { tIn := 0, τ := p.firstFreeLength / Real.sqrt (b.kapC * p.A0), ψ := fun _ ↦ 0, U := fun _ _ ↦ 0,
    Th := fun _ x ↦ b.GamBar x + b.Gam0 p Pr.f x, Om := fun _ _ ↦ 0, frame := 0, Xin :=
      0, hXin := Or.inl rfl,
    xc := fun _ ↦ 0 }

/-- The constant phase datum is a transported phase on the prefix background, which has no flow. -/
private theorem prefixKin_phase {g : RingGeom} (Pr : Profiles) (b : RingBaseParams g)
    (p : Tower.BaseParams) (M : ℕ) :
    Layer.IsTransportedPhase (prefixBg Pr b p).toBackground M (fun _ ↦
      Layer.phaseDatum (prefixBg Pr b p).toBackground M) := by
  refine ⟨fun t _ ↦ ?_, rfl⟩
  rw [show (prefixBg Pr b p).toBackground.U = fun _ _ ↦
      0 from rfl, Tower.baseKin_phase_aux_truncField_zero]
  exact hasDerivWithinAt_const _ _ _

/-- On the prefix background the kinematic propagator is the identity. -/
theorem prefixKin_flow {g : RingGeom} (Pr : Profiles) (b : RingBaseParams g)
    (p : Tower.BaseParams) :
    Layer.IsLinPropagator (fun t ↦ (prefixBg Pr b p).toBackground.D t)
      (Icc (prefixBg Pr b p).toBackground.tIn (prefixBg Pr b p).toBackground.τ)
      (fun _ _ ↦ ContinuousLinearMap.id ℝ R2) := by
  refine ⟨fun _ _ ↦ rfl, fun s _ t _ ↦ ?_⟩
  have hD : (prefixBg Pr b p).toBackground.D t = 0 := by
    unfold Layer.Background.D; rw [show (prefixBg Pr b p).toBackground.U = fun _ _ ↦ 0 from rfl];
        exact fderiv_const_apply _
  rw [hD, ContinuousLinearMap.zero_comp]
  exact hasDerivWithinAt_const _ _ _

/-- Near the centre the prefix swirl is `Γ̄₀ + Θ₀ sin(N₀ x₁)`. -/
private theorem prefixKin_prop_aux_Th_near {g : RingGeom} (Pr : Profiles) (b : RingBaseParams g)
    (p : Tower.BaseParams) :
    (fun x : R2 ↦ b.GamBar x + b.Gam0 p Pr.f x) =ᶠ[𝓝 (0 : R2)]
      (fun x : R2 ↦ b.Gbar0 + p.Theta0 * Real.sin (p.N0 * x 1)) := by
  have hr : 0 < min (g.R₀ / 2) (b.ell0 / 2) :=
    lt_min (by linarith [g.R₀_pos]) (by linarith [b.ell0_pos])
  filter_upwards [Metric.ball_mem_nhds (0 : R2) hr] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hx1 : ‖x‖ ≤ g.R₀ / 2 := le_of_lt (lt_of_lt_of_le hx (min_le_left _ _))
  have hx2 : ‖x‖ ≤ b.ell0 / 2 := le_of_lt (lt_of_lt_of_le hx (min_le_right _ _))
  have hη : b.η ‖x‖ = 1 := b.η_one _ hx1
  have hf : Pr.f (b.ell0⁻¹ • x) = 1 := by
    apply Pr.hf.eq_one
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr b.ell0_pos)]
    rw [inv_mul_le_iff₀ b.ell0_pos]; linarith
  simp only [Tower.RingBaseParams.GamBar, Tower.RingBaseParams.Gam0, hη, hf, mul_one]

/-- The swirl gradient at the centre of a background with the prefix swirl is `Θ₀ N₀ e₁`. -/
private theorem prefixKin_prop_aux_G {g : RingGeom} (Pr : Profiles) (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (B : Layer.NodeBackground g) (hTh : B.Th = fun _ x ↦ b.GamBar x + b.Gam0 p Pr.f x) (t : ℝ) :
    B.G t = (p.Theta0 * p.N0) • e 1 := by
  have h1 : HasFDerivAt (fun x : R2 ↦ x 1) (EuclideanSpace.proj (𝕜 := ℝ)
      (1 : Fin 2) : R2 →L[ℝ] ℝ) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt
  have hf : HasFDerivAt (fun x : R2 ↦ b.Gbar0 + p.Theta0 * Real.sin (p.N0 * x 1))
      (p.Theta0 • Real.cos (p.N0 * (0 : R2) 1) • p.N0 •
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ)) 0 :=
    (((h1.const_mul p.N0).sin).const_mul p.Theta0).const_add b.Gbar0
  have hfd : fderiv ℝ (B.Th t) 0 = p.Theta0 • Real.cos (p.N0 * (0 : R2) 1) • p.N0 •
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ) := by
    rw [hTh, (prefixKin_prop_aux_Th_near Pr b p).fderiv_eq, hf.fderiv]
  have hpd : ∀ i : Fin 2, pd i (B.Th t) 0 = (p.Theta0 * p.N0) * (e i : R2) 1 := by
    intro i
    unfold pd; rw [hfd]
    simp; ring
  unfold Layer.Background.G
  rw [hpd 0, hpd 1]
  ext i; fin_cases i <;> simp [e]

/-- With frame and entry 0, the normalised wave vector of the phase datum is `e₀`. -/
private theorem prefixKin_prop_aux_xiNR {g : RingGeom} (B : Layer.NodeBackground g)
    (hfr : B.frame = 0)
    (hXin : B.Xin = 0)
    (M : ℕ) (hM : 1 ≤ M) (t : ℝ) :
    Layer.xiN (fun _ ↦ Layer.phaseDatum B.toBackground M) t = e 0 := by
  have hseed : B.toBackground.seedDir = e 0 := by
    unfold Layer.Background.seedDir Layer.Background.e1' Layer.Background.e2'
    rw [show B.toBackground.frame = 0 from hfr, show B.toBackground.Xin = 0 from hXin]
    simp [Layer.frameE1, e]
  unfold Layer.xiN Layer.phaseDatum
  rw [hseed]
  unfold Analysis.Poly.linVec
  rw [Analysis.jet_linForm, Analysis.jet_linForm]
  ext i; fin_cases i <;> simp [e, hM]

/-- A background whose point stays at the origin has zero stretching rate. -/
private theorem prefixKin_prop_aux_mu {g : RingGeom} (B : Layer.NodeBackground g)
    (hxc : B.xc = fun _ ↦ 0) (t : ℝ) :
    B.mu t = 0 := by
  unfold Layer.NodeBackground.mu RingGeom.mu nodeVel
  rw [hxc]
  have : derivWithin (fun _ : ℝ ↦ (0 : R2)) (Ici 0) t = 0 := congrFun (derivWithin_const _ _) t
  rw [this]; simp

/-- On the prefix background the amplitude coefficients are `a = b = 1` and the rate is
`σ = √(κ A₀)`. -/
private theorem prefixKin_prop_aux_coef {g : RingGeom} (Pr : Profiles) (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (B : Layer.NodeBackground g) (hTh : B.Th = fun _ x ↦ b.GamBar x + b.Gam0 p Pr.f x)
    (hfr : B.frame = 0) (hXin : B.Xin = 0) (M : ℕ) (hM : 1 ≤ M) (κ t : ℝ) :
    Layer.aCoef B.toBackground (fun _ ↦ Layer.phaseDatum B.toBackground M) t = 1 ∧
    Layer.bCoef (fun _ ↦ Layer.phaseDatum B.toBackground M) t = 1 ∧
    B.toBackground.sigma κ = Real.sqrt (κ * p.A0) := by
  have hN0 := p.N0_pos
  have hA0 : 0 < p.A0 := lt_of_lt_of_le one_pos p.A0_ge
  have hΘN : p.Theta0 * p.N0 = -p.A0 := by unfold Tower.BaseParams.Theta0; field_simp
  have hG : ∀ s, B.toBackground.G s = (-p.A0) • e 1 := fun s ↦ by
    rw [show B.toBackground.G s = B.G s from rfl, prefixKin_prop_aux_G Pr b p B hTh, hΘN]
  have hAflat : B.toBackground.Aflat = p.A0 := by
    unfold Layer.Background.Aflat; rw [hG, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hA0]
    simp [e, PiLp.norm_single]
  refine ⟨?_, ?_, ?_⟩
  · unfold Layer.aCoef
    rw [prefixKin_prop_aux_xiNR B hfr hXin M hM, hG, hAflat]
    have h1 : inner ℝ (Layer.perp (e 0 : R2)) ((-p.A0) • (e 1 : R2)) = -p.A0 := by
      simp [Layer.perp, e, inner_smul_right]
    have h2 : ‖(e 0 : R2)‖ = 1 := by simp [e, PiLp.norm_single]
    rw [h1, h2]; field_simp
  · unfold Layer.bCoef; rw [prefixKin_prop_aux_xiNR B hfr hXin M hM]; simp [e]
  · unfold Layer.Background.sigma; rw [hAflat]

/-- On the prefix background the amplitude propagator is the hyperbolic rotation
`hypRot(√(κ_c A₀)(t - s))`. -/
private theorem prefixKin_prop {g : RingGeom} (Pr : Profiles) (b : RingBaseParams g)
    (p : Tower.BaseParams) (M : ℕ) (hM : 1 ≤ M) :
    Layer.IsLinPropagator
      (fun t ↦ Layer.ampGenRing
        ((prefixBg Pr b p).toBackground.sigma b.kapC *
          Layer.aCoef (prefixBg Pr b p).toBackground (fun _ ↦
            Layer.phaseDatum (prefixBg Pr b p).toBackground M) t)
        ((prefixBg Pr b p).toBackground.sigma b.kapC *
          Layer.bCoef (fun _ ↦ Layer.phaseDatum (prefixBg Pr b p).toBackground M) t)
        ((prefixBg Pr b p).mu t))
      (Icc (prefixBg Pr b p).toBackground.tIn (prefixBg Pr b p).toBackground.τ)
      (fun t s ↦ Tower.hypRot (Real.sqrt (b.kapC * p.A0) * (t - s))) := by
  refine ⟨fun s _ ↦ ?_, fun s _ t _ ↦ ?_⟩
  · rw [sub_self, mul_zero, Tower.base_prefix_aux_hypRot_zero]
  · obtain ⟨ha, hb, hσ⟩ := prefixKin_prop_aux_coef Pr b p (prefixBg Pr b p) rfl rfl
        rfl M hM b.kapC t
    rw [ha, hb, hσ, prefixKin_prop_aux_mu (prefixBg Pr b p) rfl, mul_one]
    have : Layer.ampGenRing (Real.sqrt (b.kapC * p.A0)) (Real.sqrt (b.kapC * p.A0)) 0 =
        (Real.sqrt (b.kapC * p.A0) • Layer.ampGen 1 1) := by
      ext v i
      fin_cases i <;> simp [Layer.ampGenRing, Layer.ampGen, e] <;> ring
    rw [this]
    exact (Tower.baseKin_prop_aux_hypRot _ s t).hasDerivWithinAt

/-- The first prefix layer has jet order `M ≥ 1`. -/
theorem prefixP1_M_pos {g : RingGeom} (b : RingBaseParams g) (p : Tower.BaseParams) (Λ₁ : ℝ)
    (hnorm : b.kapC * p.A0 = 1e5) :
    1 ≤ (prefixP1 b p Λ₁ hnorm).M := by
  unfold Layer.LayerParams.M prefixP1; exact Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (by norm_num)).ne'

/-- The kinematic recipe of the prefix: constant phase datum, identity propagator, the amplitude
coefficients of the prefix background, and the hyperbolic rotation as amplitude propagator. -/
@[expose] def prefixKin {g : RingGeom} (Pr : Profiles) (b : RingBaseParams g) (p : Tower.BaseParams)
    (P : Layer.LayerParams) (hM : 1 ≤ P.M) :
    Layer.NodeRecipeKin b.kapC P.M (prefixBg Pr b p) :=
  ⟨fun _ ↦ Layer.phaseDatum (prefixBg Pr b p).toBackground P.M, fun _ _ ↦
    ContinuousLinearMap.id ℝ R2,
    fun t ↦ Layer.aCoef (prefixBg Pr b p).toBackground (fun _ ↦
      Layer.phaseDatum (prefixBg Pr b p).toBackground P.M) t,
    fun t ↦ Layer.bCoef (fun _ ↦ Layer.phaseDatum (prefixBg Pr b p).toBackground P.M) t,
    fun t s ↦ Tower.hypRot (Real.sqrt (b.kapC * p.A0) * (t - s)),
    (by exact prefixKin_phase Pr b p P.M), prefixKin_flow Pr b p,
    (by exact prefixKin_prop Pr b p P.M hM)⟩

/-- Smoothness of the prefix layer: at each time of the prefix window its swirl and vorticity layers
are `C^∞` and its velocity layer is `C^∞` on the half-plane. -/
def PrefixSmoothFacts {g : RingGeom} (Kop : KOp) (Pr : Profiles) (χ₀ : R2 → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams)
    (Λ₁ : ℝ) (hnorm : b.kapC * p.A0 = 1e5) : Prop :=
  ∀ t ∈ Icc 0 (p.firstFreeLength / Real.sqrt (b.kapC * p.A0)),
    ContDiff ℝ ∞ (Layer.gamLayer Pr (prefixP1 b p Λ₁ hnorm)
      (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) p.N0 t) ∧
    ContDiff ℝ ∞ (Layer.omegaLayerR Pr (prefixP1 b p Λ₁ hnorm)
      (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) p.N0 χ₀ t) ∧
    ContDiffOn ℝ ∞ (Layer.vLayer Kop Pr (prefixP1 b p Λ₁ hnorm)
      (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) p.N0 χ₀ t)
        (Layer.halfPlaneN g 0)

/-- Joint smoothness of the prefix layer in time and space on the prefix window, with vorticity an
admissible source for the velocity law. -/
@[expose]
def PrefixJointFacts {g : RingGeom} (Kop : KOp) (Pr : Profiles) (χ₀ : R2 → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams) (Λ₁ : ℝ) (hnorm : b.kapC * p.A0 = 1e5) : Prop :=
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Layer.gamLayer Pr (prefixP1 b p Λ₁ hnorm)
      (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) p.N0 z.1 z.2)
      (Icc 0 (p.firstFreeLength / Real.sqrt (b.kapC * p.A0)) ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Layer.omegaLayerR Pr (prefixP1 b p Λ₁ hnorm)
      (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) p.N0 χ₀ z.1 z.2)
      (Icc 0 (p.firstFreeLength / Real.sqrt (b.kapC * p.A0)) ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Layer.vLayer Kop Pr (prefixP1 b p Λ₁ hnorm)
      (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) p.N0 χ₀ z.1 z.2)
      (Icc 0 (p.firstFreeLength / Real.sqrt (b.kapC * p.A0)) ×ˢ Layer.halfPlaneN g 0) ∧
    ∀ t ∈ Icc 0 (p.firstFreeLength / Real.sqrt (b.kapC * p.A0)),
      Ring3D.AdmSrc g.r₀ (Layer.omegaLayerR Pr (prefixP1 b p Λ₁ hnorm)
        (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) p.N0 χ₀ t)

/-- The prefix tower: the base layer is the planar base wave read around the centre `xc`, layer 1 is
the prefix recipe layer, all phases are `x₀`, the propagators are the identity and the hyperbolic
rotation, and there is no steering and all nodes are at the origin. -/
@[expose] noncomputable def basePrefixTower (g : RingGeom) (Pr : Profiles)
    (Kop : KOp) (χ₀ : R2 → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5) (Λ₁ : ℝ)
    (xc : ℝ → R2) :
    TowerData g b.kapC Pr :=
    { pl :=
        { base := p, P := fun m ↦ if m = 0 then prefixP1 b p 0 hnorm else prefixP1 b p Λ₁ hnorm,
           t := fun m ↦ if m = 0 then 0 else p.firstFreeLength / Real.sqrt (b.kapC * p.A0) + 1,
           manStart := fun _ ↦ p.firstFreeLength / Real.sqrt (b.kapC * p.A0),
          ψ := fun _ ↦ 0, Dsel := fun _ ↦ 0,
          θL :=
            fun m t x ↦
                if m =
                0 then p.Theta0 * Real.sin (p.N0 * (x + xc t) 1) * Pr.f (b.ell0⁻¹ • (x + xc t))
            else if m =
                  1 then
                  Layer.gamLayer Pr (prefixP1 b p Λ₁ hnorm)
                      (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm)
                    (prefixP1_M_pos b p Λ₁ hnorm)) p.N0 t (x + xc t) else 0,
          omL := fun m t x ↦ if m =
              1 then Layer.omegaLayerR Pr (prefixP1 b p Λ₁ hnorm) (prefixKin Pr b p
                      (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) p.N0 χ₀ t (x +
                      xc t) else 0,
          uL :=
            fun m t x ↦
                if m =
                1 then Layer.vLayer Kop Pr (prefixP1 b p Λ₁ hnorm) (prefixKin Pr b p
                        (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) p.N0 χ₀ t (x +
                        xc t) else 0,
          X := fun _ _ x ↦ x 0, Phi := fun _ _ _ ↦ ContinuousLinearMap.id ℝ R2,
          Rhat := fun _ t s ↦ Tower.hypRot (Real.sqrt (b.kapC * p.A0) * (t - s)) },
      GamBar := b.GamBar, vSt := fun _ _ ↦ 0, omSt := fun _ _ ↦ 0, xc := xc, node := fun _ _ ↦ 0 }

/-- A zero steering angle has zero derivative. -/
private theorem base_prefix_data_ring_aux_deriv_psi {κ : ℝ} {Pr : Profiles}
    (T : BoussinesqBlowup.Tower.TowerData κ Pr)
    (hψ : T.ψ = fun _ ↦ 0) (t : ℝ) : deriv T.ψ t = 0 := by cas

/-- With zero steering angle the normalised wave vector of the base layer is `e₁`. -/
private theorem base_prefix_data_ring_aux_xiN0 {κ : ℝ} {Pr : Profiles}
    (T : BoussinesqBlowup.Tower.TowerData κ Pr)
    (hψ : T.ψ = fun _ ↦ 0) (t : ℝ) : T.xiN 0 t = e 1 := by
  unfold Tower.TowerData.xiN; rw [ite_eq_left rfl, hψ]; simp [frameE2]

/-- With phase `x₀` for layer 1 its normalised wave vector is `e₀`. -/
theorem base_prefix_data_ring_aux_xiN1 {κ : ℝ} {Pr : Profiles}
    (T : BoussinesqBlowup.Tower.TowerData κ Pr) (t : ℝ)
    (hX : ∀ x, T.X 1 t x = x 0) : T.xiN 1 t = e 0 := by
  unfold Tower.TowerData.xiN
  rw [ite_eq_right (by norm_num)]
  have hfun : T.X 1 t = fun x : R2 ↦ x 0 := funext hX
  rw [hfun]
  have hproj : (fun x : R2 ↦ x 0) = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ) := by
    funext x; simp
  have h0 : pd 0 (fun x : R2 ↦ x 0) 0 = 1 := by
    unfold pd; rw [hproj, ContinuousLinearMap.fderiv]; simp [e]
  have h1 : pd 1 (fun x : R2 ↦ x 0) 0 = 0 := by
    unfold pd; rw [hproj, ContinuousLinearMap.fderiv]; simp [e]
  rw [h0, h1]; simp

/-- On the prefix the child slope vanishes. -/
private theorem base_prefix_data_ring_aux_childC {κ : ℝ} {Pr : Profiles}
    (T : BoussinesqBlowup.Tower.TowerData κ Pr)
    (hψ : T.ψ = fun _ ↦ 0) (hX : ∀ t x, T.X 1 t x = x 0) (t : ℝ) : T.childC 0 t = 0 := by
  unfold Tower.TowerData.childC
  rw [base_prefix_data_ring_aux_xiN1 T t (hX t), base_prefix_data_ring_aux_xiN0 T hψ]
  simp [e, EuclideanSpace.inner_single_left]

/-- On the prefix the level `⟪ξ₁^⊥, ξ₀⟫` is 1. -/
private theorem base_prefix_data_ring_aux_khat {κ : ℝ} {Pr : Profiles}
    (T : BoussinesqBlowup.Tower.TowerData κ Pr)
    (hψ : T.ψ = fun _ ↦ 0) (hX : ∀ t x, T.X 1 t x = x 0) (t : ℝ) :
    inner ℝ (Layer.perp (T.xiN 1 t)) (T.xiN 0 t) = 1 := by
  rw [base_prefix_data_ring_aux_xiN1 T t (hX t), base_prefix_data_ring_aux_xiN0 T hψ]
  simp [Layer.perp, e]

/-- With zero steering angle the base shear vanishes. -/
private theorem base_prefix_data_ring_aux_Om0 {κ : ℝ} {Pr : Profiles}
    (T : BoussinesqBlowup.Tower.TowerData κ Pr)
    (hψ : T.ψ = fun _ ↦ 0) (t : ℝ) : T.Om0 t = 0 := by
  unfold Tower.TowerData.Om0; rw [hψ]; simp

/-- With zero steering angle the base strain vanishes. -/
private theorem base_prefix_data_ring_aux_Strue0 {κ : ℝ} {Pr : Profiles}
    (T : BoussinesqBlowup.Tower.TowerData κ Pr)
    (hψ : T.ψ = fun _ ↦ 0) (t : ℝ) : T.Strue 0 t = 0 := by
  have hD : T.Dlt 0 t = 0 := by
    unfold Tower.TowerData.Dlt Layer.Background.D
    have hU : (T.bg 0 t).U t = fun _ ↦ (0 : R2) := by
      funext x
      change T.Ult 0 (min t t) x = 0
      unfold Tower.TowerData.Ult Tower.TowerData.uSt
      rw [base_prefix_data_ring_aux_deriv_psi T hψ]; simp
    rw [hU]; exact fderiv_const_apply _
  unfold Tower.TowerData.Strue
  rw [hD, base_prefix_data_ring_aux_deriv_psi T hψ]; simp

/-- With the hyperbolic rotation as amplitude propagator, the growth and drive of layer 1 are
`cosh(σ t)` and `sinh(σ t)`. -/
private theorem base_prefix_data_ring_aux_growth {κ : ℝ} {Pr : Profiles}
    (T : BoussinesqBlowup.Tower.TowerData κ Pr) (σ : ℝ)
    (ht0 : T.t 0 = 0) (hR : ∀ t s, T.Rhat 1 t s = Tower.hypRot (σ * (t - s))) (t : ℝ) :
    T.growth 1 t = Real.cosh (σ * t) ∧ T.whatD 1 t = Real.sinh (σ * t) := by
  unfold Tower.TowerData.growth Tower.TowerData.whatD Tower.TowerData.tIn
  rw [show (1 - 1 : ℕ) = 0 from rfl, ht0, hR, sub_zero, Tower.base_prefix_aux_hypRot_apply]
  constructor <;> simp [e]

/-- With steering `0.45/√2` and units `10⁵`, `0 < ψ₀(1) ≤ 1`. -/
private theorem base_prefix_data_ring_aux_psi0 {κ : ℝ} {Pr : Profiles}
    (T : BoussinesqBlowup.Tower.TowerData κ Pr)
    (hst : (T.P 1).steer = 0.45 / Real.sqrt 2) (ha : (T.P 1).aPrev = 1e5) :
    0 < T.psi0 1 ∧ T.psi0 1 ≤ 1 := by
  unfold Tower.TowerData.psi0 Layer.LayerParams.psi0
  rw [hst, ha]
  have h2 : 1 ≤ Real.sqrt 2 := by norm_num
  have hr : (0 : ℝ) < (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hs : 0 < 0.45 / Real.sqrt 2 := by positivity
  have hs1 : 0.45 / Real.sqrt 2 ≤ 1 := by cega
  exact ⟨mul_pos hs hr, by nlinarith⟩

/-- The steering schedule of layer 1 is `0.45/√2`. -/
private theorem base_prefix_data_ring_aux_steerSched {κ : ℝ} {Pr : Profiles}
    (T : BoussinesqBlowup.Tower.TowerData κ Pr) :
    T.steerSched 1 = 0.45 / Real.sqrt 2 := by rfl

/-- With frame and entry 0 the phase datum evaluates to `x₀`. -/
private theorem base_prefix_data_ring_aux_evalDatum {g : RingGeom} (B : Layer.NodeBackground g)
    (hfr : B.frame = 0) (hXin : B.Xin = 0)
    (M : ℕ) (hM : 1 ≤ M) (x : R2) :
    Analysis.Poly.eval (Layer.phaseDatum B.toBackground M) x = x 0 := by
  have hseed : B.toBackground.seedDir = e 0 := by
    unfold Layer.Background.seedDir Layer.Background.e1' Layer.Background.e2'
    rw [show B.toBackground.frame = 0 from hfr, show B.toBackground.Xin = 0 from hXin]
    simp [Layer.frameE1, e]
  unfold Layer.phaseDatum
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

/-- A background whose point stays at the origin has zero accumulated stretching. -/
private theorem base_prefix_data_ring_aux_imu {g : RingGeom} (B : Layer.NodeBackground g)
    (hxc : B.xc = fun _ ↦ 0) (t : ℝ) :
    B.imu t = 0 := by
  unfold Layer.NodeBackground.imu
  have : B.mu = fun _ ↦ 0 := funext (prefixKin_prop_aux_mu B hxc)
  rw [this]; simp

/-- On a background with the prefix swirl and point at the origin the effective buoyancy is
`b.kapC`. -/
private theorem base_prefix_data_ring_aux_kappaC {g : RingGeom} (Pr : Profiles)
    (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (B : Layer.NodeBackground g) (hTh : B.Th = fun _ x ↦ b.GamBar x + b.Gam0 p Pr.f x)
    (hxc : B.xc = fun _ ↦ 0) (t : ℝ) :
    B.kappaC t = b.kapC := by
  unfold Layer.NodeBackground.kappaC Layer.NodeBackground.GamC Layer.NodeBackground.rc RingGeom.rc
  rw [hTh, hxc]
  have hη : b.η ‖(0 : R2)‖ = 1 := b.η_one _ (by simp; linarith [g.R₀_pos])
  simp only [Tower.RingBaseParams.GamBar, Tower.RingBaseParams.Gam0, hη]
  unfold Tower.RingBaseParams.kapC kappa0 RingGeom.rad Ring3D.rr
  simp

/-- Kinematic facts of the prefix recipe: phase `x₀`, conjugated propagator the hyperbolic rotation,
normalised wave vector `e₀`, exact site coefficients, and growth and drive `cosh` and `sinh` of
`√(κ_c A₀)(t - t_in)`. -/
theorem base_prefix_data_ring_aux_kinfacts {g : RingGeom} (Pr : Profiles)
    (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (P : Layer.LayerParams) (hM : 1 ≤ P.M)
    (B : Layer.NodeBackground g) (hTh : B.Th = fun _ x ↦ b.GamBar x + b.Gam0 p Pr.f x)
    (hfr : B.frame = 0) (hXin : B.Xin = 0) (hxc : B.xc = fun _ ↦ 0)
    (R : Layer.NodeRecipeKin b.kapC P.M B)
    (hXt : R.Xt = fun _ ↦ Layer.phaseDatum B.toBackground P.M)
    (hAd : R.ad = fun t ↦ Layer.aCoef B.toBackground (fun _ ↦
      Layer.phaseDatum B.toBackground P.M) t)
    (hBd : R.bd = fun t ↦ Layer.bCoef (fun _ ↦ Layer.phaseDatum B.toBackground P.M) t)
    (hRh : R.Rhat = fun t s ↦ Tower.hypRot (Real.sqrt (b.kapC * p.A0) * (t - s))) :
    (∀ t x, R.X t x = x 0) ∧
      (∀ t s, R.Rtil t s = Tower.hypRot (Real.sqrt (b.kapC * p.A0) * (t - s))) ∧
      (∀ t, R.xiN t = e 0) ∧ Layer.ExactSiteCoeffs P R ∧
      (∀ t, R.growth t = Real.cosh (Real.sqrt (b.kapC * p.A0) * (t - B.tIn))) ∧
      (∀ t, R.whatD t = Real.sinh (Real.sqrt (b.kapC * p.A0) * (t - B.tIn))) := by
  refine ⟨fun t x ↦ ?_, fun t s ↦ ?_, fun t ↦ ?_, fun t _ ↦ ⟨?_, ?_⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · unfold Layer.NodeRecipeKin.X; rw [hXt]; exact base_prefix_data_ring_aux_evalDatum B
        hfr hXin P.M hM x
  · unfold Layer.NodeRecipeKin.Rtil
    rw [hRh, base_prefix_data_ring_aux_imu B hxc, base_prefix_data_ring_aux_imu B hxc, neg_zero,
        Real.exp_zero, one_smul]
    have hid : (EuclideanSpace.proj (0 : Fin 2)).smulRight (e 0 : R2) +
        (EuclideanSpace.proj (1 : Fin 2)).smulRight (e 1 : R2) = ContinuousLinearMap.id ℝ R2 := by
      ext v i; fin_cases i <;> simp [e]
    rw [hid, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  · unfold Layer.NodeRecipeKin.xiN; rw [hXt]; exact prefixKin_prop_aux_xiNR B hfr hXin P.M hM t
  · change R.ad t = Layer.aCoef B.toBackground R.Xt t
    rw [hAd, hXt]
  · change b.kapC * R.bd t = B.kappaC t * Layer.bCoef R.Xt t
    rw [hBd, hXt, base_prefix_data_ring_aux_kappaC Pr b p B hTh hxc]
  · unfold Layer.NodeRecipeKin.growth; rw [hRh, Tower.base_prefix_aux_hypRot_apply]; simp [e]
  · unfold Layer.NodeRecipeKin.whatD; rw [hRh, Tower.base_prefix_aux_hypRot_apply]; simp [e]

/-- Recipes on equal backgrounds have the same layer fields, drive, shear and node path. -/
private theorem base_prefix_data_ring_aux_transport {κ : ℝ} {g : RingGeom}
    {B B' : Layer.NodeBackground g} (h : B' = B)
    (Pr : Profiles) (P : Layer.LayerParams) (R : Layer.NodeRecipeKin κ P.M B) :
    ∃ R' : Layer.NodeRecipeKin κ P.M B', (∀ t x, R'.X t x = R.X t x) ∧
    (∀ t s, R'.Phi t s = R.Phi t s) ∧
      (∀ t s, R'.Rtil t s = R.Rtil t s) ∧ (∀ t, R'.xiN t = R.xiN t) ∧
      (Layer.ExactSiteCoeffs P R → Layer.ExactSiteCoeffs P R') ∧
      (∀ (Kop : KOp) (Nprev : ℝ) (χ₀ : R2 → ℝ) (t : ℝ),
        Layer.gamLayer Pr P R' Nprev t = Layer.gamLayer Pr P R Nprev t ∧
        Layer.omegaLayerR Pr P R' Nprev χ₀ t = Layer.omegaLayerR Pr P R Nprev χ₀ t ∧
        Layer.vLayer Kop Pr P R' Nprev χ₀ t = Layer.vLayer Kop Pr P R Nprev χ₀ t) ∧
      (∀ t, R'.whatD t = R.whatD t) ∧
      (∀ (N : ℝ) (Nprev : ℝ) (θ t : ℝ),
        R'.Omega N (Layer.ramp Pr B' Nprev) θ t = R.Omega N (Layer.ramp Pr B Nprev) θ t) ∧
      (∀ t, B'.xc t = B.xc t) := by
  subst h
  exact ⟨R, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, id, fun _ _ _ _ ↦
      ⟨rfl, rfl, rfl⟩,
    fun _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- The velocity law sends the zero vorticity to the zero velocity on the half-plane. -/
private theorem base_prefix_data_ring_aux_K0 {g : RingGeom} (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) :
    ∀ y ∈ g.halfPlane, Kop (fun _ ↦ (0 : ℝ)) y = 0 := by
  intro y hy
  have hadm : Ring3D.AdmSrc g.r₀ (fun _ : R2 ↦ (0 : ℝ)) := by
    refine ⟨contDiff_const,
        (show HasCompactSupport (fun _ : R2 ↦ (0 : ℝ)) from HasCompactSupport.zero), ?_⟩
    rw [show (fun _ : R2 ↦ (0 : ℝ)) = 0 from rfl, tsupport_zero]; exact Set.empty_subset _
  have h := hK.rep (fun _ ↦ (0 : ℝ)) hadm y hy
  have hL : (fun y : R2 ↦ -((Ring3D.rr g.r₀ y)⁻¹ * Ring3D.Lop g.r₀ (fun _ ↦ (0 : ℝ)) y)) =
      fun _ ↦ 0 := by
    funext z
    have h1 : ∀ i : Fin 2, pd i (fun _ : R2 ↦ (0 : ℝ)) = fun _ ↦ 0 := fun i ↦ by
      funext w; unfold pd; simp
    simp [Ring3D.Lop, h1, pd]
  rw [hL] at h
  rw [h]
  simp [Ring3D.streamVel, perpGrad_zero]

/-- The prefix tower is a base prefix: with the smoothness facts of the prefix layer and a centre
that starts at 0, is constant on the prefix window and stays within `ρ`, the prefix tower satisfies
`IsBasePrefixRing`. -/
theorem base_prefix_data_ring_aux_isPrefix (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (p : Tower.BaseParams)
    (hnorm : b.kapC * p.A0 = 1e5) (hN0 : Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0)
    (hN0r : 3e4 ≤ p.N0 * g.r₀)
    (hL : 2 ≤ p.firstFreeLength) (Λ₁ : ℝ) (ρ : ℝ)
    (hS : PrefixSmoothFacts Kop Pr χ₀ b p Λ₁ hnorm) (xc : ℝ → R2)
    (hneg : ∀ t : ℝ, t ≤ 0 → xc t = 0)
    (hxcd : ∀ t : ℝ, 0 ≤ t → DifferentiableWithinAt ℝ xc (Ici 0) t)
    (hxcC1 : ContinuousOn (fun t ↦ derivWithin xc (Ici 0) t) (Ici 0))
    (hode : ∀ t ∈ Icc 0 (p.firstFreeLength / Real.sqrt (b.kapC * p.A0)),
      HasDerivWithinAt xc (0 : R2) (Ici 0) t ∧ xc t ∈ closedBall (0 : R2) ρ) :
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ xc).IsBasePrefixRing
      (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ := by
  have hxc0 : xc 0 = 0 := by aesop
  have hA0 : 0 < p.A0 := lt_of_lt_of_le one_pos p.A0_ge
  have hκA : 0 < b.kapC * p.A0 := by rw [hnorm]; norm_num
  set σ₀ : ℝ := Real.sqrt (b.kapC * p.A0) with hσ₀
  have hσ : 0 < σ₀ := Real.sqrt_pos.mpr hκA
  set τ : ℝ := p.firstFreeLength / σ₀
  have hτ : 0 < τ := div_pos p.firstFreeLength_pos hσ
  let P1 : Layer.LayerParams := prefixP1 b p Λ₁ hnorm
  have hM : 1 ≤ P1.M := prefixP1_M_pos b p Λ₁ hnorm
  let B₀ : Layer.NodeBackground g := prefixBg Pr b p
  let R₀ : Layer.NodeRecipeKin b.kapC P1.M B₀ := prefixKin Pr b p P1 hM
  have hRPhi : ∀ t s, R₀.Phi t s = ContinuousLinearMap.id ℝ R2 := fun _ _ ↦ rfl
  obtain ⟨hRX, hRRtil, hRxiN, hRex, _, hRwhatD⟩ :=
    base_prefix_data_ring_aux_kinfacts Pr b p P1 hM B₀ rfl rfl rfl rfl R₀ rfl rfl rfl rfl
  have hodeZ : ∀ t ∈ Icc 0 (p.firstFreeLength / Real.sqrt (b.kapC * p.A0)),
      HasDerivWithinAt xc (0 : R2) (Ici 0) t :=
    fun t ht ↦ (hode t ht).1
  let T₀ : TowerData g b.kapC Pr := basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ xc
  have hψ : T₀.pl.ψ = fun _ ↦ 0 := rfl
  have hX1 : ∀ t x, T₀.pl.X 1 t x = x 0 := fun _ _ ↦ rfl
  have hRh : ∀ t s, T₀.pl.Rhat 1 t s = Tower.hypRot (σ₀ * (t - s)) := fun _ _ ↦ rfl
  have ht0 : T₀.pl.t 0 = 0 := by simp [T₀, basePrefixTower]
  have htIn1 : T₀.pl.tIn 1 = 0 := by simp [T₀, basePrefixTower, Tower.TowerData.tIn]
  have htIn0 : T₀.pl.tIn 0 = 0 := by simp [T₀, basePrefixTower, Tower.TowerData.tIn]
  have hms : T₀.pl.manStart 1 = τ := rfl
  have hϖ0 : 0 ≤ T₀.pl.varpiS 0 := by
    unfold Tower.TowerData.varpiS Tower.TowerData.psi0 LayerParams.psi0
    refine mul_nonneg (mul_nonneg ?_ (Real.rpow_nonneg (le_of_lt ?_) _)) (Real.sqrt_nonneg _)
    · change (0 : ℝ) ≤ (prefixP1 b p Λ₁ hnorm).steer; unfold prefixP1; positivity
    · change (0 : ℝ) < (prefixP1 b p Λ₁ hnorm).aPrev; exact (prefixP1 b p Λ₁ hnorm).aPrev_pos
  have huL0 : ∀ t x, T₀.pl.uL 0 t x = 0 := fun t x ↦ by simp [T₀, basePrefixTower]
  have homL0 : ∀ t x, T₀.pl.omL 0 t x = 0 := fun t x ↦ by simp [T₀, basePrefixTower]
  have huL1 : ∀ t x, T₀.pl.uL 1 t x = Layer.vLayer Kop Pr P1 R₀ p.N0 χ₀ t (x + xc t) := fun t x ↦ by
    simp [T₀, basePrefixTower, P1, R₀]
  have homL1 : ∀ t x, T₀.pl.omL 1 t x = Layer.omegaLayerR Pr P1 R₀ p.N0 χ₀ t (x + xc t) :=
    fun t x ↦ by simp [T₀, basePrefixTower, P1, R₀]
  have hθL1 : ∀ t x, T₀.pl.θL 1 t x = Layer.gamLayer Pr P1 R₀ p.N0 t (x + xc t) := fun t x ↦ by
    simp [T₀, basePrefixTower, P1, R₀]
  have hθL0 : ∀ t x, T₀.pl.θL 0 t x = p.Theta0 * Real.sin (p.N0 * (x + xc t) 1) *
      Pr.f (b.ell0⁻¹ • (x + xc t)) :=
    fun t x ↦ by simp [T₀, basePrefixTower]
  have hN0' : T₀.pl.N 0 = p.N0 := by simp [T₀, basePrefixTower, Tower.TowerData.N]
  have hnode : ∀ m t, T₀.node m t = 0 := fun _ _ ↦ rfl
  have hvSt : ∀ t y, T₀.vSt t y = 0 := fun _ _ ↦ rfl
  have homSt : ∀ t y, T₀.omSt t y = 0 := fun _ _ ↦ rfl
  have hxcT : T₀.xc = xc := rfl
  have hStrue := base_prefix_data_ring_aux_Strue0 T₀.pl hψ
  have hStrueR : ∀ t, T₀.StrueR 0 t = 0 := fun t ↦ by
    change T₀.pl.Strue 0 t = 0; exact hStrue t
  have hchild := base_prefix_data_ring_aux_childC T₀.pl hψ hX1
  have hgrowth := base_prefix_data_ring_aux_growth T₀.pl σ₀ ht0 hRh
  have hOm0 := base_prefix_data_ring_aux_Om0 T₀.pl hψ
  have hdψ := base_prefix_data_ring_aux_deriv_psi T₀.pl hψ
  have hxiN0 := base_prefix_data_ring_aux_xiN0 T₀.pl hψ
  have hX0 : Tower.TowerData.entryXOf 1 = 0 := by unfold Tower.TowerData.entryXOf; simp
  have hVlt : ∀ j, j ≤ 1 → ∀ s y, T₀.Vlt j s y = 0 := by
    intro j hj s y
    unfold TowerData.Vlt TowerData.vStS
    interval_cases j <;> simp [hvSt, huL0]
  have hnodeRel : ∀ m s, T₀.nodeRel m s = -xc s := by
    intro m s; unfold TowerData.nodeRel; rw [hnode, hxcT, zero_sub]
  have hdW : ∀ s, derivWithin (T₀.node 1) (Icc (T₀.pl.tIn 1) τ) s = 0 := fun s ↦ by
    rw [show T₀.node 1 = fun _ ↦ 0 from rfl]; exact congrFun (derivWithin_const _ _) s
  have hcl : ∀ t, xc (min t τ) = xc (max (min t τ) 0) := by
    intro t
    rcases le_total (min t τ) 0 with h | h
    · rw [max_eq_right h, hneg _ h, hxc0]
    · rw [max_eq_left h]
  have hB : T₀.nbg 1 τ = B₀ := by
    unfold TowerData.nbg
    simp only [B₀, prefixBg, Layer.NodeBackground.mk.injEq, Layer.Background.mk.injEq]
    refine ⟨⟨htIn1, rfl, ?_, ?_, ?_, ?_, ?_, hX0⟩, ?_⟩
    · funext t; rfl
    · funext t x; rw [hVlt 1 le_rfl, hdW, sub_zero]
    · funext t x
      unfold TowerData.GamFlat TowerData.GamBarS
      rw [Finset.sum_range_one, hnodeRel, hθL0, hxcT, htIn1, ← hcl t]
      change b.GamBar (xc (min t τ) + (-xc (min t τ) + x)) + _ = b.GamBar x + b.Gam0 p Pr.f x
      rw [add_neg_cancel_left, neg_add_cancel_comm]; rfl
    · funext t x
      unfold TowerData.Wlt TowerData.omStS
      rw [Finset.sum_range_one, homL0, homSt, add_zero]
    · unfold Tower.TowerData.frameAt; simp
    · funext t; rw [hnode, hdW, smul_zero, add_zero]
  obtain ⟨R', hX', hPhi', hRtil', hxiN', hex', hfields', _, hOmega', hxcB'⟩ :=
    base_prefix_data_ring_aux_transport hB Pr P1 R₀
  have hK0 := base_prefix_data_ring_aux_K0 Kop hK
  have hψ₀ := base_prefix_data_ring_aux_psi0 T₀.pl rfl hnorm
  have hΘN : p.Theta0 * p.N0 = -p.A0 := by
    have := p.N0_pos; unfold Tower.BaseParams.Theta0; field_simp
  have hBA : B₀.toBackground.Aflat = p.A0 := by
    unfold Layer.Background.Aflat
    rw [show B₀.toBackground.G B₀.toBackground.tIn = B₀.G B₀.tIn from rfl,
      prefixKin_prop_aux_G Pr b p B₀ rfl, hΘN, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hA0]
    simp [e, PiLp.norm_single]
  have hA4 : T₀.pl.Aflat4 1 = p.A0 := by
    have hTh : (T₀.pl.bg 1 0).Th 0 = fun x ↦ b.Gam0 p Pr.f x := by
      funext x
      change T₀.pl.Thlt 1 (min 0 0) x = _
      unfold Tower.TowerData.Thlt
      rw [Finset.sum_range_one, hθL0, min_self, hxc0, add_zero]; rfl
    unfold Tower.TowerData.Aflat4 Tower.TowerData.Glt Layer.Background.G
    rw [htIn1, hTh, base_prefix_data_ring_aux_pd_core p _ 0
        (base_prefix_data_ring_aux_Gam0_near Pr b p) 0,
      base_prefix_data_ring_aux_pd_core p _ 0 (base_prefix_data_ring_aux_Gam0_near Pr b p) 1]
    have : ((p.Theta0 * p.N0 * (e 0 : R2) 1) • (e 0 : R2) +
        (p.Theta0 * p.N0 * (e 1 : R2) 1) • (e 1 : R2))
        = (-p.A0) • e 1 := by
      rw [hΘN]; ext i; fin_cases i <;> simp [e]
    rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hA0]
    simp [e, PiLp.norm_single]
  have hproj1 : ∀ v : R2, inner ℝ (e 1 : R2) v = v 1 := fun v ↦ by
    simp [e, EuclideanSpace.inner_single_left]
  have hoff : ∀ t', 0 ≤ t' → T₀.basePhaseOff t' = xc t' 1 := by
    intro t' ht'
    unfold TowerData.basePhaseOff TowerData.xcDot nodeVel
    simp only [hxiN0, hproj1, hxcT]
    have hcontf : ContinuousOn (fun s ↦ xc s 1) (Icc 0 t') := fun s hs ↦
      ((EuclideanSpace.proj (𝕜 := ℝ)
        (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous.continuousAt.comp_continuousWithinAt
        (((hxcd s hs.1).continuousWithinAt).mono Set.Icc_subset_Ici_self))
    have hderiv : ∀ s ∈ Ioo (0 : ℝ) t',
        HasDerivWithinAt (fun s ↦ xc s 1) ((derivWithin xc (Ici 0) s) 1) (Ioi s) s := by
      intro s hs
      have hd := (hxcd s hs.1.le).hasDerivWithinAt
      have hc :=
        ((EuclideanSpace.proj (𝕜 := ℝ)
            (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt s hd)
      exact hc.mono (fun u hu ↦ le_trans hs.1.le (le_of_lt hu))
    have hint : IntervalIntegrable (fun s ↦ (derivWithin xc (Ici 0) s) 1)
        MeasureTheory.volume 0 t' := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ht']
      exact fun s hs ↦
          ((EuclideanSpace.proj (𝕜 := ℝ)
            (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous.continuousAt.comp_continuousWithinAt
        ((hxcC1 s hs.1).mono Set.Icc_subset_Ici_self))
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht' hcontf hderiv hint, hxc0]
    simp
  have hBOK : T₀.BaseOKRing Cg b := by
    refine ⟨ht0, ⟨rfl, ?_⟩, fun _ _ ↦ rfl, rfl, hnorm, hN0, hN0r, rfl, hxc0, rfl, ?_,
        fun x ↦ homL0 0 x,
      fun x ↦ huL0 0 x, ?_, rfl, rfl, rfl, rfl, fun t' _ ↦ hgrowth t'⟩
    · rw [hψ]; exact congrFun (derivWithin_const _ (0 : ℝ)) 0
    · intro x; rw [hθL0, hxc0, add_zero]; rfl
    · intro t' ht'
      dsimp only
      rw [hoff t' ht']
      have hΨ : (fun y : R2 ↦ T₀.pl.Om0 t' / T₀.pl.base.N0 ^ 2 * g.r₀ *
          Real.cos (T₀.pl.base.N0 * (inner ℝ (T₀.pl.xiN 0 t') (y - T₀.xc t') + xc t' 1)) *
          Pr.f (b.ell0⁻¹ • y)) = fun _ ↦ 0 := by
        funext y; rw [hOm0]; simp
      refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
      · rw [hθL0, hxiN0, hxcT, sub_add_cancel]
        simp [e, EuclideanSpace.inner_single_left, T₀, basePrefixTower]
      · rw [huL0, hΨ]
        unfold vOfPsi Ring3D.streamVel
        rw [perpGrad_zero, smul_zero]
      · rw [homL0, hΨ]
        have h1 : ∀ i : Fin 2, pd i (fun _ : R2 ↦ (0 : ℝ)) = fun _ ↦ 0 := fun i ↦ by
          funext w; unfold pd; simp
        simp [opL, Ring3D.Lop, h1, pd]
  have hrun : ∀ c : ControlMember flatScheme,
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₀ 0 c (1 / 80) Λ₁
        (T₀.pl.P 1).aPrev
        (T₀.pl.manStart 1) := by
    intro c
    refine ⟨⟨⟨rfl, fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦
        rfl, rfl, fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩,
        fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩, rfl, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl, rfl, fun _ _ _ _ ↦
          rfl, fun _ _ _ ↦ rfl, rfl⟩,
      rfl, ?_, by rw [ht0, hms]; exact hτ.le, by rw [ht0, hms]; exact hτ, fun h ↦
        absurd h ?_, rfl, rfl, ?_,
      fun h ↦ absurd h (by norm_num), fun _ ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (0.45 : ℝ) / Real.sqrt 2 = T₀.pl.steerSched 1
      rw [base_prefix_data_ring_aux_steerSched]
    · rw [not_lt, hms, show T₀.pl.t (0 + 1) = τ + 1 from rfl]; linarith
    · simp [ht0, hchild, Tower.TowerData.entryXOf]
    · simp [hchild, Tower.TowerData.entryXOf]
    · intro t' _
      rw [hStrueR, neg_zero, hψ]
      exact hasDerivWithinAt_const _ _ _
    · rw [hψ]; exact contDiffOn_const
    · rw [hψ, ht0, hStrueR, neg_zero]
      exact ⟨differentiableAt_const _, differentiableAt_const _, deriv_const _ _⟩
    · intro m hm1 hm2
      obtain rfl : m = 1 := by omega
      refine ⟨continuousOn_const, ?_, fun s _ t' _ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
      · exact (Tower.base_prefix_aux_hypRot_cont σ₀).continuousOn
      · change IsUnit (ContinuousLinearMap.id ℝ R2); exact isUnit_one
      · change ContinuousLinearMap.id ℝ R2 =
            (ContinuousLinearMap.id ℝ R2).comp (Ring.inverse (ContinuousLinearMap.id ℝ R2))
        rw [show ContinuousLinearMap.id ℝ R2 = (1 : R2 →L[ℝ] R2) from rfl, Ring.inverse_one]; rfl
      · exact Tower.base_prefix_aux_hypRot_isUnit _
      · change Tower.hypRot (σ₀ * (t' - s)) =
          (Tower.hypRot (σ₀ * (t' - T₀.pl.tIn 1))).comp
            (Ring.inverse (Tower.hypRot (σ₀ * (s - T₀.pl.tIn 1))))
        rw [Tower.base_prefix_aux_hypRot_inverse, Tower.base_prefix_aux_hypRot_add]; congr 1; ring
    · intro _
      obtain ⟨pe, C, SD, hexc, hC0, hpe0⟩ :=
        Evolution.Tower.local_step_repack_aux_fakeExc (T₀.pl.psi0 1) 0 c.D hψ₀.1 hψ₀.2 zero_le_one
      have hslow : ∀ t' ∈ Icc (T₀.pl.manStart 1) (T₀.pl.manStart 1), T₀.pl.slow 0 t' = 0 := by
        intro t' ht'
        have : t' = T₀.pl.manStart 1 := le_antisymm ht'.2 ht'.1
        rw [this]; unfold Tower.TowerData.slow; simp
      refine ⟨fun _ ↦ 0, pe, C, SD, by rw [hψ], fun t' _ ↦ ?_, hexc, fun t' ht' ↦ ⟨?_, ?_⟩⟩
      · rw [hStrueR, neg_zero]; exact hasDerivWithinAt_const _ _ _
      · rw [hslow t' ht', hC0, hchild]; ring
      · rw [hslow t' ht', hpe0, hψ]; simp
    · change T₀.SteerAlongRun η (T₀.pl.manStart 1)
      refine ⟨hη, fun t _ ↦ ?_⟩
      have hPsi : ReducedSystem.PsiSt g η T₀.xc T₀.pl.ψ t = fun _ ↦ 0 := by
        funext y; unfold ReducedSystem.PsiSt; rw [hdψ]; simp
      have hv : ReducedSystem.vSt g η T₀.xc T₀.pl.ψ t = fun _ ↦ 0 := by
        funext y; unfold ReducedSystem.vSt; rw [hPsi]
        unfold vOfPsi Ring3D.streamVel
        rw [perpGrad_zero, smul_zero]
      refine ⟨?_, ?_, ?_⟩
      · exact hv.symm
      · change (fun _ ↦ (0 : ℝ)) = vorPhi (ReducedSystem.vSt g η T₀.xc T₀.pl.ψ t)
        rw [hv]; funext y; unfold vorPhi; rw [Tower.base_prefix_aux_curl_zero]
      · change tsupport (fun _ : R2 ↦ (0 : ℝ)) ⊆ _
        rw [show (fun _ : R2 ↦ (0 : ℝ)) = 0 from rfl, tsupport_zero]; exact Set.empty_subset _
    · intro m hm1 hm2
      obtain rfl : m = 1 := by omega
      change T₀.RealisedAtRing Kop χ₀ 1 (T₀.pl.manStart 1)
      refine ⟨R', ⟨fun t' _ x ↦ ?_, fun s _ t' _ ↦ ?_, fun s _ t' _ ↦ ?_, fun t' _ ↦ ?_, hex' hRex⟩,
        fun t' _ x ↦ ?_, fun t' _ x ↦ ?_, fun t' _ x ↦ ?_, fun h ↦ absurd h ?_, fun _ t' _ ↦
          ?_, fun t' ht' ↦ ?_⟩
      · exact (hX' t' x).trans ((hRX t' x).trans (hX1 t' x).symm)
      · exact (hPhi' t' s).trans (hRPhi t' s)
      · exact (hRtil' t' s).trans (hRRtil t' s)
      · erw [hxiN', hRxiN]; exact base_prefix_data_ring_aux_xiN1 T₀.pl t' (hX1 t')
      · change T₀.pl.θL 1 t' x = Layer.gamLayer Pr P1 R' (T₀.pl.N 0) t' (x - T₀.nodeRel 1 t')
        rw [hθL1, (hfields' Kop (T₀.pl.N 0) χ₀ t').1, hnodeRel, hN0', sub_neg_eq_add]
      · change T₀.pl.omL 1 t' x = Layer.omegaLayerR Pr P1 R' (T₀.pl.N 0) χ₀ t' (x - T₀.nodeRel 1 t')
        rw [homL1, (hfields' Kop (T₀.pl.N 0) χ₀ t').2.1, hnodeRel, hN0', sub_neg_eq_add]
      · change T₀.pl.uL 1 t' x = Layer.vLayer Kop Pr P1 R' (T₀.pl.N 0) χ₀ t' (x - T₀.nodeRel 1 t')
        rw [huL1, (hfields' Kop (T₀.pl.N 0) χ₀ t').2.2, hnodeRel, hN0', sub_neg_eq_add]
      · rw [hms, show T₀.pl.t 1 = τ + 1 from rfl]; linarith
      · have himu : (T₀.nbg 1 (T₀.pl.manStart 1)).imu t' = 0 := by
          change (T₀.nbg 1 τ).imu t' = 0
          rw [hB]; exact base_prefix_data_ring_aux_imu B₀ rfl t'
        rw [himu, neg_zero, Real.exp_zero, mul_one]
        erw [show R'.Omega (T₀.pl.P 1).N
            (Layer.ramp Pr (T₀.nbg 1 (T₀.pl.manStart 1)) (T₀.pl.N (1 - 1))) (T₀.pl.P 1).thetaSeed t'
            = R₀.Omega P1.N (Layer.ramp Pr B₀ (T₀.pl.N 0)) P1.thetaSeed t' from hOmega' _ _ _ _]
        unfold Tower.TowerData.Omega Tower.TowerData.nu Tower.TowerData.ramp
            Layer.NodeRecipeKin.Omega
            Layer.Background.nu
          Layer.ramp BoussinesqBlowup.Layer.ramp
        rw [ite_eq_right one_ne_zero, hA4, hBA, hN0', htIn1, (hgrowth t').2, hRwhatD,
          show T₀.pl.N 1 =
            P1.N by simp [T₀, basePrefixTower, Tower.TowerData.N, P1]]
        simp [B₀, prefixBg, T₀, ← hσ₀, basePrefixTower, P1]
      · have ht0 :
            t' ∈
            Icc 0 (p.firstFreeLength / Real.sqrt (b.kapC * p.A0)) := by
              rw [htIn1, hms] at ht'; exact ht'
        obtain ⟨h1, h2, h3⟩ := hS t' ht0
        change ContDiff ℝ ∞ (Layer.gamLayer Pr P1 R' (T₀.pl.N 0) t') ∧
            ContDiff ℝ ∞ (Layer.omegaLayerR Pr P1 R' (T₀.pl.N 0) χ₀ t') ∧
          ContDiffOn ℝ ∞ (Layer.vLayer Kop Pr P1 R' (T₀.pl.N 0) χ₀ t')
            (Layer.halfPlaneN g ((T₀.nbg 1 τ).xc t'))
        rw [hN0', (hfields' Kop p.N0 χ₀ t').1, (hfields' Kop p.N0 χ₀ t').2.1,
            (hfields' Kop p.N0 χ₀ t').2.2, hxcB']
        exact ⟨h1, h2, h3⟩
    · refine ⟨fun t' ht' ↦ ?_, fun j hj t' _ _ ↦ ?_, fun j hj1 hj2 _ ↦ ?_, ?_, fun j hj ↦ ?_,
        fun j _ ↦ contDiffOn_const, ?_, fun j hj _ ↦ ?_⟩
      · have h : HasDerivWithinAt xc (0 : R2) (Icc 0 (T₀.pl.manStart 1)) t' :=
          (hodeZ t' ht').mono Set.Icc_subset_Ici_self
        refine h.congr_deriv ?_
        have hc1 : T₀.cwt 1 t' = 0 := by
          rw [Tower.TowerData.cwt_succ_eq]; exact T₀.chiK_eq_zero_of_le_manStart 0 t' hϖ0 ht'.2
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, htIn0, htIn1,
            ite_eq_left ht'.1, huL0, huL1,
          zero_add, smul_zero, hc1, zero_smul, add_zero]
      · rw [hVlt j hj]
        exact hasDerivWithinAt_const _ _ _
      · obtain rfl : j = 1 := by omega
        rw [htIn1, hnode, hxcT, hxc0]
      · have : T₀.xcDot = fun u ↦ derivWithin xc (Ici 0) u := by
          funext u; unfold TowerData.xcDot nodeVel; rw [hxcT]
        rw [this]; exact hxcC1.mono (fun u hu ↦ hu.1)
      · exact continuousOn_const.congr fun u _ ↦ hVlt j hj u _
      · have h : HasDerivWithinAt xc (0 : R2) (Ici 0) τ := hodeZ τ ⟨hτ.le, le_rfl⟩
        refine h.congr_deriv ?_
        have hc1 : T₀.cwt 1 τ = 0 := by
          rw [Tower.TowerData.cwt_succ_eq]; exact T₀.chiK_eq_zero_of_le_manStart 0 τ
              hϖ0 (by rw [hms])
        simp only [hms, Finset.sum_range_succ, Finset.sum_range_zero, htIn0, htIn1,
            ite_eq_left hτ.le, huL0, huL1,
          zero_add, smul_zero, hc1, zero_smul, add_zero]
      · rw [hVlt j hj]
        exact hasDerivWithinAt_const _ _ _
    · refine ⟨fun m hm t _ _ y hy ↦ ?_, fun t _ y hy ↦ ?_⟩
      · interval_cases m
        · rw [hxcT, huL0]
          simp only [homL0]
          exact (hK0 y hy).symm
        · rw [hxcT, huL1, sub_add_cancel]
          simp only [homL1, sub_add_cancel]
          show Layer.vLayer Kop Pr P1 R₀ p.N0 χ₀ t y = _
          unfold Layer.vLayer Layer.velFormRing KN
          simp [B₀, prefixBg]
      · rw [hvSt]
        change (0 : R2) = Kop (fun _ ↦ 0) y
        exact (hK0 y hy).symm
  exact ⟨rfl, rfl, hBOK, ht0, rfl, hτ,
    (by change τ ≤
         (if (1 : ℕ) = 0 then (0 : ℝ) else τ + 1); rw [ite_eq_right one_ne_zero]; linarith),
    rfl, fun t' _ ↦ ⟨rfl, hdψ t'⟩,
    fun t' _ ↦ ⟨hOm0 t', huL0 t', homL0 t'⟩,
    fun t' _ ↦ ⟨base_prefix_data_ring_aux_khat T₀.pl hψ hX1 t', hchild t', hStrue t',
      hX1 t', fun _ _ ↦ rfl⟩,
    fun _ _ _ _ ↦ rfl, hL, hxc0, ⟨rfl, rfl⟩, hrun, ⟨rfl, rfl⟩⟩

/-- Under the recipe hypotheses and with the point at the origin, the swirl, vorticity and velocity
layers of a recipe are smooth at each time of its window. -/
theorem prefixSmoothFacts_ring_s_tr_3_aux_generic (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (p : Layer.LayerParams) {κ : ℝ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : Layer.RecipeHyp p R K Nprev Cg)
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (hxc : B.xc t = 0) :
    ContDiff ℝ ∞ (Layer.gamLayer Pr p R Nprev t) ∧
    ContDiff ℝ ∞ (Layer.omegaLayerR Pr p R Nprev χ₀ t) ∧
      ContDiffOn ℝ ∞ (Layer.vLayer Kop Pr p R Nprev χ₀ t) (Layer.halfPlaneN g 0) := by
  obtain ⟨⟨hΓ, -⟩, ⟨hΩ, hΩ0⟩⟩ := Layer.layer_contDiff_eq_zero_off g Pr p R K Nprev Cg hH t ht
  have hωfun : Layer.omegaLayerR Pr p R Nprev χ₀ t =
      fun y ↦ Layer.omegaPiecesR Pr p R Nprev t y +
        Layer.corrCoeffR (Layer.omegaPiecesR Pr p R Nprev) t * χ₀ y := by
    rfl
  have hω : ContDiff ℝ ∞ (Layer.omegaLayerR Pr p R Nprev χ₀ t) := by
    rw [hωfun]; exact hΩ.add (contDiff_const.mul hχ.smooth)
  have hω0 : ∀ y ∉ Metric.closedBall (0 : R2) (g.R₀ / 2),
      Layer.omegaLayerR Pr p R Nprev χ₀ t y = 0 := by
    intro y hy
    rw [hωfun]
    have h1 := hΩ0 y hy
    have h2 : χ₀ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
        hy (Metric.ball_subset_closedBall (hχ.supp h))
    simp [h1, h2]
  refine ⟨hΓ, hω, ?_⟩
  have hnode : g.NodeOK 0 := by
    change ‖(0 : R2)‖ ≤ g.R₀ / 2; rw [norm_zero]; linarith [g.R₀_pos]
  have hts : tsupport (Layer.omegaLayerR Pr p R Nprev χ₀ t) ⊆
      Metric.closedBall (0 : R2) (g.R₀ / 2) :=
    closure_minimal (fun y hy ↦ by_contra fun h ↦ hy (hω0 y h)) Metric.isClosed_closedBall
  have hadm : Ring3D.AdmSrc g.r₀ (fun y ↦ Layer.omegaLayerR Pr p R Nprev χ₀ t (y - 0)) := by
    simp only [sub_zero]
    refine ⟨hω, HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : R2) (g.R₀ / 2))
      (subset_tsupport _ |>.trans hts), hts.trans fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have h1 : |y 1| ≤ ‖y‖ := by have h := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at h
    change -g.r₀ < y 1
    have := neg_abs_le (y 1); linarith [g.R₀_le, g.r₀_pos]
  have h := Layer.FgParts_reg_ring_aux_KN_smooth hK 0 hnode _ hadm
  have e : Layer.vLayer Kop Pr p R Nprev χ₀ t =
      KN Kop (B.xc t) (Layer.omegaLayerR Pr p R Nprev χ₀ t) := rfl
  rw [e, hxc]; exact h

/-- The recipe hypotheses for the prefix recipe give the smoothness facts of the prefix layer. -/
private theorem prefixSmoothFacts_ring_s_tr_3_aux_of_recipeHyp (g : RingGeom)
    (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (b : RingBaseParams g) (p : Tower.BaseParams)
    (hnorm : b.kapC * p.A0 = 1e5) (Λ₁ : ℝ) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : Layer.RecipeHyp (prefixP1 b p Λ₁ hnorm)
      (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm))
      K Nprev Cg) (hNp : Nprev = p.N0) :
    PrefixSmoothFacts Kop Pr χ₀ b p Λ₁ hnorm := by
  subst hNp
  intro t ht
  exact prefixSmoothFacts_ring_s_tr_3_aux_generic g Pr Kop hK χ₀ hχ _ _ K _ Cg hH t ht rfl

/-- The prefix background is well formed. -/
private theorem prefixSmoothFacts_ring_s_tr_3_aux_wf (g : RingGeom) (Pr : Profiles)
    (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (hnorm : b.kapC * p.A0 = 1e5) : (prefixBg Pr b p).WellFormed := by
  have hΓ := (base_steady_s_pot_10_aux1 g b p Pr.f Pr.hf.smooth.smooth
    (Pr.hf.smooth.support_subset.trans Metric.ball_subset_closedBall)).2.1
  have hσ : 0 < Real.sqrt (b.kapC * p.A0) := Real.sqrt_pos.2 (by rw [hnorm]; norm_num)
  have hmu : ∀ t, (prefixBg Pr b p).mu t = 0 :=
    fun t ↦ prefixKin_prop_aux_mu (prefixBg Pr b p) rfl t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) < p.firstFreeLength / Real.sqrt (b.kapC * p.A0)
    exact div_pos p.firstFreeLength_pos hσ
  · change ContDiffOn ℝ ∞ (fun _ : ℝ × R2 ↦ (0 : R2)) _
    exact contDiffOn_const
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ b.GamBar z.2 + b.Gam0 p Pr.f z.2) _
    exact (hΓ.comp contDiff_snd).contDiffOn
  · change ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)) _
    exact contDiffOn_const
  · change ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (0 : R2)) _
    exact contDiffOn_const
  · intro t _
    change ‖(0 : R2)‖ ≤ g.R₀ / 2
    rw [norm_zero]; linarith [g.R₀_pos]
  · intro t _ x _
    change (0 : ℝ) = curl2 (fun _ : R2 ↦ (0 : R2)) x
    simp [curl2, pd]
  · intro t _; rfl
  · intro t _
    rw [hmu]
    change div2 (fun _ : R2 ↦ (0 : R2)) 0 = -0
    simp [div2, pd]

/-- The recipe hypotheses for the prefix recipe, from Taylor bounds on the prefix swirl, `γ* ≥ 1`
and `ψ₀ ≤ 6.5`. -/
private theorem prefixSmoothFacts_ring_s_tr_3_aux_recipeHyp (g : RingGeom) (Pr : Profiles)
    (b : RingBaseParams g) (p : Tower.BaseParams)
    (hnorm : b.kapC * p.A0 = 1e5) (Λ₁ : ℝ) (K : Layer.S4Const) (Cg : ℝ)
    (hphase : ∀ t ∈ Icc (prefixBg Pr b p).tIn (prefixBg Pr b p).τ,
      Layer.PhaseRegimeRing g
        ((prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)).X t)
        (prefixP1 b p Λ₁ hnorm).M (prefixP1 b p Λ₁ hnorm).gammaStar K.CX
          ((prefixP1 b p Λ₁ hnorm).gammaStar * (prefixP1 b p Λ₁ hnorm).ell))
    (hTh : ∀ t ∈ Icc (prefixBg Pr b p).tIn (prefixBg Pr b p).τ,
      ∀ k ≤ (prefixP1 b p Λ₁ hnorm).m0 + 2 + ((prefixP1 b p Λ₁ hnorm).M + 1) * (2 *
        (prefixP1 b p Λ₁ hnorm).M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((prefixBg Pr b p).Th t) ≤
        ENNReal.ofReal (K.P ^ (k + 1)))
    (hgauge : Layer.GaugeHyp b.kapC (prefixP1 b p Λ₁ hnorm)
      (prefixBg Pr b p).toBackground K p.N0 Cg)
    (hr0 : g.r₀ ≤ (prefixP1 b p Λ₁ hnorm).gauge Cg ∧ g.r₀⁻¹ ≤ (prefixP1 b p Λ₁ hnorm).gauge Cg)
    (hera : (prefixBg Pr b p).τ - (prefixBg Pr b p).tIn ≤ K.Tera) (hCR : 2 ≤ K.CR')
    (hγ : 1 ≤ (prefixP1 b p Λ₁ hnorm).gammaStar) (hψ : (prefixP1 b p Λ₁ hnorm).psi0 ≤ 6.5) :
    Layer.RecipeHyp (prefixP1 b p Λ₁ hnorm)
      (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) K p.N0 Cg := by
  have hwf := prefixSmoothFacts_ring_s_tr_3_aux_wf g Pr b p hnorm
  obtain ⟨_, _, hxiN, hexact, hgrowth, -⟩ :=
    base_prefix_data_ring_aux_kinfacts Pr b p (prefixP1 b p Λ₁ hnorm)
    (prefixP1_M_pos b p Λ₁ hnorm) (prefixBg Pr b p) rfl rfl rfl rfl
    (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) rfl rfl rfl rfl
  have hmu : ∀ t, (prefixBg Pr b p).mu t = 0 :=
    fun t ↦ prefixKin_prop_aux_mu (prefixBg Pr b p) rfl t
  have himu : ∀ t, (prefixBg Pr b p).imu t = 0 :=
    fun t ↦ base_prefix_data_ring_aux_imu (prefixBg Pr b p) rfl t
  have hσ : 0 < Real.sqrt (b.kapC * p.A0) := Real.sqrt_pos.2 (by rw [hnorm]; norm_num)
  have htIn : (prefixBg Pr b p).tIn = 0 := rfl
  have hgauge0 : 0 ≤ (prefixP1 b p Λ₁ hnorm).gauge Cg := by
    unfold Layer.LayerParams.gauge
    exact Real.rpow_nonneg (Real.log_nonneg
        (le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hgauge.N_ge)) _
  have hP1 : 1 ≤ K.P := K.P_one
  refine ⟨hwf, hphase, ?_, ?_, ?_, hTh, ?_, ?_, hera, ?_, ?_, hexact, ?_, hgauge, hr0, ?_⟩
  · intro s _ t _
    change ‖(ContinuousLinearMap.id ℝ R2)‖ ≤ _
    exact ContinuousLinearMap.norm_id_le.trans hγ
  · intro t _
    rw [hxiN t]
    have h1 : ‖(e 0 : R2)‖ = 1 := by simp [e, PiLp.norm_single]
    rw [h1]
    refine ⟨?_, ?_⟩
    · rw [show (-(1/2 : ℝ)) = -((1 : ℝ)/2) by ring, Real.rpow_neg (by norm_num)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by norm_num))
    · rw [le_div_iff₀ (by
        have : 0 < (prefixP1 b p Λ₁ hnorm).gammaStar := lt_of_lt_of_le one_pos hγ
        unfold Layer.LayerParams.gammaStar at this
        exact div_pos_iff.mp this |>.elim (fun h ↦ h.2) (fun h ↦ absurd h.1 (by norm_num)))]
      linarith
  · intro t _ i k _
    change Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun _ : R2 ↦ (0 : R2) i) ≤ _
    simp only [PiLp.zero_apply]
    exact (Evolution.cnormOn_const_le _ _ _).trans
        (by rw [abs_zero]; exact ENNReal.ofReal_le_ofReal (by positivity))
  · intro t _ k _
    change Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun _ : R2 ↦ (0 : ℝ)) ≤ _
    exact (Evolution.cnormOn_const_le _ _ _).trans
        (by rw [abs_zero]; exact ENNReal.ofReal_le_ofReal (by positivity))
  · intro s hs t _ hst
    rw [hgrowth s, hgrowth t, htIn, sub_zero, sub_zero]
    change ‖Tower.hypRot (Real.sqrt (b.kapC * p.A0) * (t - s))‖ *
        Real.cosh (Real.sqrt (b.kapC * p.A0) * s) ≤
      K.CR' * Real.cosh (Real.sqrt (b.kapC * p.A0) * t)
    have hn := Tower.base_child_records_aux_hypRot_norm (Real.sqrt (b.kapC * p.A0) * (t - s))
    rw [abs_of_nonneg (mul_nonneg hσ.le (by linarith))] at hn
    have hc0 : 0 ≤ Real.cosh (Real.sqrt (b.kapC * p.A0) * s) := (Real.cosh_pos _).le
    have h1 : Real.exp (Real.sqrt (b.kapC * p.A0) * (t - s)) *
        Real.cosh (Real.sqrt (b.kapC * p.A0) * s) ≤
        2 * Real.cosh (Real.sqrt (b.kapC * p.A0) * t) := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have e1 : Real.exp (Real.sqrt (b.kapC * p.A0) * (t - s)) *
          Real.exp (Real.sqrt (b.kapC * p.A0) * s) =
          Real.exp (Real.sqrt (b.kapC * p.A0) * t) := by rw [← Real.exp_add]; ring_nf
      have e2 : Real.exp (Real.sqrt (b.kapC * p.A0) * (t - s)) *
          Real.exp (-(Real.sqrt (b.kapC * p.A0) * s)) =
          Real.exp (Real.sqrt (b.kapC * p.A0) * (t - 2 * s)) := by rw [← Real.exp_add]; ring_nf
      have e3 : Real.exp (Real.sqrt (b.kapC * p.A0) * (t - 2 * s)) ≤
          Real.exp (Real.sqrt (b.kapC * p.A0) * t) :=
        Real.exp_le_exp.2 (by nlinarith [hs.1])
      have e4 : 0 ≤ Real.exp (-(Real.sqrt (b.kapC * p.A0) * t)) := (Real.exp_pos _).le
      rw [mul_div_assoc', mul_add, e1, e2]
      linarith
    calc ‖Tower.hypRot (Real.sqrt (b.kapC * p.A0) * (t - s))‖ *
          Real.cosh (Real.sqrt (b.kapC * p.A0) * s)
        ≤ Real.exp (Real.sqrt (b.kapC * p.A0) * (t - s)) *
          Real.cosh (Real.sqrt (b.kapC * p.A0) * s) :=
          mul_le_mul_of_nonneg_right hn hc0
      _ ≤ 2 * Real.cosh (Real.sqrt (b.kapC * p.A0) * t) := h1
      _ ≤ K.CR' * Real.cosh (Real.sqrt (b.kapC * p.A0) * t) :=
        mul_le_mul_of_nonneg_right hCR (Real.cosh_pos _).le
  · refine ⟨?_, ?_, ?_⟩
    · have e : (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)).ad =
          fun _ ↦ (1 : ℝ) := by
        funext t
        exact (prefixKin_prop_aux_coef Pr b p (prefixBg Pr b p) rfl rfl rfl
            (prefixP1 b p Λ₁ hnorm).M
          (prefixP1_M_pos b p Λ₁ hnorm) b.kapC t).1
      rw [e]; exact contDiffOn_const
    · have e : (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)).bd =
          fun _ ↦ (1 : ℝ) := by
        funext t
        exact (prefixKin_prop_aux_coef Pr b p (prefixBg Pr b p) rfl rfl rfl
            (prefixP1 b p Λ₁ hnorm).M
          (prefixP1_M_pos b p Λ₁ hnorm) b.kapC t).2.1
      rw [e]; exact contDiffOn_const
    · have e : (prefixBg Pr b p).mu = fun _ ↦ (0 : ℝ) := funext hmu
      rw [e]; exact contDiffOn_const
  · intro t _; rw [himu]; simp
  · intro t _; rw [hgrowth]; exact Real.cosh_pos _
  · intro t _; rw [hmu, abs_zero]; exact hgauge0

/-- For `N ≥ e^e` and `X ≤ C` with `C ≥ 1`, `X` is at most the gauge. -/
private theorem prefixSmoothFacts_ring_s_tr_3_aux_le_gauge (p : Layer.LayerParams)
    (hN : Real.exp (Real.exp 1) ≤ p.N) {C X : ℝ}
    (hC : 1 ≤ C) (hX : X ≤ C) : X ≤ p.gauge C := by
  unfold Layer.LayerParams.gauge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos _) hN
  have hlog : Real.exp 1 ≤ Real.log p.N := by
    rw [Real.le_log_iff_exp_le hNpos]; exact hN
  have h1 : Real.exp 1 ^ C ≤ Real.log p.N ^ C :=
    Real.rpow_le_rpow (Real.exp_pos 1).le hlog (by linarith)
  have h2 : Real.exp 1 ^ C = Real.exp C := by rw [← Real.exp_mul, one_mul]
  have h3 : C + 1 ≤ Real.exp C := Real.add_one_le_exp C
  linarith

/-- Gauge hypotheses for the prefix: there are recipe constants with `P` given and a gauge exponent
with `r₀`, `1/r₀` below the gauge. -/
private theorem prefixSmoothFacts_ring_s_tr_3_aux_gauge (g : RingGeom) (Pr : Profiles)
    (b : RingBaseParams g) (p : Tower.BaseParams)
    (hnorm : b.kapC * p.A0 = 1e5) (hN0 : 1 ≤ p.N0) (Λ₁ : ℝ)
    (hN : Real.exp (Real.exp 1) ≤ (prefixP1 b p Λ₁ hnorm).N)
    (P : ℝ) (hP : 1 ≤ P) :
    ∃ (K : Layer.S4Const) (Cg : ℝ), K.CR' = 2 ∧ K.P = P ∧
    K.Tera = (prefixBg Pr b p).τ - (prefixBg Pr b p).tIn ∧ K.CX = 1 ∧
      Layer.GaugeHyp b.kapC (prefixP1 b p Λ₁ hnorm) (prefixBg Pr b p).toBackground K p.N0 Cg ∧
      g.r₀ ≤ (prefixP1 b p Λ₁ hnorm).gauge Cg ∧ g.r₀⁻¹ ≤ (prefixP1 b p Λ₁ hnorm).gauge Cg := by
  have hA0 : 1 ≤ p.A0 := p.A0_ge
  have hκA : 0 < b.kapC * p.A0 := by rw [hnorm]; norm_num
  have hκ : 0 < b.kapC := (pos_iff_pos_of_mul_pos hκA).2 (by linarith)
  have hσ : 0 < Real.sqrt (b.kapC * p.A0) := Real.sqrt_pos.2 hκA
  have hτ : 0 < (prefixBg Pr b p).τ - (prefixBg Pr b p).tIn := by
    change 0 < p.firstFreeLength / Real.sqrt (b.kapC * p.A0) - 0
    rw [sub_zero]; exact div_pos p.firstFreeLength_pos hσ
  have hψdef : (prefixP1 b p Λ₁ hnorm).psi0 =
      0.45 / Real.sqrt 2 * (b.kapC * p.A0) ^ (-(1 / 3 : ℝ)) := rfl
  have hψpos : 0 < (prefixP1 b p Λ₁ hnorm).psi0 := by cas
  have hψle : (prefixP1 b p Λ₁ hnorm).psi0 ≤ 0.01 := by
    rw [hψdef, hnorm]
    have h1 : 0.45 / Real.sqrt 2 ≤ 0.45 := by cega
    have h2 : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 46 := by cega
    have h0 : 0 ≤ (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by norm_num) _
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 0.45) (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
  have hΘN : p.Theta0 * p.N0 = -p.A0 := by unfold Tower.BaseParams.Theta0; field_simp
  have hAflat : (prefixBg Pr b p).toBackground.Aflat = p.A0 := by
    unfold Layer.Background.Aflat
    rw [show (prefixBg Pr b p).toBackground.G (prefixBg Pr b p).toBackground.tIn =
        (prefixBg Pr b p).G (prefixBg Pr b p).tIn from rfl,
      prefixKin_prop_aux_G Pr b p (prefixBg Pr b p) rfl, hΘN, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by linarith)]
    simp [e, PiLp.norm_single]
  set Cg : ℝ := 2 + P + ((prefixBg Pr b p).τ - (prefixBg Pr b p).tIn) +
      (prefixP1 b p Λ₁ hnorm).gammaStar + p.A0 +
    b.kapC + b.kapC⁻¹ + p.N0 + g.r₀ + g.r₀⁻¹ with hCg
  have hγ0 : 0 ≤ (prefixP1 b p Λ₁ hnorm).gammaStar := by
    unfold Layer.LayerParams.gammaStar; exact div_nonneg (by norm_num) hψpos.le
  have hr := g.r₀_pos
  have hCg1 : 1 ≤ Cg := by rw [hCg]; have := inv_pos.2 hκ; have := inv_pos.2 hr; linarith
  have hle := fun {X : ℝ} (hX : X ≤ Cg) ↦
      prefixSmoothFacts_ring_s_tr_3_aux_le_gauge (prefixP1 b p Λ₁ hnorm) hN hCg1 hX
  have hk0 := inv_pos.2 hκ
  have hr0 := inv_pos.2 hr
  refine ⟨⟨2, P, (prefixBg Pr b p).τ - (prefixBg Pr b p).tIn, 1, by norm_num, hP, hτ, by norm_num⟩,
      Cg, rfl, rfl, rfl, rfl,
    ⟨?_, hψle, hle (by rw [hCg]; linarith), hle (by rw [hCg]; linarith),
      hle (by rw [hCg]; linarith), hle (by rw [hCg]; linarith),
      hle (by rw [hCg]; linarith), hψpos,
        ⟨by rw [hAflat]; exact hA0, by rw [hAflat]; exact hle (by rw [hCg]; linarith)⟩,
      ⟨hκ, hle (by rw [hCg]; linarith), ?_⟩, ⟨hN0, hle (by rw [hCg]; linarith)⟩⟩,
    hle (by rw [hCg]; linarith), hle (by rw [hCg]; linarith)⟩
  · exact le_trans (Real.exp_le_exp.2 (by have := Real.add_one_le_exp (1 : ℝ); linarith)) hN
  · have h := hle (show b.kapC⁻¹ ≤ Cg by rw [hCg]; linarith)
    have hg0 : 0 < (prefixP1 b p Λ₁ hnorm).gauge Cg := lt_of_lt_of_le hk0 h
    rw [inv_le_comm₀ hg0 hκ]; exact h

/-- The prefix swirl has `C^k` norms on the ball of radius 2 at most `P^(k+1)` for some `P ≥ 1`. -/
private theorem prefixSmoothFacts_ring_s_tr_3_aux_taylorTh (g : RingGeom) (Pr : Profiles)
    (b : RingBaseParams g) (p : Tower.BaseParams)
    (kmax : ℕ) : ∃ P : ℝ, 1 ≤ P ∧ ∀ t : ℝ, ∀ k ≤ kmax,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((prefixBg Pr b p).Th t) ≤
        ENNReal.ofReal (P ^ (k + 1)) := by
  have hΓ := (base_steady_s_pot_10_aux1 g b p Pr.f Pr.hf.smooth.smooth
    (Pr.hf.smooth.support_subset.trans Metric.ball_subset_closedBall)).2.1
  have hfam : Evolution.SmoothFam (univ : Set Unit) (Metric.ball (0 : R2) 3) (fun _ x ↦
      b.GamBar x + b.Gam0 p Pr.f x) :=
    Evolution.smoothFam_fixed _ _ hΓ
  have hcl : closure (Metric.ball (0 : R2) 2) ⊆ Metric.ball (0 : R2) 3 := by
    rw [closure_ball (0 : R2) (by norm_num : (2 : ℝ) ≠ 0)];
        exact Metric.closedBall_subset_ball (by norm_num)
  have hcpt : IsCompact (closure (Metric.ball (0 : R2) 2)) := by
    rw [closure_ball (0 : R2) (by norm_num : (2 : ℝ) ≠ 0)]; exact isCompact_closedBall _ _
  have hk := fun k ↦ hfam.exists_cnormOn_le isCompact_univ hcpt hcl k
  choose bk hbk0 hbk using hk
  refine ⟨1 + ∑ k ∈ Finset.range (kmax + 1), bk k, by
    have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.range (kmax + 1)) ↦ hbk0 k); linarith,
        fun t k hk' ↦ ?_⟩
  have hTh : (prefixBg Pr b p).Th t = fun x ↦ b.GamBar x + b.Gam0 p Pr.f x := rfl
  rw [hTh]
  refine (hbk k () (mem_univ _)).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : bk k ≤ 1 + ∑ k ∈ Finset.range (kmax + 1), bk k := by
    have := Finset.single_le_sum (f := bk) (fun k _ ↦ hbk0 k)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk'))
    linarith
  have h2 : (1 : ℝ) ≤ 1 + ∑ k ∈ Finset.range (kmax + 1), bk k := by
    have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.range (kmax + 1)) ↦ hbk0 k); linarith
  exact h1.trans (le_self_pow₀ h2 (by omega))

/-- The prefix recipe is in the ring phase regime with constant 1 and support `γ* ℓ`. -/
private theorem prefixSmoothFacts_ring_s_tr_3_aux_phase (g : RingGeom) (Pr : Profiles)
    (b : RingBaseParams g) (p : Tower.BaseParams)
    (hnorm : b.kapC * p.A0 = 1e5) (Λ₁ : ℝ) (hγ : 1 ≤ (prefixP1 b p Λ₁ hnorm).gammaStar)
    (hℓ : (prefixP1 b p Λ₁ hnorm).gammaStar * (prefixP1 b p Λ₁ hnorm).ell ≤
      Layer.ell0Ring g (prefixP1 b p Λ₁ hnorm).gammaStar 1)
    (t : ℝ) :
    Layer.PhaseRegimeRing g
      ((prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)).X t)
      (prefixP1 b p Λ₁ hnorm).M (prefixP1 b p Λ₁ hnorm).gammaStar 1
        ((prefixP1 b p Λ₁ hnorm).gammaStar * (prefixP1 b p Λ₁ hnorm).ell) := by
  obtain ⟨hX, -, hxiN, -, -, -⟩ := base_prefix_data_ring_aux_kinfacts Pr b p (prefixP1 b p Λ₁ hnorm)
    (prefixP1_M_pos b p Λ₁ hnorm) (prefixBg Pr b p) rfl rfl rfl rfl
    (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) rfl rfl rfl rfl
  have hNpos : 0 < (prefixP1 b p Λ₁ hnorm).N := Real.exp_pos _
  have hℓpos : 0 < (prefixP1 b p Λ₁ hnorm).gammaStar * (prefixP1 b p Λ₁ hnorm).ell :=
    mul_pos (lt_of_lt_of_le one_pos hγ) (Real.rpow_pos_of_pos hNpos _)
  have hXfun : (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)).X t =
      fun x : R2 ↦ x 0 := funext (hX t)
  have hgs : gradSize ((prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)).X t)
      0 = 1 := by
    rw [Layer.gradSize_X_zero
        (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm))
        t, hxiN t]; simp [e, PiLp.norm_single]
  refine ⟨⟨?_, ⟨(prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)).Xt t,
      fun x ↦ rfl⟩, ?_, ?_, ?_, ?_⟩, hγ, one_pos, hℓpos, hℓ⟩
  · rw [hX t]; rfl
  · rw [hgs]
    rw [show (-(1/2 : ℝ)) = -((1 : ℝ)/2) by ring, Real.rpow_neg (by norm_num)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by norm_num))
  · rw [hgs]; exact hγ
  · intro j _
    have hrem : (fun x ↦ (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)).X
        t x -
        Analysis.taylorTrunc 1
        ((prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)).X t) x) =
        fun _ ↦ (0 : ℝ) := by
      funext x
      have e1 : (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)).X t =
          Analysis.Poly.eval
          ((prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)).Xt t) := rfl
      rw [e1, Layer.poly_eval_sub_taylorTrunc_one]
      apply Finset.sum_eq_zero
      intro ij _
      by_cases hij : (ij.val.1 : ℕ) + ij.val.2 ≤ 1
      · rw [ite_eq_left hij, zero_mul]
      · have hG :
            (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)).Xt t
            ij = 0 := by
          have hc : (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)).Xt t
              ij =
              (Analysis.jet (prefixP1 b p Λ₁ hnorm).M
                (Analysis.linForm (prefixBg Pr b
                    p).toBackground.seedDir)).coeff ij.val.1 ij.val.2 := by
            change Layer.phaseDatum (prefixBg Pr b p).toBackground (prefixP1 b p Λ₁ hnorm).M ij = _
            unfold Layer.phaseDatum Analysis.Poly.coeff
            rw [dite_eq_left ij.property]
          rw [hc, Analysis.jet_linForm]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [ite_eq_right hij, hG, zero_div, zero_mul]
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

/-- Package of the prefix recipe hypotheses: recipe constants with Taylor bounds and `RecipeHyp`,
when the support `γ* ℓ` fits in `ell0Ring`. -/
theorem prefixSmoothFacts_ring_s_tr_3_aux_recipeHypPkg (g : RingGeom) (Pr : Profiles)
    (b : RingBaseParams g) (p : Tower.BaseParams)
    (hnorm : b.kapC * p.A0 = 1e5) (hN0 : 1 ≤ p.N0) (Λ₁ : ℝ)
    (hNe : Real.exp (Real.exp 1) ≤ (prefixP1 b p Λ₁ hnorm).N)
    (hNℓ : (prefixP1 b p Λ₁ hnorm).gammaStar * (prefixP1 b p Λ₁ hnorm).ell ≤
      Layer.ell0Ring g (prefixP1 b p Λ₁ hnorm).gammaStar 1) :
    ∃ (K : Layer.S4Const) (Cg : ℝ), K.CR' = 2 ∧ K.CX = 1 ∧
    K.Tera = (prefixBg Pr b p).τ - (prefixBg Pr b p).tIn ∧ 1 ≤ K.P ∧
      (∀ t : ℝ, ∀ k ≤ (prefixP1 b p Λ₁ hnorm).m0 + 2 + ((prefixP1 b p Λ₁ hnorm).M + 1) * (2 *
        (prefixP1 b p Λ₁ hnorm).M + 2),
        Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((prefixBg Pr b p).Th t) ≤
          ENNReal.ofReal (K.P ^ (k + 1))) ∧
      Layer.RecipeHyp (prefixP1 b p Λ₁ hnorm)
        (prefixKin Pr b p (prefixP1 b p Λ₁ hnorm) (prefixP1_M_pos b p Λ₁ hnorm)) K p.N0 Cg := by
  obtain ⟨P, hP1, hTh⟩ := prefixSmoothFacts_ring_s_tr_3_aux_taylorTh g Pr b p
    ((prefixP1 b p Λ₁ hnorm).m0 + 2 + ((prefixP1 b p Λ₁ hnorm).M + 1) *
      (2 * (prefixP1 b p Λ₁ hnorm).M + 2))
  obtain ⟨K, Cg, hCR, hKP, hKT, hKX, hG, hr0a, hr0b⟩ :=
    prefixSmoothFacts_ring_s_tr_3_aux_gauge g Pr b p hnorm hN0 Λ₁ hNe P hP1
  have hψpos := hG.psi0_pos
  have hψle := hG.psi0_le
  have hγ : 1 ≤ (prefixP1 b p Λ₁ hnorm).gammaStar := by
    unfold Layer.LayerParams.gammaStar
    rw [le_div_iff₀ hψpos]; linarith
  have hψ : (prefixP1 b p Λ₁ hnorm).psi0 ≤ 6.5 := by linarith
  have hphase := fun t (_ : t ∈ Icc (prefixBg Pr b p).tIn (prefixBg Pr b p).τ) ↦
    prefixSmoothFacts_ring_s_tr_3_aux_phase g Pr b p hnorm Λ₁ hγ hNℓ t
  have hTh' : ∀ t : ℝ, ∀ k ≤ (prefixP1 b p Λ₁ hnorm).m0 + 2 + ((prefixP1 b p Λ₁ hnorm).M + 1) * (2 *
      (prefixP1 b p Λ₁ hnorm).M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((prefixBg Pr b p).Th t) ≤
        ENNReal.ofReal (K.P ^ (k + 1)) := by
    grind
  exact ⟨K, Cg, hCR, hKX, hKT, by rw [hKP]; exact hP1, hTh',
    prefixSmoothFacts_ring_s_tr_3_aux_recipeHyp g Pr b p hnorm Λ₁ K Cg (by rw [hKX]; exact hphase)
      (fun t _ k hk ↦ hTh' t k hk) hG ⟨hr0a, hr0b⟩ (by rw [hKT]) (by rw [hCR]) hγ hψ⟩

/-- The smoothness facts of the prefix layer when its support fits in `ell0Ring`. -/
private theorem prefixSmoothFacts_ring_s_tr_3_aux_main (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (b : RingBaseParams g) (p : Tower.BaseParams)
    (hnorm : b.kapC * p.A0 = 1e5) (hN0 : 1 ≤ p.N0) (Λ₁ : ℝ)
    (hNe : Real.exp (Real.exp 1) ≤ (prefixP1 b p Λ₁ hnorm).N)
    (hNℓ : (prefixP1 b p Λ₁ hnorm).gammaStar * (prefixP1 b p Λ₁ hnorm).ell ≤
      Layer.ell0Ring g (prefixP1 b p Λ₁ hnorm).gammaStar 1) :
    PrefixSmoothFacts Kop Pr χ₀ b p Λ₁ hnorm := by
  obtain ⟨K, Cg, -, -, -, -, -, hH⟩ :=
    prefixSmoothFacts_ring_s_tr_3_aux_recipeHypPkg g Pr b p hnorm hN0 Λ₁ hNe hNℓ
  exact prefixSmoothFacts_ring_s_tr_3_aux_of_recipeHyp g Pr Kop hK χ₀ hχ b p hnorm Λ₁
      K p.N0 Cg hH rfl

/-- An explicit frequency threshold gives `N ≥ e^e` and the support condition `γ* ℓ ≤ ell0Ring`. -/
theorem prefixSmoothFacts_ring_s_tr_3_aux_threshold (g : RingGeom) (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (hnorm : b.kapC * p.A0 = 1e5) (Λ₁ : ℝ)
    (hN : max (Real.exp (Real.exp 1))
      (((10 / (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)))) /
        Layer.ell0Ring g (10 / (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)))) 1) ^ (40 :
          ℕ)) ≤ (prefixP1 b p Λ₁ hnorm).N) :
    Real.exp (Real.exp 1) ≤ (prefixP1 b p Λ₁ hnorm).N ∧
    (prefixP1 b p Λ₁ hnorm).gammaStar * (prefixP1 b p Λ₁ hnorm).ell ≤
      Layer.ell0Ring g (prefixP1 b p Λ₁ hnorm).gammaStar 1 := by
  have hNe : Real.exp (Real.exp 1) ≤ (prefixP1 b p Λ₁ hnorm).N := (le_max_left _ _).trans hN
  refine ⟨hNe, ?_⟩
  have hγeq : (prefixP1 b p Λ₁ hnorm).gammaStar =
      10 / (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) := by
    change 10 / (0.45 / Real.sqrt 2 * (b.kapC * p.A0) ^ (-(1 / 3 : ℝ))) = _; rw [hnorm]
  set γc : ℝ := 10 / (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) with hγc
  have hψpos : 0 < 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) :=
    mul_pos (div_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num)))
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hγpos : 0 < γc := by rw [hγc]; exact div_pos (by norm_num) hψpos
  have hℓ0pos : 0 < Layer.ell0Ring g γc 1 := by
    unfold Layer.ell0Ring
    refine lt_min one_pos (lt_min (by linarith [g.R₀_pos]) ?_)
    rw [div_one, sub_pos, show (-(1/2 : ℝ)) = -((1 : ℝ)/2) by ring, Real.rpow_neg (by norm_num)]
    rw [lt_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)]
    have : (2 : ℝ) ^ ((1 : ℝ)/2) < 3 := by cega
    rw [one_div (3 : ℝ)] at *
    simpa using this
  rw [hγeq]
  have hNpos : 0 < (prefixP1 b p Λ₁ hnorm).N := Real.exp_pos _
  have hβ : (prefixP1 b p Λ₁ hnorm).β = 1 / 80 := rfl
  have hell : (prefixP1 b p Λ₁ hnorm).ell = (prefixP1 b p Λ₁ hnorm).N ^ (-(1 / 40 : ℝ)) := by
    unfold Layer.LayerParams.ell; rw [hβ]; norm_num
  rw [hell]
  have h40 : (γc / Layer.ell0Ring g γc 1) ^ (40 : ℕ) ≤ (prefixP1 b p Λ₁ hnorm).N :=
    (le_max_right _ _).trans hN
  have hq0 : 0 ≤ γc / Layer.ell0Ring g γc 1 := div_nonneg hγpos.le hℓ0pos.le
  have hroot : γc / Layer.ell0Ring g γc 1 ≤ (prefixP1 b p Λ₁ hnorm).N ^ ((1 : ℝ) / 40) := by
    have h1 : ((γc / Layer.ell0Ring g γc 1) ^ (40 : ℕ)) ^ ((1 : ℝ)/40) ≤
        (prefixP1 b p Λ₁ hnorm).N ^ ((1 : ℝ)/40) :=
      Real.rpow_le_rpow (by positivity) h40 (by norm_num)
    have h2 : ((γc / Layer.ell0Ring g γc 1) ^ (40 : ℕ)) ^ ((1 : ℝ)/40) =
        γc / Layer.ell0Ring g γc 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]; norm_num
    rw [h2] at h1; exact h1
  have hNr : 0 < (prefixP1 b p Λ₁ hnorm).N ^ ((1 : ℝ) / 40) := Real.rpow_pos_of_pos hNpos _
  rw [show (-(1 / 40 : ℝ)) = -((1 : ℝ)/40) by ring, Real.rpow_neg hNpos.le]
  rw [div_le_iff₀ hℓ0pos] at hroot
  calc γc * ((prefixP1 b p Λ₁ hnorm).N ^ ((1 : ℝ) / 40))⁻¹
      = γc / (prefixP1 b p Λ₁ hnorm).N ^ ((1 : ℝ) / 40) := (div_eq_mul_inv _ _).symm
    _ ≤ Layer.ell0Ring g γc 1 := by
      rw [div_le_iff₀ hNr]; linarith [mul_comm (Layer.ell0Ring g γc 1)
          ((prefixP1 b p Λ₁ hnorm).N ^ ((1 : ℝ)/40))]

/-- Above a frequency threshold, the prefix layer has the smoothness facts `PrefixSmoothFacts` for
every base with `κ_c A₀ = 10⁵` and `√(κ_c A₀)/2 ≤ N₀`. -/
theorem prefixSmoothFacts_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (b : RingBaseParams g) :
    ∃ Nsm : ℝ, ∀ (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5),
      Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0 →
      ∀ Λ₁ : ℝ, Nsm ≤ (prefixP1 b p Λ₁ hnorm).N → PrefixSmoothFacts Kop Pr χ₀ b p Λ₁ hnorm := by
  refine ⟨max (Real.exp (Real.exp 1))
      (((10 / (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)))) /
        Layer.ell0Ring g (10 / (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)))) 1) ^ (40 :
          ℕ)), fun p hnorm hN0 Λ₁ hN ↦ ?_⟩
  have hN0' : 1 ≤ p.N0 := by
    have h : Real.sqrt (1e5 : ℝ) / 2 ≤ p.N0 := by rw [← hnorm]; exact hN0
    have h4 : (2 : ℝ) ≤ Real.sqrt 1e5 := by cega
    linarith
  obtain ⟨hNe, hNℓ⟩ := prefixSmoothFacts_ring_s_tr_3_aux_threshold g b p hnorm Λ₁ hN
  exact prefixSmoothFacts_ring_s_tr_3_aux_main g Pr Kop hK χ₀ hχ b p hnorm hN0' Λ₁ hNe hNℓ

/-- The base layer swirl of the prefix tower is the planar base wave read around the centre. -/
private theorem base_prefix_family_ring_aux_thL0 (g : RingGeom) (Pr : Profiles)
    (Kop : KOp) (χ₀ : R2 → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5) (Λ₁ : ℝ)
    (xc : ℝ → R2) :
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ xc).pl.θL 0 =
      fun t x ↦ p.Theta0 * Real.sin (p.N0 * (x + xc t) 1) * Pr.f (b.ell0⁻¹ • (x + xc t)) := rfl

/-- The base layer vorticity of the prefix tower vanishes. -/
private theorem base_prefix_family_ring_aux_omL0 (g : RingGeom) (Pr : Profiles)
    (Kop : KOp) (χ₀ : R2 → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5) (Λ₁ : ℝ)
    (xc : ℝ → R2) :
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ xc).pl.omL 0 = fun _ _ ↦ 0 := rfl

/-- The base layer velocity of the prefix tower vanishes. -/
private theorem base_prefix_family_ring_aux_uL0 (g : RingGeom) (Pr : Profiles)
    (Kop : KOp) (χ₀ : R2 → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5) (Λ₁ : ℝ)
    (xc : ℝ → R2) :
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ xc).pl.uL 0 = fun _ _ ↦ 0 := rfl

/-- The base layer fields and phase of the prefix tower do not depend on the gain `Λ₁`. -/
theorem base_prefix_family_ring_aux_fields0 (g : RingGeom) (Pr : Profiles) (Kop : KOp) (χ₀ : R2 → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5) (Λ₁ Λ₂ : ℝ)
    (xc : ℝ → R2) (t' : ℝ) :
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₂ xc).pl.θL 0 t' =
        (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ xc).pl.θL 0 t' ∧
      (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₂ xc).pl.omL 0 t' =
        (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ xc).pl.omL 0 t' ∧
      (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₂ xc).pl.uL 0 t' =
        (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ xc).pl.uL 0 t' ∧
      (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₂ xc).pl.X 0 t' =
        (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ xc).pl.X 0 t' :=
  ⟨congrFun ((base_prefix_family_ring_aux_thL0 g Pr Kop χ₀ b p hnorm Λ₂ xc).trans
      (base_prefix_family_ring_aux_thL0 g Pr Kop χ₀ b p hnorm Λ₁ xc).symm) t',
    congrFun ((base_prefix_family_ring_aux_omL0 g Pr Kop χ₀ b p hnorm Λ₂ xc).trans
      (base_prefix_family_ring_aux_omL0 g Pr Kop χ₀ b p hnorm Λ₁ xc).symm) t',
    congrFun ((base_prefix_family_ring_aux_uL0 g Pr Kop χ₀ b p hnorm Λ₂ xc).trans
      (base_prefix_family_ring_aux_uL0 g Pr Kop χ₀ b p hnorm Λ₁ xc).symm) t', rfl⟩

end EulerBlowup.Ring.Tower
