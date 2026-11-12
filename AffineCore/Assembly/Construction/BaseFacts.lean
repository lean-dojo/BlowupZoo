/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Assembly.Construction.AssembledFields
import AffineCore.Cascade.Proofs.Planar.Lem31C
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Lit.PolarLaplace
import PDE.Analysis.Calculus.Laplacian.Composition
import PDE.FDeriv.PartialDeriv.Support

import AffineCore.Skeleton.Construction.BaseCalculus
import AffineCore.Cascade.Framework.Planar.SlabCalculus
import AffineCore.Framework.Planar.MixedDerivBridge
import AffineCore.Cascade.Framework.Planar.SlabNorms
import AffineCore.Design.Statement.Profiles
import AffineCore.Gauge.Statement.StdHyp
import AffineCore.Cascade.Statement.LayerFields
public import AffineCore.Assembly.Construction.OwnedForces
import AffineCore.Cascade.Proofs.Planar.SubstNormBounds
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import AffineCore.Skeleton.Framework.StageAux.Stage1ExactLanding

/-!
# The base fields of Proposition 7.1

We prove the facts about the base fields that the parts of the manuscript's Proposition 7.1 assemble
(`BaseProfileSwapStatement` to `BaseLinearAtOriginStatement`, book chapter 17). The base temperature
swaps the sine datum for the profile form during `[0, 1]` and is then the profile form turned by
`ê_0 = unitAt (-ψ)`. The base stream function is `ψ' H`, a rigid rotation on the ball of radius
`R_0 + 1`, at rest before `t = 1`.

Part (a): smoothness, oddness, support in the ball of radius `R_0`, the value `thetaIn` at `t = 0`,
the interpolation `η θ♯ + (1 - η) θ_in` for `t ≤ 1` and finite space-time `C^k` norms
(`cnormST_baseTheta_lt_top`). Part (b): `u = ψ' R x` and `ω = 2 ψ'` on the core. Part (c):
the temperature force `η' (θ♯ - θ_in)` is odd, supported in the ball and zero after `t = 1`
(`forceThetaBase_eq`). Part (d): the vorticity force `ψ'' ΔH - ∂_0 θ` and its support. Part
(e): the derivatives at the origin and the exact linear form `θ = -A_0 ⟨ê_0, x⟩` on the ball of
radius `2` inside the base strip (`baseTheta_linear_cell`). The stirring hypotheses are
`IsStirring` and `IsBoundedStirring`, which Lemma S and Theorem A supply.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Laplacian
open scoped ContDiff ENNReal NNReal

namespace AffineCore.Assembly

open BoussinesqBlowup Planar AffineCore.Fields BaseCalculus

namespace BaseFacts

open PDE

/-- The base profile term is the profile form with `c = -A_0 / N_0`, `N = N_0`, profile `F`, cutoff
`χ_0` and direction `unitAt (-ψ)`. -/
private theorem prop71_baseTheta0_eq (P : DesignParams) (S : SkeletonReadout) (t : ℝ) :
    baseTheta0 P S t = thetaZeroOf (-(P.A0 / P.N0)) P.N0 P.F P.chi0
      (Mat2.unitAt (-S.psi t)) := by
  rfl

/-- On the ball of radius `R_0 + 1` the base velocity is the rigid rotation `ψ' R x`. -/
theorem baseU_eq_rotGen {P : DesignParams} (hA : P.Admissible) (S : SkeletonReadout)
    (t : ℝ) {x : R2}
    (hx : ‖x‖ < P.R0 + 1) : baseU P S t x = S.psidot t • Mat2.rotGen x := by
  rw [baseU, Mat2.rotGen_apply, show basePsi P S t = fun y ↦ S.psidot t * P.H y from rfl,
    perpGrad_const_mul,
    perpGrad_eq_perp_of_quadratic hA.H_core hx]

/-- On the ball of radius `R_0 + 1` the base velocity has derivative `ψ' R`. -/
theorem hasFDerivAt_baseU {P : DesignParams} (hA : P.Admissible) (S : SkeletonReadout)
    (t : ℝ) {x : R2}
    (hx : ‖x‖ < P.R0 + 1) : HasFDerivAt (baseU P S t) (S.psidot t • Mat2.rotGen) x := by
  have ho : IsOpen {y : R2 | ‖y‖ < P.R0 + 1} := isOpen_lt continuous_norm continuous_const
  have hev : baseU P S t =ᶠ[𝓝 x] fun y ↦ (S.psidot t • Mat2.rotGen) y := by
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [baseU_eq_rotGen hA S t hy]
    rfl
  exact ((S.psidot t • Mat2.rotGen).hasFDerivAt).congr_of_eventuallyEq hev

/-- On the ball of radius `R_0 + 1` the base vorticity is `2 ψ'`. -/
theorem baseOmega_eq {P : DesignParams} (hA : P.Admissible) (S : SkeletonReadout)
    (t : ℝ) {x : R2}
    (hx : ‖x‖ < P.R0 + 1) : baseOmega P S t x = 2 * S.psidot t := by
  rw [baseOmega, show basePsi P S t = fun y ↦ S.psidot t * P.H y from rfl,
    laplacian_const_mul hA.H_smooth, laplacian_eq_two_of_quadratic hA.H_smooth hA.H_core hx]
  ring

/-- The base vorticity is integrable with zero integral. -/
theorem baseOmega_integral_eq_zero {P : DesignParams} (hA : P.Admissible)
    (S : SkeletonReadout) (t : ℝ) :
    Integrable (baseOmega P S t) ∧ ∫ x, baseOmega P S t x = 0 := by
  have h : baseOmega P S t = fun x ↦ S.psidot t * Δ P.H x := by
    funext x
    rw [baseOmega, show basePsi P S t = fun y ↦ S.psidot t * P.H y from rfl,
      laplacian_const_mul hA.H_smooth]
  have hi : Integrable (fun x ↦ Δ P.H x) :=
    (BoussinesqBlowup.Lit.continuous_laplacian P.H
      (hA.H_smooth.of_le (by exact WithTop.coe_le_coe.mpr le_top))).integrable_of_hasCompactSupport
      (BoussinesqBlowup.Lit.hasCompactSupport_laplacian P.H (hasCompactSupport_H hA))
  rw [h]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, integral_laplacian_eq_zero_of_compact hA.H_smooth
      (hasCompactSupport_H hA), mul_zero]

/-- The stirring data needed for part (a): `ψ` smooth on `[0, T_*)` with derivative `ψ'`, zero on
`[0, 1]`, and every derivative of `ψ` bounded. -/
@[expose] def IsBoundedStirring (S : SkeletonReadout) : Prop :=
  ContDiffOn ℝ ∞ S.psi (Ico 0 S.Tstar) ∧
  (∀ t ∈ Ico 0 S.Tstar, HasDerivWithinAt S.psi (S.psidot t) (Ico 0 S.Tstar) t) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, S.psi t = 0) ∧
  (∀ n : ℕ, ∃ M : ℝ, ∀ t ∈ Ico 0 S.Tstar, ‖iteratedDerivWithin n S.psi (Ico 0 S.Tstar) t‖ ≤ M)

/-- The stirring data needed for the other parts: `ψ` smooth on `[0, T_*)` with derivative `ψ'` and
zero on `[0, 1]`. -/
def IsStirring (S : SkeletonReadout) : Prop :=
  ContDiffOn ℝ ∞ S.psi (Ico 0 S.Tstar) ∧
  (∀ t ∈ Ico 0 S.Tstar, HasDerivWithinAt S.psi (S.psidot t) (Ico 0 S.Tstar) t) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, S.psi t = 0)

/-- The data of part (a) contain the core data. -/
theorem isStirring_of_isBoundedStirring {S : SkeletonReadout} (h : IsBoundedStirring S) :
    IsStirring S :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- The base profile term is smooth in `(t, x)` on `[0, T_*) × R2`. -/
theorem baseTheta0_contDiffOn {P : DesignParams} (hA : P.Admissible) {S : SkeletonReadout}
    (hB : IsStirring S) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ baseTheta0 P S z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) := by
  have h := thetaZeroOf_contDiffOn hA.F_smooth hA.chi0_cutoff.1 hB.1 (-(P.A0 / P.N0)) P.N0
  refine h.congr ?_
  rintro ⟨t, x⟩ -
  change baseTheta0 P S t x = _
  rw [prop71_baseTheta0_eq]

/-- The base profile term vanishes outside the ball of radius `R_0`. -/
private theorem prop71_baseTheta0_eq_zero {P : DesignParams} (hA : P.Admissible)
    (S : SkeletonReadout) (t : ℝ)
    {y : R2} (hy : P.R0 ≤ ‖y‖) : baseTheta0 P S t y = 0 := by
  rw [baseTheta0, chi0_eq_zero hA hy, mul_zero]

/-- Corotation of the base: the profile term is transported exactly by the base velocity,
`∂_t θ_0 + u · ∇θ_0 = 0`. -/
theorem baseTheta0_corotation {P : DesignParams} (hA : P.Admissible) {S : SkeletonReadout}
    (hB : IsStirring S)
    {t : ℝ} (ht : t ∈ Ico 0 S.Tstar) (x : R2) :
    pdt (baseTheta0 P S) t x + advect (baseU P S t) (baseTheta0 P S t) x = 0 := by
  by_cases hx : ‖x‖ < P.R0 + 1
  · have hpdt : pdt (baseTheta0 P S) t x = derivWithin
        (fun τ ↦ thetaZeroOf (-(P.A0 / P.N0)) P.N0 P.F P.chi0 (Mat2.unitAt (-S.psi τ)) x)
        (Ico 0 S.Tstar) t := by
      rw [pdt, derivWithin_congr_set (Ici_eventuallyEq_Ico ht)]
      simp only [prop71_baseTheta0_eq]
    have hu : baseU P S t x = (fun y ↦ S.psidot t • Mat2.perp y) x := by
      rw [baseU_eq_rotGen hA S t hx, Mat2.rotGen_apply]
    rw [hpdt, advect_congr_point (v := fun y ↦ S.psidot t • Mat2.perp y) hu,
        prop71_baseTheta0_eq]
    exact thetaZeroOf_corotation (hA.F_smooth.differentiable (by simp))
        (hA.chi0_cutoff.1.differentiable (by simp))
      hA.chi0_cutoff.2.2.1 (hB.2.1 t ht) (uniqueDiffOn_Ico 0 S.Tstar t ht) _ _ x
  · have hR : P.R0 ≤ ‖x‖ := by linarith
    have h1 : pdt (baseTheta0 P S) t x = 0 := by
      unfold pdt
      have : (fun τ ↦ baseTheta0 P S τ x) = fun _ ↦ 0 :=
        funext fun τ ↦ prop71_baseTheta0_eq_zero hA S τ hR
      rw [this]
      simp
    have h2 : ∀ j : Fin 2, pd j (baseTheta0 P S t) x = 0 := fun j ↦ by
      have ho : IsOpen {y : R2 | P.R0 < ‖y‖} := isOpen_lt continuous_const continuous_norm
      have hev : baseTheta0 P S t =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [ho.mem_nhds (show P.R0 < ‖x‖ by linarith)] with y hy
        exact prop71_baseTheta0_eq_zero hA S t hy.le
      rw [pd, hev.fderiv_eq]
      simp
    rw [h1, advect, h2 0, h2 1]
    ring

/-- The stirring rate vanishes before `t = 1`. -/
private theorem prop71_psidot_eq_zero {S : SkeletonReadout} (hB : IsStirring S) {t : ℝ}
    (ht : t ∈ Ico 0 S.Tstar)
    (ht1 : t < 1) : S.psidot t = 0 :=
  AssembledFields.psidot_eq_zero_of_lt_one hB.2.1 hB.2.2 ht ht1

/-- Time derivative of the base temperature: that of the profile term minus `η' (θ_in - θ♯)`. -/
private theorem prop71_pdt_baseTheta {P : DesignParams} (hA : P.Admissible) {S : SkeletonReadout}
    (hB : IsStirring S)
    {t : ℝ} (ht : t ∈ Ico 0 S.Tstar) (x : R2) :
    pdt (baseTheta P S) t x = pdt (baseTheta0 P S) t x
      - deriv P.eta t * (thetaIn P.A0 P.chi0 x - baseTheta0Sharp P x) := by
  have hU := uniqueDiffOn_Ico 0 S.Tstar t ht
  have h0 : HasDerivWithinAt (fun τ ↦ baseTheta0 P S τ x)
      (derivWithin (fun τ ↦ baseTheta0 P S τ x) (Ico 0 S.Tstar) t) (Ico 0 S.Tstar) t := by
    have h :=
      hasDerivWithinAt_thetaZeroOf (hA.F_smooth.differentiable (by simp)) (hB.2.1 t ht)
      (-(P.A0 / P.N0)) P.N0 P.chi0 x
    simp only [prop71_baseTheta0_eq]
    exact h.differentiableWithinAt.hasDerivWithinAt
  have h1 : HasDerivWithinAt (fun τ ↦ (1 - P.eta τ) * (thetaIn P.A0 P.chi0 x - baseTheta0Sharp P x))
      ((0 - deriv P.eta t) * (thetaIn P.A0 P.chi0 x - baseTheta0Sharp P x)) (Ico 0 S.Tstar) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub
      ((hA.eta_smooth.differentiable (by simp) t).hasDerivAt)).hasDerivWithinAt).mul_const _
  have h2 : HasDerivWithinAt (fun τ ↦ baseTheta P S τ x)
      (derivWithin (fun τ ↦ baseTheta0 P S τ x) (Ico 0 S.Tstar) t
        + (0 - deriv P.eta t) * (thetaIn P.A0 P.chi0 x - baseTheta0Sharp P x)) (Ico 0 S.Tstar) t :=
    h0.add h1
  rw [pdt, pdt, derivWithin_congr_set (Ici_eventuallyEq_Ico ht),
    derivWithin_congr_set (Ici_eventuallyEq_Ico ht), h2.derivWithin hU]
  ring

/-- The base profile term is differentiable in space. -/
theorem baseTheta0_differentiableAt {P : DesignParams} (hA : P.Admissible)
    (S : SkeletonReadout)
    (t : ℝ) (x : R2) : DifferentiableAt ℝ (baseTheta0 P S t) x := by
  rw [prop71_baseTheta0_eq]
  exact (hasFDerivAt_thetaZeroOf (hA.F_smooth.differentiable (by simp))
    (hA.chi0_cutoff.1.differentiable (by simp)) _ _ _ x).differentiableAt

/-- The swapped profile `θ♯` is the profile form with direction `e_1`. -/
private theorem prop71_baseTheta0Sharp_eq (P : DesignParams) :
    baseTheta0Sharp P = thetaZeroOf (-(P.A0 / P.N0)) P.N0 P.F P.chi0 (e 1) := by
  funext x
  rw [baseTheta0Sharp, thetaZeroOf, inner_e_left]

/-- The swapped profile `θ♯` is differentiable. -/
private theorem prop71_baseTheta0Sharp_differentiableAt {P : DesignParams}
    (hA : P.Admissible) (x : R2) :
    DifferentiableAt ℝ (baseTheta0Sharp P) x := by
  rw [prop71_baseTheta0Sharp_eq]
  exact (hasFDerivAt_thetaZeroOf (hA.F_smooth.differentiable (by simp))
    (hA.chi0_cutoff.1.differentiable (by simp)) _ _ _ x).differentiableAt

/-- The base velocity vanishes before `t = 1`. -/
private theorem prop71_baseU_eq_zero_of_lt_one {P : DesignParams} {S : SkeletonReadout}
    (hB : IsStirring S) {t : ℝ} (ht : t ∈ Ico 0 S.Tstar) (ht1 : t < 1) (x : R2) :
      baseU P S t x = 0 := by
  rw [baseU, show basePsi P S t = fun y ↦ S.psidot t * P.H y from rfl,
    perpGrad_const_mul,
    prop71_psidot_eq_zero hB ht ht1, zero_smul]

/-- Part (c): the temperature force of the base is `η' (θ♯ - θ_in)`. -/
theorem forceThetaBase_eq {P : DesignParams} (hA : P.Admissible) {S : SkeletonReadout}
    (hB : IsStirring S) {t : ℝ} (ht : t ∈ Ico 0 S.Tstar) (x : R2) :
    Planar.Rtheta (baseTheta P S) (basePsi P S) t x =
      deriv P.eta t * (baseTheta0Sharp P x - thetaIn P.A0 P.chi0 x) := by
  have hg : DifferentiableAt ℝ (fun y ↦ thetaIn P.A0 P.chi0 y - baseTheta0Sharp P y) x :=
    (thetaIn_differentiableAt hA x).sub (prop71_baseTheta0Sharp_differentiableAt hA x)
  have hadv : advect (baseU P S t) (baseTheta P S t) x
      = advect (baseU P S t) (baseTheta0 P S t) x
        + (1 - P.eta t) * advect (baseU P S t) (fun y ↦
          thetaIn P.A0 P.chi0 y - baseTheta0Sharp P y) x := by
    rw [show baseTheta P S t = fun y ↦ baseTheta0 P S t y
        + (1 - P.eta t) * (thetaIn P.A0 P.chi0 y - baseTheta0Sharp P y) from rfl,
      BoussinesqBlowup.advect_add_apply _ (baseTheta0_differentiableAt hA S t x)
        (hg.const_mul _),
        BoussinesqBlowup.advect_const_mul]
  have hkill : (1 - P.eta t)
      * advect (baseU P S t) (fun y ↦ thetaIn P.A0 P.chi0 y - baseTheta0Sharp P y) x = 0 := by
    by_cases h1 : 1 ≤ t
    · rw [hA.eta_one t h1, sub_self, zero_mul]
    · rw [advect, prop71_baseU_eq_zero_of_lt_one hB ht (not_le.1 h1) x]
      simp
  have hcor := baseTheta0_corotation hA hB ht x
  rw [Planar.Rtheta, prop71_pdt_baseTheta hA hB ht x, show perpGrad (basePsi P S t) = baseU P S t
    from rfl, hadv]
  linarith

/-- The temperature force of the base is odd in `x`. -/
theorem forceThetaBase_odd {P : DesignParams} (hA : P.Admissible) {S : SkeletonReadout}
    (hB : IsStirring S) :
      Planar.OddOn (Ico 0 S.Tstar) (Planar.Rtheta (baseTheta P S) (basePsi P S)) := by
  intro t ht x
  rw [forceThetaBase_eq hA hB ht, forceThetaBase_eq hA hB ht,
      prop71_baseTheta0Sharp_eq,
    thetaIn_eq_thetaZeroOf, thetaZeroOf_odd hA.F_odd hA.chi0_cutoff.2.2.1,
    thetaZeroOf_odd (fun s ↦ Real.sin_neg s) hA.chi0_cutoff.2.2.1]
  ring

/-- The temperature force of the base is supported in the ball of radius `R_0`. -/
theorem forceThetaBase_tsupport {P : DesignParams} (hA : P.Admissible) {S : SkeletonReadout}
    (hB : IsStirring S) {t : ℝ} (ht : t ∈ Ico 0 S.Tstar) :
    tsupport (Planar.Rtheta (baseTheta P S) (basePsi P S) t) ⊆ Metric.ball (0 : R2) P.R0 := by
  refine (closure_minimal ?_ (isClosed_tsupport P.chi0)).trans hA.chi0_support
  intro y hy
  by_contra h
  apply hy
  have hχ : P.chi0 y = 0 := image_eq_zero_of_notMem_tsupport h
  rw [forceThetaBase_eq hA hB ht, prop71_baseTheta0Sharp_eq, thetaIn_eq_thetaZeroOf,
    thetaZeroOf_eq_zero _ _ _ hχ, thetaZeroOf_eq_zero _ _ _ hχ, sub_self, mul_zero]

/-- The temperature force of the base vanishes for `t > 1`. -/
theorem forceThetaBase_eq_zero {P : DesignParams} (hA : P.Admissible) {S : SkeletonReadout}
    (hB : IsStirring S) {t : ℝ} (ht : t ∈ Ico 0 S.Tstar) (ht1 : 1 < t) (x : R2) :
    Planar.Rtheta (baseTheta P S) (basePsi P S) t x = 0 := by
  have hη : deriv P.eta t = 0 := by
    have hev : P.eta =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht1] with τ hτ
      exact hA.eta_one τ (le_of_lt hτ)
    rw [hev.deriv_eq, deriv_const]
  rw [forceThetaBase_eq hA hB ht, hη, zero_mul]

/-- At the origin the base temperature has derivative `⟨-A_0 ê_0, ·⟩`. -/
theorem hasFDerivAt_baseTheta_origin {P : DesignParams} (hA : P.Admissible)
    (S : SkeletonReadout)
    (t : ℝ) : HasFDerivAt (baseTheta P S t) (innerSL ℝ ((-P.A0) • S.ehat 0 t) : R2 →L[ℝ] ℝ) 0 := by
  have hN : P.N0 ≠ 0 := (N0_pos hA).ne'
  have hcN : -(P.A0 / P.N0) * P.N0 = -P.A0 := by field_simp
  have hχ0 : P.chi0 0 = 1 := hA.chi0_cutoff.2.2.2 0 (by simp)
  have hχd : Differentiable ℝ P.chi0 := hA.chi0_cutoff.1.differentiable (by simp)
  have h0 : HasFDerivAt (baseTheta0 P S t)
      ((-P.A0) • (innerSL ℝ (S.ehat 0 t) : R2 →L[ℝ] ℝ)) 0 := by
    rw [prop71_baseTheta0_eq, ← hcN, ehat_zero_eq_unitAt]
    exact hasFDerivAt_thetaZeroOf_origin (hA.F_smooth.differentiable (by simp)) hχd
        (F_zero hA)
      (deriv_F_zero hA) hχ0 _ _ _
  have hIn : HasFDerivAt (thetaIn P.A0 P.chi0) ((-P.A0) • (innerSL ℝ (e 1) : R2 →L[ℝ] ℝ)) 0 := by
    rw [thetaIn_eq_thetaZeroOf, ← hcN]
    exact hasFDerivAt_thetaZeroOf_origin Real.differentiable_sin hχd Real.sin_zero
      (by rw [Real.deriv_sin, Real.cos_zero]) hχ0 _ _ _
  have hSh : HasFDerivAt (baseTheta0Sharp P) ((-P.A0) • (innerSL ℝ (e 1) : R2 →L[ℝ] ℝ)) 0 := by
    rw [prop71_baseTheta0Sharp_eq, ← hcN]
    exact hasFDerivAt_thetaZeroOf_origin (hA.F_smooth.differentiable (by simp)) hχd
        (F_zero hA)
      (deriv_F_zero hA) hχ0 _ _ _
  have h := h0.add ((hIn.sub hSh).const_mul (1 - P.eta t))
  rw [sub_self, smul_zero, add_zero] at h
  rw [innerSL_smul]
  exact h

/-- At the origin the base velocity has derivative `ψ' R`. -/
theorem hasFDerivAt_baseU_origin {P : DesignParams} (hA : P.Admissible)
    (S : SkeletonReadout) (t : ℝ) :
    HasFDerivAt (baseU P S t) (S.psidot t • Mat2.rotGen) 0 :=
  hasFDerivAt_baseU hA S t (by rw [norm_zero]; linarith [hA.two_lt_R0])

/-- Exact linearity on the core: for `t ≥ 1`, `‖x‖ < 2` and `|N_0 ⟨ê_0, x⟩| < s_0`, the base
temperature is `-A_0 ⟨ê_0, x⟩`. -/
theorem baseTheta_linear_cell {P : DesignParams} (hA : P.Admissible)
    (S : SkeletonReadout) {t : ℝ}
    (ht1 : 1 ≤ t) {x : R2} (hx : ‖x‖ < 2) (hcell : |P.N0 * inner ℝ (S.ehat 0 t) x| < P.s0) :
    baseTheta P S t x = -(P.A0 * inner ℝ (S.ehat 0 t) x) := by
  have hN : P.N0 ≠ 0 := (N0_pos hA).ne'
  rw [baseTheta, hA.eta_one t ht1, sub_self, zero_mul, add_zero, baseTheta0,
    hA.F_linear _ hcell.le, hA.chi0_cutoff.2.2.2 x hx]
  field_simp

/-- The profile form is smooth when `F` and `χ` are. -/
private theorem prop71_thetaZeroOf_contDiff {F : ℝ → ℝ} {χ : R2 → ℝ} (hF : ContDiff ℝ ∞ F)
    (hχ : ContDiff ℝ ∞ χ)
    (c N : ℝ) (eh : R2) : ContDiff ℝ ∞ (thetaZeroOf c N F χ eh) := by
  unfold thetaZeroOf
  exact (contDiff_const.mul
      (hF.comp (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)))).mul hχ

/-- The datum `thetaIn` is smooth. -/
private theorem prop71_thetaIn_contDiff {P : DesignParams} (hA : P.Admissible) :
    ContDiff ℝ ∞ (thetaIn P.A0 P.chi0) := by
  rw [thetaIn_eq_thetaZeroOf]
  exact prop71_thetaZeroOf_contDiff Real.contDiff_sin hA.chi0_cutoff.1 _ _ _

/-- The swapped profile `θ♯` is smooth. -/
private theorem prop71_baseTheta0Sharp_contDiff {P : DesignParams} (hA : P.Admissible) :
    ContDiff ℝ ∞ (baseTheta0Sharp P) := by
  rw [prop71_baseTheta0Sharp_eq]
  exact prop71_thetaZeroOf_contDiff hA.F_smooth hA.chi0_cutoff.1 _ _ _

/-- The base temperature is smooth in `(t, x)` on `[0, T_*) × R2`. -/
theorem baseTheta_contDiffOn {P : DesignParams} (hA : P.Admissible) {S : SkeletonReadout}
    (hB : IsStirring S) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ baseTheta P S z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) := by
  unfold baseTheta
  refine (baseTheta0_contDiffOn hA hB).add ((contDiffOn_const.sub ?_).mul ?_)
  · exact hA.eta_smooth.comp_contDiffOn contDiffOn_fst
  · exact ((prop71_thetaIn_contDiff hA).sub (prop71_baseTheta0Sharp_contDiff hA)).comp_contDiffOn
        contDiffOn_snd

/-- The base temperature is odd in `x`. -/
theorem baseTheta_odd {P : DesignParams} (hA : P.Admissible) (S : SkeletonReadout)
    (t : ℝ) (x : R2) :
    baseTheta P S t (-x) = -baseTheta P S t x := by
  have hr := hA.chi0_cutoff.2.2.1
  rw [baseTheta, baseTheta, prop71_baseTheta0_eq, prop71_baseTheta0Sharp_eq,
      thetaIn_eq_thetaZeroOf,
    thetaZeroOf_odd hA.F_odd hr, thetaZeroOf_odd hA.F_odd hr,
      thetaZeroOf_odd (fun s ↦ Real.sin_neg s) hr]
  ring

/-- The base temperature vanishes where `χ_0` does. -/
private theorem prop71_baseTheta_eq_zero_of_chi0 {P : DesignParams} (S : SkeletonReadout)
    (t : ℝ) {x : R2}
    (hx : P.chi0 x = 0) : baseTheta P S t x = 0 := by
  rw [baseTheta, prop71_baseTheta0_eq, prop71_baseTheta0Sharp_eq, thetaIn_eq_thetaZeroOf,
      thetaZeroOf_eq_zero _ _ _ hx,
    thetaZeroOf_eq_zero _ _ _ hx, thetaZeroOf_eq_zero _ _ _ hx]
  ring

/-- The base temperature is supported in the ball of radius `R_0`. -/
theorem baseTheta_tsupport {P : DesignParams} (hA : P.Admissible)
    (S : SkeletonReadout) (t : ℝ) :
    tsupport (baseTheta P S t) ⊆ Metric.ball (0 : R2) P.R0 := by
  refine (closure_minimal ?_ (isClosed_tsupport P.chi0)).trans hA.chi0_support
  intro y hy
  by_contra h
  exact hy (prop71_baseTheta_eq_zero_of_chi0 S t (image_eq_zero_of_notMem_tsupport h))

/-- With `ψ = 0` the base profile term is the swapped profile `θ♯`. -/
private theorem prop71_baseTheta0_of_psi_zero (P : DesignParams) {S : SkeletonReadout} {t : ℝ}
    (h : S.psi t = 0) :
    baseTheta0 P S t = baseTheta0Sharp P := by
  rw [prop71_baseTheta0_eq, prop71_baseTheta0Sharp_eq, h, neg_zero,
      Skeleton.StageAux.Stage1ExactLanding.unitAt_zero]

/-- At `t = 0` the base temperature is the datum `thetaIn`. -/
theorem baseTheta_zero {P : DesignParams} (hA : P.Admissible) {S : SkeletonReadout}
    (hB : IsStirring S)
    (x : R2) : baseTheta P S 0 x = thetaIn P.A0 P.chi0 x := by
  rw [baseTheta, prop71_baseTheta0_of_psi_zero P (hB.2.2 0 ⟨le_rfl, zero_le_one⟩),
      hA.eta_zero 0 le_rfl]
  ring

/-- For `t ≤ 1` the base temperature is `η θ♯ + (1 - η) θ_in`. -/
theorem baseTheta_of_le_one {P : DesignParams} {S : SkeletonReadout}
    (hB : IsStirring S) {t : ℝ}
    (ht : t ∈ Ico 0 S.Tstar) (ht1 : t ≤ 1) (x : R2) :
    baseTheta P S t x = P.eta t * baseTheta0Sharp P x + (1 - P.eta t) * thetaIn P.A0 P.chi0 x := by
  rw [baseTheta, prop71_baseTheta0_of_psi_zero P (hB.2.2 t ⟨ht.1, ht1⟩)]
  ring

/-- For `t ≥ 1` the base temperature is the turned profile term. -/
theorem baseTheta_of_one_le {P : DesignParams} (hA : P.Admissible)
    (S : SkeletonReadout) {t : ℝ}
    (ht1 : 1 ≤ t) (x : R2) : baseTheta P S t x = baseTheta0 P S t x := by
  rw [baseTheta, hA.eta_one t ht1]
  ring

/-- `|c F(N⟨ê, x⟩) χ(x)| ≤ |c| C_F C_χ` for bounds `C_F` on `F` and `C_χ` on `χ`. -/
private theorem prop71_abs_thetaZeroOf_le {F : ℝ → ℝ} {χ : R2 → ℝ} {CF Cχ : ℝ}
    (hF : ∀ s, |F s| ≤ CF)
    (hχ : ∀ y, |χ y| ≤ Cχ) (c N : ℝ) (eh x : R2) : |thetaZeroOf c N F χ eh x| ≤
      |c| * CF * Cχ := by
  rw [thetaZeroOf, abs_mul, abs_mul]
  have h1 := hF (N * inner ℝ eh x)
  have h2 := hχ x
  have : 0 ≤ CF := (abs_nonneg _).trans h1
  gcongr

/-- The base temperature is bounded by `(A_0 / N_0) C_χ (2 C_F + 1)`. -/
theorem abs_baseTheta_le {P : DesignParams} (hA : P.Admissible)
    (S : SkeletonReadout) {CF Cχ : ℝ}
    (hχ : ∀ y, |P.chi0 y| ≤ Cχ) (hF : ∀ s, |P.F s| ≤ CF) (t : ℝ) (x : R2) :
    |baseTheta P S t x| ≤ P.A0 / P.N0 * Cχ * (2 * CF + 1) := by
  have hc : |(-(P.A0 / P.N0))| = P.A0 / P.N0 := by
    rw [abs_neg, abs_of_nonneg]
    exact div_nonneg (le_trans zero_le_one hA.one_le_A0) (N0_pos hA).le
  have h0 : |baseTheta0 P S t x| ≤ P.A0 / P.N0 * CF * Cχ := by
    rw [prop71_baseTheta0_eq]
    exact (prop71_abs_thetaZeroOf_le hF hχ _ _ _ _).trans_eq (by rw [hc])
  have h1 : |baseTheta0Sharp P x| ≤ P.A0 / P.N0 * CF * Cχ := by
    rw [prop71_baseTheta0Sharp_eq]
    exact (prop71_abs_thetaZeroOf_le hF hχ _ _ _ _).trans_eq (by rw [hc])
  have h2 : |thetaIn P.A0 P.chi0 x| ≤ P.A0 / P.N0 * 1 * Cχ := by
    rw [thetaIn_eq_thetaZeroOf]
    exact (prop71_abs_thetaZeroOf_le (fun s ↦ Real.abs_sin_le_one s) hχ _ _ _ _).trans_eq
        (by rw [hc])
  have hη := Skeleton.StageAux.RecoverGParentCore.eta_mem_unit hA t
  have h3 : |1 - P.eta t| ≤ 1 := by grind
  calc |baseTheta P S t x|
      ≤ |baseTheta0 P S t x| + |1 -
        P.eta t| * (|thetaIn P.A0 P.chi0 x| + |baseTheta0Sharp P x|) := by
        rw [baseTheta]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have h4 := abs_sub (thetaIn P.A0 P.chi0 x) (baseTheta0Sharp P x)
        have h5 := abs_nonneg (1 - P.eta t)
        nlinarith
    _ ≤ P.A0 / P.N0 * CF * Cχ + 1 * (P.A0 / P.N0 * 1 * Cχ + P.A0 / P.N0 * CF * Cχ) := by
        gcongr
    _ = P.A0 / P.N0 * Cχ * (2 * CF + 1) := by ring

/-- The stirring rate is the derivative of `ψ` within `[0, T_*)`. -/
private theorem prop71_psidot_eq_derivWithin {S : SkeletonReadout} (hB : IsStirring S) {t : ℝ}
    (ht : t ∈ Ico 0 S.Tstar) :
    S.psidot t = derivWithin S.psi (Ico 0 S.Tstar) t :=
  ((hB.2.1 t ht).derivWithin (uniqueDiffOn_Ico 0 S.Tstar t ht)).symm

/-- The stirring rate is smooth on `[0, T_*)`. -/
private theorem prop71_psidot_contDiffOn {S : SkeletonReadout} (hB : IsStirring S) :
    ContDiffOn ℝ ∞ S.psidot (Ico 0 S.Tstar) :=
  (hB.1.derivWithin (uniqueDiffOn_Ico 0 S.Tstar) (m := ∞) le_rfl).congr
    (fun _ ht ↦ prop71_psidot_eq_derivWithin hB ht)

/-- The base stream function `ψ' H` is smooth in `(t, x)`. -/
theorem basePsi_contDiffOn {P : DesignParams} (hA : P.Admissible) {S : SkeletonReadout}
    (hB : IsStirring S) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ basePsi P S z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) := by
  unfold basePsi
  exact ((prop71_psidot_contDiffOn hB).comp contDiffOn_fst (fun z hz ↦ hz.1)).mul
    (hA.H_smooth.comp_contDiffOn contDiffOn_snd)

/-- The base stream function is even in `x`. -/
theorem basePsi_even {P : DesignParams} (hA : P.Admissible) (S : SkeletonReadout)
    (t : ℝ) (x : R2) :
    basePsi P S t (-x) = basePsi P S t x := by
  rw [basePsi, basePsi, hA.H_radial (-x) x (norm_neg x)]

/-- The stirring rate vanishes on `[0, 1]`. -/
private theorem prop71_psidot_eq_zero_of_le_one {S : SkeletonReadout}
    (hB : IsStirring S) {t : ℝ}
    (ht : t ∈ Ico 0 S.Tstar) (ht1 : t ≤ 1) : S.psidot t = 0 := by
  rcases lt_or_eq_of_le ht1 with h | h
  · exact prop71_psidot_eq_zero hB ht h
  · subst h
    have hsub : Icc (0 : ℝ) 1 ⊆ Ico 0 S.Tstar := fun τ hτ ↦ ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
    have hd : HasDerivWithinAt S.psi (S.psidot 1) (Icc 0 1) 1 := (hB.2.1 1 ht).mono hsub
    have hz : HasDerivWithinAt S.psi 0 (Icc 0 1) 1 :=
      (hasDerivWithinAt_const (1 : ℝ) (Icc (0 : ℝ) 1) (0 : ℝ)).congr (fun τ hτ ↦ hB.2.2 τ hτ)
        (hB.2.2 1 ⟨zero_le_one, le_rfl⟩)
    exact (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩).eq_deriv _ hd hz

/-- The base stream function vanishes on `[0, 1]`. -/
theorem basePsi_eq_zero_of_le_one {P : DesignParams} {S : SkeletonReadout}
    (hB : IsStirring S) {t : ℝ}
    (ht : t ∈ Ico 0 S.Tstar) (ht1 : t ≤ 1) (x : R2) : basePsi P S t x = 0 := by
  rw [basePsi, prop71_psidot_eq_zero_of_le_one hB ht ht1, zero_mul]

/-- The Laplacian of a radial function is radial. -/
private theorem prop71_laplacian_radial {H : R2 → ℝ} (hrad : IsRadial H) :
    IsRadial (fun x ↦ Δ H x) := by
  intro x y hxy
  have hL : Submodule.reflection (ℝ ∙ (x - y))ᗮ x = y := Submodule.reflection_sub hxy
  have hcomp : (H ∘ ⇑(Submodule.reflection (ℝ ∙ (x - y))ᗮ : R2 ≃ₗᵢ[ℝ] R2)) = H :=
    funext fun z ↦ hrad _ _ ((Submodule.reflection (ℝ ∙ (x - y))ᗮ).norm_map z)
  have h : Δ (H ∘ ⇑(Submodule.reflection (ℝ ∙ (x - y))ᗮ)) x =
      Δ H (Submodule.reflection (ℝ ∙ (x - y))ᗮ x) :=
    congrFun (InnerProductSpace.laplacian_comp_linearIsometryEquiv
      (Submodule.reflection (ℝ ∙ (x - y))ᗮ) H) x
  rw [hcomp, hL] at h
  exact h

/-- A radial function is not advected by the rotated gradient of another radial function, given
vanishing gradient at the origin. -/
private theorem prop71_advect_perpGrad_of_radial {H G : R2 → ℝ} (hH : IsRadial H)
    (hG : IsRadial G) {x : R2}
    (hHd : DifferentiableAt ℝ H x) (hGd : DifferentiableAt ℝ G x)
    (h0 : x = 0 → pd 0 H x = 0 ∧ pd 1 H x = 0) : advect (perpGrad H) G x = 0 := by
  have a := tangential_deriv_eq_zero_of_radial hH hHd
  have b := tangential_deriv_eq_zero_of_radial hG hGd
  simp only [advect, perpGrad, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Mat2.e_apply]
  simp only [Fin.isValue, ↓reduceIte, mul_one, zero_ne_one, mul_zero, add_zero, neg_mul,
      one_ne_zero, zero_add]
  by_cases hx : x = 0
  · obtain ⟨h0', h1'⟩ := h0 hx
    rw [h0', h1']
    ring
  · have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hc
      simp only [not_or, not_not] at hc
      exact hx (Mat2.ext_coord (by simpa using hc.1) (by simpa using hc.2))
    have e0 : x 0 * (-(pd 1 H x * pd 0 G x) + pd 0 H x * pd 1 G x) = 0 := by
      linear_combination (pd 0 H x) * b - (pd 0 G x) * a
    have e1 : x 1 * (-(pd 1 H x * pd 0 G x) + pd 0 H x * pd 1 G x) = 0 := by
      linear_combination (pd 1 H x) * b - (pd 1 G x) * a
    rcases hx' with h | h
    · exact (mul_eq_zero.1 e0).resolve_left h
    · exact (mul_eq_zero.1 e1).resolve_left h

/-- `ΔH` is smooth. -/
private theorem prop71_laplacian_H_contDiff {P : DesignParams} (hA : P.Admissible) :
    ContDiff ℝ ∞ (fun x ↦ Δ P.H x) := by
  have h : (fun x ↦ Δ P.H x) = fun x ↦ pd 0 (pd 0 P.H) x + pd 1 (pd 1 P.H) x :=
    funext fun x ↦ biotSavart_curl_aux P.H hA.H_smooth x
  rw [h]
  exact (contDiff_top_partialDeriv (i := 0) (contDiff_top_partialDeriv (i := 0) hA.H_smooth)).add
      (contDiff_top_partialDeriv (i := 1) (contDiff_top_partialDeriv (i := 1) hA.H_smooth))

/-- `ΔH` is not advected by the base velocity direction `perp ∇H`. -/
private theorem prop71_advect_perpGrad_H_laplacian {P : DesignParams} (hA : P.Admissible) (x : R2) :
    advect (perpGrad P.H) (fun y ↦ Δ P.H y) x = 0 := by
  refine prop71_advect_perpGrad_of_radial hA.H_radial (prop71_laplacian_radial hA.H_radial)
    ((hA.H_smooth.differentiable (by simp)).differentiableAt)
    (((prop71_laplacian_H_contDiff hA).differentiable (by simp)).differentiableAt) (fun hx ↦ ?_)
  subst hx
  have h0 : ‖(0 : R2)‖ < P.R0 + 1 := by rw [norm_zero]; linarith [hA.two_lt_R0]
  exact ⟨by rw [pd_eq_coord_of_quadratic hA.H_core h0]; rfl,
      by rw [pd_eq_coord_of_quadratic hA.H_core h0]; rfl⟩

/-- Advection is linear in the velocity: `(c u) · ∇g = c (u · ∇g)`. -/
private theorem prop71_advect_smul_left (c : ℝ) (u : R2 → R2) (g : R2 → ℝ) (x : R2) :
    advect (fun y ↦ c • u y) g x = c * advect u g x := by
  simp only [advect, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The base temperature is differentiable in space. -/
theorem baseTheta_differentiableAt {P : DesignParams} (hA : P.Admissible)
    (S : SkeletonReadout) (t : ℝ)
    (x : R2) : DifferentiableAt ℝ (baseTheta P S t) x := by
  have h := (baseTheta0_differentiableAt hA S t x).add
    (((thetaIn_differentiableAt hA x).sub
      (prop71_baseTheta0Sharp_differentiableAt hA x)).const_mul (1 - P.eta t))
  exact h

/-- Part (d): the vorticity force of the base is `ψ'' ΔH - ∂_0 θ`, with `ψ''` the derivative of `ψ'`
within `[0, T_*)`. -/
theorem forceOmegaBase_eq {P : DesignParams} (hA : P.Admissible) {S : SkeletonReadout}
    (hB : IsStirring S)
    {t : ℝ} (ht : t ∈ Ico 0 S.Tstar) :
    ∃ a : ℝ, HasDerivWithinAt S.psidot a (Ico 0 S.Tstar) t ∧
      ∀ x : R2, DifferentiableAt ℝ (baseTheta P S t) x ∧
        Planar.Romega (baseTheta P S) (basePsi P S) t x =
          a * Δ P.H x - pd 0 (baseTheta P S t) x := by
  have hd : HasDerivWithinAt S.psidot (derivWithin S.psidot (Ico 0 S.Tstar) t) (Ico 0 S.Tstar) t :=
    ((prop71_psidot_contDiffOn hB).differentiableOn (by simp) t ht).hasDerivWithinAt
  refine ⟨derivWithin S.psidot (Ico 0 S.Tstar) t, hd, fun x ↦
      ⟨baseTheta_differentiableAt hA S t x, ?_⟩⟩
  have hΔ : ∀ τ : ℝ, (fun y ↦ Δ (basePsi P S τ) y) = fun y ↦ S.psidot τ * Δ P.H y := fun τ ↦ by
    funext y
    rw [show basePsi P S τ = fun y ↦ S.psidot τ * P.H y from rfl,
        laplacian_const_mul hA.H_smooth]
  have h1 : pdt (fun τ y ↦ Δ (basePsi P S τ) y) t x =
      derivWithin S.psidot (Ico 0 S.Tstar) t * Δ P.H x := by
    rw [pdt, derivWithin_congr_set (Ici_eventuallyEq_Ico ht)]
    simp only [hΔ]
    exact (hd.mul_const (Δ P.H x)).derivWithin (uniqueDiffOn_Ico 0 S.Tstar t ht)
  have h2 : advect (perpGrad (basePsi P S t)) (fun y ↦ Δ (basePsi P S t) y) x = 0 := by
    rw [hΔ t, BoussinesqBlowup.advect_const_mul]
    have hp : perpGrad (basePsi P S t) = fun y ↦ S.psidot t • perpGrad P.H y := funext fun y ↦ by
      rw [show basePsi P S t = fun y ↦ S.psidot t * P.H y from rfl,
        perpGrad_const_mul]
    rw [hp, prop71_advect_smul_left, prop71_advect_perpGrad_H_laplacian hA x]
    ring
  rw [Planar.Romega, h1, h2, add_zero]

/-- For an admissible design, `R_0 < R_H`. -/
private theorem prop71_R0_lt_RH {P : DesignParams} (hA : P.Admissible) : P.R0 < P.RH := by
  have hR0 : 0 < P.R0 := by linarith [hA.two_lt_R0]
  set y : R2 := P.R0 • (e 0 : R2) with hy
  have hny : ‖y‖ = P.R0 := by
    rw [hy, norm_smul, iteratedFDeriv_iterPartial_aux2, mul_one, Real.norm_eq_abs, abs_of_pos hR0]
  have hH : P.H y ≠ 0 := by
    rw [hA.H_core y (by rw [hny]; linarith), hny]
    positivity
  have hmem : y ∈ Metric.ball (0 : R2) P.RH := hA.H_support (subset_tsupport _ hH)
  rw [Metric.mem_ball, dist_zero_right, hny] at hmem
  exact hmem

/-- `H` vanishes outside the ball of radius `R_H`. -/
private theorem prop71_H_eq_zero {P : DesignParams} (hA : P.Admissible) {y : R2} (hy : P.RH ≤ ‖y‖) :
    P.H y = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have := hA.H_support h
  rw [Metric.mem_ball, dist_zero_right] at this
  linarith

/-- The base temperature vanishes outside the ball of radius `R_H`. -/
private theorem prop71_baseTheta_eq_zero_of_RH {P : DesignParams} (hA : P.Admissible)
    (S : SkeletonReadout) (t : ℝ)
    {y : R2} (hy : P.RH ≤ ‖y‖) : baseTheta P S t y = 0 :=
  prop71_baseTheta_eq_zero_of_chi0 S t (chi0_eq_zero hA ((prop71_R0_lt_RH hA).le.trans hy))

/-- The base stream function vanishes outside the ball of radius `R_H`. -/
private theorem prop71_basePsi_eq_zero_of_RH {P : DesignParams} (hA : P.Admissible)
    (S : SkeletonReadout) (t : ℝ)
    {y : R2} (hy : P.RH ≤ ‖y‖) : basePsi P S t y = 0 := by
  rw [basePsi, prop71_H_eq_zero hA hy, mul_zero]

/-- The base fields form substitution data `SubstData` on `[0, T_*)` with radius `R_H`. -/
theorem substData_base {P : DesignParams} (hA : P.Admissible) {S : SkeletonReadout}
    (hB : IsStirring S)
    (hT : 0 < S.Tstar) : SubstData (Ico 0 S.Tstar) P.phi0 (baseTheta P S) (basePsi P S) P.RH := by
  refine ⟨Or.inr ⟨S.Tstar, hT, rfl⟩, Construction.Assembly.OwnedForces.isUnitBump_phi0 hA,
      baseTheta_contDiffOn hA hB, basePsi_contDiffOn hA hB,
    fun t _ x ↦ baseTheta_odd hA S t x, fun t _ x ↦ basePsi_even hA S t x,
      ?_, fun t _ x hx ↦
    ⟨prop71_baseTheta_eq_zero_of_RH hA S t hx, prop71_basePsi_eq_zero_of_RH hA S t hx⟩⟩
  linarith [hA.two_lt_R0, prop71_R0_lt_RH hA]

/-- The vorticity force of the base is supported in the ball of radius `R_H`. -/
theorem forceOmegaBase_tsupport {P : DesignParams} (hA : P.Admissible) {S : SkeletonReadout}
    (hB : IsStirring S) {t : ℝ} (ht : t ∈ Ico 0 S.Tstar) :
    tsupport (Planar.Romega (baseTheta P S) (basePsi P S) t) ⊆ Metric.ball (0 : R2) P.RH := by
  obtain ⟨a, -, hax⟩ := forceOmegaBase_eq hA hB ht
  have hK : IsClosed (tsupport P.H ∪ tsupport P.chi0) :=
    (isClosed_tsupport _).union (isClosed_tsupport _)
  have hKsub : tsupport P.H ∪ tsupport P.chi0 ⊆ Metric.ball (0 : R2) P.RH :=
    union_subset hA.H_support
      (hA.chi0_support.trans (Metric.ball_subset_ball (prop71_R0_lt_RH hA).le))
  refine (closure_minimal ?_ hK).trans hKsub
  intro y hy
  by_contra hn
  rw [mem_union, not_or] at hn
  apply hy
  have hΔ : Δ P.H y = 0 := by
    rw [biotSavart_curl_aux P.H hA.H_smooth y]
    have h0 : ∀ j : Fin 2, pd j (pd j P.H) y = 0 := fun j ↦ image_eq_zero_of_notMem_tsupport
      fun h ↦ hn.1 (PDE.tsupport_partialDeriv_subset j (PDE.tsupport_partialDeriv_subset j h))
    rw [h0 0, h0 1, add_zero]
  have hθ : tsupport (baseTheta P S t) ⊆ tsupport P.chi0 :=
    closure_minimal (fun z hz ↦ by
      by_contra h
      exact hz (prop71_baseTheta_eq_zero_of_chi0 S t (image_eq_zero_of_notMem_tsupport h)))
          (isClosed_tsupport _)
  have hpd : pd 0 (baseTheta P S t) y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hn.2 (hθ (PDE.tsupport_partialDeriv_subset 0 h)))
  rw [(hax y).2, hΔ, hpd, mul_zero, sub_zero]

/-- The base profile term at a fixed point is differentiable in time within `[0, ∞)`. -/
theorem baseTheta0_differentiableWithinAt_time {P : DesignParams} (hA : P.Admissible)
    {S : SkeletonReadout}
    (hB : IsStirring S) {t : ℝ} (ht : t ∈ Ico 0 S.Tstar) (x : R2) :
    DifferentiableWithinAt ℝ (fun τ ↦ baseTheta0 P S τ x) (Ici 0) t := by
  rw [differentiableWithinAt_congr_set (Ici_eventuallyEq_Ico ht)]
  simp only [prop71_baseTheta0_eq]
  exact (hasDerivWithinAt_thetaZeroOf (hA.F_smooth.differentiable (by simp)) (hB.2.1 t ht)
    (-(P.A0 / P.N0)) P.N0 P.chi0 x).differentiableWithinAt

open AffineCore.Planar AffineCore.Planar.Slab AffineCore.Planar.MixedDerivBridge
  AffineCore.Planar.SlabNorms AffineCore.Assembly.BaseCalculus

/-- Iterated spatial partial derivatives of a jointly smooth `Φ(φ, x)` stay jointly smooth. -/
private theorem prop_7_1_a_iterPartial_param_contDiff {Φ : ℝ → R2 → ℝ}
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × R2 ↦ Φ p.1 p.2)) :
    ∀ w : List (Fin 2), ContDiff ℝ ∞ (fun p : ℝ × R2 ↦ iteratedPartialDeriv w (Φ p.1) p.2)
  | [] => hΦ
  | (i :: w) => by
    have ih := prop_7_1_a_iterPartial_param_contDiff hΦ w
    have hu : ContDiff ℝ ∞
        (Function.uncurry fun (p : ℝ × R2) (y : R2) ↦ iteratedPartialDeriv w (Φ p.1) y) :=
      ih.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact (ContDiff.fderiv (m := ∞) (n := ∞) hu contDiff_snd le_rfl).clm_apply contDiff_const

/-- Iterated derivatives in the parameter of a jointly smooth `h(φ, x)` stay jointly smooth. -/
private theorem prop_7_1_a_iteratedDeriv_param_contDiff {h : ℝ → R2 → ℝ}
    (hh : ContDiff ℝ ∞ (fun p : ℝ × R2 ↦ h p.1 p.2)) :
    ∀ i : ℕ, ContDiff ℝ ∞ (fun p : ℝ × R2 ↦ iteratedDeriv i (fun φ ↦ h φ p.2) p.1)
  | 0 => by simpa only [iteratedDeriv_zero] using hh
  | (i + 1) => by
    have ih := prop_7_1_a_iteratedDeriv_param_contDiff hh i
    have hu : ContDiff ℝ ∞
        (Function.uncurry fun (p : ℝ × R2) (φ : ℝ) ↦ iteratedDeriv i (fun φ' ↦ h φ' p.2) φ) :=
      ih.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hd : ContDiff ℝ ∞ (fun p : ℝ × R2 ↦
        fderiv ℝ (fun φ ↦ iteratedDeriv i (fun φ' ↦ h φ' p.2) φ) p.1 (1 : ℝ)) :=
      (ContDiff.fderiv (m := ∞) (n := ∞) hu contDiff_fst le_rfl).clm_apply contDiff_const
    have e : (fun p : ℝ × R2 ↦ iteratedDeriv (i + 1) (fun φ ↦ h φ p.2) p.1)
        = fun p : ℝ × R2 ↦ fderiv ℝ (fun φ ↦ iteratedDeriv i (fun φ' ↦ h φ' p.2) φ) p.1 1 := by
      funext p
      rw [iteratedDeriv_succ]
      rfl
    rw [e]
    exact hd

/-- For `Φ` jointly smooth and zero for `‖y‖ > R`, every mixed derivative in `φ` and `x` is bounded
uniformly for `|φ| ≤ M_0`. -/
private theorem prop_7_1_a_param_deriv_bound {Φ : ℝ → R2 → ℝ}
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × R2 ↦ Φ p.1 p.2)) {R : ℝ}
    (hR : ∀ (φ : ℝ) (y : R2), R < ‖y‖ → Φ φ y = 0) (M₀ : ℝ) (w : List (Fin 2)) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : ℝ, |φ| ≤ M₀ → ∀ x : R2,
      ‖iteratedDeriv i (fun φ' ↦ iteratedPartialDeriv w (Φ φ') x) φ‖ ≤ C := by
  have hc : Continuous
      (fun p : ℝ × R2 ↦ iteratedDeriv i (fun φ' ↦ iteratedPartialDeriv w (Φ φ') p.2) p.1) :=
    (prop_7_1_a_iteratedDeriv_param_contDiff
      (prop_7_1_a_iterPartial_param_contDiff hΦ w) i).continuous
  have hK : IsCompact (Icc (-M₀) M₀ ×ˢ Metric.closedBall (0 : R2) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun φ hφ x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · have hmem : (φ, x) ∈ Icc (-M₀) M₀ ×ˢ Metric.closedBall (0 : R2) R :=
      ⟨abs_le.1 hφ, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
    exact (hC (φ, x) hmem).trans (le_max_left _ _)
  · have hzero : (fun φ' ↦ iteratedPartialDeriv w (Φ φ') x) = fun _ ↦ (0 : ℝ) :=
      funext fun φ' ↦ iterPartial_vanish_gt (hR φ') w x (not_le.1 hx)
    rw [hzero]
    have h0 : iteratedDeriv i (fun _ : ℝ ↦ (0 : ℝ)) φ = 0 := by norm_num
    rw [h0, norm_zero]
    exact le_max_right _ _

/-- For `Φ` jointly smooth and zero for `‖y‖ > R`, and `ψ` smooth with bounded derivatives on
`[0, T)`, every mixed partial of `Φ(ψ(t), x)` is bounded on `[0, T) × R2`. -/
private theorem prop_7_1_a_comp_bound {T : ℝ} {Φ : ℝ → R2 → ℝ}
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × R2 ↦ Φ p.1 p.2)) {R : ℝ}
    (hR : ∀ (φ : ℝ) (y : R2), R < ‖y‖ → Φ φ y = 0)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (Ico 0 T))
    (hψb : ∀ n : ℕ, ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖iteratedDerivWithin n ψ (Ico 0 T) t‖ ≤ M)
    (a : ℕ) (w : List (Fin 2)) :
    ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x : R2, ‖mixedPartial a w (fun τ y ↦ Φ (ψ τ) y) t x‖ ≤ B := by
  choose M hM using hψb
  have hM0 : ∀ t ∈ Ico 0 T, |ψ t| ≤ M 0 := fun t ht ↦ by
    simpa only [iteratedDerivWithin_zero, Real.norm_eq_abs] using hM 0 t ht
  choose C hC0 hC using fun i : ℕ ↦ prop_7_1_a_param_deriv_bound hΦ hR (M 0) w i
  set Csum : ℝ := ∑ i ∈ Finset.range (a + 1), C i
  set D : ℝ := max 1 (∑ i ∈ Finset.range (a + 1), |M i|)
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨(a.factorial : ℝ) * Csum * D ^ a, fun t ht x ↦ ?_⟩
  have e1 : mixedPartial a w (fun τ y ↦ Φ (ψ τ) y) t x
      = iteratedDerivWithin a ((fun φ ↦ iteratedPartialDeriv w (Φ φ) x) ∘ ψ) (Ico 0 T) t := by
    unfold mixedPartial
    rw [mixedBridge_iterate_pdt]
    unfold iteratedDerivWithin
    rw [iteratedFDerivWithin_congr_set (Ici_eventuallyEq_Ico ht)]
    rfl
  rw [e1, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have hg : ContDiffOn ℝ ∞ (fun φ ↦ iteratedPartialDeriv w (Φ φ) x) univ :=
    ((prop_7_1_a_iterPartial_param_contDiff hΦ w).comp
      (contDiff_id.prodMk contDiff_const)).contDiffOn
  have hCb : ∀ i : ℕ, i ≤ a →
      ‖iteratedFDerivWithin ℝ i (fun φ ↦ iteratedPartialDeriv w (Φ φ) x) univ (ψ t)‖ ≤ Csum := by
    intro i hi
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (hC i (ψ t) (hM0 t ht) x).trans ?_
    exact Finset.single_le_sum (f := fun j ↦ C j) (fun j _ ↦ hC0 j)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  have hDb : ∀ i : ℕ, 1 ≤ i → i ≤ a → ‖iteratedFDerivWithin ℝ i ψ (Ico 0 T) t‖ ≤ D ^ i := by
    intro i hi1 hia
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    calc ‖iteratedDerivWithin i ψ (Ico 0 T) t‖ ≤ M i := hM i t ht
      _ ≤ |M i| := le_abs_self _
      _ ≤ ∑ j ∈ Finset.range (a + 1), |M j| :=
          Finset.single_le_sum (f := fun j ↦ |M j|) (fun j _ ↦ abs_nonneg _)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hia))
      _ ≤ D := le_max_right _ _
      _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
  exact norm_iteratedFDerivWithin_comp_le hg hψ (by exact_mod_cast le_top) uniqueDiffOn_univ
    (uniqueDiffOn_Ico 0 T) (mapsTo_univ _ _) ht hCb hDb

/-- For `Φ` jointly smooth and zero for `‖y‖ > R`, and `ψ` smooth with bounded derivatives on
`[0, T)`, `Φ(ψ(t), x)` has finite space-time `C^k` norm on `[0, T)`. -/
private theorem prop_7_1_a_cnormST_comp_lt_top {T : ℝ} {Φ : ℝ → R2 → ℝ}
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × R2 ↦ Φ p.1 p.2)) {R : ℝ}
    (hR : ∀ (φ : ℝ) (y : R2), R < ‖y‖ → Φ φ y = 0)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (Ico 0 T))
    (hψb : ∀ n : ℕ, ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖iteratedDerivWithin n ψ (Ico 0 T) t‖ ≤ M) (k : ℕ) :
    cnormST (Ico 0 T) k (fun t x ↦ Φ (ψ t) x) < ⊤ :=
  slabNorms_cnormST_lt_top_of_bounds fun a w _ ↦ prop_7_1_a_comp_bound hΦ hR hψ hψb a w

/-- The profile form with direction `unitAt (-φ)` is jointly smooth in `(φ, x)`. -/
private theorem prop_7_1_a_thetaZero_joint_contDiff {F : ℝ → ℝ} {χ : R2 → ℝ} (hF : ContDiff ℝ ∞ F)
    (hχ : ContDiff ℝ ∞ χ) (c N : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × R2 ↦ thetaZeroOf c N F χ (Mat2.unitAt (-p.1)) p.2) := by
  unfold thetaZeroOf
  have he : ContDiff ℝ ∞ (fun p : ℝ × R2 ↦ Mat2.unitAt (-p.1)) :=
    unitAt_contDiff.comp contDiff_fst.neg
  exact (contDiff_const.mul (hF.comp (contDiff_const.mul (he.inner ℝ contDiff_snd)))).mul
    (hχ.comp contDiff_snd)

/-- `1 - η` has bounded derivatives of every order on `[0, T)`. -/
private theorem prop_7_1_a_oneSubEta_bounds {P : DesignParams} (hA : P.Admissible) {T : ℝ} :
    ∀ n : ℕ, ∃ M : ℝ, ∀ t ∈ Ico 0 T,
      ‖iteratedDerivWithin n (fun s ↦ 1 - P.eta s) (Ico 0 T) t‖ ≤ M := by
  intro n
  have hsm : ContDiff ℝ ∞ (fun s ↦ 1 - P.eta s) := contDiff_const.sub hA.eta_smooth
  have hc : Continuous (iteratedDeriv n fun s ↦ 1 - P.eta s) :=
    hsm.continuous_iteratedDeriv n (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hc.continuousOn
  refine ⟨max C 0, fun t ht ↦ ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico 0 T)
      (hsm.of_le (by exact_mod_cast le_top)).contDiffAt ht]
  by_cases h2 : t ≤ 2
  · exact (hC t ⟨ht.1, h2⟩).trans (le_max_left _ _)
  · have hev : (fun s ↦ 1 - P.eta s) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < t by linarith)] with s hs
      rw [hA.eta_one s (le_of_lt hs), sub_self]
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_const]
    split_ifs <;> simp

/-- Part (a), finite norms: the base temperature has finite space-time `C^j` norm on `[0, T)` for
every `j`, when `ψ` has bounded derivatives. -/
theorem cnormST_baseTheta_lt_top {P : DesignParams} (hA : P.Admissible) {T : ℝ}
    (hT : 0 < T) {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (Ico 0 T))
    (hψb : ∀ n : ℕ, ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖iteratedDerivWithin n ψ (Ico 0 T) t‖ ≤ M)
    (j : ℕ) :
    cnormST (Ico 0 T) j (fun t x ↦
      -(P.A0 / P.N0) * P.F (P.N0 * inner ℝ (Mat2.unitAt (-ψ t)) x) * P.chi0 x
        + (1 - P.eta t) * (thetaIn P.A0 P.chi0 x
            - -(P.A0 / P.N0) * P.F (P.N0 * x 1) * P.chi0 x)) < ⊤ := by
  have hS : IsTimeSlab (Ico 0 T) := Or.inr ⟨T, hT, rfl⟩
  have hχ : ContDiff ℝ ∞ P.chi0 := hA.chi0_cutoff.1
  set Φ : ℝ → R2 → ℝ := fun φ x ↦ thetaZeroOf (-(P.A0 / P.N0)) P.N0 P.F P.chi0
    (Mat2.unitAt (-φ)) x with hΦdef
  have hΦ : ContDiff ℝ ∞ (fun p : ℝ × R2 ↦ Φ p.1 p.2) :=
    prop_7_1_a_thetaZero_joint_contDiff hA.F_smooth hχ _ _
  have hR : ∀ (φ : ℝ) (y : R2), P.R0 < ‖y‖ → Φ φ y = 0 := fun φ y hy ↦
    thetaZeroOf_eq_zero _ _ _ (chi0_eq_zero hA hy.le)
  have h1fin : ∀ k, cnormST (Ico 0 T) k (fun t x ↦ Φ (ψ t) x) < ⊤ :=
    prop_7_1_a_cnormST_comp_lt_top hΦ hR hψ hψb
  have h1sm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Φ (ψ z.1) z.2) (Ico 0 T ×ˢ univ) :=
    thetaZeroOf_contDiffOn hA.F_smooth hχ hψ _ _
  have h2fin : ∀ k, cnormST (Ico 0 T) k (fun t (_ : R2) ↦ 1 - P.eta t) < ⊤ :=
    slabNorms_cnormST_lt_top_of_time hT (prop_7_1_a_oneSubEta_bounds hA)
  have h2sm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ 1 - P.eta z.1) (Ico 0 T ×ˢ univ) :=
    ((contDiff_const.sub hA.eta_smooth).comp contDiff_fst).contDiffOn
  set g : R2 → ℝ := fun x ↦ thetaIn P.A0 P.chi0 x
    - thetaZeroOf (-(P.A0 / P.N0)) P.N0 P.F P.chi0 (e 1) x with hgdef
  have hgsm : ContDiff ℝ ∞ g := by
    rw [hgdef, thetaIn_eq_thetaZeroOf]
    exact (prop71_thetaZeroOf_contDiff Real.contDiff_sin hχ _ _ _).sub
      (prop71_thetaZeroOf_contDiff hA.F_smooth hχ _ _ _)
  have hgc : HasCompactSupport g := by
    refine Planar.BogovskiiOperatorStatement.c31_hasCompactSupport_of_vanish
        (R := P.R0) fun y hy ↦ ?_
    have h0 := chi0_eq_zero hA (le_of_lt hy)
    rw [hgdef, thetaIn_eq_thetaZeroOf]
    change thetaZeroOf _ _ _ _ _ y - thetaZeroOf _ _ _ _ _ y = 0
    rw [thetaZeroOf_eq_zero _ _ _ h0, thetaZeroOf_eq_zero _ _ _ h0, sub_self]
  have h3fin : ∀ k, cnormST (Ico 0 T) k (fun (_ : ℝ) x ↦ g x) < ⊤ :=
    slabNorms_cnormST_lt_top_of_space hgsm hgc
  have h3sm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.2) (Ico 0 T ×ˢ univ) :=
    (hgsm.comp contDiff_snd).contDiffOn
  have h23 : cnormST (Ico 0 T) j (fun t x ↦ (1 - P.eta t) * g x) < ⊤ := by
    refine lt_of_le_of_lt (Planar.SubstNormBoundsStatement.e33_cnormST_mul_le hS j h2sm h3sm) ?_
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (h2fin j)) (h3fin j)
  have h23sm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (1 - P.eta z.1) * g z.2) (Ico 0 T ×ˢ univ) :=
    h2sm.mul h3sm
  have hsum := Planar.SubstNormBoundsStatement.e33_cnormST_add_le hS j (g₁ := fun t x ↦ Φ (ψ t) x)
    (g₂ := fun t x ↦ (1 - P.eta t) * g x) h1sm h23sm
  have heq : cnormST (Ico 0 T) j (fun t x ↦
      -(P.A0 / P.N0) * P.F (P.N0 * inner ℝ (Mat2.unitAt (-ψ t)) x) * P.chi0 x
        + (1 - P.eta t) * (thetaIn P.A0 P.chi0 x
            - -(P.A0 / P.N0) * P.F (P.N0 * x 1) * P.chi0 x))
      = cnormST (Ico 0 T) j (fun t x ↦ Φ (ψ t) x + (1 - P.eta t) * g x) := by
    congr 1
    funext t x
    simp only [hΦdef, hgdef, thetaZeroOf, inner_e_left]
  rw [heq]
  exact lt_of_le_of_lt hsum (ENNReal.add_lt_top.2 ⟨h1fin j, h23⟩)

/-- Part (a), finite norms: the base stream function `ψ' H` has finite space-time `C^j` norm on
`[0, T)`. -/
theorem cnormST_basePsi_lt_top {P : DesignParams} (hA : P.Admissible) {T : ℝ}
    (hT : 0 < T) {ψ psidot : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (Ico 0 T))
    (hψb : ∀ n : ℕ, ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖iteratedDerivWithin n ψ (Ico 0 T) t‖ ≤ M)
    (hpsidot : ∀ t ∈ Ico 0 T, HasDerivWithinAt ψ (psidot t) (Ico 0 T) t) (j : ℕ) :
    cnormST (Ico 0 T) j (fun t x ↦ psidot t * P.H x) < ⊤ := by
  have hS : IsTimeSlab (Ico 0 T) := Or.inr ⟨T, hT, rfl⟩
  have hd : ∀ t ∈ Ico 0 T, psidot t = derivWithin ψ (Ico 0 T) t := fun t ht ↦
    ((hpsidot t ht).derivWithin (uniqueDiffOn_Ico 0 T t ht)).symm
  rw [Planar.SubstNormBoundsStatement.e33_cnormST_congr hS (g₂ := fun t x ↦
      derivWithin ψ (Ico 0 T) t * P.H x)
    (fun τ hτ y ↦ by rw [hd τ hτ]) j]
  have h1fin : ∀ k, cnormST (Ico 0 T) k (fun t (_ : R2) ↦ derivWithin ψ (Ico 0 T) t) < ⊤ := by
    refine slabNorms_cnormST_lt_top_of_time hT fun n ↦ ?_
    obtain ⟨M, hM⟩ := hψb (n + 1)
    exact ⟨M, fun t ht ↦ by rw [← iteratedDerivWithin_succ']; exact hM t ht⟩
  have h1sm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ derivWithin ψ (Ico 0 T) z.1) (Ico 0 T ×ˢ univ) :=
    (hψ.derivWithin (uniqueDiffOn_Ico 0 T) le_rfl).comp contDiffOn_fst (fun z hz ↦ hz.1)
  have h2fin : ∀ k, cnormST (Ico 0 T) k (fun (_ : ℝ) x ↦ P.H x) < ⊤ :=
    slabNorms_cnormST_lt_top_of_space hA.H_smooth (hasCompactSupport_H hA)
  have h2sm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ P.H z.2) (Ico 0 T ×ˢ univ) :=
    (hA.H_smooth.comp contDiff_snd).contDiffOn
  refine lt_of_le_of_lt (Planar.SubstNormBoundsStatement.e33_cnormST_mul_le hS j h1sm h2sm) ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (h1fin j)) (h2fin j)

/-- The Lemma S facts give the core stirring data. -/
theorem isStirring_of_lemmaSFacts {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : LemmaS.LemmaSFacts W P ε N1 k S) : IsStirring S :=
  ⟨hS.a.1, hS.a.2.1, fun t ht ↦ hS.a.2.2.2 t ⟨ht.1, ht.2.trans hS.a.2.2.1⟩⟩

/-- The Lemma S facts and item A3 of Theorem A (`ThmAA3`, the stirring bounds) give the stirring
data of part (a). -/
private theorem prop71_baseData_of_facts {W : LemmaSWindows} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {C : ℕ → ℝ} (hS : LemmaS.LemmaSFacts W P ε N1 k S)
    (hA3 : TheoremA.ThmAA3 P N1 k S C 1) : IsBoundedStirring S := by
  refine ⟨hS.a.1, hS.a.2.1, fun t ht ↦ hS.a.2.2.2 t ⟨ht.1, ht.2.trans hS.a.2.2.1⟩, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨P.psiPlus, fun t ht ↦ ?_⟩
    rw [iteratedDerivWithin_zero, Real.norm_eq_abs]
    exact hS.e.2.2.2.2.1 t ht
  · obtain ⟨-, hb⟩ := hA3.1.2 n hn
    exact ⟨_, hb⟩

/-- The standing hypotheses `StdHypA` give the stirring data of part (a). -/
theorem isBoundedStirring_of_stdHypA {W : LemmaSWindows} {A : TheoremA.Letters} {C : ℕ → ℝ}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (h : StdHypA W A C P B ε N1 k S) : IsBoundedStirring S :=
  prop71_baseData_of_facts h.skel.facts (h.budgets 1 le_rfl).2.2.1

end BaseFacts

end AffineCore.Assembly
