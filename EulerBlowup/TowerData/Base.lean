/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.TowerData.State
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.FDeriv.WithLp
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

/-!
# Base parameters of the ring tower

We define the data of the base stage on the ring: the parameters `RingBaseParams` (background swirl
level, first support radius and radial cutoff), the background swirl `GamBar`, the initial layer
`Gam0` and its stream function `Psi0`, and the effective buoyancy `kapC = 2 Γ̄₀ / r₀³` of the base.

`TowerData.BaseOKRing` lists what the first stage of a ring tower must satisfy: it starts at rest,
coasts freely until the first manoeuvre, has the design normalisation `κ_c A₀ = 10⁵`, starts with
the base layer `Gam0` and no vorticity, and carries the planar base layer around the moving centre.
`BaseInequalities` is the pair of base inequalities that the specification of the tower asks for.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

/-- Base-stage parameters on the ring: the background swirl level `Gbar0 > 0`, the support radius
`0 < ell0 ≤ R₀/4` of the first layer, and a smooth radial cutoff `η` that is 1 for `s ≤ R₀/2` and 0
for `s ≥ R₀`. -/
structure RingBaseParams (g : RingGeom) where
  /-- The background swirl level, positive. -/
  Gbar0 : ℝ
  /-- The support radius of the first layer, with `0 < ell0 ≤ R₀ / 4`. -/
  ell0 : ℝ
  /-- The smooth radial cutoff, `1` for `s ≤ R₀ / 2` and `0` for `s ≥ R₀`. -/
  η : ℝ → ℝ
  /-- The background swirl level is positive. -/
  Gbar0_pos : 0 < Gbar0
  /-- The support radius of the first layer is positive. -/
  ell0_pos : 0 < ell0
  /-- `ell0 ≤ R₀ / 4`. -/
  ell0_le : ell0 ≤ g.R₀ / 4
  /-- The cutoff `η` is smooth. -/
  η_smooth : ContDiff ℝ ∞ η
  /-- `η s = 1` for `s ≤ R₀ / 2`. -/
  η_one : ∀ s, s ≤ g.R₀ / 2 → η s = 1
  /-- `η s = 0` for `s ≥ R₀`. -/
  η_zero : ∀ s, g.R₀ ≤ s → η s = 0

namespace RingBaseParams

variable {g : RingGeom} (b : RingBaseParams g)

/-- Background swirl `Γ̄(x) = Gbar0 · η(‖x‖)`, constant near the centre of the core and zero outside
the core radius `R₀`. -/
@[expose] def GamBar (x : R2) : ℝ := b.Gbar0 * b.η ‖x‖
/-- Effective buoyancy of the base, `κ_C = 2 Gbar0 / r₀³` (`kappa0` at the background swirl
level). -/
@[expose] def kapC : ℝ := kappa0 g b.Gbar0
/-- Initial base layer of swirl, `Θ₀ sin(N₀ x₁) f(x / ell0)`: a planar wave of frequency `N₀` along
the radial slot, cut off by the profile `f` at scale `ell0`. -/
@[expose] def Gam0 (p : Tower.BaseParams) (f : R2 → ℝ) (x : R2) : ℝ :=
  p.Theta0 * Real.sin (p.N0 * x 1) * f (b.ell0⁻¹ • x)
/-- Stream function that goes with the base layer: `Ω₀ / N₀² · r₀ cos(N₀ X(x)) f(x / ell0)` for a
phase `X` and vorticity amplitude `Om0`. -/
@[expose] def Psi0 (p : Tower.BaseParams) (f : R2 → ℝ) (Om0 : ℝ) (X : R2 → ℝ) (x : R2) : ℝ :=
  Om0 / p.N0 ^ 2 * g.r₀ * Real.cos (p.N0 * X x) * f (b.ell0⁻¹ • x)

/-- The base swirl `GamBar` has zero derivative at points allowed as nodes. -/
theorem GamBar_hasFDerivAt_zero (y : R2) (hy : g.NodeOK y) :
    HasFDerivAt b.GamBar (0 : R2 →L[ℝ] ℝ) y := by
  have hdef : b.GamBar = fun z ↦ b.Gbar0 * b.η ‖z‖ := rfl
  have hR : ‖y‖ ≤ g.R₀ / 2 := hy
  have hη : ∀ r, r ≤ g.R₀ / 2 → HasDerivAt b.η 0 r := by
    intro r hr
    have hd : HasDerivAt b.η (deriv b.η r) r :=
      (b.η_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have hw : HasDerivWithinAt b.η 0 (Iic (g.R₀ / 2)) r :=
      (hasDerivWithinAt_const r (Iic (g.R₀ / 2)) (1 : ℝ)).congr
        (fun s hs ↦ b.η_one s hs) (b.η_one r hr)
    have huniq : deriv b.η r = 0 := by
      have h1 := hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic (g.R₀ / 2) r hr)
      have h2 := hw.derivWithin (uniqueDiffOn_Iic (g.R₀ / 2) r hr)
      rw [h1] at h2; exact h2
    rw [huniq] at hd; exact hd
  by_cases hy0 : y = 0
  · subst hy0
    have hev : b.GamBar =ᶠ[𝓝 (0 : R2)] fun _ ↦ b.Gbar0 := by
      have hb : Metric.ball (0 : R2) (g.R₀ / 2) ∈ 𝓝 (0 : R2) :=
        Metric.ball_mem_nhds 0 (by linarith [g.R₀_pos])
      filter_upwards [hb] with z hz
      rw [hdef]; change b.Gbar0 * b.η ‖z‖ = b.Gbar0
      rw [b.η_one _ (le_of_lt (by rwa [mem_ball_zero_iff] at hz)), mul_one]
    exact (hasFDerivAt_const b.Gbar0 (0 : R2)).congr_of_eventuallyEq hev
  · have hn0 : ContDiffAt ℝ ∞ (fun z : R2 ↦ ‖z‖) y := contDiffAt_norm ℝ hy0
    have hn : HasFDerivAt (fun z : R2 ↦ ‖z‖) (fderiv ℝ (fun z : R2 ↦ ‖z‖) y) y :=
      (hn0.differentiableAt (by simp)).hasFDerivAt
    have hc := ((hη ‖y‖ hR).hasFDerivAt.comp y hn).const_mul b.Gbar0
    rw [hdef]
    refine hc.congr_fderiv ?_
    ext v; simp

end RingBaseParams

/-- Smoothness and support facts for the initial swirl: `η ∘ ‖·‖` and `GamBar + Gam0` are `C^∞`, the
swirl `GamBar + Gam0` vanishes for `‖y‖ ≥ R₀`, and the radial coordinate `y ↦ y 1` has derivative
`proj 1` everywhere. -/
theorem base_steady_s_pot_10_aux1 (g : RingGeom) (b : RingBaseParams g)
    (p : Tower.BaseParams) (f : R2 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ Metric.closedBall 0 1) :
    ContDiff ℝ ∞ (fun y : R2 ↦ b.η ‖y‖) ∧ ContDiff ℝ ∞ (fun y ↦ b.GamBar y + b.Gam0 p f y) ∧
      (∀ y : R2, g.R₀ ≤ ‖y‖ → b.GamBar y + b.Gam0 p f y = 0) ∧
      (∀ x : R2, HasFDerivAt (fun y : R2 ↦ y 1)
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) x) := by
  have hR := g.R₀_pos
  have hproj : ∀ x : R2, HasFDerivAt (fun y : R2 ↦ y 1)
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) x :=
    fun x ↦ PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 1
  have h1 : ContDiff ℝ ∞ (fun y : R2 ↦ y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hη : ContDiff ℝ ∞ (fun y : R2 ↦ b.η ‖y‖) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = 0
    · subst hy
      have hev : (fun y : R2 ↦ b.η ‖y‖) =ᶠ[𝓝 (0 : R2)] fun _ ↦ 1 := by
        have hb : Metric.ball (0 : R2) (g.R₀ / 2) ∈ 𝓝 (0 : R2) :=
          Metric.ball_mem_nhds 0 (by linarith)
        filter_upwards [hb] with z hz
        exact b.η_one _ (le_of_lt (by rwa [mem_ball_zero_iff] at hz))
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact b.η_smooth.contDiffAt.comp y (contDiffAt_norm ℝ hy)
  have hΓ : ContDiff ℝ ∞ (fun y ↦ b.GamBar y + b.Gam0 p f y) := by
    have hG0 : ContDiff ℝ ∞ (b.Gam0 p f) := by
      have : b.Gam0 p f = fun y ↦ p.Theta0 * Real.sin (p.N0 * y 1) * f (b.ell0⁻¹ • y) := rfl
      rw [this]
      exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul h1))).mul
        (hf.comp (contDiff_const_smul _))
    have hGb : ContDiff ℝ ∞ b.GamBar := by
      have : b.GamBar = fun y ↦ b.Gbar0 * b.η ‖y‖ := rfl
      rw [this]; exact contDiff_const.mul hη
    exact hGb.add hG0
  refine ⟨hη, hΓ, fun y hy ↦ ?_, hproj⟩
  have hη0 : b.η ‖y‖ = 0 := b.η_zero _ hy
  have hf0 : f (b.ell0⁻¹ • y) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h := hfs hmem
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos b.ell0_pos] at h
    have hl := b.ell0_le
    have hl0 := b.ell0_pos
    rw [inv_mul_le_iff₀ hl0] at h
    linarith
  simp [RingBaseParams.GamBar, RingBaseParams.Gam0, hη0, hf0]

/-- Calculus of an affine function `z ↦ ⟪n, z⟫ + c` on the plane: its derivative is `innerSL n`, its
second derivative vanishes, and its partial derivative in direction `i` is `n i`. -/
theorem base_node_s_pot_10_aux1 (n : R2) (c : ℝ) :
    (∀ y : R2, HasFDerivAt (fun z : R2 ↦ inner ℝ n z + c) (innerSL ℝ n) y) ∧
      (∀ y : R2, iteratedFDeriv ℝ 2 (fun z : R2 ↦ inner ℝ n z + c) y = 0) ∧
      (∀ (y : R2) (i : Fin 2), pd i (fun z : R2 ↦ inner ℝ n z + c) y = n i) := by
  have h1 : ∀ y : R2, HasFDerivAt (fun z : R2 ↦ inner ℝ n z + c) (innerSL ℝ n) y := fun y ↦
    (innerSL ℝ n).hasFDerivAt.add_const c
  have hfd : fderiv ℝ (fun z : R2 ↦ inner ℝ n z + c) = fun _ ↦ innerSL ℝ n :=
    funext fun y ↦ (h1 y).fderiv
  refine ⟨h1, fun y ↦ ?_, fun y i ↦ ?_⟩
  · ext m
    rw [iteratedFDeriv_two_apply, hfd, fderiv_fun_const]
    simp
  · rw [pd, (h1 y).fderiv]
    simp [e, EuclideanSpace.inner_single_right]

/-- The distance to the axis `g.rad` has derivative `proj 1` at every point, since it is `r₀` plus
the radial coordinate. -/
theorem base_node_s_pot_10_aux2 (g : RingGeom) (x : R2) :
    HasFDerivAt g.rad (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) x := by
  have h1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (1 : Fin 2)
  exact h1.const_add g.r₀

/-- The two base inequalities between base and first-layer parameters: `A₀ / (N₀ Γ̄₀) ≤ N₀^(-β₁)`
and `A₀ ℓ'₁ ≤ Γ̄₀ N₁^(-2β₁) P₁`. -/
@[expose] def BaseInequalities (A0 N0 Gbar0 β1 ellp1 N1 P1 : ℝ) : Prop :=
  A0 / (N0 * Gbar0) ≤ N0 ^ (-β1) ∧ A0 * ellp1 ≤ Gbar0 * N1 ^ (-(2 * β1)) * P1

namespace TowerData

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)

/-- Phase offset of the base layer caused by the motion of the centre, `∫₀^u ⟪ξ₀(s), ẋ_c(s)⟫ ds`. -/
@[expose] def basePhaseOff (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, inner ℝ (T.pl.xiN 0 s) (T.xcDot s)

/-- Conditions on the first stage of a ring tower for base parameters `b`. The stage starts at time
0 at rest and coasts with zero steering angle until the first manoeuvre. The buoyancy is `b.kapC`
with `κ_c A₀ = 10⁵`, the frequencies satisfy `√(κ_c A₀)/2 ≤ N₀` and `3·10⁴ ≤ N₀ r₀`, and the
background swirl is `b.GamBar`. Centre and base node start at 0, the base layer starts as `Gam0`
with no vorticity or velocity, and at every later time it is the planar base wave read around the
moving centre, with phase shifted by `basePhaseOff`. The first layer has `β₁ = 1/80`, its steering,
units and manoeuvre start fixed, and on the free window its growth and drive are `cosh` and `sinh`
of `√(κ_c A₀) t`. -/
structure BaseOKRing (Cg : ℝ → ℝ) (b : RingBaseParams g) : Prop where
  /-- The first stage starts at time `t_0 = 0`. -/
  t_zero : T.pl.t 0 = 0
  /-- At time 0 the steering angle `ψ` and its derivative within `[0, t_1]` vanish. -/
  rest : T.pl.ψ 0 = 0 ∧ derivWithin T.pl.ψ (Icc 0 (T.pl.t 1)) 0 = 0
  /-- The steering angle vanishes on the free window `[0, firstFreeLength / √(κc A₀)]`. -/
  free_window : ∀ t' ∈ Icc 0 (T.pl.base.firstFreeLength / Real.sqrt (κc * T.pl.base.A0)),
    T.pl.ψ t' = 0
  /-- The buoyancy is `κc = b.kapC`. -/
  kapC_eq : κc = b.kapC
  /-- The normalisation `κc A₀ = 10⁵`. -/
  normalisation : κc * T.pl.base.A0 = 1e5
  /-- The base frequency satisfies `√(κc A₀) / 2 ≤ N₀`. -/
  N0_ge : Real.sqrt (κc * T.pl.base.A0) / 2 ≤ T.pl.base.N0
  /-- The base frequency and the ring radius satisfy `3·10⁴ ≤ N₀ r₀`. -/
  N0r0 : 3e4 ≤ T.pl.base.N0 * g.r₀
  /-- The background swirl is `b.GamBar`. -/
  GamBar_eq : T.GamBar = b.GamBar
  /-- The centre starts at 0. -/
  xc_zero : T.xc 0 = 0
  /-- The base node starts at 0. -/
  node_zero : T.node 0 0 = 0
  /-- At time 0 the field `θL 0` of the base layer is `b.Gam0 T.pl.base Pr.f`. -/
  gam0_init : ∀ x, T.pl.θL 0 0 x = b.Gam0 T.pl.base Pr.f x
  /-- At time 0 the vorticity of the base layer vanishes. -/
  om0_init : ∀ x, T.pl.omL 0 0 x = 0
  /-- At time 0 the velocity of the base layer vanishes. -/
  v0_init : ∀ x, T.pl.uL 0 0 x = 0
  /-- At every time `t' ≥ 0`, read around the centre `xc t'`, the base layer is the planar base
  wave with phase `X₀ = ⟪ξ₀, y - xc t'⟫ + basePhaseOff t'` and envelope `F₀ y = f (ℓ₀⁻¹ y)`:
  `θL 0 = Θ₀ sin (N₀ X₀) F₀`, and the velocity and the vorticity are `vOfPsi g Ψ₀` and
  `-(rad y)⁻¹ opL g Ψ₀` for `Ψ₀ = Om0 / N₀² · r₀ cos (N₀ X₀) F₀`. -/
  layer0 : ∀ t', 0 ≤ t' →
    let F0 : R2 → ℝ := fun y ↦ Pr.f (b.ell0⁻¹ • y)
    let X0 : R2 → ℝ := fun y ↦ inner ℝ (T.pl.xiN 0 t') (y - T.xc t') + T.basePhaseOff t'
    let Ψ0 : R2 → ℝ := fun y ↦
      T.pl.Om0 t' / T.pl.base.N0 ^ 2 * g.r₀ * Real.cos (T.pl.base.N0 * X0 y) * F0 y
    (∀ y, T.pl.θL 0 t' (y - T.xc t') = T.pl.base.Theta0 * Real.sin (T.pl.base.N0 * X0 y) * F0 y) ∧
    (∀ y, T.pl.uL 0 t' (y - T.xc t') = vOfPsi g Ψ0 y) ∧
    (∀ y, T.pl.omL 0 t' (y - T.xc t') = -(g.rad y)⁻¹ * opL g Ψ0 y)
  /-- The first layer has `β₁ = 1/80`. -/
  beta1 : (T.pl.P 1).β = 1 / 80
  /-- The steering factor of the first layer is `0.45 / √2`. -/
  steer1 : (T.pl.P 1).steer = 0.45 / Real.sqrt 2
  /-- The number `aPrev` of the first layer is `κc A₀`. -/
  units1 : (T.pl.P 1).aPrev = κc * T.pl.base.A0
  /-- The manoeuvre of the first layer starts at the end of the free window,
  `firstFreeLength / √(κc A₀)`. -/
  manStart1 : T.pl.manStart 1 = T.pl.base.firstFreeLength / Real.sqrt (κc * T.pl.base.A0)
  /-- On `[0, manStart 1]`, the growth of the first layer is `cosh (√(κc A₀) t')` and its drive
  `whatD 1` is `sinh (√(κc A₀) t')`. -/
  free_growth : ∀ t' ∈ Icc 0 (T.pl.manStart 1),
    T.pl.growth 1 t' = Real.cosh (Real.sqrt (κc * T.pl.base.A0) * t') ∧
    T.pl.whatD 1 t' = Real.sinh (Real.sqrt (κc * T.pl.base.A0) * t')

/-- The base inequalities `BaseInequalities` read off the tower: base amplitude and frequency,
background swirl level, first exponent `β₁`, first support scale `γ*₁ ℓ₁`, first frequency `N₁` and
its gauge. -/
@[expose] def Ineq911At (Cg : ℝ → ℝ) (b : RingBaseParams g) : Prop :=
  BaseInequalities T.pl.base.A0 T.pl.base.N0 b.Gbar0 (T.pl.P 1).β
    ((T.pl.P 1).gammaStar * (T.pl.P 1).ell) (T.pl.N 1) (T.gaugeL Cg 1)

end TowerData

end Tower
end EulerBlowup.Ring
