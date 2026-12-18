/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.Support

public import EulerBlowup.Geometry.Objects
public import BoussinesqBlowup.Frame.Pinned
public import BoussinesqBlowup.ReducedSystem.Interface
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Steering on the ring

The ring version of the planar steering flow. The stream function `PsiSt` is `-ψ' r_c` times the
planar profile `ReducedSystem.steerH` centred at the node, its velocity `vSt` is `-r⁻¹ ∇^⊥ PsiSt`,
and `fPhiSt` is the azimuthal force `vSt · ∇Γ̄ / r` that keeps the background swirl steady under the
stir. The cutoff is a `SteerCutoff`.

`vSt_localized_divFree` shows that the steering velocity is smooth, vanishes outside the disc of
radius `R₀` about the node and is incompressible in the ring sense, and that its lift to `R3` is
axisymmetric, smooth, divergence free and compactly supported. `vSt_eq_rotation_near_node` shows
that near the node it is the planar rotation `ψ' J x` weighted by `r_c / r`, expanded as a geometric
series. Book chapter 14, "Steering on the ring", describes this flow.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace ReducedSystem

open PDE

/-- The quarter turn `Frame.rotJ` preserves the Euclidean norm. -/
theorem norm_rotJ (v : R2) : ‖Frame.rotJ v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [Frame.rotJ, Fin.sum_univ_two]
  ring



/-- A steering cutoff: a smooth function equal to 1 on `|r| ≤ 1/2` and to 0 on `|r| ≥ 1`. -/
structure SteerCutoff (η : ℝ → ℝ) : Prop where
  /-- The cutoff is smooth. -/
  smooth : ContDiff ℝ ∞ η
  /-- It equals 1 on `|r| ≤ 1/2`. -/
  one_on : ∀ r : ℝ, |r| ≤ 1 / 2 → η r = 1
  /-- It vanishes on `|r| ≥ 1`. -/
  zero_off : ∀ r : ℝ, 1 ≤ |r| → η r = 0

/-- Stream function of the steering flow at time `t`: `-ψ'(t) r_c(t) h(y - xc t)` with the planar
profile `h = ReducedSystem.steerH η R₀`, centred at the node. -/
@[expose] def PsiSt (g : RingGeom) (η : ℝ → ℝ) (xc : ℝ → R2) (ψ : ℝ → ℝ) (t : ℝ) (y : R2) : ℝ :=
  -(deriv ψ t) * g.rc xc t * ReducedSystem.steerH η g.R₀ (y - xc t)

/-- The steering velocity on the ring, the stream-function velocity `-r⁻¹ ∇^⊥ PsiSt`. -/
@[expose] def vSt (g : RingGeom) (η : ℝ → ℝ) (xc : ℝ → R2) (ψ : ℝ → ℝ) (t : ℝ) : R2 → R2 :=
  vOfPsi g (PsiSt g η xc ψ t)

/-- The azimuthal force `vSt · ∇Γ̄ / r` that the stir costs, the transport of the background swirl
`Γbar` by the steering velocity divided by the distance to the axis. -/
@[expose] def fPhiSt (g : RingGeom) (η : ℝ → ℝ) (xc : ℝ → R2) (ψ : ℝ → ℝ) (Γbar : R2 → ℝ) (t : ℝ)
    (y : R2) : ℝ :=
  advect (vSt g η xc ψ t) Γbar y / g.rad y

/-- The quarter turn `J (a, b) = (-b, a)` as a continuous linear map of the plane. -/
@[expose] def Jclm : R2 →L[ℝ] R2 :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight (-(e 0)) +
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (e 1)

/-- The planar steering profile `ReducedSystem.steerH η R₀` is smooth for a steering cutoff `η`. -/
theorem contDiff_steerH (η : ℝ → ℝ) (hη : SteerCutoff η) (R₀ : ℝ)
    (hR : 0 < R₀) :
    ContDiff ℝ ∞ (ReducedSystem.steerH η R₀) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · have hev : ReducedSystem.steerH η R₀ =ᶠ[𝓝 x] fun y ↦ ‖y‖ ^ 2 / 2 := by
      have hopen : IsOpen (Metric.ball (0 : R2) (R₀ / 2)) := Metric.isOpen_ball
      have hmem : x ∈ Metric.ball (0 : R2) (R₀ / 2) := by
        rw [hx]; exact Metric.mem_ball_self (by linarith)
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hmem, fun y hy ↦ ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hy
      have h1 : η (‖y‖ / R₀) = 1 := by
        apply hη.one_on
        rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hR.le), div_le_iff₀ hR]
        linarith
      simp only [ReducedSystem.steerH, h1, one_mul]
    exact (((contDiff_norm_sq ℝ (E := R2)).div_const 2).contDiffAt).congr_of_eventuallyEq hev
  · have h1 : ContDiffAt ℝ ∞ (fun y : R2 ↦ ‖y‖) x := contDiffAt_norm ℝ hx
    have h2 : ContDiffAt ℝ ∞ (fun y : R2 ↦ η (‖y‖ / R₀)) x :=
      hη.smooth.contDiffAt.comp x (h1.div_const R₀)
    exact (h2.mul ((contDiff_norm_sq ℝ (E := R2)).contDiffAt)).div_const 2

/-- The steering profile vanishes outside the open disc of radius `R₀`. -/
theorem steerH_eq_zero_of_le_norm (η : ℝ → ℝ) (hη : SteerCutoff η) (R₀ : ℝ) (hR : 0 < R₀)
    (x : R2) (hx : R₀ ≤ ‖x‖) : ReducedSystem.steerH η R₀ x = 0 := by
  have h1 : η (‖x‖ / R₀) = 0 := by
    apply hη.zero_off
    rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hR.le), le_div_iff₀ hR]
    linarith
  simp only [ReducedSystem.steerH, h1, zero_mul, zero_div]

/-- Points within `R₀` of a node at distance at most `r₀ / 2` from the core centre are at distance
at least `r₀ / 4` from the axis. -/
private theorem r₀_div_four_le_rad (g : RingGeom) (c y : R2) (hc : ‖c‖ ≤ g.r₀ / 2)
    (hy : ‖y - c‖ ≤ g.R₀) : g.r₀ / 4 ≤ g.rad y := by
  have h1 : |(y - c) 1| ≤ ‖y - c‖ := by
    have := PiLp.norm_apply_le (y - c) 1; simpa using this
  have h2 : |c 1| ≤ ‖c‖ := by
    have := PiLp.norm_apply_le c 1; simpa using this
  have h3 : (y - c) 1 = y 1 - c 1 := by simp
  rw [h3] at h1
  have hR := g.R₀_le
  change g.r₀ / 4 ≤ g.r₀ + y 1
  have := abs_le.mp h1; have := abs_le.mp h2
  linarith

/-- The lift `liftAxi` of any swirl and stream function is axisymmetric. -/
private theorem axisymmetric_liftAxi (g : RingGeom) (Γ Ψ : R2 → ℝ) :
    Axisymmetric (liftAxi g Γ Ψ) := by
  intro φ Y
  have hc : ∀ v : R3, rotZ φ v 0 = Real.cos φ * v 0 - Real.sin φ * v 1 ∧
      rotZ φ v 1 = Real.sin φ * v 0 + Real.cos φ * v 1 ∧ rotZ φ v 2 = v 2 := fun v ↦ by
    simp [rotZ, e3]
  have hcyl : cylR (rotZ φ Y) = cylR Y := by
    unfold cylR
    rw [(hc Y).1, (hc Y).2.1]
    congr 1
    linear_combination (Y 0 ^ 2 + Y 1 ^ 2) * Real.sin_sq_add_cos_sq φ
  have hmer : merid g (rotZ φ Y) = merid g Y := by
    simp only [merid, hcyl, (hc Y).2.2]
  have hL : ∀ Z : R3,
      liftAxi g Γ Ψ Z 0 = (vOfPsi g Ψ (merid g Z)) 1 * (Z 0 / cylR Z)
        + Γ (merid g Z) / g.rad (merid g Z) * (-(Z 1) / cylR Z) ∧
      liftAxi g Γ Ψ Z 1 = (vOfPsi g Ψ (merid g Z)) 1 * (Z 1 / cylR Z)
        + Γ (merid g Z) / g.rad (merid g Z) * (Z 0 / cylR Z) ∧
      liftAxi g Γ Ψ Z 2 = (vOfPsi g Ψ (merid g Z)) 0 := fun Z ↦ by
    simp [liftAxi, lift3, eR, ePhi, eZ, e3]
  have hc0 : ∀ v : R3, rotZ φ v 0 = Real.cos φ * v 0 - Real.sin φ * v 1 := fun v ↦ (hc v).1
  have hc1 : ∀ v : R3, rotZ φ v 1 = Real.sin φ * v 0 + Real.cos φ * v 1 := fun v ↦ (hc v).2.1
  have hc2 : ∀ v : R3, rotZ φ v 2 = v 2 := fun v ↦ (hc v).2.2
  have hL0 : ∀ Z : R3, liftAxi g Γ Ψ Z 0 = (vOfPsi g Ψ (merid g Z)) 1 * (Z 0 / cylR Z)
        + Γ (merid g Z) / g.rad (merid g Z) * (-(Z 1) / cylR Z) := fun Z ↦ (hL Z).1
  have hL1 : ∀ Z : R3, liftAxi g Γ Ψ Z 1 = (vOfPsi g Ψ (merid g Z)) 1 * (Z 1 / cylR Z)
        + Γ (merid g Z) / g.rad (merid g Z) * (Z 0 / cylR Z) := fun Z ↦ (hL Z).2.1
  have hL2 : ∀ Z : R3, liftAxi g Γ Ψ Z 2 = (vOfPsi g Ψ (merid g Z)) 0 := fun Z ↦ (hL Z).2.2
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, hL0, hL1, hc0, hc1, hmer, hcyl]
    ring
  · simp only [Fin.mk_one, Fin.isValue, hL0, hL1, hc0, hc1, hmer, hcyl]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, hL2, hc2, hmer]

/-- The steering stream function is smooth and vanishes, with its first partial derivatives, outside
the disc of radius `R₀` about the node. -/
private theorem contDiff_PsiSt_eq_zero_of_le_norm (g : RingGeom) (η : ℝ → ℝ)
    (hη : SteerCutoff η) (xc : ℝ → R2)
    (ψ : ℝ → ℝ) (t : ℝ) :
    ContDiff ℝ ∞ (PsiSt g η xc ψ t) ∧
    (∀ y : R2, g.R₀ ≤ ‖y - xc t‖ → PsiSt g η xc ψ t y = 0) ∧
    (∀ y : R2, g.R₀ < ‖y - xc t‖ → ∀ i : Fin 2, pd i (PsiSt g η xc ψ t) y = 0) := by
  have hR := g.R₀_pos
  have hH := contDiff_steerH η hη g.R₀ hR
  have h1 : ContDiff ℝ ∞ (PsiSt g η xc ψ t) := by
    change ContDiff ℝ ∞ (fun y ↦ -(deriv ψ t) * g.rc xc t * ReducedSystem.steerH η g.R₀ (y - xc t))
    exact contDiff_const.mul (hH.comp (contDiff_id.sub contDiff_const))
  have h2 : ∀ y : R2, g.R₀ ≤ ‖y - xc t‖ → PsiSt g η xc ψ t y = 0 := by
    intro y hy
    change -(deriv ψ t) * g.rc xc t * ReducedSystem.steerH η g.R₀ (y - xc t) = 0
    rw [steerH_eq_zero_of_le_norm η hη g.R₀ hR _ hy, mul_zero]
  refine ⟨h1, h2, fun y hy i ↦ ?_⟩
  have hopen : IsOpen {z : R2 | g.R₀ < ‖z - xc t‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hev : PsiSt g η xc ψ t =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hy, fun z hz ↦ h2 z (le_of_lt hz)⟩
  rw [pd, hev.fderiv_eq]
  simp

/-- Componentwise form of the steering velocity, `r v = (∂_r Ψ, -∂_z Ψ)`, its vanishing outside the
disc of radius `R₀` about the node, the fact that the axis lies outside that disc, and its
smoothness. The steps of `vSt_localized_divFree` about the velocity. -/
theorem vSt_coord_support_smooth (g : RingGeom) (η : ℝ → ℝ) (hη : SteerCutoff η) (xc : ℝ → R2)
    (ψ : ℝ → ℝ) (t : ℝ) (hxc : ‖xc t‖ ≤ g.r₀ / 2) :
    (∀ y, (vSt g η xc ψ t y) 0 = (g.rad y)⁻¹ * pd 1 (PsiSt g η xc ψ t) y ∧
          (vSt g η xc ψ t y) 1 = -((g.rad y)⁻¹ * pd 0 (PsiSt g η xc ψ t) y)) ∧
    (∀ y, g.R₀ < ‖y - xc t‖ → vSt g η xc ψ t y = 0) ∧
    (∀ y, g.rad y = 0 → g.R₀ < ‖y - xc t‖) ∧
    (∀ y, g.rad y * (vSt g η xc ψ t y) 0 = pd 1 (PsiSt g η xc ψ t) y ∧
          g.rad y * (vSt g η xc ψ t y) 1 = -pd 0 (PsiSt g η xc ψ t) y) ∧
    ContDiff ℝ ∞ (vSt g η xc ψ t) := by
  obtain ⟨hΨs, _, hΨd⟩ := contDiff_PsiSt_eq_zero_of_le_norm g η hη xc ψ t
  have hcomp : ∀ y, (vSt g η xc ψ t y) 0 = (g.rad y)⁻¹ * pd 1 (PsiSt g η xc ψ t) y ∧
      (vSt g η xc ψ t y) 1 = -((g.rad y)⁻¹ * pd 0 (PsiSt g η xc ψ t) y) := by
    intro y
    simp [vSt, Ring3D.streamVel, perpGrad, e]
  have hzero : ∀ y, g.R₀ < ‖y - xc t‖ → vSt g η xc ψ t y = 0 := by
    intro y hy
    ext i
    fin_cases i
    · simp [(hcomp y).1, hΨd y hy 1]
    · simp [(hcomp y).2, hΨd y hy 0]
  have haxis : ∀ y, g.rad y = 0 → g.R₀ < ‖y - xc t‖ := by
    intro y hr
    by_contra h
    push Not at h
    have := r₀_div_four_le_rad g (xc t) y hxc h
    rw [hr] at this
    linarith [g.r₀_pos]
  have hradv : ∀ y, g.rad y * (vSt g η xc ψ t y) 0 = pd 1 (PsiSt g η xc ψ t) y ∧
      g.rad y * (vSt g η xc ψ t y) 1 = -pd 0 (PsiSt g η xc ψ t) y := by grind
  refine ⟨hcomp, hzero, haxis, hradv, ?_⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hr : g.rad y = 0
  · have hy := haxis y hr
    have hopen : IsOpen {z : R2 | g.R₀ < ‖z - xc t‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hev : vSt g η xc ψ t =ᶠ[𝓝 y] fun _ ↦ (0 : R2) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hy, fun z hz ↦ hzero z hz⟩
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hpd : ∀ i, ContDiff ℝ ∞ (pd i (PsiSt g η xc ψ t)) := fun i ↦ by
      have h := (contDiff_infty_iff_fderiv.mp hΨs).2
      change ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (PsiSt g η xc ψ t) x (e i))
      exact h.clm_apply contDiff_const
    have hrad : ContDiff ℝ ∞ (fun z : R2 ↦ g.rad z) := by
      change ContDiff ℝ ∞ (fun z : R2 ↦ g.r₀ + z 1)
      exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
    have hinv : ContDiffAt ℝ ∞ (fun z ↦ (g.rad z)⁻¹) y := hrad.contDiffAt.inv hr
    have hpg : ContDiff ℝ ∞ (perpGrad (PsiSt g η xc ψ t)) := by
      change ContDiff ℝ ∞ (fun x ↦
          -(pd 1 (PsiSt g η xc ψ t) x) • e 0 + (pd 0 (PsiSt g η xc ψ t) x) • e 1)
      exact (((hpd 1).neg).smul contDiff_const).add ((hpd 0).smul contDiff_const)
    have h : ContDiffAt ℝ ∞ (fun z ↦ -((g.rad z)⁻¹) • perpGrad (PsiSt g η xc ψ t) z) y :=
      hinv.neg.smul hpg.contDiffAt
    exact h

/-- **The lift of the steering velocity is smooth**: off the axis through the smooth cylindrical
frame, and near the axis because it vanishes there. -/
private theorem contDiff_liftAxi_PsiSt (g : RingGeom) (η : ℝ → ℝ) (xc : ℝ → R2) (ψ : ℝ → ℝ)
    (t : ℝ) (hvs : ContDiff ℝ ∞ (vSt g η xc ψ t))
    (hUev : ∀ Z : R3, cylR Z < g.r₀ / 4 →
      liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t) =ᶠ[𝓝 Z] fun _ ↦ (0 : R3)) :
    ContDiff ℝ ∞ (liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t)) := by
  have hm0 : ∀ Z : R3, (merid g Z) 0 = Z 2 - g.z₀ := fun Z ↦ by simp [merid]
  have hm1 : ∀ Z : R3, (merid g Z) 1 = cylR Z - g.r₀ := fun Z ↦ by simp [merid]
  have hcylc : Continuous cylR := by unfold cylR; fun_prop
  have hOopen : IsOpen {Z : R3 | 0 < cylR Z} := isOpen_lt continuous_const hcylc
  have hP : ∀ k : Fin 3, ContDiff ℝ ∞ (fun Z : R3 ↦ Z k) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).contDiff
  have hq : ContDiff ℝ ∞ (fun Z : R3 ↦ (Z 0) ^ 2 + (Z 1) ^ 2) := ((hP 0).pow 2).add ((hP 1).pow 2)
  have hcylOn : ContDiffOn ℝ ∞ cylR {Z : R3 | 0 < cylR Z} := by
    intro Z hZ
    have hne : (Z 0) ^ 2 + (Z 1) ^ 2 ≠ 0 := by
      intro h
      have : cylR Z = 0 := by unfold cylR; rw [h, Real.sqrt_zero]
      simp [this] at hZ
    exact ((hq.contDiffAt (x := Z)).sqrt hne).contDiffWithinAt
  have hne : ∀ Z ∈ {Z : R3 | 0 < cylR Z}, cylR Z ≠ 0 := fun Z hZ ↦ ne_of_gt hZ
  have hmerOn : ContDiffOn ℝ ∞ (merid g) {Z : R3 | 0 < cylR Z} := by
    rw [contDiffOn_euclidean]
    intro i
    fin_cases i
    · change ContDiffOn ℝ ∞ (fun Z ↦ (merid g Z) 0) _
      simp_rw [hm0]
      exact ((hP 2).sub contDiff_const).contDiffOn
    · change ContDiffOn ℝ ∞ (fun Z ↦ (merid g Z) 1) _
      simp_rw [hm1]
      exact hcylOn.sub contDiffOn_const
  have heR : ContDiffOn ℝ ∞ eR {Z : R3 | 0 < cylR Z} := by
    change ContDiffOn ℝ ∞ (fun Z : R3 ↦ (Z 0 / cylR Z) • e3 0 + (Z 1 / cylR Z) • e3 1) _
    exact (((hP 0).contDiffOn.div hcylOn hne).smul contDiffOn_const).add
      (((hP 1).contDiffOn.div hcylOn hne).smul contDiffOn_const)
  have hePhi : ContDiffOn ℝ ∞ ePhi {Z : R3 | 0 < cylR Z} := by
    change ContDiffOn ℝ ∞ (fun Z : R3 ↦ (-(Z 1) / cylR Z) • e3 0 + (Z 0 / cylR Z) • e3 1) _
    exact (((hP 1).neg.contDiffOn.div hcylOn hne).smul contDiffOn_const).add
      (((hP 0).contDiffOn.div hcylOn hne).smul contDiffOn_const)
  have ha : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ (vSt g η xc ψ t x) i) :=
    fun i ↦ contDiff_euclidean.mp hvs i
  have hUon : ContDiffOn ℝ ∞ (liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t)) {Z : R3 | 0 < cylR Z} := by
    have h1 : ContDiffOn ℝ ∞ (fun Z ↦ (vSt g η xc ψ t (merid g Z)) 1) {Z : R3 | 0 < cylR Z} :=
      (ha 1).comp_contDiffOn hmerOn
    have h0 : ContDiffOn ℝ ∞ (fun Z ↦ (vSt g η xc ψ t (merid g Z)) 0) {Z : R3 | 0 < cylR Z} :=
      (ha 0).comp_contDiffOn hmerOn
    have hz : ContDiffOn ℝ ∞ (fun Z : R3 ↦ (0 : ℝ) / g.rad (merid g Z)) {Z : R3 | 0 < cylR Z} := by
      simp only [zero_div]; exact contDiffOn_const
    change ContDiffOn ℝ ∞ (fun Z ↦ ((vSt g η xc ψ t (merid g Z)) 1) • eR Z
      + ((0 : ℝ) / g.rad (merid g Z)) • ePhi Z + ((vSt g η xc ψ t (merid g Z)) 0) • eZ) _
    exact ((h1.smul heR).add (hz.smul hePhi)).add (h0.smul contDiffOn_const)
  rw [contDiff_iff_contDiffAt]
  intro Z
  by_cases hZ : 0 < cylR Z
  · exact hUon.contDiffAt (hOopen.mem_nhds hZ)
  · have hZ' : cylR Z < g.r₀ / 4 := by
      have := Real.sqrt_nonneg ((Z 0) ^ 2 + (Z 1) ^ 2)
      have h0 : cylR Z = 0 := le_antisymm (not_lt.mp hZ) this
      rw [h0]; linarith [g.r₀_pos]
    exact contDiffAt_const.congr_of_eventuallyEq (hUev Z hZ')

/-- Lemma 2.6 (i) on the ring. For a node within `r₀ / 2` of the core centre, the steering velocity
is smooth, vanishes outside the disc of radius `R₀` about the node, sees only points with
`r ≥ r₀ / 4` inside it, and satisfies `∂_z (r v_z) + ∂_r (r v_r) = 0`. Its lift to `R3` with zero
swirl is axisymmetric, divergence free, smooth and zero outside the tube of radius `R₀` about the
node. -/
theorem vSt_localized_divFree (g : RingGeom) (η : ℝ → ℝ) (hη : SteerCutoff η) (xc : ℝ → R2)
    (ψ : ℝ → ℝ) (t : ℝ)
    (hxc : ‖xc t‖ ≤ g.r₀ / 2) :
    (ContDiff ℝ ∞ (vSt g η xc ψ t) ∧
      (∀ y : R2, g.R₀ ≤ ‖y - xc t‖ → vSt g η xc ψ t y = 0) ∧
      (∀ y : R2, ‖y - xc t‖ ≤ g.R₀ → g.r₀ / 4 ≤ g.rad y) ∧
      (∀ y : R2, pd 0 (fun z ↦ g.rad z * (vSt g η xc ψ t z) 0) y
          + pd 1 (fun z ↦ g.rad z * (vSt g η xc ψ t z) 1) y = 0)) ∧
    (Axisymmetric (liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t)) ∧
      (∀ Y : R3, div3 (liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t)) Y = 0) ∧
      ContDiff ℝ ∞ (liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t)) ∧
      (∀ Y : R3, g.R₀ < ‖merid g Y - xc t‖ → liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t) Y = 0)) := by
  obtain ⟨hΨs, _, _⟩ := contDiff_PsiSt_eq_zero_of_le_norm g η hη xc ψ t
  obtain ⟨_, hzero, _, hradv, hvs⟩ := vSt_coord_support_smooth g η hη xc ψ t hxc
  have hzero' : ∀ y : R2, g.R₀ ≤ ‖y - xc t‖ → vSt g η xc ψ t y = 0 := by
    intro y hy
    have hcl : IsClosed {z : R2 | vSt g η xc ψ t z = 0} :=
      isClosed_eq hvs.continuous continuous_const
    have hsub : (Metric.closedBall (xc t) g.R₀)ᶜ ⊆ {z : R2 | vSt g η xc ψ t z = 0} := by
      intro z hz
      apply hzero
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hcl2 := hcl.closure_subset_iff.mpr hsub
    rw [closure_compl, interior_closedBall _ (ne_of_gt g.R₀_pos)] at hcl2
    apply hcl2
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hdivw : ∀ y : R2, pd 0 (fun z ↦ g.rad z * (vSt g η xc ψ t z) 0) y
      + pd 1 (fun z ↦ g.rad z * (vSt g η xc ψ t z) 1) y = 0 := by
    have hfun0 : (fun z ↦ g.rad z * (vSt g η xc ψ t z) 0) = pd 1 (PsiSt g η xc ψ t) :=
      funext (fun z ↦ (hradv z).1)
    have hfun1 : (fun z ↦ g.rad z * (vSt g η xc ψ t z) 1) = fun z ↦ -pd 0 (PsiSt g η xc ψ t) z :=
      funext (fun z ↦ (hradv z).2)
    intro y
    rw [hfun0, hfun1]
    have hneg : pd 1 (fun z ↦ -pd 0 (PsiSt g η xc ψ t) z) y =
        -pd 1 (pd 0 (PsiSt g η xc ψ t)) y := by
      simp only [pd, fderiv_fun_neg, neg_apply]
      rfl
    rw [hneg, lerayQ_ker_auxPdComm _ hΨs 0 1 y]
    ring
  refine ⟨⟨hvs, hzero', fun y hy ↦ r₀_div_four_le_rad g (xc t) y hxc hy, hdivw⟩, ?_⟩
  have hUdef : ∀ Z : R3, liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t) Z =
      ((vSt g η xc ψ t (merid g Z)) 1) • eR Z + ((0 : ℝ) / g.rad (merid g Z)) • ePhi Z
        + ((vSt g η xc ψ t (merid g Z)) 0) • eZ := fun Z ↦ rfl
  have hm1 : ∀ Z : R3, (merid g Z) 1 = cylR Z - g.r₀ := fun Z ↦ by simp [merid]
  have hradm : ∀ Z : R3, g.rad (merid g Z) = cylR Z := fun Z ↦ by
    change g.r₀ + (merid g Z) 1 = cylR Z
    rw [hm1]; ring
  have hu : ∀ Z : R3, (liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t) Z) 0
        = (vSt g η xc ψ t (merid g Z)) 1 * (Z 0 / cylR Z) ∧
      (liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t) Z) 1 =
        (vSt g η xc ψ t (merid g Z)) 1 * (Z 1 / cylR Z) ∧
      (liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t) Z) 2 = (vSt g η xc ψ t (merid g Z)) 0 := by
    intro Z
    rw [hUdef]
    simp [eR, ePhi, eZ, e3]
  have hcylc : Continuous cylR := by unfold cylR; fun_prop
  have hUzero : ∀ Z : R3, g.R₀ < ‖merid g Z - xc t‖ →
      liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t) Z = 0 := by
    intro Z hZ
    have h0 := hzero _ hZ
    rw [hUdef, h0]
    simp
  have hnear : ∀ Z : R3, cylR Z < g.r₀ / 4 → g.R₀ < ‖merid g Z - xc t‖ := by
    intro Z hZ
    by_contra h
    push Not at h
    have := r₀_div_four_le_rad g (xc t) (merid g Z) hxc h
    rw [hradm] at this
    linarith
  have hVopen : IsOpen {Z : R3 | cylR Z < g.r₀ / 4} := isOpen_lt hcylc continuous_const
  have hUev : ∀ Z : R3, cylR Z < g.r₀ / 4 →
      liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t) =ᶠ[𝓝 Z] fun _ ↦ (0 : R3) := fun Z hZ ↦
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hVopen.mem_nhds hZ, fun W hW ↦ hUzero W (hnear W hW)⟩
  have ha : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ (vSt g η xc ψ t x) i) :=
    fun i ↦ contDiff_euclidean.mp hvs i
  have hUsmooth : ContDiff ℝ ∞ (liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t)) :=
    contDiff_liftAxi_PsiSt g η xc ψ t hvs hUev
  have hdiv : ∀ Z : R3, div3 (liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t)) Z = 0 := by
    intro Z
    by_cases hZ : cylR Z < g.r₀ / 4
    · have hev := hUev Z hZ
      simp only [div3]
      apply Finset.sum_eq_zero
      intro i _
      have hevi : (fun W ↦ (liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t) W) i) =ᶠ[𝓝 Z] fun _ ↦
          (0 : ℝ) := by
        filter_upwards [hev] with W hW
        rw [hW]; rfl
      rw [pd3, hevi.fderiv_eq]
      simp
    · have hρ : 0 < cylR Z := lt_of_lt_of_le (by linarith [g.r₀_pos]) (not_lt.mp hZ)
      have hρne : cylR Z ≠ 0 := ne_of_gt hρ
      have hqZ : (Z 0) ^ 2 + (Z 1) ^ 2 = cylR Z ^ 2 := by
        unfold cylR; rw [Real.sq_sqrt (by positivity)]
      have hPd : ∀ k : Fin 3, HasFDerivAt (fun W : R3 ↦ (W k : ℝ))
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k : R3 →L[ℝ] ℝ) Z := fun k ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).hasFDerivAt
      have hqd : HasFDerivAt (fun W : R3 ↦ (W 0) ^ 2 + (W 1) ^ 2)
          (((2 : ℕ) • (Z 0) ^ (2 - 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 : R3 →L[ℝ] ℝ)
            + ((2 : ℕ) • (Z 1) ^ (2 - 1)) • (EuclideanSpace.proj (𝕜 := ℝ)
              (ι := Fin 3) 1 : R3 →L[ℝ] ℝ)) Z :=
        ((hPd 0).pow 2).add ((hPd 1).pow 2)
      have hqne : (Z 0) ^ 2 + (Z 1) ^ 2 ≠ 0 := by rw [hqZ]; positivity
      have hρd : HasFDerivAt cylR _ Z := hqd.sqrt hqne
      have hρd' : HasFDerivAt cylR (fderiv ℝ cylR Z) Z := hρd.differentiableAt.hasFDerivAt
      have hc : ∀ j : Fin 3, fderiv ℝ cylR Z (e3 j) = Z j * (if j = 2 then 0 else 1) / cylR Z := by
        intro j
        have hsq : Real.sqrt ((Z 0) ^ 2 + (Z 1) ^ 2) = cylR Z := rfl
        rw [hρd.fderiv]
        fin_cases j <;> simp [e3, hsq] <;> field_simp
      have hmfun : merid g = fun W : R3 ↦ (W 2 - g.z₀) • e 0 + (cylR W - g.r₀) • e 1 := by
        funext W; ext i; fin_cases i <;> simp [merid, e]
      have hmd : HasFDerivAt (merid g)
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 : R3 →L[ℝ] ℝ).smulRight (e 0)
            + (fderiv ℝ cylR Z).smulRight (e 1)) Z := by
        rw [hmfun]
        exact (((hPd 2).sub_const g.z₀).smul_const (e 0)).add
            ((hρd'.sub_const g.r₀).smul_const (e 1))
      have had : ∀ i : Fin 2, Differentiable ℝ (fun y ↦ (vSt g η xc ψ t y) i) := fun i ↦
        (ha i).differentiable (by simp)
      have ham : ∀ i : Fin 2, HasFDerivAt (fun W ↦ (vSt g η xc ψ t (merid g W)) i)
          ((fderiv ℝ (fun y ↦ (vSt g η xc ψ t y) i) (merid g Z)).comp
            ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 : R3 →L[ℝ] ℝ).smulRight (e 0)
              + (fderiv ℝ cylR Z).smulRight (e 1))) Z := fun i ↦
        ((had i) (merid g Z)).hasFDerivAt.comp Z hmd
      have hinv : HasFDerivAt (fun W ↦ (cylR W)⁻¹) ((-(cylR Z ^ 2)⁻¹) • fderiv ℝ cylR Z) Z :=
        (hasDerivAt_inv hρne).comp_hasFDerivAt Z hρd'
      have hquot : ∀ k : Fin 3, HasFDerivAt (fun W : R3 ↦ (W k : ℝ) * (cylR W)⁻¹)
          ((Z k : ℝ) • ((-(cylR Z ^ 2)⁻¹) • fderiv ℝ cylR Z)
            + (cylR Z)⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k : R3 →L[ℝ] ℝ)) Z := fun k ↦
        (hPd k).mul hinv
      have hf : ∀ k : Fin 3, HasFDerivAt (fun W : R3 ↦
          (vSt g η xc ψ t (merid g W)) 1 * ((W k : ℝ) * (cylR W)⁻¹))
          ((vSt g η xc ψ t (merid g Z)) 1 • ((Z k : ℝ) • ((-(cylR Z ^ 2)⁻¹) • fderiv ℝ cylR Z)
            + (cylR Z)⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k : R3 →L[ℝ] ℝ))
            + ((Z k : ℝ) * (cylR Z)⁻¹) • (fderiv ℝ (fun y ↦ (vSt g η xc ψ t y) 1) (merid g Z)).comp
              ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 : R3 →L[ℝ] ℝ).smulRight (e 0)
                + (fderiv ℝ cylR Z).smulRight (e 1))) Z := fun k ↦
        (ham 1).mul (hquot k)
      have hU0 : (fun W ↦ (liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t) W) 0)
          = fun W ↦ (vSt g η xc ψ t (merid g W)) 1 * ((W 0 : ℝ) * (cylR W)⁻¹) :=
        funext fun W ↦ by rw [(hu W).1, div_eq_mul_inv]
      have hU1 : (fun W ↦ (liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t) W) 1)
          = fun W ↦ (vSt g η xc ψ t (merid g W)) 1 * ((W 1 : ℝ) * (cylR W)⁻¹) :=
        funext fun W ↦ by rw [(hu W).2.1, div_eq_mul_inv]
      have hU2 : (fun W ↦ (liftAxi g (fun _ ↦ 0) (PsiSt g η xc ψ t) W) 2)
          = fun W ↦ (vSt g η xc ψ t (merid g W)) 0 := funext fun W ↦ (hu W).2.2
      have hradd : HasFDerivAt (fun z : R2 ↦ g.rad z)
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 : R2 →L[ℝ] ℝ) (merid g Z) := by
        change HasFDerivAt (fun z : R2 ↦ g.r₀ + (z 1 : ℝ)) _ _
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt).const_add g.r₀
      have hr0 : HasFDerivAt (fun z : R2 ↦ g.rad z * (vSt g η xc ψ t z) 0) _ (merid g Z) :=
        hradd.mul ((had 0) _).hasFDerivAt
      have hr1 : HasFDerivAt (fun z : R2 ↦ g.rad z * (vSt g η xc ψ t z) 1) _ (merid g Z) :=
        hradd.mul ((had 1) _).hasFDerivAt
      have hrel := hdivw (merid g Z)
      rw [pd, pd, hr0.fderiv, hr1.fderiv] at hrel
      simp only [add_apply, smul_apply, smul_eq_mul] at hrel
      simp only [div3, Fin.sum_univ_three, pd3]
      rw [hU0, hU1, hU2, (hf 0).fderiv, (hf 1).fderiv, (ham 0).fderiv]
      simp only [add_apply, smul_apply,
        smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          map_add, map_smul, hc]
      simp only [hradm, Fin.isValue, PiLp.proj_apply, Fin.reduceEq, ↓reduceIte, mul_one, neg_mul,
          mul_neg, e3, PiLp.single_eq_same, ne_eq, not_false_eq_true, PiLp.single_eq_of_ne,
          zero_mul, zero_add, one_mul, mul_zero, zero_div, add_zero] at hrel ⊢
      have he01 : (e 0 : R2) 1 = 0 := by simp [e]
      have he11 : (e 1 : R2) 1 = 1 := by simp [e]
      rw [he01, he11] at hrel
      set A1 : ℝ := (vSt g η xc ψ t (merid g Z)) 1
      set A0 : ℝ := (vSt g η xc ψ t (merid g Z)) 0
      set D11 : ℝ := (fderiv ℝ (fun y ↦ (vSt g η xc ψ t y) 1) (merid g Z)) (e 1)
      set D00 : ℝ := (fderiv ℝ (fun y ↦ (vSt g η xc ψ t y) 0) (merid g Z)) (e 0)
      set ρ : ℝ := cylR Z
      set Z0 : ℝ := Z 0
      set Z1 : ℝ := Z 1
      have h1 : ρ * D00 + ρ * D11 + A1 = 0 := by linarith [hrel]
      have key : A1 * (-(Z0 * ((ρ ^ 2)⁻¹ * (Z0 / ρ))) + ρ⁻¹) + Z0 * ρ⁻¹ * (Z0 / ρ * D11)
            + (A1 * (-(Z1 * ((ρ ^ 2)⁻¹ * (Z1 / ρ))) + ρ⁻¹) + Z1 * ρ⁻¹ * (Z1 / ρ * D11)) + D00
          = ρ⁻¹ ^ 3 * (ρ ^ 2 * (ρ * D00 + ρ * D11 + A1) +
            (A1 - D11 * ρ) * (ρ ^ 2 - (Z0 ^ 2 + Z1 ^ 2))) := by
        field_simp
        ring
      rw [key, h1, hqZ]
      ring
  exact ⟨axisymmetric_liftAxi g _ _, hdiv, hUsmooth, fun Z hZ ↦ hUzero Z hZ⟩

/-- A steering cutoff has zero derivative on `|r| ≤ 1/2`, where it is constant. -/
private theorem deriv_eq_zero_of_steerCutoff (η : ℝ → ℝ) (hη : SteerCutoff η) (r : ℝ)
    (hr : |r| ≤ 1 / 2) :
    deriv η r = 0 := by
  have hr' : r ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith [(abs_le.mp hr).1], (abs_le.mp hr).2⟩
  have hU : UniqueDiffWithinAt ℝ (Icc (-(1 / 2 : ℝ)) (1 / 2)) r :=
    uniqueDiffOn_Icc (by norm_num) r hr'
  have hd : DifferentiableAt ℝ η r := (hη.smooth.differentiable (by simp)).differentiableAt
  rw [← hd.derivWithin hU]
  have h1 : derivWithin η (Icc (-(1 / 2 : ℝ)) (1 / 2)) r
      = derivWithin (fun _ ↦ (1 : ℝ)) (Icc (-(1 / 2 : ℝ)) (1 / 2)) r :=
    derivWithin_congr (fun y hy ↦ hη.one_on y (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩))
      (hη.one_on r hr)
  rw [h1]
  simp

/-- On the disc of radius `R₀ / 2` the steering profile is `|x|² / 2`, so its derivative at `x` is
`⟨x, ·⟩`. -/
private theorem hasFDerivAt_steerH_of_norm_le (η : ℝ → ℝ) (hη : SteerCutoff η)
    (R₀ : ℝ) (hR : 0 < R₀)
    (x : R2) (hx : ‖x‖ ≤ R₀ / 2) :
    HasFDerivAt (ReducedSystem.steerH η R₀) (innerSL ℝ x : R2 →L[ℝ] ℝ) x := by
  have hsq : HasFDerivAt (fun y : R2 ↦ ‖y‖ ^ 2) ((2 : ℕ) • (innerSL ℝ x : R2 →L[ℝ] ℝ)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  by_cases h0 : x = 0
  · have hev : ReducedSystem.steerH η R₀ =ᶠ[𝓝 x] fun y ↦ ‖y‖ ^ 2 * (2 : ℝ)⁻¹ := by
      have hopen : IsOpen (Metric.ball (0 : R2) (R₀ / 2)) := Metric.isOpen_ball
      have hmem : x ∈ Metric.ball (0 : R2) (R₀ / 2) := by
        rw [h0]; exact Metric.mem_ball_self (by linarith)
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hmem, fun y hy ↦ ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hy
      have h1 : η (‖y‖ / R₀) = 1 := by
        apply hη.one_on
        rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hR.le), div_le_iff₀ hR]
        linarith
      rw [ReducedSystem.steerH, h1, one_mul, div_eq_mul_inv]
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
    refine (hsq.mul_const (2 : ℝ)⁻¹).congr_fderiv ?_
    ext v
    simp
  · have hn : HasFDerivAt (fun y : R2 ↦ ‖y‖) (fderiv ℝ (fun y : R2 ↦ ‖y‖) x) x :=
      ((contDiffAt_norm ℝ h0 (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
    have hηd : HasDerivAt η (deriv η (‖x‖ * R₀⁻¹)) (‖x‖ * R₀⁻¹) :=
      (hη.smooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have hcomp : HasFDerivAt (fun y : R2 ↦ η (‖y‖ * R₀⁻¹))
        (deriv η (‖x‖ * R₀⁻¹) • (R₀⁻¹ • fderiv ℝ (fun y : R2 ↦ ‖y‖) x)) x :=
      hηd.comp_hasFDerivAt x (hn.mul_const R₀⁻¹)
    have hd0 : deriv η (‖x‖ * R₀⁻¹) = 0 := by
      apply deriv_eq_zero_of_steerCutoff η hη
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hR.le)), ← div_eq_mul_inv,
        div_le_iff₀ hR]
      linarith
    have h1 : η (‖x‖ * R₀⁻¹) = 1 := by
      apply hη.one_on
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hR.le)), ← div_eq_mul_inv,
        div_le_iff₀ hR]
      linarith
    have hprod := (hcomp.mul hsq).mul_const (2 : ℝ)⁻¹
    have hfun : ReducedSystem.steerH η R₀ = fun y ↦ η (‖y‖ * R₀⁻¹) * ‖y‖ ^ 2 * (2 : ℝ)⁻¹ := by rfl
    rw [hfun]
    refine hprod.congr_fderiv ?_
    ext v
    simp [hd0, h1]

/-- Near the node the steering stream function has gradient `-ψ' r_c (y - xc)`, together with the
component form of the velocity, `r_c ≥ r₀ / 2`, `r ≥ r₀ / 4` on the inner disc and
`r(y) = r_c + (y - xc) 1`. The facts `vSt_eq_rotation_near_node` combines. -/
theorem pd_PsiSt_near_node (g : RingGeom) (η : ℝ → ℝ) (hη : SteerCutoff η) (xc : ℝ → R2)
    (ψ : ℝ → ℝ) (t : ℝ) (hxc : ‖xc t‖ ≤ g.r₀ / 2) :
    (∀ y : R2, ‖y - xc t‖ ≤ g.R₀ / 2 → ∀ i : Fin 2,
        pd i (PsiSt g η xc ψ t) y = -(deriv ψ t) * g.rc xc t * (y - xc t) i) ∧
    (∀ y : R2, (vSt g η xc ψ t y) 0 = (g.rad y)⁻¹ * pd 1 (PsiSt g η xc ψ t) y ∧
        (vSt g η xc ψ t y) 1 = -((g.rad y)⁻¹ * pd 0 (PsiSt g η xc ψ t) y)) ∧
    g.r₀ / 2 ≤ g.rc xc t ∧
    (∀ y : R2, ‖y - xc t‖ ≤ g.R₀ / 2 → g.r₀ / 4 ≤ g.rad y) ∧
    (∀ y : R2, g.rad y = g.rc xc t + (y - xc t) 1) := by
  have hR := g.R₀_pos
  refine ⟨fun y hy i ↦ ?_, fun y ↦ ?_, ?_, fun y hy ↦ ?_, fun y ↦ ?_⟩
  · have hH := hasFDerivAt_steerH_of_norm_le η hη g.R₀ hR (y - xc t) hy
    have h1 := hH.comp y ((hasFDerivAt_id y).sub_const (xc t))
    have h2 : HasFDerivAt (PsiSt g η xc ψ t) ((-(deriv ψ t) * g.rc xc t) •
        ((innerSL ℝ (y - xc t) : R2 →L[ℝ] ℝ).comp (ContinuousLinearMap.id ℝ R2))) y :=
      h1.const_mul (-(deriv ψ t) * g.rc xc t)
    rw [pd, h2.fderiv]
    simp [e, EuclideanSpace.inner_single_right]
  · simp [vSt, Ring3D.streamVel, perpGrad, e]
  · have h2 : |(xc t) 1| ≤ ‖xc t‖ := by
      have := PiLp.norm_apply_le (xc t) 1; simpa using this
    change g.r₀ / 2 ≤ g.r₀ + (xc t) 1
    have := abs_le.mp h2
    linarith
  · have h1 : |(y - xc t) 1| ≤ ‖y - xc t‖ := by
      have := PiLp.norm_apply_le (y - xc t) 1; simpa using this
    have h2 : |(xc t) 1| ≤ ‖xc t‖ := by
      have := PiLp.norm_apply_le (xc t) 1; simpa using this
    have h3 : (y - xc t) 1 = y 1 - (xc t) 1 := by simp
    rw [h3] at h1
    have hR' := g.R₀_le
    change g.r₀ / 4 ≤ g.r₀ + y 1
    have := abs_le.mp h1; have := abs_le.mp h2
    linarith
  · change g.r₀ + y 1 = (g.r₀ + (xc t) 1) + (y - xc t) 1
    simp

/-- Lemma 2.6 (ii) on the ring. On the disc of radius `R₀ / 2` about the node the steering velocity
is the rotation `ψ' (r_c / (r_c + x 1)) J x`. It vanishes at the node, its derivative there is
`ψ' J`, and it is the sum of the geometric series `∑_j ψ' (-(x 1) / r_c) ^ j J x` whose terms are at
most `|ψ'| |x| (|x| / r_c) ^ j`. -/
theorem vSt_eq_rotation_near_node (g : RingGeom) (η : ℝ → ℝ) (hη : SteerCutoff η) (xc : ℝ → R2)
    (ψ : ℝ → ℝ) (t : ℝ)
    (hxc : ‖xc t‖ ≤ g.r₀ / 2) :
    (∀ x : R2, ‖x‖ ≤ g.R₀ / 2 →
      vSt g η xc ψ t (xc t + x) = (deriv ψ t * (g.rc xc t / (g.rc xc t + x 1))) • Frame.rotJ x) ∧
    vSt g η xc ψ t (xc t) = 0 ∧
    HasFDerivAt (vSt g η xc ψ t) ((deriv ψ t) • Jclm) (xc t) ∧
    (∀ x : R2, ‖x‖ ≤ g.R₀ / 2 →
      HasSum (fun j : ℕ ↦ (deriv ψ t * (-(x 1) / g.rc xc t) ^ j) • Frame.rotJ x)
        (vSt g η xc ψ t (xc t + x)) ∧
      ∀ j : ℕ, ‖(deriv ψ t * (-(x 1) / g.rc xc t) ^ j) • Frame.rotJ x‖
        ≤ |deriv ψ t| * ‖x‖ * (‖x‖ / g.rc xc t) ^ j) := by
  obtain ⟨hpd, hcomp, hrc, _, hradeq⟩ := pd_PsiSt_near_node g η hη xc ψ t hxc
  have hR0 := g.R₀_pos
  have hRle := g.R₀_le
  have hrcpos : 0 < g.rc xc t := by linarith
  have hJ0 : ∀ x : R2, (Frame.rotJ x) 0 = -(x 1) := fun x ↦ by simp [Frame.rotJ]
  have hJ1 : ∀ x : R2, (Frame.rotJ x) 1 = x 0 := fun x ↦ by simp [Frame.rotJ]
  have h1 : ∀ x : R2, ‖x‖ ≤ g.R₀ / 2 →
      vSt g η xc ψ t (xc t + x) = (deriv ψ t * (g.rc xc t / (g.rc xc t + x 1))) • Frame.rotJ x := by
    intro x hx
    have hx' : ‖xc t + x - xc t‖ ≤ g.R₀ / 2 := by simpa using hx
    have hx1 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; simpa using this
    have hden : g.rc xc t + x 1 ≠ 0 := by grind
    have hp0 := hpd (xc t + x) hx' 0
    have hp1 := hpd (xc t + x) hx' 1
    have hr := hradeq (xc t + x)
    simp only [add_sub_cancel_left] at hp0 hp1 hr
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, (hcomp _).1, hp1, hr, PiLp.smul_apply, smul_eq_mul, hJ0]
      field_simp
    · simp only [Fin.mk_one, Fin.isValue, (hcomp _).2, hp0, hr, PiLp.smul_apply, smul_eq_mul, hJ1]
      field_simp
  have h2 : vSt g η xc ψ t (xc t) = 0 := by
    have := h1 0 (by simp only [norm_zero]; positivity)
    rw [add_zero] at this
    rw [this]
    have hJ : Frame.rotJ (0 : R2) = 0 := by ext i; fin_cases i <;> simp [Frame.rotJ]
    rw [hJ, smul_zero]
  have hJclm : ∀ v : R2, Jclm v = Frame.rotJ v := fun v ↦ by
    ext i; fin_cases i <;> simp [Jclm, Frame.rotJ, e]
  have h3 : HasFDerivAt (vSt g η xc ψ t) ((deriv ψ t) • Jclm) (xc t) := by
    have hradd : HasFDerivAt (fun z : R2 ↦ g.rad z)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 : R2 →L[ℝ] ℝ) (xc t) := by
      change HasFDerivAt (fun z : R2 ↦ g.r₀ + (z 1 : ℝ)) _ _
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt).const_add g.r₀
    have hrcne : g.rad (xc t) ≠ 0 := ne_of_gt hrcpos
    have hf : DifferentiableAt ℝ (fun y : R2 ↦ deriv ψ t * g.rc xc t * (g.rad y)⁻¹) (xc t) :=
      (hradd.differentiableAt.inv hrcne).const_mul _
    have hg : HasFDerivAt (fun y : R2 ↦ Jclm (y - xc t)) Jclm (xc t) := by
      have hfun : (fun y : R2 ↦ Jclm (y - xc t)) = fun y ↦ Jclm y - Jclm (xc t) :=
        funext fun y ↦ map_sub Jclm y (xc t)
      rw [hfun]
      exact Jclm.hasFDerivAt.sub_const _
    have hF : HasFDerivAt (fun y : R2 ↦ (deriv ψ t * g.rc xc t * (g.rad y)⁻¹) • Jclm (y - xc t))
        ((deriv ψ t * g.rc xc t * (g.rad (xc t))⁻¹) • Jclm
          + (fderiv ℝ (fun y : R2 ↦ deriv ψ t * g.rc xc t * (g.rad y)⁻¹) (xc t)).smulRight
              (Jclm (xc t - xc t))) (xc t) :=
      hf.hasFDerivAt.smul hg
    have hF' : HasFDerivAt (fun y : R2 ↦ (deriv ψ t * g.rc xc t * (g.rad y)⁻¹) • Jclm (y - xc t))
        ((deriv ψ t) • Jclm) (xc t) := by
      refine hF.congr_fderiv ?_
      have hc : deriv ψ t * g.rc xc t * (g.rad (xc t))⁻¹ = deriv ψ t := by
        change deriv ψ t * g.rad (xc t) * (g.rad (xc t))⁻¹ = deriv ψ t
        rw [mul_assoc, mul_inv_cancel₀ hrcne, mul_one]
      rw [hc, sub_self, map_zero]
      ext v i
      simp
    have hev : vSt g η xc ψ t =ᶠ[𝓝 (xc t)]
        fun y ↦ (deriv ψ t * g.rc xc t * (g.rad y)⁻¹) • Jclm (y - xc t) := by
      have hopen : IsOpen (Metric.ball (xc t) (g.R₀ / 2)) := Metric.isOpen_ball
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨_, hopen.mem_nhds (Metric.mem_ball_self (by linarith)), fun y hy ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hy1 := h1 (y - xc t) hy.le
      rw [add_sub_cancel] at hy1
      rw [hy1]
      change _ = (deriv ψ t * g.rc xc t * (g.rad y)⁻¹) • Jclm (y - xc t)
      rw [hJclm, hradeq y, div_eq_mul_inv, mul_assoc]
    exact hF'.congr_of_eventuallyEq hev
  have h4 : ∀ x : R2, ‖x‖ ≤ g.R₀ / 2 →
      HasSum (fun j : ℕ ↦ (deriv ψ t * (-(x 1) / g.rc xc t) ^ j) • Frame.rotJ x)
        (vSt g η xc ψ t (xc t + x)) ∧
      ∀ j : ℕ, ‖(deriv ψ t * (-(x 1) / g.rc xc t) ^ j) • Frame.rotJ x‖
        ≤ |deriv ψ t| * ‖x‖ * (‖x‖ / g.rc xc t) ^ j := by
    intro x hx
    have hx1 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; simpa using this
    have hq : |(-(x 1) / g.rc xc t)| ≤ ‖x‖ / g.rc xc t := by
      rw [abs_div, abs_neg, abs_of_pos hrcpos]
      exact div_le_div_of_nonneg_right hx1 hrcpos.le
    have hratio : ‖x‖ / g.rc xc t ≤ 1 / 4 := by
      rw [div_le_iff₀ hrcpos]
      linarith
    have hq1 : |(-(x 1) / g.rc xc t)| < 1 := by linarith
    have hgeom := hasSum_geometric_of_abs_lt_one hq1
    have hs := (hgeom.mul_left (deriv ψ t)).smul_const (Frame.rotJ x)
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [h1 x hx]
      have hv : 1 - -(x 1) / g.rc xc t = (g.rc xc t + x 1) / g.rc xc t := by cas
      convert hs using 2
      rw [hv, inv_div]
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
      have hJn : ‖Frame.rotJ x‖ = ‖x‖ := by
        simp [EuclideanSpace.norm_eq, Frame.rotJ, Fin.sum_univ_two, add_comm]
      rw [hJn]
      have := pow_le_pow_left₀ (abs_nonneg _) hq j
      calc |deriv ψ t| * |(-(x 1) / g.rc xc t)| ^ j * ‖x‖
          ≤ |deriv ψ t| * (‖x‖ / g.rc xc t) ^ j * ‖x‖ := by gcongr
        _ = |deriv ψ t| * ‖x‖ * (‖x‖ / g.rc xc t) ^ j := by ring
  exact ⟨h1, h2, h3, h4⟩

/-- The steering profile is smooth, compactly supported and zero outside the open disc of radius
`R₀`. -/
theorem steerH_contDiff_compact (η : ℝ → ℝ) (hη : SteerCutoff η) (R₀ : ℝ) (hR : 0 < R₀) :
    ContDiff ℝ ∞ (ReducedSystem.steerH η R₀) ∧ HasCompactSupport (ReducedSystem.steerH η R₀) ∧
      ∀ x : R2, R₀ ≤ ‖x‖ → ReducedSystem.steerH η R₀ x = 0 := by
  have hzero : ∀ x : R2, R₀ ≤ ‖x‖ → ReducedSystem.steerH η R₀ x = 0 := by
    intro x hx
    have h1 : 1 ≤ |‖x‖ / R₀| := by
      rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hR.le), le_div_iff₀ hR, one_mul]; exact hx
    unfold ReducedSystem.steerH
    rw [hη.zero_off _ h1, zero_mul, zero_div]
  refine ⟨?_, ?_, hzero⟩
  · refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : ‖x‖ < R₀ / 2
    · have hev : ReducedSystem.steerH η R₀ =ᶠ[𝓝 x] fun z ↦ ‖z‖ ^ 2 / 2 := by
        have hopen : IsOpen {z : R2 | ‖z‖ < R₀ / 2} := isOpen_lt continuous_norm continuous_const
        filter_upwards [hopen.mem_nhds hx] with z hz
        have hz' : |‖z‖ / R₀| ≤ 1 / 2 := by
          rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hR.le), div_le_iff₀ hR]
          linarith
        unfold ReducedSystem.steerH
        rw [hη.one_on _ hz', one_mul]
      exact (((contDiff_norm_sq ℝ (n := ∞)).div_const 2).contDiffAt).congr_of_eventuallyEq hev
    · have hx0 : x ≠ 0 := by
        intro h; apply hx; rw [h, norm_zero]; positivity
      have h1 : ContDiffAt ℝ ∞ (fun z : R2 ↦ η (‖z‖ / R₀)) x :=
        hη.smooth.contDiffAt.comp x ((contDiffAt_norm ℝ hx0).div_const R₀)
      exact (h1.mul (contDiff_norm_sq ℝ).contDiffAt).div_const 2
  · exact HasCompactSupport.intro (isCompact_closedBall (0 : R2) R₀)
      (fun x hx ↦
        hzero x (by rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le))

/-- A smooth compactly supported function vanishing outside the disc of radius `R₀` has partial
derivatives and perpendicular gradient with the same three properties, zero outside the closed disc.
-/
theorem pd_perpGrad_contDiff_compact (Hf : R2 → ℝ) (hH : ContDiff ℝ ∞ Hf)
    (hHc : HasCompactSupport Hf) (R₀ : ℝ)
    (hz : ∀ x : R2, R₀ ≤ ‖x‖ → Hf x = 0) :
    (∀ j : Fin 2, ContDiff ℝ ∞ (pd j Hf) ∧ HasCompactSupport (pd j Hf) ∧
      ∀ x : R2, R₀ < ‖x‖ → pd j Hf x = 0) ∧
    ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ perpGrad Hf x i) ∧
    HasCompactSupport (fun x ↦ perpGrad Hf x i) ∧
      ∀ x : R2, R₀ < ‖x‖ → perpGrad Hf x i = 0 := by
  have hpd : ∀ j : Fin 2, ContDiff ℝ ∞ (pd j Hf) := fun j ↦
    (hH.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
  have hts : tsupport Hf ⊆ Metric.closedBall (0 : R2) R₀ := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    exact hx (hz x (not_le.mp h).le)
  have hpdz : ∀ j : Fin 2, ∀ x : R2, R₀ < ‖x‖ → pd j Hf x = 0 := by
    intro j x hx
    have hx' : x ∉ tsupport (pd j Hf) := fun h ↦ by
      have h2 := hts (PDE.tsupport_partialDeriv_subset j h)
      rw [Metric.mem_closedBall, dist_zero_right] at h2
      exact absurd h2 (not_le.mpr hx)
    exact image_eq_zero_of_notMem_tsupport hx'
  have hpdc : ∀ j : Fin 2, HasCompactSupport (pd j Hf) := fun j ↦ hHc.fderiv_apply (𝕜 := ℝ) (e j)
  have h0 : (fun x ↦ perpGrad Hf x 0) = fun x ↦ -pd 1 Hf x := by
    funext x; simp [perpGrad, e]
  have h1 : (fun x ↦ perpGrad Hf x 1) = fun x ↦ pd 0 Hf x := by
    funext x; simp [perpGrad, e]
  refine ⟨fun j ↦ ⟨hpd j, hpdc j, hpdz j⟩, fun i ↦ ?_⟩
  fin_cases i
  · refine ⟨?_, ?_, fun x hx ↦ ?_⟩
    · change ContDiff ℝ ∞ (fun x ↦ perpGrad Hf x 0); rw [h0]; exact (hpd 1).neg
    · change HasCompactSupport (fun x ↦ perpGrad Hf x 0); rw [h0]; exact (hpdc 1).neg
    · change perpGrad Hf x 0 = 0
      rw [show perpGrad Hf x 0 = -pd 1 Hf x from congrFun h0 x, hpdz 1 x hx, neg_zero]
  · refine ⟨?_, ?_, fun x hx ↦ ?_⟩
    · change ContDiff ℝ ∞ (fun x ↦ perpGrad Hf x 1); rw [h1]; exact hpd 0
    · change HasCompactSupport (fun x ↦ perpGrad Hf x 1); rw [h1]; exact hpdc 0
    · change perpGrad Hf x 1 = 0
      rw [show perpGrad Hf x 1 = pd 0 Hf x from congrFun h1 x, hpdz 0 x hx]

/-- Iterated partial derivatives commute with translation, so a translate `F (· - c)` has the same
`C^k` norm as `F`. -/
theorem cnorm_comp_sub_const (k : ℕ) (F : R2 → ℝ) (c : R2) :
    (∀ w : List (Fin 2), iteratedPartialDeriv w (fun y ↦ F (y - c)) = fun y ↦
      iteratedPartialDeriv w F (y - c)) ∧
    Analysis.cnorm k (fun y ↦ F (y - c)) = Analysis.cnorm k F := by
  have key : ∀ w : List (Fin 2), iteratedPartialDeriv w (fun y ↦ F (y - c)) =
      fun y ↦ iteratedPartialDeriv w F (y - c) := by
    intro w
    induction w with
    | nil => rfl
    | cons i w ih =>
      funext x
      change ∂[i] (iteratedPartialDeriv w (fun y ↦ F (y - c))) x =
        ∂[i] (iteratedPartialDeriv w F) (x - c)
      rw [ih]
      unfold PDE.partialDeriv
      rw [fderiv_comp_sub]
  refine ⟨key, ?_⟩
  unfold Analysis.cnorm
  refine iSup_congr fun w ↦ iSup_congr fun _ ↦ ?_
  rw [key w]
  have hs : Function.Surjective (fun y : R2 ↦ y - c) := fun z ↦ ⟨z + c, add_sub_cancel_right z c⟩
  exact hs.iSup_comp (fun y ↦ (‖iteratedPartialDeriv w F y‖₊ : ENNReal))

/-- A smooth compactly supported function `Φ` equal to `1 / r = (r₀ + y 1)⁻¹` on the disc of radius
`3 r₀ / 4`. -/
theorem exists_smooth_inv_rad (g : RingGeom) :
    ∃ Φ : R2 → ℝ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
      ∀ y : R2, ‖y‖ ≤ 3 / 4 * g.r₀ → Φ y = (g.r₀ + y 1)⁻¹ := by
  have hr := g.r₀_pos
  let χ : ContDiffBump (0 : R2) := ⟨3 / 4 * g.r₀, 7 / 8 * g.r₀, by positivity, by linarith⟩
  refine ⟨fun y ↦ χ y * (g.r₀ + y 1)⁻¹, ?_, χ.hasCompactSupport.mul_right, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : ‖y‖ < g.r₀
    · have h1 : ‖y 1‖ ≤ ‖y‖ := PiLp.norm_apply_le y 1
      rw [Real.norm_eq_abs] at h1
      have h2 : -g.r₀ < y 1 := by grind
      have hpos : g.r₀ + y 1 ≠ 0 := by linarith
      exact χ.contDiff.contDiffAt.mul
        ((contDiff_const.add (Analysis.contDiff_coord 1)).contDiffAt.inv hpos)
    · have hy' : 7 / 8 * g.r₀ < ‖y‖ := by rw [not_lt] at hy; linarith
      have hopen : IsOpen {z : R2 | 7 / 8 * g.r₀ < ‖z‖} :=
        isOpen_lt continuous_const continuous_norm
      have hev : (fun z : R2 ↦ χ z * (g.r₀ + z 1)⁻¹) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [hopen.mem_nhds hy'] with z hz
        have hz' : χ.rOut ≤ dist z 0 := by rw [dist_zero_right]; exact le_of_lt hz
        rw [χ.zero_of_le_dist hz', zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro y hy
    change χ y * (g.r₀ + y 1)⁻¹ = (g.r₀ + y 1)⁻¹
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hy), one_mul]

/-- Derivatives and partial derivatives of a translate `F (· - c)` and of its multiples are those of
`F` read at `x - c`. -/
private theorem pd_comp_sub_const_apply (F : R2 → ℝ) (hF : ContDiff ℝ ∞ F) (c : R2) (a : ℝ)
    (j : Fin 2) (x : R2) :
    HasFDerivAt (fun y ↦ F (y - c)) (fderiv ℝ F (x - c)) x ∧
    pd j (fun y ↦ F (y - c)) x = pd j F (x - c) ∧ pd j (fun y ↦ a * F (y - c)) x =
      a * pd j F (x - c) := by
  have hd : HasFDerivAt (fun y ↦ F (y - c)) (fderiv ℝ F (x - c)) x := by
    have h := ((hF.differentiable (by simp)) (x - c)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const c)
    rwa [ContinuousLinearMap.comp_id] at h
  refine ⟨hd, ?_, ?_⟩
  · unfold pd; rw [hd.fderiv]
  · unfold pd; rw [(hd.const_mul a).fderiv]; rfl

/-- With `Φ` equal to `1 / r` near the core, the steering velocity is `ψ' r_c Φ(y) ∇^⊥ h(y - xc)`,
which writes it through compactly supported smooth factors. -/
theorem vSt_eq_smul_perpGrad (g : RingGeom) (η : ℝ → ℝ)
    (Hs : ContDiff ℝ ∞ (ReducedSystem.steerH η g.R₀))
    (Hz : ∀ (j : Fin 2) (x : R2), g.R₀ < ‖x‖ → pd j (ReducedSystem.steerH η g.R₀) x = 0)
    (Φ : R2 → ℝ) (hΦ : ∀ y : R2, ‖y‖ ≤ 3 / 4 * g.r₀ → Φ y = (g.r₀ + y 1)⁻¹)
    (xc : ℝ → R2) (ψ : ℝ → ℝ) (t : ℝ) (hxc : ‖xc t‖ ≤ g.r₀ / 2) (y : R2) :
    vSt g η xc ψ t y = (deriv ψ t * g.rc xc t * Φ y) • perpGrad (ReducedSystem.steerH η g.R₀)
      (y - xc t) := by
  have hP : PsiSt g η xc ψ t = fun z ↦
      (-(deriv ψ t) * g.rc xc t) * ReducedSystem.steerH η g.R₀ (z - xc t) := by
    rfl
  have hpd : ∀ j : Fin 2, pd j (PsiSt g η xc ψ t) y =
      (-(deriv ψ t) * g.rc xc t) * pd j (ReducedSystem.steerH η g.R₀) (y - xc t) := by
    intro j; rw [hP]; exact (pd_comp_sub_const_apply _ Hs _ _ j y).2.2
  have hgrad : perpGrad (PsiSt g η xc ψ t) y =
      (-(deriv ψ t) * g.rc xc t) • perpGrad (ReducedSystem.steerH η g.R₀) (y - xc t) := by
    unfold perpGrad
    rw [hpd 0, hpd 1, smul_add, smul_smul, smul_smul, neg_mul_eq_mul_neg]
  have hv : vSt g η xc ψ t y = -((g.r₀ + y 1)⁻¹) • perpGrad (PsiSt g η xc ψ t) y := rfl
  rw [hv, hgrad, smul_smul]
  by_cases hyc : ‖y - xc t‖ ≤ g.R₀
  · have hy : ‖y‖ ≤ 3 / 4 * g.r₀ := by
      have h1 : ‖y‖ ≤ ‖xc t‖ + ‖y - xc t‖ := by
        calc ‖y‖ = ‖xc t + (y - xc t)‖ := by congr 1; abel
          _ ≤ ‖xc t‖ + ‖y - xc t‖ := norm_add_le _ _
      linarith [g.R₀_le]
    rw [hΦ y hy]; congr 1; ring
  · have h0 : perpGrad (ReducedSystem.steerH η g.R₀) (y - xc t) = 0 := by
      unfold perpGrad
      rw [Hz 0 _ (lt_of_not_ge hyc), Hz 1 _ (lt_of_not_ge hyc), neg_zero,
          zero_smul, zero_smul, add_zero]
    rw [h0, smul_zero, smul_zero]


end ReducedSystem
end EulerBlowup.Ring
