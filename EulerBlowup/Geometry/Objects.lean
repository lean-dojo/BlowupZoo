/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Ring
public import EulerBlowup.Geometry.Merid
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
# Ring geometry and axisymmetric objects

We define the ring `RingGeom` (a circle of radius `r₀` at height `z₀` with a core disc of radius
`R₀` in the meridional half-plane), the meridional coordinates `merid` with slot 0 axial and slot 1
radial, the cylindrical frame `eR`, `ePhi`, `eZ`, and the lift `liftAxi` of a swirl and a stream
function to an axisymmetric field on `R3`.

We also prove the two identities of the stream-function velocity `vOfPsi` that the ring tower uses,
`div_vOfPsi` and `curl_vOfPsi`, and define the effective buoyancy `kappaEff`, the node conditions
`RingGeom.NodeOK` and the stretching rate `RingGeom.mu` of a moving node. Book chapter 14, "The ring
and its coordinates", describes these objects.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup

/-- A ring around the symmetry axis: radius `r₀`, height `z₀` and a core disc of radius `R₀` in the
meridional half-plane, with `0 < R₀`, `1 ≤ R₀ ≤ r₀ / 4`, so that the core stays at distance at least
`3 r₀ / 4` from the axis. -/
structure RingGeom where
  /-- Distance of the ring's centre circle from the symmetry axis. -/
  r₀ : ℝ
  /-- Height of the ring along the axis. -/
  z₀ : ℝ
  /-- Radius of the core disc in meridional coordinates. -/
  R₀ : ℝ
  /-- The ring radius is positive. -/
  r₀_pos : 0 < r₀
  /-- The core radius is positive. -/
  R₀_pos : 0 < R₀
  /-- The core is at most a quarter of the ring radius, which keeps it away from the axis. -/
  R₀_le : R₀ ≤ r₀ / 4
  /-- The core has radius at least 1, the scale of the planar construction. -/
  one_le_R₀ : 1 ≤ R₀

namespace RingGeom

/-- The two size conditions on the core force the ring radius to be at least 4. -/
theorem four_le_r₀ (g : RingGeom) : 4 ≤ g.r₀ := by
  have h₁ := g.one_le_R₀; have h₂ := g.R₀_le; linarith

/-- The disc of radius `2 R₀` around the core centre lies in the half-plane where the distance to
the axis exceeds `r₀ / 4`. -/
theorem closedBall_two_R₀_subset (g : RingGeom) :
    Metric.closedBall (0 : R2) (2 * g.R₀) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  change -(3 * g.r₀ / 4) < x 1
  have h₁ : ‖x 1‖ ≤ ‖x‖ := PiLp.norm_apply_le x 1
  rw [Real.norm_eq_abs] at h₁
  have h₂ := g.R₀_le
  have h₃ := g.r₀_pos
  have h₄ := neg_abs_le (x 1)
  linarith

/-- The disc of radius 2 around the core centre lies in the half-plane where the distance to the
axis exceeds `r₀ / 4`. -/
theorem closedBall_two_subset (g : RingGeom) :
    Metric.closedBall (0 : R2) 2 ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
  intro x hx
  refine g.closedBall_two_R₀_subset ?_
  rw [Metric.mem_closedBall] at hx ⊢
  have h₁ := g.one_le_R₀
  linarith

/-- Distance to the symmetry axis of the point with meridional coordinates `x`, namely `r₀ + x 1`.
-/
abbrev rad (g : RingGeom) (x : R2) : ℝ := Ring3D.rr g.r₀ x

/-- The core of the ring: the closed disc of radius `R₀` in meridional coordinates. -/
@[expose] def torus (g : RingGeom) : Set R2 := Metric.closedBall 0 g.R₀

/-- The meridional half-plane of points at positive distance from the axis, `-r₀ < x 1`. -/
abbrev halfPlane (g : RingGeom) : Set R2 := Ring3D.halfPlane g.r₀

end RingGeom

/-- Meridional coordinates of a point `y` of `R3`: its height minus `z₀` in slot 0 and its distance
to the axis minus `r₀` in slot 1. -/
@[expose] def merid (g : RingGeom) (y : R3) : R2 := !₂[y 2 - g.z₀, cylR y - g.r₀]

/-- The radial unit vector of cylindrical coordinates at `y`. -/
@[expose] def eR (y : R3) : R3 := (y 0 / cylR y) • e3 0 + (y 1 / cylR y) • e3 1

/-- The azimuthal unit vector of cylindrical coordinates at `y`. -/
@[expose] def ePhi (y : R3) : R3 := (-(y 1) / cylR y) • e3 0 + (y 0 / cylR y) • e3 1

/-- The axial unit vector. -/
@[expose] def eZ : R3 := e3 2


/-- Lift of a meridional field `a` and an azimuthal component `aφ` to an axisymmetric vector field
on `R3`: `a 1` along `eR`, `aφ` along `ePhi` and `a 0` along `eZ`, all read at the meridional point
of `y`. -/
@[expose] def lift3 (g : RingGeom) (a : R2 → R2) (aφ : R2 → ℝ) (y : R3) : R3 :=
  (a (merid g y)) 1 • eR y + aφ (merid g y) • ePhi y + (a (merid g y)) 0 • eZ

/-- The ring operator `L Ψ = ∂_r² Ψ - r⁻¹ ∂_r Ψ + ∂_z² Ψ` acting on stream functions in meridional
coordinates. -/
abbrev opL (g : RingGeom) (Ψ : R2 → ℝ) (x : R2) : ℝ := Ring3D.Lop g.r₀ Ψ x

/-- The meridional velocity of a stream function on the ring, `-r⁻¹ ∇^⊥ Ψ`. -/
abbrev vOfPsi (g : RingGeom) (Ψ : R2 → ℝ) (x : R2) : R2 := Ring3D.streamVel g.r₀ Ψ x

/-- Azimuthal vorticity of a meridional velocity field, its planar curl. -/
@[expose] def vorPhi (v : R2 → R2) (x : R2) : ℝ := curl2 v x

/-- The swirl torque `r⁻³ ∂_z (Γ²)` that drives the azimuthal vorticity in axisymmetric flow. -/
@[expose]
def torque (g : RingGeom) (Γ : R2 → ℝ) (x : R2) : ℝ := (g.rad x)⁻¹ ^ 3 * pd 0 (fun y ↦ Γ y ^ 2) x

/-- The axisymmetric velocity on `R3` with swirl `Γ` and stream function `Ψ`: meridional part
`vOfPsi Ψ` and azimuthal part `Γ / r`. -/
@[expose] def liftAxi (g : RingGeom) (Γ Ψ : R2 → ℝ) : R3 → R3 :=
  lift3 g (vOfPsi g Ψ) (fun x ↦ Γ x / g.rad x)

/-- The two components of `vOfPsi Ψ`: `r⁻¹ ∂_r Ψ` in slot 0 and `-r⁻¹ ∂_z Ψ` in slot 1. A step of
`div_vOfPsi` and `curl_vOfPsi`. -/
private theorem div_vOfPsi_comp_aux (g : RingGeom) (Ψ : R2 → ℝ) (y : R2) :
    (vOfPsi g Ψ y) 0 = (g.rad y)⁻¹ * pd 1 Ψ y ∧ (vOfPsi g Ψ y) 1 = -(g.rad y)⁻¹ * pd 0 Ψ y := by
  simp [Ring3D.streamVel, perpGrad, e, RingGeom.rad]

/-- The distance to the axis has derivative the projection onto slot 1, used in `div_vOfPsi`. -/
private theorem div_vOfPsi_rad_aux (g : RingGeom) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ g.rad y) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have : (fun y : R2 ↦ g.rad y) = fun y ↦ g.r₀ + (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y := by
    rfl
  rw [this]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).const_add g.r₀

/-- Derivative of `1 / r` where `r ≠ 0`, used in `div_vOfPsi` and `curl_vOfPsi`. -/
private theorem div_vOfPsi_rinv_aux (g : RingGeom) (x : R2) (hr : g.rad x ≠ 0) :
    HasFDerivAt (fun y : R2 ↦ (g.rad y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(g.rad x ^ 2)⁻¹)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x :=
  (hasFDerivAt_inv hr).comp x (div_vOfPsi_rad_aux g x)

/-- For a `C^2` function at `x`, the iterated partial derivative `∂_i ∂_j Ψ` exists and equals the
second Fréchet derivative applied to `e i` and `e j`. -/
private theorem div_vOfPsi_pd2_aux (Ψ : R2 → ℝ) (x : R2) (hΨ : ContDiffAt ℝ 2 Ψ x) (i j : Fin 2) :
    DifferentiableAt ℝ (pd j Ψ) x ∧ pd i (pd j Ψ) x = fderiv ℝ (fderiv ℝ Ψ) x (e i) (e j) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hpd : (pd j Ψ) = fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (e j)) (fderiv ℝ Ψ y) := by rfl
  refine ⟨by rw [hpd]; exact (ContinuousLinearMap.apply ℝ ℝ (e j)).differentiableAt.comp x hdf, ?_⟩
  change fderiv ℝ (fun y ↦ fderiv ℝ Ψ y (e j)) x (e i) = _
  rw [fderiv_clm_apply hdf (differentiableAt_const _)]
  simp

/-- The planar divergence of `vOfPsi Ψ` is `-(v_r) / r`, so `r * vOfPsi Ψ` is divergence free. This
is incompressibility of the lifted flow in meridional coordinates. -/
theorem div_vOfPsi (g : RingGeom) (Ψ : R2 → ℝ) (x : R2) (hΨ : ContDiffAt ℝ 2 Ψ x)
    (hr : g.rad x ≠ 0) :
    div2 (vOfPsi g Ψ) x = -((vOfPsi g Ψ x) 1) / g.rad x := by
  obtain ⟨hd1, h01⟩ := div_vOfPsi_pd2_aux Ψ x hΨ 0 1
  obtain ⟨hd0, h10⟩ := div_vOfPsi_pd2_aux Ψ x hΨ 1 0
  have hsymm : fderiv ℝ (fderiv ℝ Ψ) x (e 0) (e 1) = fderiv ℝ (fderiv ℝ Ψ) x (e 1) (e 0) :=
    hΨ.isSymmSndFDerivAt (by simp) (e 0) (e 1)
  have hri := div_vOfPsi_rinv_aux g x hr
  have hv0 : (fun y ↦ vOfPsi g Ψ y 0) = fun y ↦ (g.rad y)⁻¹ * pd 1 Ψ y :=
    funext fun y ↦ (div_vOfPsi_comp_aux g Ψ y).1
  have hv1 : (fun y ↦ vOfPsi g Ψ y 1) = fun y ↦ -(g.rad y)⁻¹ * pd 0 Ψ y :=
    funext fun y ↦ (div_vOfPsi_comp_aux g Ψ y).2
  have hA : pd 0 (fun y ↦ (g.rad y)⁻¹ * pd 1 Ψ y) x = (g.rad x)⁻¹ * pd 0 (pd 1 Ψ) x := by
    change fderiv ℝ (fun y ↦ (g.rad y)⁻¹ * pd 1 Ψ y) x (e 0) =
        (g.rad x)⁻¹ * fderiv ℝ (pd 1 Ψ) x (e 0)
    rw [fderiv_fun_mul hri.differentiableAt hd1, hri.fderiv]
    simp [e]
  have hB : pd 1 (fun y ↦ -(g.rad y)⁻¹ * pd 0 Ψ y) x =
      (g.rad x ^ 2)⁻¹ * pd 0 Ψ x - (g.rad x)⁻¹ * pd 1 (pd 0 Ψ) x := by
    have hneg : (fun y ↦ -(g.rad y)⁻¹ * pd 0 Ψ y) = fun y ↦ -((g.rad y)⁻¹ * pd 0 Ψ y) := by
      norm_num
    rw [hneg]
    change fderiv ℝ (fun y ↦ -((g.rad y)⁻¹ * pd 0 Ψ y)) x (e 1) =
      (g.rad x ^ 2)⁻¹ * pd 0 Ψ x - (g.rad x)⁻¹ * fderiv ℝ (pd 0 Ψ) x (e 1)
    rw [fderiv_fun_neg, fderiv_fun_mul hri.differentiableAt hd0, hri.fderiv]
    simp [e]
    ring
  rw [div2, hv0, hv1, hA, hB, h01, h10, hsymm, (div_vOfPsi_comp_aux g Ψ x).2]
  field_simp
  ring

/-- The planar curl of `vOfPsi Ψ` is `-r⁻¹ L Ψ`, so the azimuthal vorticity of the stream-function
velocity is given by the ring operator `opL`. -/
theorem curl_vOfPsi (g : RingGeom) (Ψ : R2 → ℝ) (x : R2) (hΨ : ContDiffAt ℝ 2 Ψ x)
    (hr : g.rad x ≠ 0) :
    curl2 (vOfPsi g Ψ) x = -(g.rad x)⁻¹ * opL g Ψ x := by
  obtain ⟨hd0, -⟩ := div_vOfPsi_pd2_aux Ψ x hΨ 0 0
  obtain ⟨hd1, -⟩ := div_vOfPsi_pd2_aux Ψ x hΨ 1 1
  have hri := div_vOfPsi_rinv_aux g x hr
  have hv0 : (fun y ↦ vOfPsi g Ψ y 0) = fun y ↦ (g.rad y)⁻¹ * pd 1 Ψ y :=
    funext fun y ↦ (div_vOfPsi_comp_aux g Ψ y).1
  have hv1 : (fun y ↦ vOfPsi g Ψ y 1) = fun y ↦ -((g.rad y)⁻¹ * pd 0 Ψ y) :=
    funext fun y ↦ by rw [(div_vOfPsi_comp_aux g Ψ y).2]; ring
  have hA : pd 0 (fun y ↦ -((g.rad y)⁻¹ * pd 0 Ψ y)) x = -((g.rad x)⁻¹ * pd 0 (pd 0 Ψ) x) := by
    change fderiv ℝ (fun y ↦ -((g.rad y)⁻¹ * pd 0 Ψ y)) x (e 0) =
        -((g.rad x)⁻¹ * fderiv ℝ (pd 0 Ψ) x (e 0))
    rw [fderiv_fun_neg, fderiv_fun_mul hri.differentiableAt hd0, hri.fderiv]
    simp [e]
  have hB : pd 1 (fun y ↦ (g.rad y)⁻¹ * pd 1 Ψ y) x =
      -(g.rad x ^ 2)⁻¹ * pd 1 Ψ x + (g.rad x)⁻¹ * pd 1 (pd 1 Ψ) x := by
    change fderiv ℝ (fun y ↦ (g.rad y)⁻¹ * pd 1 Ψ y) x (e 1) =
      -(g.rad x ^ 2)⁻¹ * pd 1 Ψ x + (g.rad x)⁻¹ * fderiv ℝ (pd 1 Ψ) x (e 1)
    rw [fderiv_fun_mul hri.differentiableAt hd1, hri.fderiv]
    simp [e]
    ring
  rw [curl2, hv0, hv1, hA, hB]
  simp only [Ring3D.Lop, RingGeom.rad]
  field_simp
  ring

/-- Effective buoyancy of a background swirl `Γb` at `x`: `2 Γb / r³`, the coefficient by which
swirl plays temperature. -/
def kappaEff (g : RingGeom) (Γb : R2 → ℝ) (x : R2) : ℝ := 2 * Γb x / g.rad x ^ 3

/-- Effective buoyancy `2 Γ̄₀ / r₀³` of a constant swirl `Γ̄₀` at the ring radius. -/
@[expose] def kappa0 (g : RingGeom) (Γbar0 : ℝ) : ℝ := 2 * Γbar0 / g.r₀ ^ 3

/-- Distance to the axis of the point `xc + xt`, the radial weight of a field read at offset `xt`
from a node `xc`. -/
@[expose] def RingGeom.radN (g : RingGeom) (xc xt : R2) : ℝ := g.rad (xc + xt)

/-- A node is admissible when it lies within `R₀ / 2` of the core centre. -/
@[expose] def RingGeom.NodeOK (g : RingGeom) (xc : R2) : Prop := ‖xc‖ ≤ g.R₀ / 2

/-- Velocity of a moving node `xc`, its right derivative on `[0, ∞)`. -/
@[expose] def nodeVel (xc : ℝ → R2) (t : ℝ) : R2 := derivWithin xc (Ici 0) t

/-- Distance to the axis of the moving node `xc t`. -/
@[expose] def RingGeom.rc (g : RingGeom) (xc : ℝ → R2) (t : ℝ) : ℝ := g.rad (xc t)

/-- Stretching rate `μ = ṙ_c / r_c` of a moving node, the radial velocity of the node divided by its
distance to the axis. -/
@[expose] def RingGeom.mu (g : RingGeom) (xc : ℝ → R2) (t : ℝ) : ℝ := (nodeVel xc t) 1 / g.rc xc t

end EulerBlowup.Ring
