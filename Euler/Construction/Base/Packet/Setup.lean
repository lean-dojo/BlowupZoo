/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Base.Euler.Data.State
public import Euler.Construction.Parent.State
public import Euler.Packets.Parent.Data.ForwardInput

/-!
# Setup for the first packet over the base solution

The first packet of §5.6 of the paper sits over the base solution `U_B`, with the following data.
`initialState` bundles the base evolution, its Sobolev data, label data and oddness into one
`SmoothState`, so that all four refer to the same solution. The packet support is
`support = tsupport innerCutoff`, a compact symmetric set inside the ball of radius `1/2`. The first
normal is `firstNormal = e₀` (the paper's `p`) and the transverse coordinate is
`firstCoordinate = e₁` (the paper's `q`). `packetBaseParent`, `packetBaseState` and
`packetBaseLowBounds` restrict the initial state to a time `T ≤ initialTime`. On this interval the
base strain and curvature are bounded by `initialCoefficientCost`, the initial strain is `linear β`
on the support, and the pressure numerator `m·M_B v` stays at least `1/2`.

## Main definitions

* `firstNormal`: the first packet normal `e₀`, the vector `p` of §5.1
* `FirstPlane`: the plane orthogonal to the first normal
* `firstFrame`: the identity frame of the first plane
* `firstCoordinate`: the first transverse direction `e₁`, the vector `q` of §5.1
* `packetBaseParent`: the base parent restricted to `[0,T]`, with `T ≤ initialTime`
* `packetBaseState`: the initial smooth state restricted to `[0,T]`
* `packetBaseLowBounds`: the initial low bounds restricted to `[0,T]`
* `firstPacketInputs`: the forward packet inputs for the first packet: label data, strain bound, the
  half ball as localization set, and the short-time condition

## Main results

* `Euler.PacketSupport.subset_halfBall`: the packet support lies in the open ball of radius `1/2`
* `Euler.PacketSupport.symmetric`: the packet support is symmetric under `x ↦ −x`
* `firstCoordinate_norm`: the first transverse direction is a unit vector
* `packetBase_short`: on `[0,T]` the short-time condition `initialCoefficientCost·T ≤ 1/2` holds
* `packetBase_strain_bound`: the restricted base strain is bounded by `initialCoefficientCost`
* `packetBase_curvature_bound`: the restricted base curvature is bounded by `initialCoefficientCost`
* `packetBase_initialStrain`: on the packet support the initial strain of the restricted base parent
  is `linear β`
* `firstPacket_pressure_numerator`: on the packet support the first pressure numerator `⟨n, M_B v⟩`
  stays at least `1/2` on `[0,T]`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.1 and 5.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.1 to 16.3.
-/

public section

noncomputable section

namespace Euler.BaseDatum

open Euler.ParentPacketFrames

/-- The initial smooth state: the restricted base evolution with its Sobolev data, label data and
oddness. -/
@[expose] def initialState (β : ℝ) (hβ : |β| ≤ 1) (ell : ℝ)
    (hell : 0 < ell) (hell1 : ell ≤ 1) :
    SmoothState (initialParent β hβ ell hell hell1) where
  evolution := initialEvolution β hβ ell hell hell1
  regularity := initialSobolevData β hβ ell hell hell1
  labels := initialLabelData β hβ ell hell hell1
  odd := oddData_initialParent β hβ ell hell hell1

end Euler.BaseDatum

namespace Euler.PacketSupport

open Set Euler.SpatialCutoffs

/-- The packet support `tsupport innerCutoff`. -/
@[expose] def support : Set ℝ^3 := tsupport innerCutoff

/-- The packet support is compact. -/
theorem compact : IsCompact support := innerCutoff_compactSupport

/-- The packet support lies in the open ball of radius `1/2`. -/
theorem subset_halfBall : support ⊆ Metric.ball 0 (1/2 : ℝ) := innerCutoff_support

/-- The packet support is symmetric under `x ↦ −x`. -/
theorem symmetric (x : ℝ^3) : -x ∈ support ↔ x ∈ support := by
  have hf : innerCutoff ∘ Homeomorph.neg ℝ^3=innerCutoff := by
    funext y
    exact innerCutoff_even y
  calc
    -x ∈ support ↔ x ∈ tsupport (innerCutoff ∘ Homeomorph.neg ℝ^3) := by
      rw [tsupport_comp_eq_preimage]
      rfl
    _ ↔ x ∈ support := by rw [hf]; rfl

/-- Points of the packet support have norm less than `1/2`. -/
private theorem norm_lt (x : ℝ^3) (hx : x ∈ support) : ‖x‖ < (1/2 : ℝ) := by
  simpa only [Metric.mem_ball,dist_zero_right] using subset_halfBall hx

end Euler.PacketSupport

namespace Euler.BaseDatum

open Set InnerProductSpace Euler.ParentPacketFrames Euler.TransverseFrameCoordinates
  Euler.BaseGuards Euler.PacketSupport

/-- The first packet normal `e₀`, the vector `p` of §5.1. -/
@[expose] def firstNormal : ℝ^3 := EuclideanSpace.single 0 1

/-- The first packet normal is a unit vector. -/
theorem firstNormal_unit : ‖firstNormal‖=1 := by simp [firstNormal]

/-- The plane orthogonal to the first normal. -/
abbrev FirstPlane := referencePlane firstNormal

/-- The identity frame of the first plane. -/
@[expose]
def firstFrame : FirstPlane ≃ₗᵢ[ℝ] referencePlane firstNormal := LinearIsometryEquiv.refl ℝ _

/-- The first transverse direction `e₁`, the vector `q` of §5.1. -/
@[expose] def firstCoordinate : FirstPlane := ⟨EuclideanSpace.single 1 1,by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [firstNormal,EuclideanSpace.inner_single_left]⟩

/-- The first frame sends the first transverse direction to the coordinate vector `e₁`. -/
theorem firstCoordinate_map : (firstFrame firstCoordinate : ℝ^3)=EuclideanSpace.single 1 1 := by rfl

/-- The first transverse direction is a unit vector. -/
theorem firstCoordinate_norm : ‖firstCoordinate‖=1 := by
  change ‖(EuclideanSpace.single 1 1 : ℝ^3)‖=1
  simp

variable (β : ℝ) (hβ : |β| ≤ 1) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
  (T : ℝ) (hT : 0 < T) (hTB : T ≤ initialTime)

/-- The base parent restricted to `[0,T]`, with `T ≤ initialTime`. -/
@[expose] def packetBaseParent : Parent :=
  (initialParent β hβ ell hell hell1).restrictTime T hT hTB

/-- The initial smooth state restricted to `[0,T]`. -/
@[expose] def packetBaseState : SmoothState (packetBaseParent β hβ ell hell hell1 T hT hTB) :=
  (initialState β hβ ell hell hell1).restrictTime T hT hTB

/-- The initial low bounds restricted to `[0,T]`. -/
@[expose] def packetBaseLowBounds : LowBounds (packetBaseParent β hβ ell hell hell1 T hT hTB) :=
  (initialLowBounds β hβ ell hell hell1).restrictTime T hT hTB

include hTB in
/-- On `[0,T]` the short-time condition `initialCoefficientCost·T ≤ 1/2` holds. -/
theorem packetBase_short : initialCoefficientCost*T ≤ 1/2 :=
  ((mul_le_mul_of_nonneg_left hTB initialCoefficientCost_nonneg).trans initialTime_small.1).trans
    (by norm_num)

include hTB in
/-- On `[0,T]` the pressure-sign condition `firstSignRate·T ≤ 1/2` holds. -/
private theorem packetBase_sign_short :
    Euler.PacketFirstPressureSign.firstSignRate initialCoefficientCost initialCoefficientCost*T ≤
      1/2 := by
  have hnonneg : 0 ≤
      Euler.PacketFirstPressureSign.firstSignRate initialCoefficientCost
          initialCoefficientCost := by
    unfold Euler.PacketFirstPressureSign.firstSignRate
    positivity [initialCoefficientCost_nonneg]
  exact ((mul_le_mul_of_nonneg_left hTB hnonneg).trans initialTime_small.2).trans (by norm_num)

/-- The restricted base strain is bounded by `initialCoefficientCost`. -/
theorem packetBase_strain_bound (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    ‖(packetBaseParent β hβ ell hell hell1 T hT hTB).strain.field t x‖ ≤
      initialCoefficientCost := by
  change ‖((initialParent β hβ ell hell hell1).restrictTime T hT hTB).strain.field t x‖ ≤ _
  erw [Parent.restrictTime_strain]
  exact initial_strain_bound β hβ ell hell hell1 _ x

/-- The restricted base curvature is bounded by `initialCoefficientCost`. -/
theorem packetBase_curvature_bound (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    ‖(packetBaseParent β hβ ell hell hell1 T hT hTB).curvature.field t x‖ ≤
      initialCoefficientCost := by
  change ‖((initialParent β hβ ell hell hell1).restrictTime T hT hTB).curvature.field t x‖ ≤ _
  erw [Parent.restrictTime_curvature]
  exact initial_curvature_bound β hβ ell hell hell1 _ x

/-- On the packet support the initial strain of the restricted base parent is `linear β`. -/
theorem packetBase_initialStrain (x : ℝ^3) (hx : x ∈ support) :
    (packetBaseParent β hβ ell hell hell1 T hT hTB).initialStrain.field x=linear β := by
  erw [packetBaseParent,Parent.restrictTime_initialStrain]
  apply initialStrain_plateau β hβ ell hell hell1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hell]
  have hb := mul_le_mul_of_nonneg_right hell1 (norm_nonneg x)
  have hx' := norm_lt x hx
  nlinarith only [hb,hx']

/-- The forward packet inputs for the first packet: label data, strain bound, the half ball as
localization set, and the short-time condition. -/
@[expose] def firstPacketInputs :
    ForwardInputs
      ((packetBaseParent β hβ ell hell hell1 T hT hTB).meanData
        (packetBaseLowBounds β hβ ell hell hell1 T hT hTB))
      ((packetBaseParent β hβ ell hell hell1 T hT hTB).transverseData
        firstNormal firstNormal_unit firstFrame support compact) :=
  (packetBaseState β hβ ell hell hell1 T hT hTB).labels.forwardInputs
    (packetBaseLowBounds β hβ ell hell hell1 T hT hTB)
    firstNormal firstNormal_unit firstFrame support compact
    initialCoefficientCost initialCoefficientCost_nonneg
    (fun t x _ ↦ packetBase_strain_bound β hβ ell hell hell1 T hT hTB t x)
    (Metric.ball 0 (1/2 : ℝ)) Metric.isOpen_ball.measurableSet Metric.isOpen_ball subset_halfBall
    (fun x hx ↦ le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hx))
    (packetBase_short T hTB) T⁻¹ (hTB.trans initialTime_le_one) le_rfl

/-- On the packet support the first pressure numerator `⟨n, M_B v⟩` stays at least `1/2` on
`[0,T]`. -/
theorem firstPacket_pressure_numerator (t : Icc (0 : ℝ) T)
    (x : ℝ^3) (hx : x ∈ support) :
    1/2 ≤ ⟪((packetBaseParent β hβ ell hell hell1 T hT hTB).transverseData
      firstNormal firstNormal_unit firstFrame support compact).normal.field t x,
      (packetBaseParent β hβ ell hell hell1 T hT hTB).strain.field t x
        (Euler.PacketForwardFactorization.uncutVelocity
          ((packetBaseParent β hβ ell hell hell1 T hT hTB).transverseData
            firstNormal firstNormal_unit firstFrame support compact) firstCoordinate t x)⟫_ℝ := by
  apply source_numerator_pos (packetBaseState β hβ ell hell hell1 T hT hTB).labels
    firstNormal firstNormal_unit firstFrame support compact firstCoordinate firstCoordinate_norm x
  · rw [packetBase_initialStrain β hβ ell hell hell1 T hT hTB x hx,firstCoordinate_map,linear_q]
    simp [firstNormal,EuclideanSpace.inner_single_left,PiLp.add_apply,PiLp.smul_apply]
  · exact packetBase_short T hTB
  · exact packetBase_sign_short T hTB

end Euler.BaseDatum
