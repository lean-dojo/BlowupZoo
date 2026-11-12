/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Geometry.FrameReframe
public import Euler.Packets.Parent.Data.Restriction
public import Euler.Construction.Scales.NestedHorizons
public import Euler.Construction.Scales.Source.Choice.Guards

/-!
# Restricting the parent frame to the next horizon

A parent frame restricts to the parent over a shorter interval `[0,S]`, with the same scalar
parameters; only the horizon changes, to `a(S - τ)/ε`. The scalar identities
`physical_target_identity` and `scaled_horizon_identity` convert between physical and scaled times.
On the scheduled scales, the physical target time equals `τ + stepLength n`, and the horizon of the
frame restricted to `τ + stepLength n + 2 timeWidth (n+1)` is the scheduled horizon. These are the
target time and retained horizon (5.8) of the paper. The last field identity is closed by
SymLean's `cas`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.9 and 15.3.
-/

public section

noncomputable section

namespace Euler.PacketSourceGeometry.ParentFrame

open Set InnerProductSpace ContinuousLinearMap Euler.ParentPacketFrames
  Euler.TransversePacketProvider Euler.TransverseFrameCoordinates Euler.PacketMovingFrame

variable {A : Parent} {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {m : ℝ^3} {hm : ‖m‖ = 1} {R : U ≃ₗᵢ[ℝ] referencePlane m}
  {support : Set ℝ^3} {hSupport : IsCompact support} {τ : ℝ}
  (P : ParentFrame (A.transverseData m hm R support hSupport) τ)
  (S : ℝ) (hS : 0 < S) (hST : S ≤ A.T) (hτ : 0 ≤ τ)

/-- The parent frame restricted to `[0,S]`, with the same matrix, ray, velocity and error. -/
@[expose] def restrictTime :
    ParentFrame ((A.restrictTime S hS hST).transverseData m hm R support hSupport) τ where
  B := P.B
  B₁ := P.B₁
  m := P.m
  v := P.v
  c := P.c
  G := P.G
  error := P.error
  G_lower := P.G_lower
  error_nonneg := P.error_nonneg
  B_derivative t ht := (P.B_derivative t ⟨ht.1,ht.2.trans hST⟩).mono (Icc_subset_Icc le_rfl hST)
  ray_equation t ht := (P.ray_equation t ⟨ht.1,ht.2.trans hST⟩).mono (Icc_subset_Icc le_rfl hST)
  velocity_equation t ht :=
      (P.velocity_equation t ⟨ht.1,ht.2.trans hST⟩).mono (Icc_subset_Icc le_rfl hST)
  ray_nonzero t ht := P.ray_nonzero t ⟨ht.1,ht.2.trans hST⟩
  velocity_nonzero t ht := P.velocity_nonzero t ⟨ht.1,ht.2.trans hST⟩
  tangent t ht := P.tangent t ⟨ht.1,ht.2.trans hST⟩
  B_bound t ht := P.B_bound t ⟨ht.1,ht.2.trans hST⟩
  B₁_bound t ht := P.B₁_bound t ⟨ht.1,ht.2.trans hST⟩
  remainder_bound t ht := by
    let ts : Icc (0 : ℝ) S := ⟨t,hτ.trans ht.1,ht.2⟩
    let ta : Icc (0 : ℝ) A.T := ⟨t,hτ.trans ht.1,ht.2.trans hST⟩
    have h := P.remainder_bound t ⟨ht.1,ht.2.trans hST⟩
    rw [Data.clamp_coe (A.transverseData m hm R support hSupport) ta] at h
    change ‖(A.restrictTime S hS hST).strain.field
      (((A.restrictTime S hS hST).transverseData m hm R support hSupport).clamp t) 0-
      P.B t-primaryShear P.c P.m P.v t •
        rankOne ℝ (Euler.PacketNormalizedPrimary.unit (P.v t))
          (Euler.PacketNormalizedPrimary.unit (P.m t))‖ ≤ P.error
    rw [Data.clamp_coe ((A.restrictTime S hS hST).transverseData m hm R support hSupport) ts,
      A.restrictTime_strain S hS hST ts 0]
    exact h

/-- Restricting the frame keeps `a`. -/
@[simp] theorem restrictTime_a : (P.restrictTime S hS hST hτ).a=P.a := by rfl
/-- Restricting the frame keeps `sigma`. -/
@[simp] theorem restrictTime_sigma : (P.restrictTime S hS hST hτ).sigma=P.sigma := by rfl
/-- Restricting the frame keeps `shear`. -/
@[simp] theorem restrictTime_shear : (P.restrictTime S hS hST hτ).shear=P.shear := by rfl
/-- Restricting the frame keeps `epsilon`. -/
@[simp] theorem restrictTime_epsilon : (P.restrictTime S hS hST hτ).epsilon=P.epsilon := by rfl
/-- Restricting the frame keeps `G`. -/
@[simp] theorem restrictTime_G : (P.restrictTime S hS hST hτ).G=P.G := by rfl
/-- Restricting the frame keeps `error`. -/
@[simp] theorem restrictTime_error : (P.restrictTime S hS hST hτ).error=P.error := by rfl
/-- The restricted horizon is `a (S - τ) / ε`. -/
@[simp] private theorem restrictTime_horizon :
    (P.restrictTime S hS hST hτ).horizon=P.a*(S-τ)/P.epsilon := rfl

end Euler.PacketSourceGeometry.ParentFrame

namespace Euler.ParentStageHorizon

open Real Euler.PacketMovingFrame Euler.PacketSourceScaleChoice
  Euler.PacketSourceScaleSequence Euler.PacketNestedHorizons

/-- `a/√(a/h) = √(a h)` for `a ≥ 0`. -/
private theorem scaled_rate {a h : ℝ} (ha : 0 ≤ a) : a/sqrt (a/h)=sqrt (a*h) := by
  rw [sqrt_div ha,div_div_eq_mul_div,sqrt_mul ha]
  calc
    a*sqrt h/sqrt a = (a/sqrt a)*sqrt h := by ring
    _ = sqrt a*sqrt h := by rw [div_sqrt]

/-- `√(a/h)/a = 1/√(a h)` for `a ≥ 0`. -/
private theorem physical_rate {a h : ℝ} (ha : 0 ≤ a) : sqrt (a/h)/a=1/sqrt (a*h) := by
  rw [one_div,← scaled_rate ha,inv_div]

/-- The physical time of scaled time `x/√β` is `τ + x/√(β a h)`. -/
private theorem physical_target_identity {a h β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (τ x : ℝ) :
    physicalTime τ a (sqrt (a/h)) (x/sqrt β)=τ+x/sqrt (β*a*h) := by
  have hd : sqrt β*sqrt (a*h)=sqrt (β*a*h) := by
    rw [← sqrt_mul hβ]
    congr 1
    ring
  unfold physicalTime
  rw [physical_rate ha]
  have he : (1/sqrt (a*h))*(x/sqrt β)=x/(sqrt β*sqrt (a*h)) := by ring
  rw [he,hd]

/-- The scaled length of `[τ, τ + x/√(β a h) + 2W]` is `x/√β + 2√(a h) W`. -/
private theorem scaled_horizon_identity {a h β : ℝ} (ha : 0 < a) (hh : 0 < h) (hβ : 0 < β)
    (τ x W : ℝ) :
    a*(τ+x/sqrt (β*a*h)+2*W-τ)/sqrt (a/h)=x/sqrt β+2*sqrt (a*h)*W := by
  have hd : sqrt (β*a*h)=sqrt β*sqrt (a*h) := by
    rw [← sqrt_mul hβ.le]
    congr 1
    ring
  calc
    _ = (a/sqrt (a/h))*(x/(sqrt β*sqrt (a*h))+2*W) := by rw [hd]; ring
    _ = sqrt (a*h)*(x/(sqrt β*sqrt (a*h))+2*W) := by rw [scaled_rate ha.le]
    _ = _ := by cas

end Euler.ParentStageHorizon

namespace Euler.PacketSourceGeometry.ParentFrame

open Set Euler.ParentPacketFrames Euler.TransversePacketProvider Euler.TransverseFrameCoordinates
  Euler.PacketMovingFrame Euler.ParentStageHorizon Euler.PacketSourceScaleChoice
  Euler.PacketSourceScaleSequence Euler.PacketNestedHorizons

variable {A : Parent} {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {m : ℝ^3} {hm : ‖m‖ = 1} {R : U ≃ₗᵢ[ℝ] referencePlane m}
  {support : Set ℝ^3} {hSupport : IsCompact support} {τ : ℝ}
  (P : ParentFrame (A.transverseData m hm R support hSupport) τ)

/-- On the scheduled scales the physical target time is `τ + stepLength n`. -/
theorem target_on_scales (J : ℕ) (X : ℝ) (a β : ℕ → ℝ) (n : ℕ)
    (ha : 0 ≤ a n) (hβ : 0 ≤ β n) (haMatch : P.a = a n)
    (hShear : P.shear = previousShear J X n) (hSigma : P.sigma = Real.sqrt (β n)) :
    physicalTime τ P.a P.epsilon (scaleSequence J X (n+1)/P.sigma)=
      τ+stepLength J X a β n := by
  simp only [ParentFrame.epsilon,haMatch,hShear,hSigma,stepLength]
  exact physical_target_identity ha hβ τ _

/-- Restricting to `S = τ + stepLength n + 2 timeWidth (n+1)` gives the scheduled horizon. -/
theorem restricted_horizon_on_scales (J : ℕ) (X : ℝ) (hX : 0 < X) (a β : ℕ → ℝ) (n : ℕ)
    (ha : 0 < a n) (hβ : 0 < β n) (haMatch : P.a = a n)
    (hShear : P.shear = previousShear J X n)
    (S : ℝ) (hS : 0 < S) (hST : S ≤ A.T) (hτ : 0 ≤ τ)
    (hSMatch : S = τ + stepLength J X a β n + 2 * timeWidth J X (n + 1)) :
    (P.restrictTime S hS hST hτ).horizon=
      Euler.PacketSourceScaleGuards.horizon J X (a n) (β n) n := by
  rw [P.restrictTime_horizon,ParentFrame.epsilon,haMatch,hShear,hSMatch]
  exact scaled_horizon_identity ha (previousShear_pos J hX n) hβ τ
    (scaleSequence J X (n+1)) (timeWidth J X (n+1))

end Euler.PacketSourceGeometry.ParentFrame
