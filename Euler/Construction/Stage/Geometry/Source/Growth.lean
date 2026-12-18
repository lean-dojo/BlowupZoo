/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Geometry.Source.Assembly
public import Euler.Construction.Stage.Geometry.SourceGrowth

/-!
# Physical growth on the forward source interval

Claim 4 of Proposition 4.1 gives a positive scalar `g` with `g(t₀) = 1` that controls every tangent
solution of the linearized flow with constant `560 Θ¹⁰ / ε`. That claim applies to the geometric
stage built from the source guards. The stage interval is `[τ, T]`, its scaled horizon ends at `T`,
and its strain and normal are those of the forward tail of the transverse data. The same scalar
solution yields the growth profile and the weighted `PhysicalGrowth` bound on any subset of the
guard ball, in particular on the half ball.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

namespace Euler.PacketSourceGeometry.Guards

open Set InnerProductSpace Euler.TransversePacketProvider Euler.PacketMovingFrame
  Euler.PacketGeometrySourceGrowth Euler.PacketSourcePropagator Euler.TimeIntervalRestriction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T} {P : ParentFrame D τ}
  {H : HistoryData (D.initial τ hτ hτT.le)} (A : Guards hτ hτT P H)
  (Ω : Set ℝ^3) (h0 : 0 ∈ Ω) (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ A.radius)

/-- The geometric stage interval is `[t₀, t₀ + (T - τ)]`, the forward tail of the source
interval. -/
private theorem source_interval :
    (A.geometryData Ω h0 hΩ).S =
      Icc (A.geometryData Ω h0 hΩ).t₀
        ((A.geometryData Ω h0 hΩ).t₀+(D.tail τ hτ.le hτT).T) := by
  change Icc τ D.T=Icc τ (τ+(D.T-τ))
  congr 1
  ring

/-- The physical time at the scaled horizon is the end `T` of the source interval. -/
theorem source_horizon :
    (A.geometryData Ω h0 hΩ).time (A.geometryData Ω h0 hΩ).H =
      (A.geometryData Ω h0 hΩ).t₀+(D.tail τ hτ.le hτT).T := by
  change physicalTime τ P.a P.epsilon (P.a*(D.T-τ)/P.epsilon)=τ+(D.T-τ)
  rw [activation_horizon_exact τ D.T P.a P.epsilon (a_pos hτ hτT P H A).ne'
    (epsilon_pos hτ hτT P H A).ne']
  ring

/-- The strain of the geometric stage is the strain of the forward tail, shifted by `t₀`. -/
private theorem source_strain (x : {x : ℝ^3 // x ∈ Ω}) (t : Icc (0 : ℝ) (D.tail τ hτ.le hτT).T) :
    (A.geometryData Ω h0 hΩ).M x ((A.geometryData Ω h0 hΩ).t₀+t) =
      (D.tail τ hτ.le hτT).M.field t x.val := by
  change D.M.field (D.clamp (τ+(t:ℝ))) x.val =
    D.M.field (tailInclusion D.T τ hτ.le t) x.val
  have hc : D.clamp (τ+(t:ℝ))=tailInclusion D.T τ hτ.le t :=
    Data.clamp_coe D (tailInclusion D.T τ hτ.le t)
  rw [hc]

/-- The ray field of the geometric stage is the normal of the forward tail, shifted by `t₀`. -/
private theorem source_normal (x : {x : ℝ^3 // x ∈ Ω}) (t : Icc (0 : ℝ) (D.tail τ hτ.le hτT).T) :
    (A.geometryData Ω h0 hΩ).r x ((A.geometryData Ω h0 hΩ).t₀+t) =
      (D.tail τ hτ.le hτT).normal.field t x.val := by
  change D.normal.field (D.clamp (τ+(t:ℝ))) x.val =
    D.normal.field (tailInclusion D.T τ hτ.le t) x.val
  have hc : D.clamp (τ+(t:ℝ))=tailInclusion D.T τ hτ.le t :=
    Data.clamp_coe D (tailInclusion D.T τ hτ.le t)
  rw [hc]

/-- The geometric stage has a physical geometry conclusion whose growth profile is positive, equals
`1` at time zero and satisfies `PhysicalGrowth` with the stage growth constant. -/
theorem exists_geometry_and_growth :
    ∃ F F₁ Z Z₁ : ℝ → ℝ,
      ∃ J : PhysicalGeometryConclusion (A.geometryData Ω h0 hΩ) F F₁ Z Z₁,
        (∀ t, 0 < growthProfile (D.tail τ hτ.le hτT) (A.geometryData Ω h0 hΩ) J t) ∧
        growthProfile (D.tail τ hτ.le hτT) (A.geometryData Ω h0 hΩ) J
          ⟨0, le_rfl, (sub_pos.mpr hτT).le⟩ = 1 ∧
        PhysicalGrowth (D.tail τ hτ.le hτT) Ω
          (growthProfile (D.tail τ hτ.le hτT) (A.geometryData Ω h0 hΩ) J)
          (growthConstant (A.geometryData Ω h0 hΩ)) := by
  obtain ⟨F, F₁, Z, Z₁, J⟩ := (A.geometryData Ω h0 hΩ).exists_geometry
  refine ⟨F, F₁, Z, Z₁, J, ?_, ?_, ?_⟩
  · exact growthProfile_pos (D.tail τ hτ.le hτT) _ J (A.source_horizon Ω h0 hΩ)
  · exact growthProfile_initial (D.tail τ hτ.le hτT) _ J
  · exact physicalGrowth_of_geometry (D.tail τ hτ.le hτT) _ J
      (A.source_interval Ω h0 hΩ) (A.source_horizon Ω h0 hΩ)
      (A.source_strain Ω h0 hΩ) (A.source_normal Ω h0 hΩ)

omit [CompleteSpace U] in
include A in
/-- The growth constant `560 Θ¹⁰ / ε` is positive. -/
theorem growth_constant_pos : 0 < P.growthCost := by
  have hpos : 0 < P.horizon := zero_lt_one.trans_le A.horizon_lower
  exact div_pos (mul_pos (by norm_num) (pow_pos hpos 10)) (epsilon_pos hτ hτT P H A)

end Euler.PacketSourceGeometry.Guards
