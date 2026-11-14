/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Transverse.Packets.Primary.Fields.Pressure
public import Euler.Transverse.Packets.Primary.History
import Euler.Analysis.Linear.Fundamental.Path

/-!
# Angular factorization of the primary

The coefficients of the primary equation (3.9) do not depend on the angle `θ`. By uniqueness for
this linear homogeneous ODE, the primary keeps the angular profile of its datum on the whole
joined interval, `vector(t,x,θ) = f_δ(θ) · w(t,x)`. The factor `w` is `envelopedVelocity`,
obtained by dividing by the reference value `f_δ(π/2) > 0`. It does not depend on `δ`, and its
`δ = 1` instance is `canonicalVelocity`. On the history interval it equals the cutoff times the
history velocity `FR⊥ξ_t`, as in the localization `A₁ = αχ₁v f_δ` of §3.5.

## Main definitions

* `Euler.PacketPrimaryFactorization.physicalGenerator`: the generator of (3.9).
* `Euler.PacketPrimaryFactorization.envelopedVelocity`: the primary at angle `π/2`, divided by
  `f_δ(π/2)`.
* `Euler.PacketPrimaryFactorization.canonicalVelocity`: the enveloped velocity at `δ = 1`.

## Main results

* `Euler.PacketPrimaryFactorization.vector_factorization_canonical`: the primary is `f_δ(θ)`
  times the canonical velocity.
* `Euler.PacketPrimaryFactorization.envelopedVelocity_independent_profile`: the enveloped
  velocity does not depend on `δ`.
* `Euler.PacketPrimaryFactorization.canonicalVelocity_history`: on the history interval the
  canonical velocity is the cutoff times the history velocity.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketPrimaryFactorization

open Set InnerProductSpace ContinuousLinearMap Euler.TransversePacketProvider
  Euler.TransversePacketPrimary Euler.PacketTerminalDatum Euler.PeriodicProfile Euler.SpatialCutoffs
  Euler.LinearDuhamel
open scoped ContDiff BoundedContinuousFunction

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The generator of (3.9): `v ↦ -Mv + 2m(m · Mv)/|m|²`, as a continuous path of linear maps. -/
@[expose] def physicalGenerator (D : Data U) (x : ℝ^3) : C(Icc (0 : ℝ) D.T, ℝ^3 →L[ℝ] ℝ^3) where
  toFun t := -(D.M.field t x)+(2/‖D.normal.field t x‖^2) •
    ((rankOne ℝ (D.normal.field t x) (D.normal.field t x)).comp (D.M.field t x))
  continuous_toFun := by
    have hM : Continuous (fun t ↦ D.M.field t x) := by fun_prop
    have hm : Continuous (fun t ↦ D.normal.field t x) := by fun_prop
    exact hM.neg.add ((continuous_const.div (hm.norm.pow 2)
      (fun t ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (HistoryData.normal_ne_zero t x)))).smul
        ((((rankOne ℝ).continuous.comp hm).clm_apply hm).clm_comp hM))

/-- Pointwise formula for the generator of (3.9). -/
theorem physicalGenerator_apply (D : Data U) (x : ℝ^3) (t : Icc (0 : ℝ) D.T) (v : ℝ^3) :
    physicalGenerator D x t v = -D.M.field t x v+
      (2*⟪D.normal.field t x, D.M.field t x v⟫_ℝ/‖D.normal.field t x‖^2) • D.normal.field t x := by
  simp only [physicalGenerator, ContinuousMap.coe_mk, add_apply, neg_apply, smul_apply, comp_apply,
    rankOne_apply, smul_smul]
  congr 2
  ring

variable [CompleteSpace U] {D : Data U}
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))

/-- The primary solves the homogeneous equation (3.9) in time at each label and angle. -/
theorem vector_homogeneous_time {P : ℝ} [Fact (0 < P)] (Y : InitialData P D)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    HasDerivWithinAt (fun s ↦ vector τ hτ hτT B Y (s, (x, θ)))
      (physicalGenerator D x t (vector τ hτ hτT B Y (t, (x, θ)))) (Icc (0 : ℝ) D.T) t := by
  have h := vector_hasDerivWithinAt τ hτ hτT B Y t x θ
  have hb : vectorDerivative τ hτ hτT B Y (t, (x, θ))+
    D.M.field t x (vector τ hτ hτT B Y (t, (x, θ)))+
    (-(2*⟪D.normal.field t x, D.M.field t x (vector τ hτ hτT B Y (t, (x, θ)))⟫_ℝ)/
      ‖D.normal.field t x‖^2) • D.normal.field t x=0 := by
    simpa only [vectorDerivative, vector, normalResidual, Data.clamp_coe] using
      field_balance τ hτ hτT B Y t (x, (θ : AddCircle P))
  have he : vectorDerivative τ hτ hτT B Y (t, (x, θ)) =
      physicalGenerator D x t (vector τ hτ hτT B Y (t, (x, θ))) := by
    rw [physicalGenerator_apply]
    have hh : vectorDerivative τ hτ hτT B Y (t, (x, θ))+
        D.M.field t x (vector τ hτ hτT B Y (t, (x, θ))) =
        (2*⟪D.normal.field t x, D.M.field t x (vector τ hτ hτT B Y (t, (x, θ)))⟫_ℝ/
          ‖D.normal.field t x‖^2) • D.normal.field t x :=
      sub_eq_zero.mp (by simpa only [neg_div, neg_smul, sub_eq_add_neg] using hb)
    exact (eq_sub_of_add_eq hh).trans (by abel)
  rwa [he] at h

/-- Values of the primary at two angles are proportional through the profile `f_δ`. -/
private theorem angular_proportional (δ : ℝ) (hδ : 0 < δ) (ξ : U)
    (hs : tsupport innerCutoff ⊆ D.support) (t : Icc (0 : ℝ) D.T)
    (x : ℝ^3) (θ φ : ℝ) :
    profile δ φ • vector τ hτ hτT B (initialData D δ hδ ξ hs) (t, (x, θ)) =
      profile δ θ • vector τ hτ hτT B (initialData D δ hδ ξ hs) (t, (x, φ)) := by
  apply homogeneous_unique D.T D.T_pos.le (physicalGenerator D x)
    (fun s ↦ profile δ φ • vector τ hτ hτT B (initialData D δ hδ ξ hs) (s, (x, θ)))
    (fun s ↦ profile δ θ • vector τ hτ hτT B (initialData D δ hδ ξ hs) (s, (x, φ))) _ _ _ t
  · intro s
    rw [map_smul]
    convert! (vector_homogeneous_time τ hτ hτT B
      (initialData D δ hδ ξ hs) s x θ).const_smul (profile δ φ) using 1
  · intro s
    rw [map_smul]
    convert! (vector_homogeneous_time τ hτ hτT B
      (initialData D δ hδ ξ hs) s x φ).const_smul (profile δ θ) using 1
  · have hθ := vector_compact_wave_history τ hτ hτT B δ hδ ξ hs ⟨0, le_rfl, hτ.le⟩ x θ
    have hφ := vector_compact_wave_history τ hτ hτT B δ hδ ξ hs ⟨0, le_rfl, hτ.le⟩ x φ
    dsimp only at hθ hφ
    rw [hθ, hφ, smul_smul, smul_smul]
    congr 1
    ring

/-- The reference value `f_δ(π/2)` used to divide out the angular profile. -/
def referenceValue (δ : ℝ) : ℝ := profile δ (Real.pi/2)

/-- The reference value is positive. -/
private theorem referenceValue_pos (δ : ℝ) (hδ : 0 < δ) : 0 < referenceValue δ := by
  simp only [referenceValue, profile, Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero]
  exact Real.arctan_pos.mpr (div_pos zero_lt_one (by linarith))

/-- The primary at angle `π/2`, divided by `f_δ(π/2)`. On the history interval it agrees with the
history velocity times the cutoff, and it is defined for every time. -/
@[expose] def envelopedVelocity (δ : ℝ) (hδ : 0 < δ) (ξ : U)
    (hs : tsupport innerCutoff ⊆ D.support) (t : ℝ) (x : ℝ^3) : ℝ^3 :=
  (referenceValue δ)⁻¹ •
    vector τ hτ hτT B (initialData D δ hδ ξ hs) (t, (x, Real.pi/2))

/-- The primary factors as `f_δ(θ)` times the enveloped velocity. -/
theorem vector_factorization (δ : ℝ) (hδ : 0 < δ) (ξ : U)
    (hs : tsupport innerCutoff ⊆ D.support) (t : Icc (0 : ℝ) D.T)
    (x : ℝ^3) (θ : ℝ) :
    vector τ hτ hτT B (initialData D δ hδ ξ hs) (t, (x, θ)) =
      profile δ θ • envelopedVelocity τ hτ hτT B δ hδ ξ hs t x := by
  have h := congrArg (fun v : ℝ^3 ↦ (referenceValue δ)⁻¹ • v)
    (angular_proportional τ hτ hτT B δ hδ ξ hs t x θ (Real.pi/2))
  change (referenceValue δ)⁻¹ • (referenceValue δ • _) = _ at h
  rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (referenceValue_pos δ hδ)), one_smul] at h
  simpa only [envelopedVelocity, smul_smul, mul_comm] using h

/-- On the history interval the enveloped velocity is the cutoff times the history velocity. -/
private theorem envelopedVelocity_history (δ : ℝ) (hδ : 0 < δ) (ξ : U)
    (hs : tsupport innerCutoff ⊆ D.support) (t : Icc (0 : ℝ) τ) (x : ℝ^3) :
    envelopedVelocity τ hτ hτT B δ hδ ξ hs t x =
      innerCutoff x • B.coefficients.labelVelocity x ξ t := by
  rw [envelopedVelocity, vector_compact_wave_history, smul_smul]
  change ((referenceValue δ)⁻¹*(innerCutoff x*referenceValue δ)) • _ = _
  have he : (referenceValue δ)⁻¹*(innerCutoff x*referenceValue δ)=innerCutoff x := by
    field_simp [ne_of_gt (referenceValue_pos δ hδ)]
  rw [he]

/-- The enveloped velocity solves (3.9). -/
private theorem envelopedVelocity_homogeneous_time (δ : ℝ) (hδ : 0 < δ) (ξ : U)
    (hs : tsupport innerCutoff ⊆ D.support) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    HasDerivWithinAt (fun s ↦ envelopedVelocity τ hτ hτT B δ hδ ξ hs s x)
      (physicalGenerator D x t (envelopedVelocity τ hτ hτT B δ hδ ξ hs t x))
      (Icc (0 : ℝ) D.T) t := by
  simp only [envelopedVelocity, map_smul]
  convert! (vector_homogeneous_time τ hτ hτT B
    (initialData D δ hδ ξ hs) t x (Real.pi/2)).const_smul (referenceValue δ)⁻¹ using 1

/-- The enveloped velocity does not depend on the width `δ` of the angular profile. -/
private theorem envelopedVelocity_independent_profile (δ δ' : ℝ) (hδ : 0 < δ) (hδ' : 0 < δ')
    (ξ : U) (hs : tsupport innerCutoff ⊆ D.support)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    envelopedVelocity τ hτ hτT B δ hδ ξ hs t x =
      envelopedVelocity τ hτ hτT B δ' hδ' ξ hs t x := by
  apply homogeneous_unique D.T D.T_pos.le (physicalGenerator D x)
    (fun s ↦ envelopedVelocity τ hτ hτT B δ hδ ξ hs s x)
    (fun s ↦ envelopedVelocity τ hτ hτT B δ' hδ' ξ hs s x)
    (fun s ↦ envelopedVelocity_homogeneous_time τ hτ hτT B δ hδ ξ hs s x)
    (fun s ↦ envelopedVelocity_homogeneous_time τ hτ hτT B δ' hδ' ξ hs s x) _ t
  exact (envelopedVelocity_history τ hτ hτT B δ hδ ξ hs ⟨0, le_rfl, hτ.le⟩ x).trans
    (envelopedVelocity_history τ hτ hτT B δ' hδ' ξ hs ⟨0, le_rfl, hτ.le⟩ x).symm

/-- The enveloped velocity at `δ = 1`, which serves every `δ`. -/
@[expose] def canonicalVelocity (ξ : U) (hs : tsupport innerCutoff ⊆ D.support)
    (t : ℝ) (x : ℝ^3) : ℝ^3 :=
  envelopedVelocity τ hτ hτT B 1 zero_lt_one ξ hs t x

/-- The primary factors as `f_δ(θ)` times the canonical velocity. -/
theorem vector_factorization_canonical (δ : ℝ) (hδ : 0 < δ) (ξ : U)
    (hs : tsupport innerCutoff ⊆ D.support) (t : Icc (0 : ℝ) D.T)
    (x : ℝ^3) (θ : ℝ) :
    vector τ hτ hτT B (initialData D δ hδ ξ hs) (t, (x, θ)) =
      profile δ θ • canonicalVelocity τ hτ hτT B ξ hs t x := by
  rw [vector_factorization, envelopedVelocity_independent_profile τ hτ hτT B δ 1 hδ zero_lt_one]
  rfl

/-- On the history interval the canonical velocity is the cutoff times the history velocity. -/
theorem canonicalVelocity_history (ξ : U) (hs : tsupport innerCutoff ⊆ D.support)
    (t : Icc (0 : ℝ) τ) (x : ℝ^3) :
    canonicalVelocity τ hτ hτT B ξ hs t x = innerCutoff x • B.coefficients.labelVelocity x ξ t :=
  envelopedVelocity_history τ hτ hτT B 1 zero_lt_one ξ hs t x

/-- The canonical velocity solves (3.9). -/
theorem canonicalVelocity_homogeneous_time (ξ : U) (hs : tsupport innerCutoff ⊆ D.support)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    HasDerivWithinAt (fun s ↦ canonicalVelocity τ hτ hτT B ξ hs s x)
      (physicalGenerator D x t (canonicalVelocity τ hτ hτT B ξ hs t x))
      (Icc (0 : ℝ) D.T) t :=
  envelopedVelocity_homogeneous_time τ hτ hτT B 1 zero_lt_one ξ hs t x

end Euler.PacketPrimaryFactorization
