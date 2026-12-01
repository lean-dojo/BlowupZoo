/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Potential.Regularity

/-!
# The angular vector potential on the periodic cylinder

For a field `A` tangential to `m` with angle mean zero, the angle primitive of
`potentialMultiplier m A` is periodic. It is the vector potential of the fast part of the packet. On
the cylinder `ℝ^3 × AddCircle P` it is `field`, the lift of the primitive from `[0, P)` to the
circle; it is smooth, compactly supported when `A` is, and its angle derivative is the potential
multiplier applied to `A`. The constructed corrector of `Potential/ConstructedPiola` is the slow
curl of this field.

## Main definitions

* `field`: the angular vector potential on the cylinder.

## Main results

* `field_smooth`: the potential is smooth.
* `field_compact`: the potential keeps the compact spatial support of `A`.
* `field_angle_derivative`: its angle derivative is the potential multiplier applied to `A`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketPeriodicPotential

open Euler.PacketPiola Euler.PacketAngularPotential Euler.PacketCrossProduct
  Euler.LiftedGradientSpace Euler.MetricTransport Euler.TransportDerivatives Set MeasureTheory
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

/-- For a periodic function, lifting from `[0, P)` agrees with the periodic
lift to the circle. -/
private theorem liftIco_eq_periodicLift {E : Type*} (f : ℝ → E) (hf : Function.Periodic f P) :
    AddCircle.liftIco P 0 f = hf.lift := by
  funext θ
  change f (AddCircle.equivIco P 0 θ) = hf.lift θ
  exact (hf.lift_coe (AddCircle.equivIco P 0 θ)).symm.trans
    (congrArg hf.lift (AddCircle.coe_equivIco (p := P) (a := 0) (y := θ)))

/-- The angular vector potential on the cylinder: at each spatial point, the
angular primitive of `A` with multiplier `m`, read off on the circle. -/
def field (m : ℝ^3 → ℝ^3) (A : LiftDomain P → ℝ^3) (x : LiftDomain P) : ℝ^3 :=
  AddCircle.liftIco P 0 (potential P (m x.1) (fun θ ↦ A (x.1, (θ : AddCircle P)))) x.2

omit [Fact (0 < P)] in
/-- A field on the cylinder is periodic in the angle when read along the
real line. -/
private theorem angle_periodic (A : LiftDomain P → ℝ^3) (y : ℝ^3) :
    Function.Periodic (fun θ : ℝ ↦ A (y, (θ : AddCircle P))) P := by norm_num

/-- On the covering space the cylinder potential is the covering potential
of the local lift of `A`. -/
theorem field_cover (m : ℝ^3 → ℝ^3) (A : LiftDomain P → ℝ^3)
    (hA : Continuous A)
    (hmean : ∀ y, (∫ θ in (0 : ℝ)..P, A (y, (θ : AddCircle P))) = 0)
    (z : LiftTangent) :
    field P m A (coveringMap P z) =
      coveringPotential P m (localFieldLift P A 0) z := by
  have hAc : Continuous (fun θ : ℝ ↦ A (z.1, (θ : AddCircle P))) :=
    hA.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))
  have hper := potential_periodic P (m z.1) _ hAc (angle_periodic P A z.1) (hmean z.1)
  change AddCircle.liftIco P 0 (potential P (m z.1) (fun θ ↦ A (z.1, (θ : AddCircle P))))
    (z.2 : AddCircle P) = _
  rw [liftIco_eq_periodicLift P _ hper, Function.Periodic.lift_coe]
  simp only [coveringPotential, localFieldLift, Prod.fst_zero, Prod.snd_zero, zero_add]

/-- At the base point the local lift of the cylinder potential is the covering potential. -/
private theorem field_localFieldLift_zero (m : ℝ^3 → ℝ^3) (A : LiftDomain P → ℝ^3)
    (hA : Continuous A)
    (hmean : ∀ y, (∫ θ in (0 : ℝ)..P, A (y, (θ : AddCircle P))) = 0) :
    localFieldLift P (field P m A) 0 = coveringPotential P m (localFieldLift P A 0) := by
  funext z
  simpa only [localFieldLift, Prod.fst_zero, Prod.snd_zero, zero_add, coveringMap] using
    field_cover P m A hA hmean z

/-- The cylinder potential is smooth when `m` is smooth and nonvanishing and
`A` is smooth with angle mean zero. -/
theorem field_smooth (m : ℝ^3 → ℝ^3) (A : LiftDomain P → ℝ^3)
    (hm : ContDiff ℝ ∞ m) (hnz : ∀ y, m y ≠ 0)
    (hA : ∀ x, ContDiff ℝ ∞ (localFieldLift P A x))
    (hmean : ∀ y, (∫ θ in (0 : ℝ)..P, A (y, (θ : AddCircle P))) = 0)
    (x : LiftDomain P) : ContDiff ℝ ∞ (localFieldLift P (field P m A) x) := by
  have hAc := smoothField_continuous P A hA
  have hQ := coveringPotential_contDiff P m _ hm hnz (hA 0)
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.2
  have hx : x = coveringMap P (x.1, θ) := by
    apply Prod.ext
    · rfl
    · exact hθ.symm
  rw [hx, localFieldLift_cover]
  have he := field_localFieldLift_zero P m A hAc hmean
  rw [he]
  exact hQ.comp (contDiff_const.add contDiff_id)

/-- The potential vanishes over every spatial point where `A` vanishes on
the whole circle. -/
private theorem field_vanishes (m : ℝ^3 → ℝ^3) (A : LiftDomain P → ℝ^3)
    (y : ℝ^3) (hy : ∀ θ : AddCircle P, A (y, θ)=0) (θ : AddCircle P) :
    field P m A (y, θ)=0 := by
  unfold field
  have hzero : (fun s : ℝ ↦ A (y, (s : AddCircle P))) = fun _ ↦ 0 := funext fun s ↦ hy s
  rw [hzero, potential_zero]
  rfl

/-- Angular integration preserves the compact spatial support of the input. -/
theorem field_compact (m : ℝ^3 → ℝ^3) (A : LiftDomain P → ℝ^3)
    (hA : HasCompactSupport A) : HasCompactSupport (field P m A) := by
  let K : Set ℝ^3 := Prod.fst '' tsupport A
  have hK : IsCompact K := hA.image continuous_fst
  apply HasCompactSupport.intro (hK.prod (isCompact_univ : IsCompact (univ : Set (AddCircle P))))
  intro x hx
  have hy : x.1 ∉ K := fun h ↦ hx ⟨h, mem_univ _⟩
  apply field_vanishes P m A x.1 _ x.2
  intro θ
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  exact hy ⟨(x.1, θ), hs, rfl⟩

/-- The angle derivative of the periodic potential is the potential multiplier applied to `A`. -/
theorem field_angle_derivative (m : ℝ^3 → ℝ^3) (A : LiftDomain P → ℝ^3)
    (hm : ContDiff ℝ ∞ m) (hnz : ∀ y, m y ≠ 0)
    (hA : ∀ x, ContDiff ℝ ∞ (localFieldLift P A x))
    (hmean : ∀ y, (∫ θ in (0 : ℝ)..P, A (y, (θ : AddCircle P))) = 0)
    (x : LiftDomain P) :
    fieldDerivative P (0, 1) (field P m A) x = potentialMultiplier (m x.1) (A x) := by
  have hAc := smoothField_continuous P A hA
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.2
  have hx : x = coveringMap P (x.1, θ) := by
    apply Prod.ext
    · rfl
    · exact hθ.symm
  rw [hx]
  unfold fieldDerivative
  rw [fderiv_localFieldLift_cover]
  have he := field_localFieldLift_zero P m A hAc hmean
  rw [he]
  simpa only [localFieldLift, Prod.fst_zero, Prod.snd_zero, zero_add, coveringMap] using
    coveringPotential_angle_derivative P m _ (x.1, θ)
    ((hA 0).continuous.comp (continuous_const.prodMk continuous_id))
    ((coveringPotential_contDiff P m _ hm hnz (hA 0)).differentiable
      (by simp) _)

end Euler.PacketPeriodicPotential
