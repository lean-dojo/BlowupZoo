/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.ExtendedNodes
public import NavierStokes.Unforced.Cert.TestPairing
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Lp.Functions
public import PDE.Analysis.MeasureTheory.Integral
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# The pairing with an adjoint field passes to the solenoidal projections

An extended certificate states the clauses on its adjoint fields with integrals over one period and
`ℝ³`, while the fixed point argument pairs solenoidal projections. From `ProjectionHolds` and
`TestPairingHolds`, `Breakdown.Cert.extendedAdjointPairingHolds_of` shows `periodPairing F
(d.adjoint j q) = inner ℝ (physToHH F) (physToHH (d.adjoint j q))` for every periodic square
integrable `F`. The reason is that an adjoint field equals its own projection, which follows from
the clause `adjoint_defect` at the zero perturbation. `NavierStokes.Unforced.Cert.ExtendedMain` uses
the theorem.

## Motivation

The clauses of an extended certificate on its adjoint fields `ψⱼ` are stated with integrals
over one period and `ℝ³`, while the fixed point argument works in a Hilbert space of
solenoidal projections. This module shows that the two pairings with an adjoint field agree.
It serves the fixed point argument that leads from an extended certificate to a weak profile
(question `unforced`), in the chains certificate and cell.

## The idea

The pairing `⟨F, ψ⟩` over a period depends only on the solenoidal projection of `F` if `ψ`
itself is solenoidal at almost every time. This is not a clause of the certificate. It
follows from the clause `adjoint_defect` applied to the zero perturbation. A field `D` whose
projection vanishes is a right side for the zero perturbation, so the clause gives
`|⟨D, ψ⟩| ≤ 0`. Take for `D` the field `ψ` minus its projection: then
`‖ψ - Pψ‖² = ⟨ψ - Pψ, ψ⟩ = 0`. So `ψ = Pψ`, and `⟨F, ψ⟩ = ⟨PF, Pψ⟩` for every periodic
square integrable `F`.

## Main results

* **all** `Breakdown.Cert.extendedAdjointPairingHolds_of`: from `ProjectionHolds` and
  `TestPairingHolds`, the proposition `ExtendedAdjointPairingHolds`. For every extended
  certificate, every `j` in `d.adjointSet` and every parameter `q`, the adjoint field
  `d.adjoint j q` is measurable, periodic and square integrable over a period, and for every
  such field `F` the pairing `periodPairing F (d.adjoint j q)` equals the inner product of
  `physToHH F` and `physToHH (d.adjoint j q)`.
* **all** `Breakdown.Cert.Internal.ExtendedAdjointPairing.adjoint_isPeriodicField`: the first
  part; square integrability comes from the bound of the adjoint field in `L²` at every time.
* **general lemma** `Breakdown.Cert.Internal.ExtendedAdjointPairing.zero_isPerturbation`: the zero
  fields form a perturbation for every set of symmetries and every period.
* **general lemma** `Breakdown.Cert.Internal.ExtendedAdjointPairing.pairing_eq_inner`: if two curves
  in `L²` represent the fields `F` and `Z` at almost every time, the pairing of `F` and `Z`
  over a period is the inner product of the curves.
* **general lemma** `Breakdown.Cert.Internal.ExtendedAdjointPairing.inner_sub_proj_self`,
  `Breakdown.Cert.Internal.ExtendedAdjointPairing.inner_sub_proj_proj`: for `x` in `L²(ℝ³)`
  with solenoidal projection `Px`, `⟨x - Px, x⟩ = ‖x - Px‖²` and `⟨x - Px, Px⟩ = 0`.

And 3 further lemmas.

## Relations

The module uses the curves of `NavierStokes.Unforced.Cert.TestPairing` and the clauses
`adjoint_defect` and `adjoint_l2` of `Breakdown.IsExtendedCertificate`.
`Breakdown.Cert.ExtendedAdjointPairingHolds` is stated in
`NavierStokes.Unforced.Cert.ExtendedNodes`. The theorem is a node of
`Breakdown.extended_certificate_orbit_proved` and a hypothesis of
`Breakdown.Cert.extendedAdjointEnclosureHolds_of`.

## What stays open

Nothing beyond the two propositions in the hypotheses, which other modules prove. The
statement is about the adjoint fields of an extended certificate and is conditional on
`Breakdown.IsExtendedCertificate`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.ExtendedAdjointPairing

/-- The adjoint field `d.adjoint j q` of an extended certificate `d` is measurable, periodic in time
and square integrable over a period (`IsPeriodicField`). Here `j ∈ d.adjointSet` and `q ∈ d.params`.
Square integrability comes from the bound of the adjoint field in `L²` at every time. -/
theorem adjoint_isPeriodicField {k : ℕ} {d : ExtendedCertificateData k}
    (hd : IsExtendedCertificate d) {j : Fin k} (hj : j ∈ d.adjointSet) {q : Fin k → ℝ}
    (hq : q ∈ d.params) : IsPeriodicField (d.adjoint j q) := by
  refine ⟨hd.adjoint_measurable j hj q hq, hd.adjoint_periodic j hj q hq, ?_⟩
  unfold periodLIntegral
  calc (∫⁻ σ in Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (‖d.adjoint j q σ y‖ ^ 2))
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (d.adjointL2 j ^ 2) :=
        lintegral_mono fun σ => hd.adjoint_l2 j hj q hq σ
    _ < ⊤ := by
        rw [setLIntegral_const, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem coe_ae_of_toLpOrZero {F : Space → Space} {c : L2R} (hm : MemLp F 2)
    (h : toLpOrZero 2 F = c) : (c : Space → Space) =ᵐ[volume] F := by
  rw [← h, toLpOrZero, dite_eq_left hm]
  exact hm.coeFn_toLp

/-- If two curves in `L²` represent the fields `F` and `Z` at almost every time, the pairing of `F`
and `Z` over a period is the inner product of the curves. -/
theorem pairing_eq_inner {F Z : ℝ → Space → Space} {f z : Lp (α := UnitAddCircle) L2R 2}
    (hf : ∀ᵐ σ : ℝ, ((f (σ : UnitAddCircle) : Space → Space) =ᵐ[volume] F σ))
    (hz : ∀ᵐ σ : ℝ, ((z (σ : UnitAddCircle) : Space → Space) =ᵐ[volume] Z σ)) :
    periodPairing F Z = inner ℝ f z := by
  unfold periodPairing
  rw [L2.inner_def f z]
  refine Eq.trans ?_ (integral_Icc_coe_addCircle (fun t : UnitAddCircle => inner ℝ (f t) (z t)))
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [hf, hz] with σ h1 h2 _
  rw [L2.inner_def (f (σ : UnitAddCircle)) (z (σ : UnitAddCircle))]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with y e1 e2
  rw [e1, e2]

theorem inner_sub_proj_proj (hP : ProjectionHolds) (x : L2R) :
    inner ℝ (x - toPhysH (solProj x)) (toPhysH (solProj x)) = 0 := by
  rw [inner_sub_left, ← hP.2.2.1, ← hP.2.2.1, hP.2.2.2, sub_self]

theorem inner_sub_proj_self (hP : ProjectionHolds) (x : L2R) :
    inner ℝ (x - toPhysH (solProj x)) x = ‖x - toPhysH (solProj x)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_right (x - toPhysH (solProj x)) x,
    inner_sub_proj_proj hP, sub_zero]

theorem isWeakGradient_of_zero {f : Space → Space} {g : Space → (Space →L[ℝ] Space)}
    (hf : ∀ y, f y = 0) (hg : ∀ y, g y = 0) : IsWeakGradient f g := by
  have hf' : f = 0 := funext hf
  have hg' : g = 0 := funext hg
  subst hf' hg'
  exact ⟨locallyIntegrable_zero, locallyIntegrable_zero, fun φ _ i => by simp⟩

/-- The zero fields form a perturbation for every set of symmetries and every period. -/
theorem zero_isPerturbation (Γ : Set Symmetry) (P : ℝ) : IsPerturbation Γ P 0 0 0 0 where
  measurable_velocity :=
    show AEStronglyMeasurable (fun _ : ℝ × Space => (0 : Space)) volume from aestronglyMeasurable_const
  measurable_gradient :=
    show AEStronglyMeasurable (fun _ : ℝ × Space => (0 : Space →L[ℝ] Space)) volume from
      aestronglyMeasurable_const
  measurable_secondDeriv :=
    show AEStronglyMeasurable (fun _ : ℝ × Space => (0 : Space →L[ℝ] Space →L[ℝ] Space)) volume from
      aestronglyMeasurable_const
  measurable_derivative :=
    show AEStronglyMeasurable (fun _ : ℝ × Space => (0 : Space)) volume from aestronglyMeasurable_const
  periodic_velocity := fun _ _ => rfl
  periodic_gradient := fun _ _ => rfl
  periodic_secondDeriv := fun _ _ => rfl
  periodic_derivative := fun _ _ => rfl
  weak_gradient := ae_of_all _ fun _ => isWeakGradient_of_zero (fun _ => rfl) (fun _ => rfl)
  weak_secondDeriv := ae_of_all _ fun _ _ => isWeakGradient_of_zero (fun _ => by simp)
    (fun _ => by ext; simp)
  divergence_free := ae_of_all _ fun _ => ae_of_all _ fun _ => by simp
  sixth_power := ae_of_all _ fun _ => by simp
  gradient_finite := by simp [periodLIntegral, matSq]
  sumSecondPartials_finite := by simp [periodLIntegral, secondDerivTrace]
  derivative_finite := by simp [periodLIntegral]
  transport := fun _ _ => by simp
  invariant := fun _ _ => ae_of_all _ fun _ => by simp

end Internal.ExtendedAdjointPairing

set_option maxHeartbeats 1000000 in
open Internal.ExtendedAdjointPairing in
/-- `ProjectionHolds` and `TestPairingHolds` imply `ExtendedAdjointPairingHolds`. That proposition
says: for every extended certificate `d`, every `j ∈ d.adjointSet` and every `q ∈ d.params`, the
adjoint field `d.adjoint j q` is measurable, periodic and square integrable over a period. For every
field `F` with these three properties, `periodPairing F (d.adjoint j q)` equals the inner product of
`physToHH F` and `physToHH (d.adjoint j q)`. -/
theorem extendedAdjointPairingHolds_of (hP : ProjectionHolds) (hT : TestPairingHolds) :
    ExtendedAdjointPairingHolds := by
  intro k d hd j hj q hq
  have hZ : IsPeriodicField (d.adjoint j q) := adjoint_isPeriodicField hd hj hq
  refine ⟨hZ, ?_⟩
  obtain ⟨c, hcZ, hcae⟩ := Internal.TestPairing.exists_curve (d.adjoint j q) hZ
  have hcZ' : ∀ᵐ σ : ℝ, ((c (σ : UnitAddCircle) : Space → Space) =ᵐ[volume] d.adjoint j q σ) :=
    hcae.mono fun σ h => coe_ae_of_toLpOrZero h.1 h.2
  obtain ⟨e, he⟩ : ∃ e : Lp (α := UnitAddCircle) L2R 2,
      ∀ᵐ t : UnitAddCircle, e t = toPhysH (solProj (c t)) := by
    have h := ContinuousLinearMap.coeFn_compLpL (toPhysH.comp solProj) c
    refine ⟨ContinuousLinearMap.compLpL 2 volume (toPhysH.comp solProj) c, h.mono fun t ht => ?_⟩
    rw [ht]
    rfl
  have hsub : ∀ᵐ t : UnitAddCircle, (c - e) t = c t - toPhysH (solProj (c t)) := by
    filter_upwards [Lp.coeFn_sub c e, he] with t h1 h2
    rw [h1, Pi.sub_apply, h2]
  obtain ⟨D, hDm, hDp, hDae⟩ := exists_joint_representative (p := 2) (c - e)
  have hmeas : AEMeasurable (fun t : UnitAddCircle => ENNReal.ofReal (‖(c - e) t‖ ^ 2)) volume :=
    ((Lp.aestronglyMeasurable (c - e)).norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hDfin : periodLIntegral (fun σ y => ‖D σ y‖ ^ 2) < ⊤ := by
    have h1 : periodLIntegral (fun σ y => ‖D σ y‖ ^ 2) =
        ∫⁻ σ in Icc (0 : ℝ) 1, ENNReal.ofReal (‖(c - e) (σ : UnitAddCircle)‖ ^ 2) := by
      unfold periodLIntegral
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hDae] with σ hσ
      rw [← lintegral_ofReal_norm_sq_Lp]
      exact lintegral_congr_ae (hσ.mono fun y hy => by simp only [hy])
    have h2 := lintegral_Icc_coe_addCircle (fun t : UnitAddCircle => ENNReal.ofReal (‖(c - e) t‖ ^ 2))
    rw [h1, h2, lintegral_ofReal_norm_sq_Lp]
    exact ENNReal.ofReal_lt_top
  have hD : IsPeriodicField D := ⟨hDm, hDp, hDfin⟩
  have hPD : physToHH D = 0 := by
    obtain ⟨cD, hcD, hcDae⟩ := Internal.TestPairing.exists_curve D hD
    have h0 : ∀ᵐ t : UnitAddCircle, solProj (cD t) = 0 := by
      rw [ae_coe_iff]
      filter_upwards [hcDae, hDae, JointRepresentativeInternal.ae_coe_of_ae hsub] with σ h1 h2 h3
      have h4 : cD (σ : UnitAddCircle) = (c - e) (σ : UnitAddCircle) := by
        rw [← h1.2, toLpOrZero, dite_eq_left h1.1]
        exact Lp.ext (h1.1.coeFn_toLp.trans h2.symm)
      rw [h4, h3, map_sub, hP.2.2.2, sub_self]
    refine Lp.ext (hcD.trans ?_)
    filter_upwards [h0, Lp.coeFn_zero (E := HBar) (p := 2) (μ := (volume : Measure UnitAddCircle))]
      with t h1 h2
    exact h1.trans h2.symm
  have hRS : IsRightSide (d.profile q) d.actuator 0 0 0 0 D := by
    intro φ hφ
    rw [← hT D hD φ hφ, hPD, inner_zero_left]
    simp [matInner]
  have hdef := hd.adjoint_defect j hj q hq 0 0 0 0 (zero_isPerturbation _ _) D hDm hDp hDfin hRS
  have hw : weightedEnergy d.weightFn 0 0 = 0 := by
    simp [weightedEnergy, periodLIntegral, secondDerivTrace, matSq]
  have hpin : ∀ l, pinValue (d.pin l) 0 = 0 := fun l => by simp [pinValue, matInner]
  simp only [hw, hpin, Real.sqrt_zero, mul_zero, Finset.sum_const_zero, sub_zero,
    abs_nonpos_iff] at hdef
  have hpair : periodPairing D (d.adjoint j q) = inner ℝ (c - e) c := pairing_eq_inner hDae hcZ'
  have hnorm : inner ℝ (c - e) c = ‖c - e‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def (c - e) c, L2.inner_def (c - e) (c - e)]
    refine integral_congr_ae ?_
    filter_upwards [hsub] with t ht
    rw [ht, inner_sub_proj_self hP, real_inner_self_eq_norm_sq]
  have hce : c = e := by
    have h1 : ‖c - e‖ ^ 2 = 0 := by rw [← hnorm, ← hpair]; exact hdef
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1))
  intro F hF
  obtain ⟨cF, hcF, hcFae⟩ := Internal.TestPairing.exists_curve F hF
  have hcF' : ∀ᵐ σ : ℝ, ((cF (σ : UnitAddCircle) : Space → Space) =ᵐ[volume] F σ) :=
    hcFae.mono fun σ h => coe_ae_of_toLpOrZero h.1 h.2
  rw [Internal.TestPairing.inner_eq_of_ae hcF hcZ, pairing_eq_inner hcF' hcZ', L2.inner_def cF c]
  refine (integral_Icc_coe_addCircle (fun t : UnitAddCircle => inner ℝ (cF t) (c t))).symm.trans ?_
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [JointRepresentativeInternal.ae_coe_of_ae he] with σ hσ _
  rw [hP.2.2.1, ← hσ, ← hce]

end Breakdown.Cert
