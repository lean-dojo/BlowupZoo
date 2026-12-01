/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.Nodes
public import NavierStokes.Unforced.Cert.ReadingExists
public import NavierStokes.Unforced.Cert.PeriodIntegral
public import PDE.Analysis.Complex.Definitions

/-!
# The nonlinear term paired with test fields

The nonlinear term `productH u u'` is defined time by time from two slices, while the weak equation
tests the field `productField u u'` on `ℝ × ℝ³`. `Breakdown.Cert.productPairingHolds_of` shows from
node propositions that the two agree: for `u`, `u'` in `XX` with `supGrad u' < ∞` and every
divergence-free test field `φ` on space-time,
`⟨productH u u', testInHH φ⟩ = ∫ productField u u' · φ`. `Breakdown.certificate_orbit_proved` passes
it to the assembly, and `NavierStokes.Unforced.Cert.ProductSub` uses two of the lemmas.

## Motivation

The nonlinear term `productH u u'` is defined time by time, as the solenoidal part of a
product of two slices. The weak equation tests the field `(v·∇)v'` on `ℝ × ℝ³` against
divergence-free test fields. This module shows that the two agree. It serves the step "the
nonlinear term" of the fixed point of a certificate (question `unforced`), in the chains
certificate and cell.

## The idea

Let `(v, G, H)` be a reading of `u` and `(v', G', H')` a reading of `u'`. At almost every
time the field `y ↦ G'(y) v(y)` is the product `productSlice` of the two slices, because a
weak gradient is unique and the gradient of a slice is the matrix of its partial derivatives.
So `productH u u'` is `physToHH (productField u u')`, the curve of the solenoidal parts of a
field of period one that is square integrable over a period. For such fields
`TestPairingHolds` says that the pairing with `testInHH φ` is the integral against `φ`.

## Main results

* **all** `Breakdown.Cert.productPairingHolds_of`: from `ProductBoundHolds`,
  `TestPairingHolds` and `ReadingExistsHolds`, the proposition `ProductPairingHolds`. For
  `u`, `u'` in `XX` with `supGrad u' < ∞` and every divergence-free test field `φ` on
  space-time, `⟨productH u u', testInHH φ⟩ = ∫ productField u u' · φ` over `ℝ × ℝ³`. The
  hypothesis `ProjectionHolds` of the statement is not used in the proof.
* **all** `Breakdown.Cert.Internal.ProductPairing.productH_eq_physToHH`: under
  `ReadingExistsHolds`, if `productField u u'` has period one, then
  `productH u u' = physToHH (productField u u')`.
* **all** `Breakdown.Cert.Internal.ProductPairing.ae_productField_eq`: under
  `ReadingExistsHolds`, at almost every time `productField u u'` equals `productSlice` of the
  two gradient parts almost everywhere.

Eight further lemmas are steps of these proofs. Several lemmas of this module, among them
`weakGradient_unique` and `isReadingOf_readingOf`, are stated with the same text in
`NavierStokes.Unforced.Cert.ProductBound`.

## Relations

The propositions are stated in `NavierStokes.Unforced.Cert.Nodes`; the hypotheses are proved
by `Breakdown.Cert.productBoundHolds_of`, `Breakdown.Cert.testPairingHolds_proof` and
`Breakdown.Cert.readingExistsHolds_proof`. `NavierStokes.Unforced.Cert.ProductSub` and
`NavierStokes.Unforced.Cert.ExtendedAdjointEnclosure` use `productH_eq_physToHH`.
`NavierStokes.Unforced.Cert.Main` and `NavierStokes.Unforced.Cert.ExtendedMain` pass the
result to the nodes of the fixed point and to `Breakdown.Cert.heldWeakEquationHolds_of`.

The module uses the shared lemmas `Breakdown.Cert.isReadingOf_readingOf` of
`NavierStokes.Unforced.Cert.Nodes`, and `Breakdown.weakGradient_unique` of
`NavierStokes.Unforced.Space.Measure`.

## What stays open

The three propositions are hypotheses here; other modules prove them. The identity needs
`supGrad u' < ∞`, which makes the product square integrable.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace Breakdown.Cert

open Freq Internal.SliceFields Internal.ReadingExists

namespace Internal.ProductPairing

theorem ae_apply_eq {u u' : XX} {v : VelField} {G : GradField} {H : SecondField}
    {v' : VelField} {G' : GradField} {H' : SecondField}
    (hr : IsReadingOf u v G H) (hr' : IsReadingOf u' v' G' H') :
    ∀ᵐ σ : ℝ, (fun y => G' σ y (v σ y)) =ᵐ[volume]
      productSlice (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle)))
        (gradPart ((u' : UnitAddCircle → XBar) (σ : UnitAddCircle))) := by
  filter_upwards [hr.velocity_eq, hr'.velocity_eq, hr'.weak_gradient] with σ hv hv' hw
  have hG := weakGradient_unique (isWeakGradient_congr hw hv' EventuallyEq.rfl)
    (weakGradient_velocity (gradPart ((u' : UnitAddCircle → XBar) (σ : UnitAddCircle))))
  filter_upwards [hv, hG] with y hy1 hy2
  simp only [hy1, hy2, gradField_apply, productSlice_apply]

/-- If `ReadingExistsHolds` holds, at almost every time `productField u u'` equals `productSlice` of
the two gradient parts almost everywhere. The gradient parts are those of `u` and `u'` at that time,
for `u`, `u'` in `XX`. -/
theorem ae_productField_eq (h : ReadingExistsHolds) (u u' : XX) :
    ∀ᵐ σ : ℝ, productField u u' σ =ᵐ[volume]
      productSlice (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle)))
        (gradPart ((u' : UnitAddCircle → XBar) (σ : UnitAddCircle))) := by
  unfold productField
  exact ae_apply_eq (isReadingOf_readingOf h u) (isReadingOf_readingOf h u')

theorem circleRep_coe (x : ℝ) : circleRep (x : UnitAddCircle) = Int.fract x := by
  have e := AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) x
  rw [div_one, mul_one] at e
  exact e

theorem periodic_circleRep {β : Type*} {F : ℝ → Space → β} (hF : IsTimePeriodic F) (σ : ℝ) :
    F (circleRep (σ : UnitAddCircle)) = F σ := by
  have hp : Function.Periodic F 1 := fun s => funext (hF s)
  rw [circleRep_coe, Int.fract, ← mul_one ((⌊σ⌋ : ℤ) : ℝ)]
  exact hp.sub_int_mul_eq ⌊σ⌋

theorem circleLpOrZero_congr {g g' : UnitAddCircle → HBar} (h : g =ᵐ[volume] g') :
    circleLpOrZero g = circleLpOrZero g' := by
  by_cases hg : MemLp g 2 volume
  · have hg' : MemLp g' 2 volume := hg.ae_eq h
    simp only [circleLpOrZero, dite_eq_left hg, dite_eq_left hg']
    exact MemLp.toLp_congr hg hg' h
  · have hg' : ¬ MemLp g' 2 volume := fun hg' => hg (hg'.ae_eq h.symm)
    simp only [circleLpOrZero, dite_eq_right hg, dite_eq_right hg']

/-- If `ReadingExistsHolds` holds and `productField u u'` has period one, then
`productH u u' = physToHH (productField u u')`. -/
theorem productH_eq_physToHH (h : ReadingExistsHolds) {u u' : XX}
    (hper : IsTimePeriodic (productField u u')) :
    productH u u' = physToHH (productField u u') := by
  unfold productH physToHH
  refine circleLpOrZero_congr ?_
  refine (ae_coe_iff (fun t => solField (productSlice (gradPart ((u : UnitAddCircle → XBar) t))
    (gradPart ((u' : UnitAddCircle → XBar) t))) = onCircle (fun σ => solField (productField u u' σ)) t)).2 ?_
  filter_upwards [ae_productField_eq h u u'] with σ hσ
  exact (solField_congr hσ.symm).trans (congrArg solField (periodic_circleRep hper σ).symm)

end Internal.ProductPairing

open Internal.ProductPairing

/-- If `ProductBoundHolds`, `TestPairingHolds` and `ReadingExistsHolds` hold, the proposition
`ProductPairingHolds` holds. It says that for `u`, `u'` in `XX` with `supGrad u' < ∞` and every
divergence-free test field `φ` on space-time,
`⟨productH u u', testInHH φ⟩ = ∫ productField u u' · φ` over `ℝ × ℝ³`. The statement also takes
`ProjectionHolds` as a hypothesis, which the proof does not use. -/
theorem productPairingHolds_of (h1 : ProductBoundHolds) (_h2 : ProjectionHolds)
    (h3 : TestPairingHolds) (h4 : ReadingExistsHolds) : ProductPairingHolds := by
  intro u u' hu' φ hφ
  have hw : IsAdmissibleWeight (fun _ => (1 : ℝ)) 1 :=
    ⟨one_pos, measurable_const, fun _ => le_rfl, 1, fun _ => le_rfl⟩
  have hP := (h1 _ _ hw u u' hu').1
  rw [productH_eq_physToHH h4 hP.2.1]
  exact h3 _ hP φ hφ

end Breakdown.Cert
