/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedNodes
public import NavierStokes.Unforced.Cert.Rescale
public import NavierStokes.Unforced.Held.Statements
import PDE.Analysis.Complex.Definitions

/-!
# From an extended certificate to a weak profile: the composition of the steps

The passage from an extended certificate to a weak profile is split into about fifty propositions,
each proved in its own module, and here we compose them.
`Breakdown.Cert.extended_certificate_orbit_of_nodes` takes 51 hypotheses, each one of these
propositions or an implication between them, and shows that `ExtendedCertificateHypothesis` implies
`WeakPeriodicSimilarityProfileExists`. It normalizes the certificate and applies
`Breakdown.Cert.extended_normal_orbit_of_nodes`, the same statement for `multiplierWeight = 1`,
`model = profile`, `gapSize = 0` and `formShift = 0`. `Breakdown.extended_certificate_orbit_proved`
supplies a proof of every hypothesis.

## Motivation

The passage from an extended certificate to a weak profile is split into about fifty
propositions, each proved in its own module. This module composes them. It is the assembly of
the fixed point argument for the extended certificate (question `unforced`), in the chains
certificate and cell.

## The idea

The certificate is first normalized: the weight of the coefficients of the force is made one
and the reference profile is replaced by the approximate profile. For a normalized
certificate the steps are, in order: the free linear problem and the fields read off its
solution; bounds for the quadratic term; the convection operator, the symmetries and the
data in the abstract spaces; the coercive estimate for the bordered operator and the bound of
the supremum in time; compactness, hence a bounded inverse of the bordered operator; one held
solution for each parameter by the contraction principle; continuity of its coefficients in
the parameter; the enclosures from the adjoint fields, which give a parameter where the
coefficients of the extra force vanish; and at that parameter a weak solution, not zero, of
the profile equations. A rescaling of the time gives the weak profile. Each hypothesis of the
theorem is one of these propositions or an implication between them.

## Main results

* **all** `Breakdown.Cert.extended_certificate_orbit_of_nodes`: from
  `ExtendedUnitWeightHolds`, `ExtendedAtProfileHolds` and the 49 hypotheses of the next
  theorem, `ExtendedCertificateHypothesis` implies `WeakPeriodicSimilarityProfileExists`.
  The proof applies the next theorem to the data `d.withUnitWeight.atProfile`.
* **all** `Breakdown.Cert.extended_normal_orbit_of_nodes`: from 49 hypotheses, each a
  proposition of the proof or an implication between such propositions, the proposition
  `ExtendedNormalOrbitHolds`: every extended certificate with `multiplierWeight = 1`,
  `model = profile`, `gapSize = 0` and `formShift = 0` gives a weak profile.

## Relations

The propositions are stated in `NavierStokes.Unforced.Cert.Nodes`,
`NavierStokes.Unforced.Cert.ExtendedNodes` and `NavierStokes.Unforced.Held.Statements`; the
last step is `Breakdown.weakPeriodicSimilarityProfileExists_of_sigma` of
`NavierStokes.Unforced.Cert.Rescale`. `Breakdown.extended_certificate_orbit_proved` of
`NavierStokes.Unforced.Cert.ExtendedMain` supplies a proof for every hypothesis and is the
theorem `Breakdown.extended_certificate_orbit` of the package.
`NavierStokes.Unforced.Cert.Assembly` is the same composition for the first form of a
certificate.

## What stays open

The module proves implications only. Its conclusion is conditional on
`Breakdown.ExtendedCertificateHypothesis`, which Lean proves for no data. The conclusion is a
weak profile; the name of the theorem says orbit, but no orbit in the sense of
`Breakdown.MildFramework.IsOrbit` appears.
-/

@[expose] public section

namespace Breakdown.Cert

/-- A normalized extended certificate gives a weak profile, if 49 propositions of the proof hold.
The conclusion is `ExtendedNormalOrbitHolds`: every extended certificate with
`multiplierWeight = 1`, `model = profile`, `gapSize = 0` and `formShift = 0` gives
`WeakPeriodicSimilarityProfileExists`, and each hypothesis is a proposition of the proof or an
implication between such propositions. The proof chains them up to `ExtendedExistsZeroHeldHolds`,
which gives a parameter `q` and a held solution with `d.multiplier q + κ = 0`, turns this solution
into an `IsSigmaProfile` by `ExtendedSigmaProfileOfHeldHolds`, and rescales the time with
`weakPeriodicSimilarityProfileExists_of_sigma`. -/
theorem extended_normal_orbit_of_nodes
    (hProj : ProjectionHolds) (hTest : TestPairingHolds) (hGraph : GraphClosedHolds)
    (hRead : GraphClosedHolds → ReadingExistsHolds) (hProp : PropagatorBoundHolds)
    (hDense : TestDenseHolds)
    (hTrans : TranslationCriterionHolds) (hFix : ContractionFixedPointHolds)
    (hRow : RowNormHolds)
    (hHeldZero : Held.TestSetZeroStatement) (hHeldAdj : Held.AdjointEnclosureStatement)
    (hEnergy : GraphClosedHolds → ReadingEnergyHolds)
    (hGradInv : PropagatorBoundHolds → GradInvHolds)
    (hFree : GradInvHolds → GraphClosedHolds → FreeInvHolds)
    (hLocal : PropagatorBoundHolds → GradInvHolds → FreeInvHolds → FreeEnergyLocalHolds)
    (hEquiv : PropagatorBoundHolds → GradInvHolds → FreeInvHolds → FreeEquivariantHolds)
    (hPert : PropagatorBoundHolds → GradInvHolds → FreeInvHolds → FreeEquivariantHolds →
      ReadingExistsHolds → ProjectionHolds → TestPairingHolds → FreePerturbationHolds)
    (hPeriod : PropagatorBoundHolds → GradInvHolds → FreeInvHolds → PeriodContinuityHolds)
    (hSliceSup : GraphClosedHolds → SliceSupBoundHolds)
    (hSlice : FreeEnergyLocalHolds → ReadingExistsHolds → GraphClosedHolds → GradInvHolds →
      FreeInvHolds → SliceReadingHolds)
    (hProd : SliceSupBoundHolds → ReadingExistsHolds → ReadingEnergyHolds → ProductBoundHolds)
    (hProdPair : ProductBoundHolds → ProjectionHolds → TestPairingHolds → ReadingExistsHolds →
      ProductPairingHolds)
    (hProdSub : ReadingExistsHolds → ProductBoundHolds → ProductSubHolds)
    (hSpace : ReadingExistsHolds → GraphClosedHolds → SpaceModulusHolds)
    (hTime : PropagatorBoundHolds → GradInvHolds → FreeInvHolds → FreePerturbationHolds →
      ReadingExistsHolds → TimeModulusHolds)
    (hLoc : TimeModulusHolds → SpaceModulusHolds → TranslationCriterionHolds → FreeInvHolds →
      ReadingExistsHolds → ReadingEnergyHolds → LocalCompactnessHolds)
    (hConv : ReadingExistsHolds → ProjectionHolds → TestPairingHolds → ExtendedConvectionHolds)
    (hInv : ExtendedConvectionHolds → ProjectionHolds → TestPairingHolds → TestDenseHolds →
      ExtendedInvarianceHolds)
    (hConvCont : ExtendedConvectionHolds → ExtendedConvectionContinuityHolds)
    (hData : ProjectionHolds → TestPairingHolds → ReadingEnergyHolds → ExtendedDataHolds)
    (hDataCont : ExtendedDataHolds → ExtendedDataContinuityHolds)
    (hCoer : ReadingExistsHolds → ReadingEnergyHolds → FreePerturbationHolds →
      ExtendedConvectionHolds → ExtendedDataHolds → TestPairingHolds → ExtendedCoerciveBorderedHolds)
    (hFrozen : SliceReadingHolds → FreeEquivariantHolds → ProjectionHolds → ExtendedConvectionHolds →
      ExtendedFrozenBridgeHolds)
    (hSup : FreeEnergyLocalHolds → ExtendedFrozenBridgeHolds → ExtendedInvarianceHolds →
      ExtendedDataHolds → ReadingEnergyHolds → ExtendedConvectionHolds → FreeEquivariantHolds →
      ExtendedSupBoundHolds)
    (hCpt : LocalCompactnessHolds → ExtendedConvectionHolds → FreeInvHolds → ReadingExistsHolds →
      ExtendedConvectionCompactHolds)
    (hBord : ExtendedConvectionCompactHolds → ExtendedCoerciveBorderedHolds →
      ExtendedInvarianceHolds → FreeEquivariantHolds → ExtendedDataHolds → FreeInvHolds →
      ExtendedBorderedInvertibleHolds)
    (hMetric : GraphClosedHolds → ReadingEnergyHolds → ExtendedHeldMetricHolds)
    (hMaps : ExtendedBorderedInvertibleHolds → ExtendedCoerciveBorderedHolds →
      ExtendedSupBoundHolds → ProductBoundHolds → ProductPairingHolds → ExtendedDataHolds →
      ExtendedInvarianceHolds → FreeEquivariantHolds → RowNormHolds → ExtendedHeldMapsToHolds)
    (hContr : ExtendedBorderedInvertibleHolds → ExtendedCoerciveBorderedHolds →
      ExtendedSupBoundHolds → ProductBoundHolds → ProductPairingHolds → ProductSubHolds →
      ExtendedDataHolds → ExtendedInvarianceHolds → FreeEquivariantHolds → RowNormHolds →
      ExtendedHeldContractsHolds)
    (hUniq : ContractionFixedPointHolds → ExtendedHeldMetricHolds → ExtendedHeldMapsToHolds →
      ExtendedHeldContractsHolds → ExtendedBorderedInvertibleHolds → FreeEquivariantHolds →
      ExtendedInvarianceHolds → ExtendedHeldExistsUniqueHolds)
    (hLim : PeriodContinuityHolds → LocalCompactnessHolds → ExtendedConvectionContinuityHolds →
      ExtendedDataContinuityHolds → ProductPairingHolds → ProductBoundHolds →
      ExtendedHeldMetricHolds → ExtendedInvarianceHolds → FreeInvHolds → ExtendedConvectionHolds →
      ExtendedDataHolds → ReadingExistsHolds → TestDenseHolds → ExtendedHeldLimitHolds)
    (hMult : ExtendedHeldLimitHolds → ExtendedHeldExistsUniqueHolds →
      ExtendedMultiplierContinuityHolds)
    (hAdjPair : ProjectionHolds → TestPairingHolds → TestDenseHolds → ExtendedAdjointPairingHolds)
    (hAdj : ExtendedAdjointPairingHolds → FreePerturbationHolds → ReadingExistsHolds →
      ReadingEnergyHolds → ExtendedConvectionHolds → ExtendedDataHolds → ProductPairingHolds →
      ProductBoundHolds → TestPairingHolds → ProjectionHolds → Held.AdjointEnclosureStatement →
      ExtendedAdjointEnclosureHolds)
    (hStiff : ExtendedStiffEnclosureHolds)
    (hZero : ExtendedHeldExistsUniqueHolds → ExtendedMultiplierContinuityHolds →
      ExtendedAdjointEnclosureHolds → ExtendedStiffEnclosureHolds → Held.TestSetZeroStatement →
      ExtendedExistsZeroHeldHolds)
    (hWeak : FreePerturbationHolds → ExtendedConvectionHolds → ExtendedDataHolds →
      ProductPairingHolds → ProductBoundHolds → TestPairingHolds → ExtendedHeldWeakEquationHolds)
    (hNonzero : ReadingEnergyHolds → ExtendedHeldNonzeroHolds)
    (hSigma : SliceReadingHolds → ExtendedHeldWeakEquationHolds → ExtendedHeldNonzeroHolds →
      ExtendedSigmaProfileOfHeldHolds) :
    ExtendedNormalOrbitHolds := by
  have r0 : ReadingExistsHolds := hRead hGraph
  have e1 : ReadingEnergyHolds := hEnergy hGraph
  have g1 : GradInvHolds := hGradInv hProp
  have f1 : FreeInvHolds := hFree g1 hGraph
  have f2 : FreeEnergyLocalHolds := hLocal hProp g1 f1
  have f3 : FreeEquivariantHolds := hEquiv hProp g1 f1
  have f4 : FreePerturbationHolds := hPert hProp g1 f1 f3 r0 hProj hTest
  have s1 : SliceReadingHolds := hSlice f2 r0 hGraph g1 f1
  have p1 : ProductBoundHolds := hProd (hSliceSup hGraph) r0 e1
  have p2 : ProductPairingHolds := hProdPair p1 hProj hTest r0
  have p3 : ProductSubHolds := hProdSub r0 p1
  have c1 : ExtendedConvectionHolds := hConv r0 hProj hTest
  have c2 : ExtendedInvarianceHolds := hInv c1 hProj hTest hDense
  have d1 : ExtendedDataHolds := hData hProj hTest e1
  have b2 : ExtendedCoerciveBorderedHolds := hCoer r0 e1 f4 c1 d1 hTest
  have q4 : ExtendedSupBoundHolds := hSup f2 (hFrozen s1 f3 hProj c1) c2 d1 e1 c1 f3
  have l1 : LocalCompactnessHolds :=
    hLoc (hTime hProp g1 f1 f4 r0) (hSpace r0 hGraph) hTrans f1 r0 e1
  have rs : ExtendedBorderedInvertibleHolds := hBord (hCpt l1 c1 f1 r0) b2 c2 f3 d1 f1
  have m1 : ExtendedHeldMetricHolds := hMetric hGraph e1
  have u1 : ExtendedHeldExistsUniqueHolds :=
    hUniq hFix m1 (hMaps rs b2 q4 p1 p2 d1 c2 f3 hRow) (hContr rs b2 q4 p1 p2 p3 d1 c2 f3 hRow)
      rs f3 c2
  have lim : ExtendedHeldLimitHolds :=
    hLim (hPeriod hProp g1 f1) l1 (hConvCont c1) (hDataCont d1) p2 p1 m1 c2 f1 c1 d1 r0 hDense
  have a1 : ExtendedAdjointEnclosureHolds :=
    hAdj (hAdjPair hProj hTest hDense) f4 r0 e1 c1 d1 p2 p1 hTest hProj hHeldAdj
  have z1 : ExtendedExistsZeroHeldHolds := hZero u1 (hMult lim u1) a1 hStiff hHeldZero
  have w1 : ExtendedSigmaProfileOfHeldHolds := hSigma s1 (hWeak f4 c1 d1 p2 p1 hTest) (hNonzero e1)
  intro k d hd hw hm hg hs
  have hN : IsNormalExtendedCertificate d := ⟨hd, hw, hm, hg, hs⟩
  obtain ⟨q, hq, f, κ, hf, h0⟩ := z1 d hN
  obtain ⟨P, W, G, H, C, hσ⟩ := w1 d hd q hq f κ hf h0
  exact weakPeriodicSimilarityProfileExists_of_sigma hσ

/-- An extended certificate gives a weak profile, given the 51 steps of the proof as hypotheses. The
hypotheses are `ExtendedUnitWeightHolds`, `ExtendedAtProfileHolds` and the 49 of
`extended_normal_orbit_of_nodes`, and the conclusion is `ExtendedCertificateHypothesis →
WeakPeriodicSimilarityProfileExists`. The proof takes the data `d` of a certificate, shows with the
first two hypotheses that `d.withUnitWeight.atProfile` is again an extended certificate, and applies
`extended_normal_orbit_of_nodes` to it, where the four normalizations hold by `rfl`. -/
theorem extended_certificate_orbit_of_nodes
    (hUnit : ExtendedUnitWeightHolds) (hAt : ExtendedAtProfileHolds)
    (hProj : ProjectionHolds) (hTest : TestPairingHolds) (hGraph : GraphClosedHolds)
    (hRead : GraphClosedHolds → ReadingExistsHolds) (hProp : PropagatorBoundHolds)
    (hDense : TestDenseHolds)
    (hTrans : TranslationCriterionHolds) (hFix : ContractionFixedPointHolds)
    (hRow : RowNormHolds)
    (hHeldZero : Held.TestSetZeroStatement) (hHeldAdj : Held.AdjointEnclosureStatement)
    (hEnergy : GraphClosedHolds → ReadingEnergyHolds)
    (hGradInv : PropagatorBoundHolds → GradInvHolds)
    (hFree : GradInvHolds → GraphClosedHolds → FreeInvHolds)
    (hLocal : PropagatorBoundHolds → GradInvHolds → FreeInvHolds → FreeEnergyLocalHolds)
    (hEquiv : PropagatorBoundHolds → GradInvHolds → FreeInvHolds → FreeEquivariantHolds)
    (hPert : PropagatorBoundHolds → GradInvHolds → FreeInvHolds → FreeEquivariantHolds →
      ReadingExistsHolds → ProjectionHolds → TestPairingHolds → FreePerturbationHolds)
    (hPeriod : PropagatorBoundHolds → GradInvHolds → FreeInvHolds → PeriodContinuityHolds)
    (hSliceSup : GraphClosedHolds → SliceSupBoundHolds)
    (hSlice : FreeEnergyLocalHolds → ReadingExistsHolds → GraphClosedHolds → GradInvHolds →
      FreeInvHolds → SliceReadingHolds)
    (hProd : SliceSupBoundHolds → ReadingExistsHolds → ReadingEnergyHolds → ProductBoundHolds)
    (hProdPair : ProductBoundHolds → ProjectionHolds → TestPairingHolds → ReadingExistsHolds →
      ProductPairingHolds)
    (hProdSub : ReadingExistsHolds → ProductBoundHolds → ProductSubHolds)
    (hSpace : ReadingExistsHolds → GraphClosedHolds → SpaceModulusHolds)
    (hTime : PropagatorBoundHolds → GradInvHolds → FreeInvHolds → FreePerturbationHolds →
      ReadingExistsHolds → TimeModulusHolds)
    (hLoc : TimeModulusHolds → SpaceModulusHolds → TranslationCriterionHolds → FreeInvHolds →
      ReadingExistsHolds → ReadingEnergyHolds → LocalCompactnessHolds)
    (hConv : ReadingExistsHolds → ProjectionHolds → TestPairingHolds → ExtendedConvectionHolds)
    (hInv : ExtendedConvectionHolds → ProjectionHolds → TestPairingHolds → TestDenseHolds →
      ExtendedInvarianceHolds)
    (hConvCont : ExtendedConvectionHolds → ExtendedConvectionContinuityHolds)
    (hData : ProjectionHolds → TestPairingHolds → ReadingEnergyHolds → ExtendedDataHolds)
    (hDataCont : ExtendedDataHolds → ExtendedDataContinuityHolds)
    (hCoer : ReadingExistsHolds → ReadingEnergyHolds → FreePerturbationHolds →
      ExtendedConvectionHolds → ExtendedDataHolds → TestPairingHolds → ExtendedCoerciveBorderedHolds)
    (hFrozen : SliceReadingHolds → FreeEquivariantHolds → ProjectionHolds → ExtendedConvectionHolds →
      ExtendedFrozenBridgeHolds)
    (hSup : FreeEnergyLocalHolds → ExtendedFrozenBridgeHolds → ExtendedInvarianceHolds →
      ExtendedDataHolds → ReadingEnergyHolds → ExtendedConvectionHolds → FreeEquivariantHolds →
      ExtendedSupBoundHolds)
    (hCpt : LocalCompactnessHolds → ExtendedConvectionHolds → FreeInvHolds → ReadingExistsHolds →
      ExtendedConvectionCompactHolds)
    (hBord : ExtendedConvectionCompactHolds → ExtendedCoerciveBorderedHolds →
      ExtendedInvarianceHolds → FreeEquivariantHolds → ExtendedDataHolds → FreeInvHolds →
      ExtendedBorderedInvertibleHolds)
    (hMetric : GraphClosedHolds → ReadingEnergyHolds → ExtendedHeldMetricHolds)
    (hMaps : ExtendedBorderedInvertibleHolds → ExtendedCoerciveBorderedHolds →
      ExtendedSupBoundHolds → ProductBoundHolds → ProductPairingHolds → ExtendedDataHolds →
      ExtendedInvarianceHolds → FreeEquivariantHolds → RowNormHolds → ExtendedHeldMapsToHolds)
    (hContr : ExtendedBorderedInvertibleHolds → ExtendedCoerciveBorderedHolds →
      ExtendedSupBoundHolds → ProductBoundHolds → ProductPairingHolds → ProductSubHolds →
      ExtendedDataHolds → ExtendedInvarianceHolds → FreeEquivariantHolds → RowNormHolds →
      ExtendedHeldContractsHolds)
    (hUniq : ContractionFixedPointHolds → ExtendedHeldMetricHolds → ExtendedHeldMapsToHolds →
      ExtendedHeldContractsHolds → ExtendedBorderedInvertibleHolds → FreeEquivariantHolds →
      ExtendedInvarianceHolds → ExtendedHeldExistsUniqueHolds)
    (hLim : PeriodContinuityHolds → LocalCompactnessHolds → ExtendedConvectionContinuityHolds →
      ExtendedDataContinuityHolds → ProductPairingHolds → ProductBoundHolds →
      ExtendedHeldMetricHolds → ExtendedInvarianceHolds → FreeInvHolds → ExtendedConvectionHolds →
      ExtendedDataHolds → ReadingExistsHolds → TestDenseHolds → ExtendedHeldLimitHolds)
    (hMult : ExtendedHeldLimitHolds → ExtendedHeldExistsUniqueHolds →
      ExtendedMultiplierContinuityHolds)
    (hAdjPair : ProjectionHolds → TestPairingHolds → TestDenseHolds → ExtendedAdjointPairingHolds)
    (hAdj : ExtendedAdjointPairingHolds → FreePerturbationHolds → ReadingExistsHolds →
      ReadingEnergyHolds → ExtendedConvectionHolds → ExtendedDataHolds → ProductPairingHolds →
      ProductBoundHolds → TestPairingHolds → ProjectionHolds → Held.AdjointEnclosureStatement →
      ExtendedAdjointEnclosureHolds)
    (hStiff : ExtendedStiffEnclosureHolds)
    (hZero : ExtendedHeldExistsUniqueHolds → ExtendedMultiplierContinuityHolds →
      ExtendedAdjointEnclosureHolds → ExtendedStiffEnclosureHolds → Held.TestSetZeroStatement →
      ExtendedExistsZeroHeldHolds)
    (hWeak : FreePerturbationHolds → ExtendedConvectionHolds → ExtendedDataHolds →
      ProductPairingHolds → ProductBoundHolds → TestPairingHolds → ExtendedHeldWeakEquationHolds)
    (hNonzero : ReadingEnergyHolds → ExtendedHeldNonzeroHolds)
    (hSigma : SliceReadingHolds → ExtendedHeldWeakEquationHolds → ExtendedHeldNonzeroHolds →
      ExtendedSigmaProfileOfHeldHolds) :
    ExtendedCertificateHypothesis → WeakPeriodicSimilarityProfileExists := by
  intro h
  obtain ⟨k, d, hd⟩ := h
  exact extended_normal_orbit_of_nodes hProj hTest hGraph hRead hProp hDense hTrans hFix hRow
    hHeldZero hHeldAdj hEnergy hGradInv hFree hLocal hEquiv hPert hPeriod hSliceSup hSlice hProd
    hProdPair hProdSub hSpace hTime hLoc hConv hInv hConvCont hData hDataCont hCoer hFrozen hSup
    hCpt hBord hMetric hMaps hContr hUniq hLim hMult hAdjPair hAdj hStiff hZero hWeak hNonzero
    hSigma d.withUnitWeight.atProfile (hAt (hUnit hd)) rfl rfl rfl rfl

end Breakdown.Cert
