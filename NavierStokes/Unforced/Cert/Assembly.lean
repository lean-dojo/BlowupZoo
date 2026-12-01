/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.Nodes
public import NavierStokes.Unforced.Cert.Rescale
import PDE.Analysis.Complex.Definitions

/-!
# From a certificate to a weak profile: the nodes of the fixed point argument composed

## Motivation

How do the steps of the fixed point argument around an approximate profile fit together? This
module composes them: it takes the node propositions of the plan as hypotheses, each with the
nodes it depends on, and concludes that every certificate gives a weak profile, which is the
conclusion of the certificate chain (question `unforced`).

## The idea

The proof is bookkeeping: it feeds the node propositions into each other in the order of their
dependencies. The plan behind this order is the following. A propagator gives the solution
operator of the free linear problem; the coercive clause and a compactness argument make the
linearized problem with `k` extra forces and `k` pin conditions invertible; the frozen form
bounds the supremum in time of the gradient norm, which controls the quadratic term. A
contraction then gives, for each parameter `p` of the box, one solution with multipliers `κ`
of the extra forces. The multipliers depend continuously on `p`, and the slope and inclusion
clauses give a `p` with `d.multiplier p + κ = 0`. At that `p` the sum of the approximate
profile and the perturbation is a nonzero weak solution of the profile equations in the time
`σ = s/P`, and a rescaling of time gives a weak profile.

## Main results

* **all** `Breakdown.Cert.certificate_orbit_of_nodes`: if the 43 node hypotheses hold, then for
  every `k` and all data `d : CertificateData k` with `IsCertificate d`, the proposition
  `WeakPeriodicSimilarityProfileExists` holds. Seven hypotheses are node propositions
  (`ProjectionHolds`, `TestPairingHolds`, `GraphClosedHolds`, `PropagatorBoundHolds`,
  `TestDenseHolds`, `TranslationCriterionHolds`, `ContractionFixedPointHolds`). The other 36
  are implications between node propositions, for example
  `GraphClosedHolds → ReadingExistsHolds`.

The module has this one declaration.

## Relations

The node propositions are defined in `NavierStokes.Unforced.Cert.Nodes`, on the objects of
`NavierStokes.Unforced.Cert.Basic`. The last step uses
`Breakdown.weakPeriodicSimilarityProfileExists_of_sigma` of
`NavierStokes.Unforced.Cert.Rescale`. `Breakdown.certificate_orbit_proved` of
`NavierStokes.Unforced.Cert.Main` supplies the 43 proofs; it is the proof of the headline
theorem `Breakdown.certificate_orbit`.

## What stays open

The theorem assumes the 43 nodes, which `NavierStokes.Unforced.Cert.Main` proves. Its
conclusion is for data with `IsCertificate d`; Lean proves this hypothesis for no data.
-/

@[expose] public section

namespace Breakdown.Cert

theorem certificate_orbit_of_nodes
    (hProj : ProjectionHolds) (hTest : TestPairingHolds) (hGraph : GraphClosedHolds)
    (hRead : GraphClosedHolds → ReadingExistsHolds) (hProp : PropagatorBoundHolds)
    (hDense : TestDenseHolds)
    (hTrans : TranslationCriterionHolds) (hFix : ContractionFixedPointHolds)
    (hEnergy : GraphClosedHolds → ReadingEnergyHolds)
    (hGradInv : PropagatorBoundHolds → GradInvHolds)
    (hFree : GradInvHolds → GraphClosedHolds → FreeInvHolds)
    (hLocal : PropagatorBoundHolds → GradInvHolds → FreeInvHolds → FreeEnergyLocalHolds)
    (hEquiv : PropagatorBoundHolds → GradInvHolds → FreeInvHolds → FreeEquivariantHolds)
    (hPert : PropagatorBoundHolds → GradInvHolds → FreeInvHolds → FreeEquivariantHolds → ReadingExistsHolds → ProjectionHolds →
      TestPairingHolds → FreePerturbationHolds)
    (hPeriod : PropagatorBoundHolds → GradInvHolds → FreeInvHolds → PeriodContinuityHolds)
    (hSliceSup : GraphClosedHolds → SliceSupBoundHolds)
    (hSlice : FreeEnergyLocalHolds → ReadingExistsHolds → GraphClosedHolds → GradInvHolds →
      FreeInvHolds → SliceReadingHolds)
    (hProd : SliceSupBoundHolds → ReadingExistsHolds → ReadingEnergyHolds → ProductBoundHolds)
    (hProdPair : ProductBoundHolds → ProjectionHolds → TestPairingHolds → ReadingExistsHolds →
      ProductPairingHolds)
    (hProdSub : ReadingExistsHolds → ProductBoundHolds → ProductSubHolds)
    (hConv : ReadingExistsHolds → ProjectionHolds → TestPairingHolds → ConvectionHolds)
    (hInv : ConvectionHolds → ProjectionHolds → InvarianceHolds)
    (hConvCont : ConvectionHolds → ConvectionContinuityHolds)
    (hData : ProjectionHolds → TestPairingHolds → ReadingEnergyHolds → DataHolds)
    (hDataCont : DataHolds → DataContinuityHolds)
    (hCoer : ReadingExistsHolds → ReadingEnergyHolds → FreePerturbationHolds → ConvectionHolds →
      DataHolds → TestPairingHolds → CoerciveBorderedHolds)
    (hFrozen : SliceReadingHolds → FreeEquivariantHolds → ProjectionHolds → ConvectionHolds →
      FrozenBridgeHolds)
    (hSup : FreeEnergyLocalHolds → FrozenBridgeHolds → InvarianceHolds → DataHolds →
      ReadingEnergyHolds → ConvectionHolds → FreeEquivariantHolds → SupBoundHolds)
    (hSpace : ReadingExistsHolds → GraphClosedHolds → SpaceModulusHolds)
    (hTime : PropagatorBoundHolds → GradInvHolds → FreeInvHolds → FreePerturbationHolds → ReadingExistsHolds → TimeModulusHolds)
    (hLoc : TimeModulusHolds → SpaceModulusHolds → TranslationCriterionHolds → FreeInvHolds →
      ReadingExistsHolds → ReadingEnergyHolds → LocalCompactnessHolds)
    (hCpt : LocalCompactnessHolds → ConvectionHolds → FreeInvHolds → ReadingExistsHolds →
      ConvectionCompactHolds)
    (hBord : ConvectionCompactHolds → CoerciveBorderedHolds → InvarianceHolds →
      FreeEquivariantHolds → DataHolds → FreeInvHolds → BorderedInvertibleHolds)
    (hMetric : GraphClosedHolds → ReadingEnergyHolds → HeldMetricHolds)
    (hMaps : BorderedInvertibleHolds → CoerciveBorderedHolds → SupBoundHolds → ProductBoundHolds →
      ProductPairingHolds → DataHolds → InvarianceHolds → FreeEquivariantHolds → HeldMapsToHolds)
    (hContr : BorderedInvertibleHolds → CoerciveBorderedHolds → SupBoundHolds →
      ProductBoundHolds → ProductPairingHolds → ProductSubHolds → DataHolds → InvarianceHolds →
      FreeEquivariantHolds → HeldContractsHolds)
    (hUniq : ContractionFixedPointHolds → HeldMetricHolds → HeldMapsToHolds →
      HeldContractsHolds → BorderedInvertibleHolds → FreeEquivariantHolds → InvarianceHolds →
      HeldExistsUniqueHolds)
    (hLim : PeriodContinuityHolds → LocalCompactnessHolds → ConvectionContinuityHolds →
      DataContinuityHolds → ProductPairingHolds → ProductBoundHolds → HeldMetricHolds →
      InvarianceHolds → FreeInvHolds → ConvectionHolds → DataHolds → ReadingExistsHolds →
      TestDenseHolds → HeldLimitHolds)
    (hMult : HeldLimitHolds → HeldExistsUniqueHolds → MultiplierContinuityHolds)
    (hZero : HeldExistsUniqueHolds → MultiplierContinuityHolds → ExistsZeroHeldHolds)
    (hWeak : FreePerturbationHolds → ConvectionHolds → DataHolds → ProductPairingHolds →
      ProductBoundHolds → TestPairingHolds → HeldWeakEquationHolds)
    (hNonzero : ReadingEnergyHolds → HeldNonzeroHolds)
    (hSigma : SliceReadingHolds → HeldWeakEquationHolds → HeldNonzeroHolds →
      SigmaProfileOfHeldHolds) :
    ∀ {k : ℕ} (d : CertificateData k), IsCertificate d → WeakPeriodicSimilarityProfileExists := by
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
  have c1 : ConvectionHolds := hConv r0 hProj hTest
  have c2 : InvarianceHolds := hInv c1 hProj
  have d1 : DataHolds := hData hProj hTest e1
  have b2 : CoerciveBorderedHolds := hCoer r0 e1 f4 c1 d1 hTest
  have q4 : SupBoundHolds := hSup f2 (hFrozen s1 f3 hProj c1) c2 d1 e1 c1 f3
  have l1 : LocalCompactnessHolds := hLoc (hTime hProp g1 f1 f4 r0) (hSpace r0 hGraph) hTrans f1 r0 e1
  have rs : BorderedInvertibleHolds := hBord (hCpt l1 c1 f1 r0) b2 c2 f3 d1 f1
  have m1 : HeldMetricHolds := hMetric hGraph e1
  have u1 : HeldExistsUniqueHolds := hUniq hFix m1 (hMaps rs b2 q4 p1 p2 d1 c2 f3) (hContr rs b2 q4 p1 p2 p3 d1 c2 f3)
    rs f3 c2
  have lim : HeldLimitHolds := hLim (hPeriod hProp g1 f1) l1 (hConvCont c1) (hDataCont d1) p2 p1 m1 c2 f1 c1 d1 r0 hDense
  have z1 : ExistsZeroHeldHolds := hZero u1 (hMult lim u1)
  have w1 : SigmaProfileOfHeldHolds := hSigma s1 (hWeak f4 c1 d1 p2 p1 hTest) (hNonzero e1)
  intro k d hd
  obtain ⟨p, hp, f, κ, hf, h0⟩ := z1 d hd
  obtain ⟨P, W, G, H, C, hs⟩ := w1 d hd p hp f κ hf h0
  exact weakPeriodicSimilarityProfileExists_of_sigma hs

end Breakdown.Cert
