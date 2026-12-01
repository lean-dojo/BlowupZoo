/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedNodes
public import NavierStokes.Unforced.Cert.HeldExistsUnique
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Sums

/-!
# One held solution at each parameter of an extended certificate

At a fixed parameter `q`, the fixed point argument solves the perturbation equation with extra
forces of unknown multipliers `κ` and the pin values held at their targets. The main result is
`Breakdown.Cert.extendedHeldExistsUniqueHolds_of`: if seven propositions of the folder hold, a
normalized extended certificate has exactly one held solution `(f, κ)` at each `q` of its parameter
set. So `κ` is a function of `q`, and `NavierStokes.Unforced.Cert.ExtendedMain` uses the theorem.

## Motivation

At a fixed parameter `q` the fixed point argument solves the equation for the perturbation with
`k` extra forces, whose multipliers `κ` are unknowns, and with the `k` pin values held at their
targets. Is there exactly one small symmetric solution? If so, `κ` is a function of `q`, and the
last step can look for a zero of it. This module answers yes for a normalized extended
certificate. It serves the fixed point argument that leads from an extended certificate to a
weak profile (question `unforced`); the chains certificate and cell reach it.

## The idea

Write `P = d.period q`. A held solution at `q` is a pair `(f, κ)` of a symmetric right side `f`
and multipliers `κ` such that `u = freeInv P f` solves
`f + convection u + Σ κᵢ actuatorᵢ + productH u u + defect = 0`, has the pin values
`targetGap q`, weighted size at most `2ε` and gradient supremum at most `M`. The step
`heldStep q` sends `(u, κ)` to `(freeInv P f', κ')`, where `(f', κ')` is the inverse of the
bordered operator applied to `(-defect - productH u u, targetGap q)`. A point of the closed set
`heldSet` is fixed by the step exactly when it is `(freeInv P f, κ)` for a held solution
`(f, κ)`. The step maps the set to itself and contracts the distance `heldDist`, so the
contraction principle with two distances gives one fixed point. The bordered operator is
injective on symmetric right sides, so uniqueness of `(u, κ)` gives uniqueness of `(f, κ)`.

## Main results

* **all** `Breakdown.Cert.extendedHeldExistsUniqueHolds_of`: the proposition
  `ExtendedHeldExistsUniqueHolds`. For every normalized extended certificate `d`
  (`IsNormalExtendedCertificate`) and every `q` in `d.params` there is a pair `(f, κ)` with
  `d.IsHeldSolution q f κ`, and every held solution at `q` is equal to it. Hypotheses:
  `ContractionFixedPointHolds`, `ExtendedHeldMetricHolds`, `ExtendedHeldMapsToHolds`,
  `ExtendedHeldContractsHolds`, `ExtendedBorderedInvertibleHolds`, `FreeEquivariantHolds`,
  `ExtendedInvarianceHolds`.
* **all** `Breakdown.Cert.Internal.ExtendedHeldExistsUnique.solution_of_fixed`: a fixed point
  `x` of `d.heldStep q` in `heldSet` gives the held solution
  `((borderedInv (d.heldRight q x.1)).1, x.2)`. Hypotheses:
  `ExtendedBorderedInvertibleHolds`, `ExtendedInvarianceHolds`.
* **all** `Breakdown.Cert.Internal.ExtendedHeldExistsUnique.inv_of_solution`: for a held
  solution `(f, κ)` the pair `(freeInv P f, κ)` is in `heldSet`, and the inverse of the bordered
  operator sends `d.heldRight q (freeInv P f)` to `(f, κ)`. Hypotheses: the same two and
  `FreeEquivariantHolds`.
* **all** `Breakdown.Cert.Internal.ExtendedHeldExistsUnique.fixed_of_solution`: if the inverse
  of the bordered operator sends `d.heldRight q (freeInv P f)` to `(f, κ)`, then
  `(freeInv P f, κ)` is a fixed point of `d.heldStep q`.
* **all** `Breakdown.Cert.Internal.ExtendedHeldExistsUnique.zero_mem_heldSet`: the pair `(0, 0)`
  is in `heldSet`, so the set is not empty.

The other nine public declarations unfold `heldRight` and `heldStep`, show that the right side
of the step is symmetric, and pass between the equation of a held solution and the equation
`bordered (f, κ) = d.heldRight q u`.

## Relations

The propositions are stated in `NavierStokes.Unforced.Cert.Nodes` and
`NavierStokes.Unforced.Cert.ExtendedNodes`. The module follows
`NavierStokes.Unforced.Cert.HeldExistsUnique`, the same statement for the first form of a
certificate, and reuses its lemmas through `Breakdown.ExtendedCertificateData.toCertificateData`.
`Breakdown.extended_certificate_orbit_proved` of `NavierStokes.Unforced.Cert.ExtendedMain`
passes the theorem to `Breakdown.Cert.extended_certificate_orbit_of_nodes`, where it gives the
continuity of the multiplier and the parameter at which the multiplier vanishes.

## What stays open

The seven propositions are hypotheses here; other modules prove them, the invertibility of the
bordered operator from the coercive clause of the certificate. The statement is about data that
satisfy `IsNormalExtendedCertificate`; the library contains no such data.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.ExtendedHeldExistsUnique

open Internal.HeldExistsUnique

theorem heldRight_fst {k : ℕ} (d : ExtendedCertificateData k) (q : Fin k → ℝ) (u : XX) :
    (d.heldRight q u).1 = -(d.defectH q) - productH u u := rfl

theorem heldRight_snd {k : ℕ} (d : ExtendedCertificateData k) (q : Fin k → ℝ) (u : XX) :
    (d.heldRight q u).2 = d.targetGap q := rfl

theorem heldStep_fst {k : ℕ} (d : ExtendedCertificateData k) (q : Fin k → ℝ)
    (x : XX × (Fin k → ℝ)) :
    (d.heldStep q x).1 =
      freeInv (d.period q) (borderedInv d.toCertificateData q (d.heldRight q x.1)).1 := rfl

theorem heldStep_snd {k : ℕ} (d : ExtendedCertificateData k) (q : Fin k → ℝ)
    (x : XX × (Fin k → ℝ)) :
    (d.heldStep q x).2 = (borderedInv d.toCertificateData q (d.heldRight q x.1)).2 := rfl

theorem heldStep_mk {k : ℕ} (d : ExtendedCertificateData k) (q : Fin k → ℝ) (u : XX)
    (κ : Fin k → ℝ) :
    d.heldStep q (u, κ) =
      (freeInv (d.period q) (borderedInv d.toCertificateData q (d.heldRight q u)).1,
        (borderedInv d.toCertificateData q (d.heldRight q u)).2) := rfl

theorem heldRight_mem {k : ℕ} (d : ExtendedCertificateData k) (hd : IsExtendedCertificate d)
    (h7 : ExtendedInvarianceHolds) (q : Fin k → ℝ) (hq : q ∈ d.params) (u : XX)
    (hu : gradCLM u ∈ invariantHH d.symmetries) :
    (d.heldRight q u).1 ∈ invariantHH d.symmetries := by
  have hI := h7 d hd q hq
  exact Submodule.sub_mem _ (Submodule.neg_mem _ hI.2.2) (hI.1 u hu).2

theorem borderedInv_apply {k : ℕ} (d : ExtendedCertificateData k)
    (hd : IsNormalExtendedCertificate d) (h5 : ExtendedBorderedInvertibleHolds) (q : Fin k → ℝ)
    (hq : q ∈ d.params) (y : HH × (Fin k → ℝ)) (hy : y.1 ∈ invariantHH d.symmetries) :
    (borderedInv d.toCertificateData q y).1 ∈ invariantHH d.symmetries ∧
      bordered d.toCertificateData q (borderedInv d.toCertificateData q y) = y :=
  borderedInv_spec d.toCertificateData q (h5 d hd q hq).1 y hy

/-- If the inverse of the bordered operator sends `d.heldRight q (freeInv P f)` to `(f, κ)`, then
`(freeInv P f, κ)` is a fixed point of `d.heldStep q`. Here `P = d.period q`, and the inverse is
`borderedInv d.toCertificateData q`. -/
theorem fixed_of_solution {k : ℕ} (d : ExtendedCertificateData k) (q : Fin k → ℝ) (f : HH)
    (κ : Fin k → ℝ)
    (hB : borderedInv d.toCertificateData q (d.heldRight q (freeInv (d.period q) f)) = (f, κ)) :
    d.heldStep q (freeInv (d.period q) f, κ) = (freeInv (d.period q) f, κ) := by
  have h := congrArg (fun z : HH × (Fin k → ℝ) => (freeInv (d.period q) z.1, z.2)) hB
  exact (heldStep_mk d q _ κ).trans h

theorem bordered_of_solution {k : ℕ} (d : ExtendedCertificateData k) (q : Fin k → ℝ) (f : HH)
    (κ : Fin k → ℝ) (hsol : d.IsHeldSolution q f κ) :
    bordered d.toCertificateData q (f, κ) = d.heldRight q (freeInv (d.period q) f) := by
  have hs : f + convection d.toCertificateData q (freeInv (d.period q) f)
      + actuatorH d.toCertificateData κ
      - (-(d.defectH q) - productH (freeInv (d.period q) f) (freeInv (d.period q) f)) =
      f + convection d.toCertificateData q (freeInv (d.period q) f)
        + actuatorH d.toCertificateData κ
        + productH (freeInv (d.period q) f) (freeInv (d.period q) f) + d.defectH q := by
    abel
  have h1 := (bordered_fst d.toCertificateData q (f, κ)).trans
    ((sub_eq_zero.mp (hs.trans hsol.equation)).trans (heldRight_fst d q _).symm)
  have h2 := (bordered_apply_snd d.toCertificateData q (f, κ)).trans
    (hsol.pins.trans (heldRight_snd d q (freeInv (d.period q) f)).symm)
  exact Prod.ext h1 h2

/-- For an extended certificate `d`, the pair `(0, 0)` is in `heldSet d.toCertificateData`, so the
set is not empty. -/
theorem zero_mem_heldSet {k : ℕ} (d : ExtendedCertificateData k) (hd : IsExtendedCertificate d) :
    ((0 : XX), (0 : Fin k → ℝ)) ∈ heldSet d.toCertificateData := by
  have h0 : sizeZ d.weightFn (0 : XX) (0 : Fin k → ℝ) = 0 := by
    unfold sizeZ
    rw [energyW_zero]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.map_zero]
    exact Submodule.zero_mem _
  · change sizeZ d.weightFn (0 : XX) (0 : Fin k → ℝ) ≤ 2 * d.sizeBound
    rw [h0]
    linarith [hd.sizeBound_nonneg]
  · rw [supGrad_zero]
    exact bot_le

theorem solution_of_eqs {k : ℕ} (d : ExtendedCertificateData k) (q : Fin k → ℝ)
    (z : HH × (Fin k → ℝ)) (u : XX) (κ : Fin k → ℝ) (hu : freeInv (d.period q) z.1 = u)
    (hκ : z.2 = κ) (hinv : z.1 ∈ invariantHH d.symmetries)
    (hbord : bordered d.toCertificateData q z = d.heldRight q u)
    (hsz : sizeZ d.weightFn u κ ≤ 2 * d.sizeBound)
    (hsup : supGrad u ≤ ENNReal.ofReal d.supBound) :
    d.IsHeldSolution q z.1 κ := by
  subst hu
  subst hκ
  have h := (bordered_fst d.toCertificateData q z).symm.trans
    ((congrArg Prod.fst hbord).trans (heldRight_fst d q _))
  have h' := (bordered_apply_snd d.toCertificateData q z).symm.trans
    ((congrArg Prod.snd hbord).trans (heldRight_snd d q _))
  exact ⟨hinv, add_eq_zero_of_eq_neg_sub h, h', hsz, hsup⟩

/-- If `ExtendedBorderedInvertibleHolds` and `ExtendedInvarianceHolds` hold, a fixed point `x` of
`d.heldStep q` in `heldSet` gives a held solution at `q`. For a normalized extended certificate `d`
and a parameter `q` of `d`, the held solution is `((borderedInv d.toCertificateData q (d.heldRight q
x.1)).1, x.2)`. -/
theorem solution_of_fixed {k : ℕ} (d : ExtendedCertificateData k)
    (hd : IsNormalExtendedCertificate d) (h5 : ExtendedBorderedInvertibleHolds)
    (h7 : ExtendedInvarianceHolds) (q : Fin k → ℝ) (hq : q ∈ d.params) (x : XX × (Fin k → ℝ))
    (hxS : x ∈ heldSet d.toCertificateData) (hfix : d.heldStep q x = x) :
    d.IsHeldSolution q (borderedInv d.toCertificateData q (d.heldRight q x.1)).1 x.2 := by
  have hB := borderedInv_apply d hd h5 q hq (d.heldRight q x.1)
    (heldRight_mem d hd.certificate h7 q hq x.1 hxS.1)
  have hu : freeInv (d.period q) (borderedInv d.toCertificateData q (d.heldRight q x.1)).1 = x.1 :=
    (heldStep_fst d q x).symm.trans (congrArg Prod.fst hfix)
  have hκ : (borderedInv d.toCertificateData q (d.heldRight q x.1)).2 = x.2 :=
    (heldStep_snd d q x).symm.trans (congrArg Prod.snd hfix)
  exact solution_of_eqs d q _ x.1 x.2 hu hκ hB.1 hB.2 hxS.2.1 hxS.2.2

/-- If three propositions hold, a held solution `(f, κ)` at `q` gives the point `(freeInv P f, κ)`
of `heldSet`, with `P = d.period q`. The inverse `borderedInv d.toCertificateData q` of the bordered
operator sends `d.heldRight q (freeInv P f)` to `(f, κ)`. The propositions are
`ExtendedBorderedInvertibleHolds`, `FreeEquivariantHolds` and `ExtendedInvarianceHolds`, and `d` is
a normalized extended certificate with the parameter `q`. -/
theorem inv_of_solution {k : ℕ} (d : ExtendedCertificateData k)
    (hd : IsNormalExtendedCertificate d) (h5 : ExtendedBorderedInvertibleHolds)
    (h6 : FreeEquivariantHolds) (h7 : ExtendedInvarianceHolds) (q : Fin k → ℝ)
    (hq : q ∈ d.params) (f : HH) (κ : Fin k → ℝ) (hsol : d.IsHeldSolution q f κ) :
    (freeInv (d.period q) f, κ) ∈ heldSet d.toCertificateData ∧
      borderedInv d.toCertificateData q (d.heldRight q (freeInv (d.period q) f)) = (f, κ) := by
  have hg : gradCLM (freeInv (d.period q) f) ∈ invariantHH d.symmetries :=
    h6 d.symmetries (d.period q) (hd.certificate.period_pos q hq) f hsol.invariant
  have hmem : (freeInv (d.period q) f, κ) ∈ heldSet d.toCertificateData :=
    ⟨hg, hsol.size, hsol.sup⟩
  have hB := borderedInv_apply d hd h5 q hq _ (heldRight_mem d hd.certificate h7 q hq _ hg)
  exact ⟨hmem, (h5 d hd q hq).2 _ _ hB.1 hsol.invariant
    (hB.2.trans (bordered_of_solution d q f κ hsol).symm)⟩

end Internal.ExtendedHeldExistsUnique

open Internal.ExtendedHeldExistsUnique in
/-- At each parameter of a normalized extended certificate there is exactly one held solution. If
`ContractionFixedPointHolds`, `ExtendedHeldMetricHolds`, `ExtendedHeldMapsToHolds`,
`ExtendedHeldContractsHolds`, `ExtendedBorderedInvertibleHolds`, `FreeEquivariantHolds` and
`ExtendedInvarianceHolds` hold, then `ExtendedHeldExistsUniqueHolds`: for every `q` of the parameter
set there is `(f, κ)` with `d.IsHeldSolution q f κ`, and every held solution at `q` equals it. The
proof applies the contraction principle to the step `d.heldStep q` on `heldSet` with the distance
`heldDist`; `solution_of_fixed` turns the fixed point into a held solution, and `inv_of_solution`
with `fixed_of_solution` turns a held solution into a fixed point, which gives uniqueness. -/
theorem extendedHeldExistsUniqueHolds_of (h1 : ContractionFixedPointHolds)
    (h2 : ExtendedHeldMetricHolds) (h3 : ExtendedHeldMapsToHolds)
    (h4 : ExtendedHeldContractsHolds) (h5 : ExtendedBorderedInvertibleHolds)
    (h6 : FreeEquivariantHolds) (h7 : ExtendedInvarianceHolds) :
    ExtendedHeldExistsUniqueHolds := by
  intro k d hd q hq
  have hm := h2 d hd.certificate
  have hc := hm.2.1
  have hθ := h4 d hd q hq
  have hfp := h1 (heldSet d.toCertificateData) (heldDist d.toCertificateData) (d.heldStep q)
    hc.choose hθ.choose hm.1 ⟨_, zero_mem_heldSet d hd.certificate⟩ (h3 d hd q hq)
    hc.choose_spec.1 hθ.choose_spec.1 hc.choose_spec.2 hm.2.2.1 hm.2.2.2 hθ.choose_spec.2
  have hx := hfp.choose_spec
  refine ⟨_, _, solution_of_fixed d hd h5 h7 q hq hfp.choose hx.1 hx.2.1, ?_⟩
  intro f' κ' hsol
  have hI := inv_of_solution d hd h5 h6 h7 q hq f' κ' hsol
  have he := hx.2.2 _ hI.1 (fixed_of_solution d q f' κ' hI.2)
  have e1 : freeInv (d.period q) f' = hfp.choose.1 := congrArg Prod.fst he
  have e2 : κ' = hfp.choose.2 := congrArg Prod.snd he
  have e3 : (borderedInv d.toCertificateData q (d.heldRight q (freeInv (d.period q) f'))).1 = f' :=
    congrArg Prod.fst hI.2
  have e4 := congrArg (fun u => (borderedInv d.toCertificateData q (d.heldRight q u)).1) e1
  exact ⟨e3.symm.trans e4, e2⟩

end Breakdown.Cert
