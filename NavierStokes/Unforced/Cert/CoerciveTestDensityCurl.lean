/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveTestDensityProof
public import NavierStokes.Unforced.Cert.CoerciveTestDensityCurlApprox

/-!
# Test fields approximate the solenoidal part of a field together with its curl

The splitting of the pairing with the multiplier field needs divergence-free test fields that
approximate the solenoidal part of a `C¹` field `F` in `L²` while their curls approximate `curl F`.
`Breakdown.Coercive.curlGraphDensityHolds_proof` proves this for a time periodic `F` of bounded
support in space and every solenoidal part `Q` of `F`: the proposition `CurlGraphDensityHolds`. The
test fields come from `Breakdown.Coercive.exists_solenoidalPart_approx_core` for one solenoidal
part, and two solenoidal parts agree almost everywhere.
`NavierStokes.Unforced.Cert.CoerciveSmoothPiecePairingSplitDensity` uses the result.

## Motivation

The splitting of the pairing with the multiplier field needs, for a continuously
differentiable right side `F`, divergence-free test fields that approximate the solenoidal
part of `F` in `L²` while their curls approximate the curl of `F`. This module proves that
statement, the proposition `CurlGraphDensityHolds`. It serves the coercive estimate of a
certificate (question `unforced`), in the chains coercive and cell.

## The idea

The module `NavierStokes.Unforced.Cert.CoerciveTestDensityCurlApprox` gives the approximating
test fields for one solenoidal part `Q'` of `F`. The solenoidal part is unique up to a null
set: the difference of two solenoidal parts is square integrable over a period and orthogonal
to all gradients of test potentials and to all divergence-free test fields, so it vanishes by
the density statement `GradSolenoidalDensityHolds`. Hence the approximation holds for every
solenoidal part `Q`.

## Main results

* **general lemma** `Breakdown.Coercive.curlGraphDensityHolds_proof`: the proposition
  `CurlGraphDensityHolds`. Let `F` be continuously differentiable in `(σ, y)`, of period one
  in `σ` and zero for `|y| > R`, and let `Q` be a solenoidal part of `F`. Then there are
  periodic test fields `ψₙ` such that the integrals over one period of `|ψₙ - Q|²` and of
  `|curl ψₙ - curl F|²` tend to zero.
* **general lemma** `Breakdown.Coercive.Internal.CurlGraphDensity.solenoidalPart_unique`: two
  solenoidal parts of one field agree almost everywhere. No hypothesis is left.
* **general lemma** `Breakdown.Coercive.Internal.CurlGraphDensity.pairing_sub`,
  `Breakdown.Coercive.Internal.CurlGraphDensity.periodLIntegral_congr`,
  `Breakdown.Coercive.Internal.CurlGraphDensity.lt_top_of_memLp`: the pairing over a period
  of a difference of two fields is the difference of the pairings;
  the integral over a period depends only on the class almost everywhere and is finite for a
  square integrable field.

And one further lemma on the derivative of a time slice.

## Relations

The module uses `Breakdown.Coercive.exists_solenoidalPart_approx_core` of
`NavierStokes.Unforced.Cert.CoerciveTestDensityCurlApprox` and
`Breakdown.Coercive.gradSolenoidalDensityHolds_proof` of
`NavierStokes.Unforced.Cert.CoerciveTestDensityProof`. The proposition
`Breakdown.Coercive.CurlGraphDensityHolds` is stated in
`NavierStokes.Unforced.Cert.CoerciveTestDensity`. The results are used by
`NavierStokes.Unforced.Cert.CoerciveSmoothPiecePairingSplitDensity`. The uniqueness lemma
also uses `Breakdown.Coercive.Internal.CurlGraphMollify.memLp_of_continuous`,
`Breakdown.Coercive.Internal.CurlGraphMollify.gradient_continuous'` and
`Breakdown.Coercive.Internal.CurlGraphMollify.gradient_bound`: a continuous field that
vanishes for `|y| > R` is square integrable over a period, and the gradient of a smooth
`q(σ, y)` is continuous and vanishes where `q` does for large `|y|`.

## What stays open

Nothing: the proposition is proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Filter Topology

noncomputable section

namespace Breakdown.Coercive

namespace Internal.CurlGraphDensity

open Internal.TestDensityProof

theorem periodLIntegral_congr {f g : ℝ → Space → ℝ}
    (h : ∀ᵐ z : ℝ × Space, f z.1 z.2 = g z.1 z.2) : periodLIntegral f = periodLIntegral g := by
  have h1 : ∀ᵐ z ∂periodMeasure, f z.1 z.2 = g z.1 z.2 := by
    rw [periodMeasure_eq]
    exact ae_restrict_of_ae h
  have h2 := Measure.ae_ae_of_ae_prod h1
  unfold periodLIntegral
  refine lintegral_congr_ae ?_
  filter_upwards [h2] with σ hσ
  refine lintegral_congr_ae ?_
  filter_upwards [hσ] with y hy
  rw [hy]

theorem lt_top_of_memLp {X : ℝ → Space → Space}
    (h : MemLp (fun z : ℝ × Space => X z.1 z.2) 2 periodMeasure) :
    periodLIntegral (fun σ y => ‖X σ y‖ ^ 2) < ⊤ := by
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  unfold periodLIntegral
  rw [← lintegral_prod _ hi.1.aemeasurable.ennreal_ofReal]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => sq_nonneg _)).1 hi.2

theorem pairing_sub {X₁ X₂ Y : ℝ → Space → Space}
    (h₁ : MemLp (fun z : ℝ × Space => X₁ z.1 z.2) 2 periodMeasure)
    (h₂ : MemLp (fun z : ℝ × Space => X₂ z.1 z.2) 2 periodMeasure)
    (hY : MemLp (fun z : ℝ × Space => Y z.1 z.2) 2 periodMeasure) :
    ∫ σ in Icc (0 : ℝ) 1, ∫ y, inner ℝ (X₁ σ y - X₂ σ y) (Y σ y) =
      (∫ σ in Icc (0 : ℝ) 1, ∫ y, inner ℝ (X₁ σ y) (Y σ y)) -
        ∫ σ in Icc (0 : ℝ) 1, ∫ y, inner ℝ (X₂ σ y) (Y σ y) := by
  have hi : ∀ {X : ℝ → Space → Space}, MemLp (fun z : ℝ × Space => X z.1 z.2) 2 periodMeasure →
      Integrable (fun z : ℝ × Space => inner ℝ (X z.1 z.2) (Y z.1 z.2)) periodMeasure := by
    intro X hX
    refine (L2.integrable_inner (𝕜 := ℝ) (toL2 X) (toL2 Y)).congr ?_
    filter_upwards [coeFn_toL2 hX, coeFn_toL2 hY] with z a b
    rw [a, b]
  have i1 := hi h₁
  have i2 := hi h₂
  have i3 : Integrable (fun z : ℝ × Space => inner ℝ (X₁ z.1 z.2 - X₂ z.1 z.2) (Y z.1 z.2))
      periodMeasure := by
    refine (i1.sub i2).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply, inner_sub_left]
  rw [← integral_prod _ i1, ← integral_prod _ i2, ← integral_prod _ i3, ← integral_sub i1 i2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [inner_sub_left]

/-- Two solenoidal parts `Q`, `Q'` of one field `F` agree almost everywhere. A solenoidal part,
`IsSolenoidalPartOf F Q`, is measurable, periodic and square integrable over a period, is orthogonal
to the gradients of periodic test potentials, and has the same pairings as `F` with divergence-free
periodic test fields. -/
theorem solenoidalPart_unique {F Q Q' : ℝ → Space → Space} (h : IsSolenoidalPartOf F Q)
    (h' : IsSolenoidalPartOf F Q') : ∀ᵐ z : ℝ × Space, Q z.1 z.2 = Q' z.1 z.2 := by
  have m1 := memLp_of h.1 h.2.2.1
  have m2 := memLp_of h'.1 h'.2.2.1
  have hD := gradSolenoidalDensityHolds_proof (fun σ y => Q σ y - Q' σ y) (h.1.sub h'.1)
    (fun σ y => by simp only [h.2.1 σ y, h'.2.1 σ y]) (lt_top_of_memLp (m1.sub m2))
    (fun q hq => by
      obtain ⟨R, hR⟩ := hq.2.2
      have hY := Breakdown.Coercive.Internal.CurlGraphMollify.memLp_of_continuous (Breakdown.Coercive.Internal.CurlGraphMollify.gradient_continuous' hq.1)
        ⟨R, fun σ y hy => Breakdown.Coercive.Internal.CurlGraphMollify.gradient_bound hR σ y hy⟩
      rw [pairing_sub m1 m2 hY, h.2.2.2.1 q hq, h'.2.2.2.1 q hq, sub_zero])
    (fun ψ hψ => by
      have hY := Breakdown.Coercive.Internal.CurlGraphMollify.memLp_of_continuous hψ.1.continuous hψ.2.2.1
      rw [pairing_sub m1 m2 hY, h.2.2.2.2 ψ hψ, h'.2.2.2.2 ψ hψ, sub_self])
  filter_upwards [hD] with z hz
  exact sub_eq_zero.1 hz

end Internal.CurlGraphDensity

open Internal.CurlGraphDensity in
/-- A solenoidal part of a `C¹` field of bounded support is a limit of test fields, with convergence
of the curls. It is the proposition `CurlGraphDensityHolds`: for `F` of class `C¹` in `(σ, y)`, time
periodic and zero for `|y| > R`, and every solenoidal part `Q` of `F`, there are periodic test
fields `ψₙ` with `∫∫ |ψₙ - Q|² → 0` and `∫∫ |curl ψₙ - curl F|² → 0` over one period. The proof
takes the test fields of `Breakdown.Coercive.exists_solenoidalPart_approx_core` for one solenoidal
part `Q'`, and `solenoidalPart_unique` gives `Q = Q'` almost everywhere. -/
theorem curlGraphDensityHolds_proof : CurlGraphDensityHolds := by
  intro F Q hF hp hR hQ
  obtain ⟨Q', hQ', ψ, hψ, h1, h2⟩ := Breakdown.Coercive.exists_solenoidalPart_approx_core F hF hp hR
  have hu := solenoidalPart_unique hQ hQ'
  refine ⟨ψ, hψ, ?_, h2⟩
  refine h1.congr fun n => (periodLIntegral_congr ?_).symm
  filter_upwards [hu] with z hz
  rw [hz]

end Breakdown.Coercive
