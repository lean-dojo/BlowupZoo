/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveTestDensityCurlApproxProjection
public import NavierStokes.Unforced.Cert.CoerciveTestDensityCurlApproxOrthogonal
public import NavierStokes.Unforced.Cert.CoerciveTestDensityCurlApproxMollify
public import NavierStokes.Unforced.Cert.CoerciveTestDensityCurlApproxBound
import PDE.Analysis.Topology.Limits

/-!
# Mollified test fields that approximate a solenoidal part and the curl of the field

Test fields that converge in `L²` to the solenoidal part of a field need not have converging curls,
and a mollification in space corrects this. `Breakdown.Coercive.exists_solenoidalPart_approx_core`
shows that a `C¹` time periodic `F` that vanishes for `|y| > R` has a solenoidal part `Q'` and
periodic test fields `ψₙ` with `ψₙ → Q'` and `curl ψₙ → curl F` in `L²` over one period.
`NavierStokes.Unforced.Cert.CoerciveTestDensityCurl` uses it to prove `CurlGraphDensityHolds`.

## Motivation

A sequence of test fields that converges in `L²` to the solenoidal part of a field need not
have converging curls. This module corrects the sequence by a mollification in space and so
gives the approximation that the proposition `CurlGraphDensityHolds` asks for. It serves the
coercive estimate of a certificate (question `unforced`), in the chains coercive and cell.

## The idea

Let `Q` be the projection of `F` onto the closure of the divergence-free test fields, and let
`φₙ` be test fields with `φₙ → Q` in `L²` over one period. Mollify in space with a kernel
`ρₖ` supported in the ball of radius `1/(k + 1)`. The field `ρₖ * φₙ` is again a
divergence-free test field. Mollification does not increase the `L²` norm, and the curl of a
mollified field is bounded in `L²` by a constant `Cₖ` times the norm of the field. The curl
of `ρₖ * Q` equals the curl of `ρₖ * F`, and `curl (ρₖ * F) → curl F` because `F` is
continuously differentiable with bounded support in space. Choose `n(k)` with
`Cₖ ‖φ_{n(k)} - Q‖² ≤ 1/(k + 1)`. Then `ψₖ = ρₖ * φ_{n(k)}` converges to `Q`, and its curl
converges to the curl of `F`.

## Main results

* **general lemma** `Breakdown.Coercive.exists_solenoidalPart_approx_core`: let `F` be continuously
  differentiable in `(σ, y)`, of period one in `σ` and zero for `|y| > R`. Then `F` has a
  solenoidal part `Q'` and there are periodic test fields `ψₙ` such that the integrals over
  one period of `|ψₙ - Q'|²` and of `|curl ψₙ - curl F|²` tend to zero.
* **general lemma** `Breakdown.Coercive.Internal.CurlGraphMollify.moll_tendsto_of_seq`: if `Q` is
  square integrable over a period and is a limit in `L²` of periodic test fields, then the
  mollifications `moll k Q` converge to `Q` in `L²` over a period as `k` tends to infinity.

## Relations

The proof combines four modules:
`Breakdown.Coercive.Internal.CurlGraphMollify.exists_solenoidal_part_seq` of
`NavierStokes.Unforced.Cert.CoerciveTestDensityCurlApproxProjection`,
`Breakdown.Coercive.Internal.CurlGraphMollify.curl_moll_solenoidal_part` of
`NavierStokes.Unforced.Cert.CoerciveTestDensityCurlApproxOrthogonal`, the convergence lemmas
of `NavierStokes.Unforced.Cert.CoerciveTestDensityCurlApproxMollify` and the bounds of
`NavierStokes.Unforced.Cert.CoerciveTestDensityCurlApproxBound`. The result is used by
`NavierStokes.Unforced.Cert.CoerciveTestDensityCurl`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Filter Topology

noncomputable section

namespace Breakdown.Coercive

namespace Internal.CurlGraphMollify

open Internal.TestDensityProof

/-- If `Q` is square integrable over a period and a limit in `L²` of periodic test fields, the
mollifications `moll k Q` converge to `Q` in `L²` over a period. Precisely,
`∫₀¹∫ |moll k Q - Q|² → 0` as `k → ∞`, if `∫₀¹∫ |φ n - Q|² → 0` for periodic test fields `φ n`
(`IsPeriodicTestField`). -/
theorem moll_tendsto_of_seq {Q : ℝ → Space → Space}
    (hQm : MemLp (fun z : ℝ × Space => Q z.1 z.2) 2 periodMeasure)
    {φ : ℕ → ℝ → Space → Space} (hφ : ∀ n, IsPeriodicTestField (φ n))
    (hd : Tendsto (fun n => periodLIntegral (fun σ y => ‖φ n σ y - Q σ y‖ ^ 2)) atTop (nhds 0)) :
    Tendsto (fun k => periodLIntegral (fun σ y => ‖moll k Q σ y - Q σ y‖ ^ 2)) atTop (nhds 0) := by
  have hφm : ∀ n, MemLp (fun z : ℝ × Space => φ n z.1 z.2) 2 periodMeasure := fun n =>
    memLp_of_continuous (hφ n).1.continuous (hφ n).2.2.1
  have hb : ∀ n k, periodLIntegral (fun σ y => ‖moll k Q σ y - Q σ y‖ ^ 2) ≤
      6 * periodLIntegral (fun σ y => ‖φ n σ y - Q σ y‖ ^ 2) +
        4 * periodLIntegral (fun σ y => ‖moll k (φ n) σ y - φ n σ y‖ ^ 2) := by
    intro n k
    have t1 := periodLIntegral_tri (aestronglyMeasurable_moll k hQm)
      (aestronglyMeasurable_moll k (hφm n)) hQm.aestronglyMeasurable
    have t2 := periodLIntegral_tri (aestronglyMeasurable_moll k (hφm n)) (hφm n).aestronglyMeasurable hQm.aestronglyMeasurable
    have t3 := moll_sub_le k hQm (hφm n)
    rw [periodLIntegral_sub_comm Q (φ n)] at t3
    calc _ ≤ _ := t1
      _ ≤ 2 * periodLIntegral (fun σ y => ‖φ n σ y - Q σ y‖ ^ 2) +
          2 * (2 * periodLIntegral (fun σ y => ‖moll k (φ n) σ y - φ n σ y‖ ^ 2) +
            2 * periodLIntegral (fun σ y => ‖φ n σ y - Q σ y‖ ^ 2)) := by gcongr
      _ = _ := by ring
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h6 : Tendsto (fun n => 6 * periodLIntegral (fun σ y => ‖φ n σ y - Q σ y‖ ^ 2)) atTop
      (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul hd (Or.inr ENNReal.ofNat_ne_top)
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 h6) _ hε2).exists
  have h4 : Tendsto (fun k => 4 * periodLIntegral (fun σ y => ‖moll k (φ n) σ y - φ n σ y‖ ^ 2))
      atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (moll_tendsto_of_continuous (hφ n).1.continuous (hφ n).2.2.1) (Or.inr ENNReal.ofNat_ne_top)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h4) _ hε2] with k hk
  calc _ ≤ _ := hb n k
    _ ≤ ε / 2 + ε / 2 := add_le_add hn hk
    _ = ε := ENNReal.add_halves ε

end Internal.CurlGraphMollify

open Internal.TestDensityProof Internal.CurlGraphMollify in
/-- A `C¹` field `F` of bounded support in space has a solenoidal part `Q'` and test fields
`ψₙ → Q'` with `curl ψₙ → curl F`. Here `F` is `C¹` in `(σ, y)`, time periodic and zero for
`|y| > R`, and both limits are in `L²` over one period. The proof mollifies in space test fields
`φₙ → Q'`: it takes `ψₖ = moll k (φ (n k))` with `Cₖ ‖φ_{n(k)} - Q'‖² ≤ 1/(k + 1)`, where `Cₖ`
bounds the curl of a mollified field, and `curl (moll k Q')` is `curl (moll k F)` almost everywhere,
which converges to `curl F`. -/
theorem exists_solenoidalPart_approx_core (F : ℝ → Space → Space)
    (hF : ContDiff ℝ 1 (fun z : ℝ × Space => F z.1 z.2)) (hp : IsTimePeriodic F)
    (hR : ∃ R, ∀ σ y, R < ‖y‖ → F σ y = 0) :
    ∃ Q' : ℝ → Space → Space, IsSolenoidalPartOf F Q' ∧
      ∃ ψ : ℕ → ℝ → Space → Space, (∀ n, IsPeriodicTestField (ψ n)) ∧
        Tendsto (fun n => periodLIntegral (fun σ y => ‖ψ n σ y - Q' σ y‖ ^ 2)) atTop (nhds 0) ∧
        Tendsto (fun n => periodLIntegral (fun σ y =>
            ‖curlVec (fderiv ℝ (ψ n σ) y) - curlVec (fderiv ℝ (F σ) y)‖ ^ 2)) atTop (nhds 0) := by
  have hFm := memLp_of_continuous hF.continuous hR
  obtain ⟨Q, hQ, φ, hφ, hd⟩ :=
    exists_solenoidal_part_seq F hF.continuous.aestronglyMeasurable hp hFm
  have hQm : MemLp (fun z : ℝ × Space => Q z.1 z.2) 2 periodMeasure := memLp_of hQ.1 hQ.2.2.1
  have hφm : ∀ n, MemLp (fun z : ℝ × Space => φ n z.1 z.2) 2 periodMeasure := fun n =>
    memLp_of_continuous (hφ n).1.continuous (hφ n).2.2.1
  have ha := moll_tendsto_of_seq hQm hφ hd
  have hbF := curl_moll_tendsto hF hR
  choose C hCt hC using curl_moll_sub_le
  have hn : ∀ k, ∃ n, C k * periodLIntegral (fun σ y => ‖φ n σ y - Q σ y‖ ^ 2) ≤
      (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ ∧
      periodLIntegral (fun σ y => ‖φ n σ y - Q σ y‖ ^ 2) ≤ (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
    intro k
    have hpos : (0 : ℝ≥0∞) < (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
    have hc : Tendsto (fun n => C k * periodLIntegral (fun σ y => ‖φ n σ y - Q σ y‖ ^ 2)) atTop
        (nhds 0) := by
      simpa using ENNReal.Tendsto.const_mul hd (Or.inr (hCt k))
    exact (((ENNReal.tendsto_nhds_zero.1 hc) _ hpos).and
      ((ENNReal.tendsto_nhds_zero.1 hd) _ hpos)).exists
  choose n hn1 hn2 using hn
  refine ⟨Q, hQ, fun k => moll k (φ (n k)), fun k => isPeriodicTestField_moll k (hφ _), ?_, ?_⟩
  · have hup : Tendsto (fun k : ℕ => 2 * (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ +
        2 * periodLIntegral (fun σ y => ‖moll k Q σ y - Q σ y‖ ^ 2)) atTop (nhds 0) := by
      simpa using (ENNReal.Tendsto.const_mul ennreal_tendsto_inv_nat_succ (Or.inr ENNReal.ofNat_ne_top)).add
        (ENNReal.Tendsto.const_mul ha (Or.inr ENNReal.ofNat_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => zero_le)
      (fun k => ?_)
    have t1 := periodLIntegral_tri (aestronglyMeasurable_moll k (hφm (n k)))
      (aestronglyMeasurable_moll k hQm) hQm.aestronglyMeasurable
    have t2 := moll_sub_le k (hφm (n k)) hQm
    calc _ ≤ _ := t1
      _ ≤ _ := by gcongr; exact t2.trans (hn2 k)
  · have hup : Tendsto (fun k : ℕ => 2 * (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ +
        2 * periodLIntegral (fun σ y =>
          ‖curlVec (fderiv ℝ (moll k F σ) y) - curlVec (fderiv ℝ (F σ) y)‖ ^ 2)) atTop
          (nhds 0) := by
      simpa using (ENNReal.Tendsto.const_mul ennreal_tendsto_inv_nat_succ (Or.inr ENNReal.ofNat_ne_top)).add
        (ENNReal.Tendsto.const_mul hbF (Or.inr ENNReal.ofNat_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => zero_le)
      (fun k => ?_)
    have t1 := periodLIntegral_tri (u := fun σ y => curlVec (fderiv ℝ (moll k (φ (n k)) σ) y))
      (v := fun σ y => curlVec (fderiv ℝ (moll k Q σ) y)) (w := fun σ y => curlVec (fderiv ℝ (F σ) y))
      (aestronglyMeasurable_curl_moll k (hφm (n k)))
      (aestronglyMeasurable_curl_moll k hQm) (aestronglyMeasurable_curl_of_contDiff hF)
    have t2 := hC k _ _ (hφm (n k)) hQm
    have t3 : periodLIntegral (fun σ y =>
        ‖curlVec (fderiv ℝ (moll k Q σ) y) - curlVec (fderiv ℝ (F σ) y)‖ ^ 2) =
        periodLIntegral (fun σ y =>
          ‖curlVec (fderiv ℝ (moll k F σ) y) - curlVec (fderiv ℝ (F σ) y)‖ ^ 2) := by
      refine periodLIntegral_congr_ae ?_
      filter_upwards [curl_moll_solenoidal_part hF hp hR hQ k] with z hz
      rw [hz]
    calc _ ≤ _ := t1
      _ ≤ _ := by
        rw [t3]
        gcongr
        exact t2.trans (hn1 k)

end Breakdown.Coercive
