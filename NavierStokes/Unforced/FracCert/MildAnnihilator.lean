/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StMildProfile
public import NavierStokes.Unforced.Frac.NNicePairing
public import NavierStokes.Unforced.Frac.NNiceField
public import NavierStokes.Unforced.Frac.NNiceDense
public import NavierStokes.Unforced.Frac.RMildOfWeakHeat
public import NavierStokes.Unforced.Frac.RHeat
public import NavierStokes.Unforced.FreqTr.Realization
public import NavierStokes.Unforced.FreqTr.BilinTestFormula
public import NavierStokes.Unforced.FreqTr.VelocityExists
public import NavierStokes.Unforced.Weak.PairingVelocity
public import PDE.Analysis.Complex.Definitions

/-!
# An element of the space `X` that pairs to zero with every nice field is zero

## Motivation

The mild form of a weak rotating profile is proved by pairing both sides with nice fields. To
conclude an identity in the Hilbert space `X` one needs that nice fields separate its points.
This module proves it. It serves the step "a weak rotating profile is a profile" of the
analogue with fractional dissipation (question `unforced`).

## The idea

For a nice field `φ` and `x` in `X`, `⟨x, embed φ⟩ = ∫ ⟨velocity x, -Δφ⟩`: this holds on the
span of test fields by integration by parts and extends by continuity, because `-Δφ` is in
`L^{6/5}` and the velocity is in `L⁶`. Since `-Δφ` is again a nice field, a `z` that pairs to
zero with all nice fields is orthogonal to `embed φ` for every nice `φ`. For `τ > 0` the
element `e^{-τ(-Δ)^α} z`, with the fixed exponent `α = 9/8`, is a limit of embedded nice fields,
so `⟨z, e^{-τ(-Δ)^α} z⟩ = 0`. Letting `τ → 0` gives `⟨z, z⟩ = 0`.

## Main results

* **all** `Breakdown.FracCert.niceAnnihilator`: if `z` in `X` satisfies
  `∫ ⟨velocity z, φ⟩ = 0` for every nice field `φ`, then `z = 0` (`NiceAnnihilatorStatement`).
* **all** `Breakdown.FracCert.Internal.MildAnnihilator.inner_embed_nice`: for `x` in `X` and a
  nice field `φ`, `⟨x, embedX φ⟩ = ∫ ⟨velocity x, negSsp φ⟩`, where `negSsp φ = -Δφ`.

## Relations

The proposition is defined in `NavierStokes.Unforced.FracCert.StMildProfile`. The proof uses
the properties of nice fields (`Breakdown.Freq.niceFieldProps`), the density of nice fields in
the graph of the fractional power (`NavierStokes.Unforced.Frac.NNiceDense`), the fractional
heat semigroup (`NavierStokes.Unforced.Frac.RHeat`) and the pairing of
`NavierStokes.Unforced.Weak.PairingVelocity`. `NavierStokes.Unforced.FracCert.Main` passes the
theorem to `Breakdown.FracCert.mildOfWeakProfile_of`.

## What stays open

Nothing: the statement is proved for all elements of `X`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq

namespace Internal.MildAnnihilator

open Freq.Internal.VelocityInjective in
theorem inner_embed_nice (x : X) {φ : Space → Space} (hφ : IsNiceField φ) :
    inner ℝ x (embedX φ) = ∫ y, inner ℝ ((velocity x : Space → Space) y) (negSsp φ y) := by
  have hN := niceFieldProps (9 / 8) (by norm_num) (by norm_num)
  obtain ⟨-, hφd, hψn, -, -⟩ := hN φ hφ
  obtain ⟨⟨S, hS⟩, -, -, -, -⟩ := hN _ hψn
  have hG : MemLp (negSsp φ) (6 / 5) volume := by rw [← hS]; exact S.memLp (6 / 5) (by norm_num) volume
  have hE : PairingEmbed := pairingEmbed embedNormLinear_holds.1 embedNormLinear_holds.2
  have hspec : VelocitySpec velocity :=
    Freq.velocity_spec velocity_holds
  let P := (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).lpPairing (volume : Measure Space) 6 (6 / 5)
  have hpair : ∀ y : X, ∫ z, inner ℝ ((velocity y : Space → Space) z) (negSsp φ z) =
      P (velocity y) (hG.toLp _) :=
    fun y => WeakProfile.Internal.PairingVelocity.pairing_eq_lp φ hG y
  have heq : (fun y : X => inner ℝ y (embedX φ)) = fun y => P (velocity y) (hG.toLp _) := by
    apply Continuous.ext_on testDense_holds.2 (by fun_prop)
      ((P.flip (hG.toLp _)).continuous.comp velocity.continuous)
    intro y hy
    obtain ⟨ψ, hψ, rfl⟩ := testSpan_holds y hy
    show inner ℝ (embedX ψ) (embedX φ) = P (velocity (embedX ψ)) (hG.toLp _)
    have hψd : IsDecayField ψ := isDecayField_of_isTestField hψ
    rw [hE _ _ hψd hφd, nicePairingByParts _ _ hψd hφ, ← hpair]
    unfold fieldPairing
    apply integral_congr_ae
    filter_upwards [(hspec ψ hψ) ▸ Freq.Internal.VelocityInjective.toLp6_test ψ hψ] with z hz
    rw [hz]
  rw [congrFun heq x, ← hpair]

end Internal.MildAnnihilator

open Internal.MildAnnihilator FracInternal.MildWeak in
theorem niceAnnihilator : NiceAnnihilatorStatement := by
  intro z hz
  have hα1 : (1 : ℝ) < 9 / 8 := by norm_num
  have hα2 : (9 / 8 : ℝ) < 3 / 2 := by norm_num
  have hN := niceFieldProps (9 / 8) hα1 hα2
  have h0 : ∀ φ, IsNiceField φ → inner ℝ z (embedX φ) = 0 := by
    intro φ hφ
    rw [inner_embed_nice z hφ]
    exact hz _ (hN φ hφ).2.2.1
  have hD : FracNiceGraphDense (9 / 8) := fracNiceGraphDense (9 / 8) hα1 hα2 niceEmbedSymbol
    (fun m hm => fracPower_niceField (9 / 8) hα1 hα2 m hm)
  have hH := fracHeatSemigroup (9 / 8)
  have h1 : ∀ τ : ℝ, 0 < τ → inner ℝ z (fracHeatX (9 / 8) τ z) = 0 := by
    intro τ hτ
    have hfr := isFracOf_heat (by norm_num) hH hτ z
    have hc : IsClosed {y : X | inner ℝ z y = 0} := isClosed_eq (by fun_prop) continuous_const
    have hcl : fracHeatX (9 / 8) τ z ∈ closure {y : X | inner ℝ z y = 0} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨φ, hφ, e1, -⟩ := hD _ _ hfr ε hε
      exact ⟨embedX φ, h0 φ hφ, by rw [dist_comm, dist_eq_norm]; exact e1⟩
    exact hc.closure_subset hcl
  have e : fracHeatX (9 / 8) 0 z = z := by rw [hH.1]; rfl
  have hc : Tendsto (fun τ => fracHeatX (9 / 8) τ z) (𝓝[>] 0) (𝓝 z) := by
    have h := ((hH.2.2.2.1 z 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
    simpa only [e] using h
  have hlim : Tendsto (fun τ => inner ℝ z (fracHeatX (9 / 8) τ z)) (𝓝[>] 0) (𝓝 (inner ℝ z z)) :=
    tendsto_const_nhds.inner hc
  have hev : (fun τ => inner ℝ z (fracHeatX (9 / 8) τ z)) =ᶠ[𝓝[>] 0] fun _ => (0 : ℝ) :=
    eventually_nhdsWithin_of_forall (fun τ hτ => h1 τ hτ)
  have hzz : inner ℝ z z = (0 : ℝ) := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  exact inner_self_eq_zero.1 hzz

end Breakdown.FracCert
