/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.DecayStatements
public import NavierStokes.Unforced.Uniqueness.FundSolByParts
public import NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux4

/-!
# The mean value property of harmonic functions, with a mollifier

A function that is harmonic in a ball equals, at the centre, its average against a mollifier of
smaller radius. `Breakdown.FarField.harmonicMeanValue_holds` proves this proposition,
`HarmonicMeanValue`: for a smooth `g : ℝ³ → ℝ` with `Σ ∂ᵢ∂ᵢ g = 0` in `B(y, r)` and `0 < ρ < r`,
`g(y) = ∫ mollifier ρ (y - z) g(z) dz`. `NavierStokes.Unforced.CertTorus.FarFieldDecayClosed` uses
it as the hypothesis of `Breakdown.FarField.harmonicGradientBound_of_meanValue`.

## Motivation

The interior estimate for the gradient of a harmonic function rests on the mean value
property. This module proves it in the form that the library uses: a function that is
harmonic in a ball equals, at the centre, its average against a radial mollifier of smaller
radius. This is the proposition `HarmonicMeanValue`. It serves the decay of the far field in
the proof that a weak profile gives a profile, on the way from a cell system to the statement
on the torus (question `unforced`).

## The idea

Let `g` be smooth and harmonic in `B(y, r)` and let `0 < ρ < r`. Multiply `g` by a bump that
is one on the ball of radius `(ρ + r)/2`: the product `f` is smooth with compact support and
equals `g` there. A smooth function of compact support is the Newtonian potential of its
Laplacian, so `f(y) = ∫ Δf(z) N(y - z) dz`. Where `|y - z| < ρ` the Laplacian vanishes. Where
`|y - z| ≥ ρ` the kernel `N(y - z)` equals the potential of the mollifier `m_ρ` at `y - z`,
because the potential of a radial density outside its support is that of a point mass. So
`N` can be replaced by the potential of `m_ρ`. Two integrations by parts move the Laplacian
to that potential, whose Laplacian is `m_ρ`. This gives `f(y) = ∫ m_ρ(y - z) f(z) dz`, and
`f = g` on the support of `m_ρ(y - ·)`.

## Main results

* **general lemma** `Breakdown.FarField.harmonicMeanValue_holds`: the proposition
  `HarmonicMeanValue`. For a smooth `g : ℝ³ → ℝ` with `Σ ∂ᵢ∂ᵢ g = 0` in `B(y, r)`, `r > 0`, and
  `0 < ρ < r`, `g(y) = ∫ mollifier ρ (y - z) g(z) dz`.

The module has 1 private lemma, the two integrations by parts.

## Relations

`Breakdown.FarField.HarmonicMeanValue` is defined in
`NavierStokes.Unforced.CertTorus.DecayStatements`. The proof uses the Newtonian potential of
the folder `Uniqueness`: the identity `Breakdown.FundSol.potential_mollifier_eq_kernel` of
`NavierStokes.Unforced.Uniqueness.FundSolMeanValue`, and lemmas reached through the imports
`NavierStokes.Unforced.Uniqueness.FundSolByParts` and
`NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux4`. The theorem is used in
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`, as the hypothesis of
`Breakdown.FarField.harmonicGradientBound_of_meanValue`.

## What stays open

Nothing: the property is a general lemma on harmonic functions in `ℝ³`, proved as stated.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Breakdown.FarField

open Breakdown.FundSol Breakdown.FundSol.Internal

private theorem integral_mollifier_mul_eq_laplacian {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {ρ : ℝ} (hρ : 0 < ρ) (y : Space) :
    ∫ z, mollifier ρ (y - z) * f z =
      ∫ z, scalarSumSecondPartials f z * potential (mollifier ρ) (y - z) := by
  have hP : ContDiff ℝ ∞ (potential (mollifier ρ)) :=
    contDiff_potential (FundSol.contDiff_mollifier_aux ρ) (FundSol.hasCompactSupport_mollifier hρ)
  have hsub : Continuous (fun z : Space => y - z) := continuous_const.sub continuous_id
  calc ∫ z, mollifier ρ (y - z) * f z
      = ∫ z, ∑ i, f z * secondPartial (potential (mollifier ρ)) i i (y - z) := by
        congr 1; ext z
        rw [← Finset.mul_sum, mul_comm]
        congr 1
        exact (scalarSumSecondPartials_potential (FundSol.contDiff_mollifier_aux ρ)
          (FundSol.hasCompactSupport_mollifier hρ) (y - z)).symm
    _ = ∑ i, ∫ z, f z * secondPartial (potential (mollifier ρ)) i i (y - z) := by
        refine integral_finsetSum _ fun i _ => ?_
        exact integrable_mul_of_cpt hf.continuous ((FundSol.continuous_secondPartial_of_smooth hP i i).comp hsub)
          (Or.inl hc)
    _ = ∑ i, ∫ z, secondPartial f i i z * potential (mollifier ρ) (y - z) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (integral_secondPartial_mul hf hc hP y i i).symm
    _ = ∫ z, scalarSumSecondPartials f z * potential (mollifier ρ) (y - z) := by
        rw [← integral_finsetSum]
        · congr 1; ext z; rw [scalarSumSecondPartials, Finset.sum_mul]
        · intro i _
          exact integrable_mul_of_cpt (FundSol.continuous_secondPartial_of_smooth hf i i) (hP.continuous.comp hsub)
            (Or.inl (hasCompactSupport_secondPartial hf hc i i))

/-- The proposition `HarmonicMeanValue`. For a smooth `g : ℝ³ → ℝ` with `Σ ∂ᵢ∂ᵢ g = 0` in `B(y, r)`,
`r > 0`, and `0 < ρ < r`, `g(y) = ∫ mollifier ρ (y - z) g(z) dz`. -/
theorem harmonicMeanValue_holds : HarmonicMeanValue := by
  intro g y r hr hg hharm ρ hρ hρr
  let c : ContDiffBump y := ⟨(ρ + r) / 2, r + 1, by linarith, by linarith⟩
  set f : Space → ℝ := fun z => c z * g z with hfdef
  have hfs : ContDiff ℝ ∞ f := c.contDiff.mul hg
  have hfc : HasCompactSupport f := c.hasCompactSupport.mul_right
  have hfg : ∀ z ∈ ball y ((ρ + r) / 2), f z = g z := fun z hz => by
    simp only [hfdef, c.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]
  have hin : ∀ z : Space, ‖y - z‖ < ρ → z ∈ ball y ((ρ + r) / 2) := fun z hz => by
    rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith
  have hlap : ∀ z, ‖y - z‖ < ρ → scalarSumSecondPartials f z = 0 := by
    intro z hz
    have hzb := hin z hz
    have hev : f =ᶠ[𝓝 z] g := Filter.eventually_of_mem (isOpen_ball.mem_nhds hzb) hfg
    rw [scalarSumSecondPartials_congr_nhds hev]
    exact hharm z (ball_subset_ball (by linarith) hzb)
  calc g y = f y := (hfg y (mem_ball_self (by linarith))).symm
    _ = potential (scalarSumSecondPartials f) y := (potential_scalarSumSecondPartials hfs hfc y).symm
    _ = ∫ z, scalarSumSecondPartials f z * kernel (y - z) := potential_apply _ _
    _ = ∫ z, scalarSumSecondPartials f z * potential (mollifier ρ) (y - z) := by
        congr 1; ext z
        by_cases hz : ‖y - z‖ < ρ
        · rw [hlap z hz, zero_mul, zero_mul]
        · rw [potential_mollifier_eq_kernel hρ (not_lt.1 hz)]
    _ = ∫ z, mollifier ρ (y - z) * f z := (integral_mollifier_mul_eq_laplacian hfs hfc hρ y).symm
    _ = ∫ z, mollifier ρ (y - z) * g z := by
        congr 1; ext z
        by_cases hz : ‖y - z‖ < ρ
        · rw [hfg z (hin z hz)]
        · rw [mollifier_eq_zero hρ (not_lt.1 hz), zero_mul, zero_mul]

end Breakdown.FarField
