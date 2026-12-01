/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.FundSolPotential
public import NavierStokes.Unforced.Uniqueness.FundSolPointwise
public import NavierStokes.Unforced.Uniqueness.FundSolByPartsRadial

/-!
# The Newtonian potential inverts the Laplacian on smooth compactly supported functions

On smooth functions with compact support on `ℝ³`, the Newtonian potential inverts the Laplacian from
both sides. `Breakdown.FundSol.scalarSumSecondPartials_potential` says that `Δ (potential g) = g` at
every point, and `Breakdown.FundSol.potential_scalarSumSecondPartials` that the potential of `Δf` is
`f`. `NavierStokes.Unforced.Uniqueness.FundSolEnergy`,
`NavierStokes.Unforced.Uniqueness.PressureMollify` and
`NavierStokes.Unforced.CertTorus.PressureIdentification` use the first identity.

## Motivation

The pressure of a solution is recovered from the velocity through the Newtonian potential.
For that the potential must be an inverse of the Laplacian (question `unforced`). This
module proves the two identities, for the uniqueness step of the chain `space`; the folders
`CertTorus` and `FracCell` use them too.

## The idea

The Laplacian commutes with the potential, because the potential is a convolution, so one
identity implies the other. Fix a point `x` and a smooth compactly supported `g`. Subtract
`g(x)` times a radial bump that equals one at `x`. The remainder vanishes at `x`, and for
such a function the second derivatives of the potential at `x` are absolutely convergent
integrals against the second derivatives of the kernel; their trace vanishes because the
kernel is harmonic away from the origin. For the bump the potential of its Laplacian at the
centre is an explicit radial integral, equal to one.

## Main results

* **general lemma** `Breakdown.FundSol.potential_scalarSumSecondPartials`: for `f` smooth with
  compact support, the potential of `Δf` is `f` at every point.
* **general lemma** `Breakdown.FundSol.scalarSumSecondPartials_potential`: for `g` smooth with
  compact support, `Δ (potential g) = g` at every point.

Seven private lemmas carry out the steps above.

## Relations

The module uses `Breakdown.FundSol.secondPartial_potential_eq_integral` of
`NavierStokes.Unforced.Uniqueness.FundSolPointwise`, the bump of
`NavierStokes.Unforced.Uniqueness.FundSolByPartsRadial`, and
`Breakdown.FundSol.sum_kernelSecondDeriv_diag` of
`NavierStokes.Unforced.Uniqueness.FundSolKernel`. The second identity is used by
`NavierStokes.Unforced.Uniqueness.FundSolEnergy`,
`NavierStokes.Unforced.Uniqueness.PressureMollify`,
`NavierStokes.Unforced.CertTorus.PressureIdentification` and three further modules.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FundSol

private theorem hasCompactSupport_secondPartial {g : Space → ℝ} (hc : HasCompactSupport g)
    (i j : Fin 3) : HasCompactSupport (secondPartial g i j) :=
  (hc.iteratedFDeriv (𝕜 := ℝ) 2).comp_left
    (g := fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Space) ℝ => L ![unitVector i, unitVector j])
    (by simp)

private theorem scalarSumSecondPartials_potential_eq_potential {g : Space → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (x : Space) :
    scalarSumSecondPartials (potential g) x = potential (scalarSumSecondPartials g) x := by
  have hfun : scalarSumSecondPartials g = secondPartial g 0 0 + secondPartial g 1 1 + secondPartial g 2 2 := by
    funext y
    simp [scalarSumSecondPartials, Fin.sum_univ_three]
  rw [hfun, potential_add (g := secondPartial g 0 0 + secondPartial g 1 1) (h := secondPartial g 2 2)
    (((contDiff_secondPartial hg 0 0).add (contDiff_secondPartial hg 1 1)))
    ((hasCompactSupport_secondPartial hc 0 0).add (hasCompactSupport_secondPartial hc 1 1))
    (contDiff_secondPartial hg 2 2) (hasCompactSupport_secondPartial hc 2 2),
    potential_add (contDiff_secondPartial hg 0 0) (hasCompactSupport_secondPartial hc 0 0)
    (contDiff_secondPartial hg 1 1) (hasCompactSupport_secondPartial hc 1 1)]
  simp [scalarSumSecondPartials, Fin.sum_univ_three, secondPartial_potential hg hc]

private theorem scalarSumSecondPartials_potential_of_eq_zero {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {x : Space} (h0 : f x = 0) : scalarSumSecondPartials (potential f) x = 0 := by
  simp only [scalarSumSecondPartials, secondPartial_potential_eq_integral hf hc h0]
  rw [← integral_finsetSum _ (fun i _ => Breakdown.FundSol.Internal.integrable_kernelSecondDeriv_mul_aux hf hc h0 i i)]
  have h : ∀ y, ∑ i, kernelSecondDeriv i i (x - y) * f y = 0 := by
    intro y
    by_cases hy : y = x
    · simp [hy, h0]
    · rw [← Finset.sum_mul, sum_kernelSecondDeriv_diag (sub_ne_zero.2 (Ne.symm hy)), zero_mul]
  simp [h]

private theorem scalarSumSecondPartials_add_smul {u v : Space → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (c : ℝ) (x : Space) :
    scalarSumSecondPartials (u + c • v) x = scalarSumSecondPartials u x + c * scalarSumSecondPartials v x := by
  simp only [scalarSumSecondPartials, secondPartial]
  rw [iteratedFDeriv_add_apply (f := u) (g := c • v) (hu.contDiffAt.of_le (by norm_cast))
    ((hv.const_smul c).contDiffAt.of_le (by norm_cast)),
    iteratedFDeriv_const_smul_apply (hv.contDiffAt.of_le (by norm_cast))]
  simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- The potential of the Laplacian of the bump centred at `x` equals one at `x`. The proof writes
the potential as a convolution, replaces the Laplacian of the bump by its radial profile with
`Breakdown.FundSol.scalarSumSecondPartials_centeredBump`, shifts the variable by `x`, and ends with
the radial integral `Breakdown.FundSol.integral_bumpSumSecondPartialsProfile_mul_kernel`. -/
private theorem potential_scalarSumSecondPartials_centeredBump (x : Space) :
    potential (scalarSumSecondPartials (centeredBump x)) x = 1 := by
  rw [potential, convolution_def]
  have h : ∀ t, (ContinuousLinearMap.lsmul ℝ ℝ) (scalarSumSecondPartials (centeredBump x) t) (kernel (x - t)) =
      (fun s : Space => bumpSumSecondPartialsProfile (‖s‖ ^ 2) * kernel s) (t - x) := by
    intro t
    simp [scalarSumSecondPartials_centeredBump, kernel, norm_sub_rev x t]
  simp_rw [h]
  rw [integral_sub_right_eq_self (fun s : Space => bumpSumSecondPartialsProfile (‖s‖ ^ 2) * kernel s) x]
  exact integral_bumpSumSecondPartialsProfile_mul_kernel

/-- For `g` smooth with compact support, `Δ (potential g) = g` at every point `x`. The proof splits
`g` into `g - g(x) ψ` and `g(x) ψ`, where `ψ` is the bump `centeredBump x` with `ψ(x) = 1`. The
first part vanishes at `x`, so the Laplacian of its potential at `x` is zero, because the kernel is
harmonic away from the origin; for the bump it is one, by
`potential_scalarSumSecondPartials_centeredBump`. -/
theorem scalarSumSecondPartials_potential {g : Space → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (x : Space) : scalarSumSecondPartials (potential g) x = g x := by
  have hψ := contDiff_centeredBump x
  have hψc := hasCompactSupport_centeredBump x
  have hψs : ContDiff ℝ ∞ (g x • centeredBump x) := hψ.const_smul (g x)
  have hf : ContDiff ℝ ∞ (g - g x • centeredBump x) := hg.sub hψs
  have hψc' : HasCompactSupport (g x • centeredBump x) := hψc.smul_left (f := fun _ => g x)
  have hfc : HasCompactSupport (g - g x • centeredBump x) := hc.sub hψc'
  have hfx : (g - g x • centeredBump x) x = 0 := by simp [centeredBump_self]
  have hsplit : potential g = potential (g - g x • centeredBump x) + g x • potential (centeredBump x) := by
    conv_lhs => rw [show g = (g - g x • centeredBump x) + g x • centeredBump x by simp]
    rw [potential_add hf hfc hψs hψc', potential_smul]
  rw [hsplit, scalarSumSecondPartials_add_smul (contDiff_potential hf hfc) (contDiff_potential hψ hψc),
    scalarSumSecondPartials_potential_of_eq_zero hf hfc hfx,
    scalarSumSecondPartials_potential_eq_potential hψ hψc, potential_scalarSumSecondPartials_centeredBump]
  ring

/-- For `f` smooth with compact support, the potential of `Δf` is `f` at every point. -/
theorem potential_scalarSumSecondPartials {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x : Space) : potential (scalarSumSecondPartials f) x = f x := by
  rw [← scalarSumSecondPartials_potential_eq_potential hf hc x, scalarSumSecondPartials_potential hf hc x]

end Breakdown.FundSol
