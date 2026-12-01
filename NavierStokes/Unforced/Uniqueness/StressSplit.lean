/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.CutoffBounds
public import NavierStokes.Unforced.Uniqueness.FundSolEnergy
public import NavierStokes.Unforced.Uniqueness.FundSolPointwise

/-!
# Splitting the second derivatives of the potential of the cutoff source

For a smooth divergence-free `w` and the radial cutoff `χ` at radius `r > 0`, the source `div(χ⁴ w)`
is `4 χ³` times the flux `∇χ · w`. `Breakdown.secondPartial_source_split` writes `∂ᵢ∂ⱼ` of its
Newtonian potential at `x` as `4 χ(x)³` times `∂ᵢ∂ⱼ` of the potential of the flux, plus
`4 ∫ K_{ij}(x - y) (χ(y)³ - χ(x)³) (∇χ · w)(y) dy`. Here `K_{ij}` is the second derivative of the
Newtonian kernel, and no principal value is needed because the source vanishes at `x`.
`NavierStokes.Unforced.Uniqueness.SelfStress` bounds the two parts separately.

## Motivation

The pressure term of the local energy identity contains second derivatives of the Newtonian
potential of `div(χ⁴ w)`. To estimate them, this module writes them as a near part plus a far part
with an integrable kernel. It serves the uniqueness of smooth solutions of bounded energy, step 3
of the chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

For a divergence-free field, `div(χ⁴ w) = 4 χ³ (∇χ · w)`: the source is `4 χ³` times the flux
`∇χ · w`, which is smooth with compact support. Fix `x` and write
`χ(y)³ = χ(x)³ + (χ(y)³ - χ(x)³)`. The first term gives `4 χ(x)³` times the second derivatives of
the potential of the flux. The second term gives a source that vanishes at `x`, and for such a
source the second derivative of the potential at `x` is the integral of the second derivative
of the kernel against the source, without a principal value.

## Main results

* **general lemma** `Breakdown.cutoffSource_eq`: for `r > 0` and a smooth divergence-free `w`,
  `div(χ⁴ w)(x) = 4 χ(x)³ (∇χ · w)(x)`.
* **general lemma** `Breakdown.contDiff_cutoffFlux`, `Breakdown.hasCompactSupport_cutoffFlux`: for
  `r > 0`, the flux `∇χ · w` is smooth when `w` is, and it has compact support.
* **all** `Breakdown.secondPartial_source_split`: for `r > 0`, a smooth divergence-free `w`, all
  indices `i`, `j` and every `x`, the second derivative `∂ᵢ∂ⱼ` at `x` of the potential of
  `div(χ⁴ w)` equals `4 χ(x)³` times `∂ᵢ∂ⱼ` of the potential of the flux at `x`, plus
  `4 ∫ K_{ij}(x - y) (χ(y)³ - χ(x)³) (∇χ · w)(y) dy`, with `K_{ij}` the second derivative of the
  Newtonian kernel.

## Relations

Uses the pointwise formula for the potential of
`NavierStokes.Unforced.Uniqueness.FundSolPointwise`, and
`NavierStokes.Unforced.Uniqueness.FundSolEnergy` and
`NavierStokes.Unforced.Uniqueness.CutoffBounds`. Used by
`NavierStokes.Unforced.Uniqueness.StressNear`, `NavierStokes.Unforced.Uniqueness.StressFar`,
`NavierStokes.Unforced.Uniqueness.SelfStress` and `NavierStokes.Unforced.Uniqueness.MixedStress`.

## What stays open

Nothing: the identities are proved as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- For `r > 0` and a smooth divergence-free `w`, `div(χ⁴ w)(x) = 4 χ(x)³ (∇χ · w)(x)`, where
`χ = radialCutoff r`. In the code, `cutoffSource r w x = 4 * radialCutoff r x ^ 3 * cutoffFlux r w
x`. -/
theorem cutoffSource_eq {r : ℝ} (hr : 0 < r) {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hdiv : ∀ x, divergenceAt w x = 0) (x : Space) :
    cutoffSource r w x = 4 * radialCutoff r x ^ 3 * cutoffFlux r w x := by
  have hdp : DifferentiableAt ℝ (cutoffPow r) x :=
    ((contDiff_radialCutoff hr).pow 4).differentiable (by simp) x
  have hdw : DifferentiableAt ℝ w x := hw.differentiable (by simp) x
  have hsm : (fun y => cutoffPow r y • w y) = cutoffPow r • w := rfl
  have hdx := hdiv x
  unfold divergenceAt at hdx
  unfold cutoffSource divergenceAt
  rw [hsm, fderiv_smul hdp hdw]
  simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, hdx, mul_zero, zero_add]
  rw [clm_sum_coord, Breakdown.fderiv_cutoffPow hr, cutoffFlux]
  simp [mul_assoc]

theorem contDiff_cutoffFlux {r : ℝ} (hr : 0 < r) {w : Space → Space} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (cutoffFlux r w) :=
  ((contDiff_radialCutoff hr).fderiv_right (m := ∞) le_rfl).clm_apply hw

theorem hasCompactSupport_cutoffFlux {r : ℝ} (hr : 0 < r) (w : Space → Space) :
    HasCompactSupport (cutoffFlux r w) :=
  ((hasCompactSupport_radialCutoff hr).fderiv (𝕜 := ℝ)).mono'
    (fun x hx => subset_tsupport _ (fun h => hx (by simp [cutoffFlux, h])))

private theorem secondPartial_add_smul {P Q : Space → ℝ} (hP : ContDiff ℝ ∞ P)
    (hQ : ContDiff ℝ ∞ Q) (c : ℝ) (i j : Fin 3) (x : Space) :
    FundSol.secondPartial (P + c • Q) i j x =
      FundSol.secondPartial P i j x + c * FundSol.secondPartial Q i j x := by
  have hP2 : ContDiffAt ℝ 2 P x := hP.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hQ2 : ContDiffAt ℝ 2 Q x := hQ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hcQ2 : ContDiffAt ℝ 2 (c • Q) x := hQ2.const_smul c
  unfold FundSol.secondPartial
  rw [iteratedFDeriv_add_apply (f := P) (g := c • Q) hP2 hcQ2,
    iteratedFDeriv_const_smul_apply (f := Q) hQ2]
  simp

private theorem potential_split_generic {S γ h : Space → ℝ} (a : ℝ) (hγ : ContDiff ℝ ∞ γ)
    (hγc : HasCompactSupport γ) (hh : ContDiff ℝ ∞ h) {x : Space} (hx : h x = 0)
    (hS : S = fun y => 4 * a * γ y + 4 * (h y * γ y)) (i j : Fin 3) :
    FundSol.secondPartial (FundSol.potential S) i j x =
      4 * a * FundSol.secondPartial (FundSol.potential γ) i j x +
        4 * ∫ y, FundSol.kernelSecondDeriv i j (x - y) * (h y * γ y) := by
  have hg : ContDiff ℝ ∞ (fun y => 4 * (h y * γ y)) := contDiff_const.mul (hh.mul hγ)
  have hgc : HasCompactSupport (fun y => 4 * (h y * γ y)) :=
    (hγc.mul_left (f := h)).mul_left (f := fun _ => (4 : ℝ))
  have hg0 : (fun y => 4 * (h y * γ y)) x = 0 := by simp [hx]
  have hsc : HasCompactSupport ((4 * a) • γ) := by
    have e : (4 * a) • γ = fun y => 4 * a * γ y := by funext y; simp
    rw [e]
    exact hγc.mul_left
  have hsplit : S = (fun y => 4 * (h y * γ y)) + (4 * a) • γ := by
    rw [hS]
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcs : ContDiff ℝ ∞ ((4 * a) • γ) := hγ.const_smul (4 * a)
  rw [hsplit, FundSol.potential_add (h := (4 * a) • γ) hg hgc hcs hsc, FundSol.potential_smul,
    secondPartial_add_smul (FundSol.contDiff_potential hg hgc) (FundSol.contDiff_potential hγ hγc),
    FundSol.secondPartial_potential_eq_integral hg hgc hg0]
  have hI : ∫ y, FundSol.kernelSecondDeriv i j (x - y) * (4 * (h y * γ y)) =
      4 * ∫ y, FundSol.kernelSecondDeriv i j (x - y) * (h y * γ y) := by
    rw [← integral_const_mul]
    congr 1
    funext y
    ring
  rw [hI]
  ring

/-- For `r > 0` and a smooth divergence-free `w`, `∂ᵢ∂ⱼ` of the potential of `div(χ⁴ w)` at `x`
splits into a part with the flux `∇χ · w` and an integral. It equals `4 χ(x)³` times `∂ᵢ∂ⱼ` of the
potential of the flux at `x`, plus `4 ∫ K_{ij}(x - y) (χ(y)³ - χ(x)³) (∇χ · w)(y) dy`. Here
`χ = radialCutoff r`, the potential is `FundSol.potential`, and
`K_{ij} = FundSol.kernelSecondDeriv i j` is the second derivative of the Newtonian kernel. -/
theorem secondPartial_source_split {r : ℝ} (hr : 0 < r) {w : Space → Space}
    (hw : ContDiff ℝ ∞ w) (hdiv : ∀ x, divergenceAt w x = 0) (i j : Fin 3) (x : Space) :
    FundSol.secondPartial (FundSol.potential (cutoffSource r w)) i j x =
      4 * radialCutoff r x ^ 3 * FundSol.secondPartial (FundSol.potential (cutoffFlux r w)) i j x +
        4 * ∫ y, FundSol.kernelSecondDeriv i j (x - y) *
          ((radialCutoff r y ^ 3 - radialCutoff r x ^ 3) * cutoffFlux r w y) := by
  refine potential_split_generic (radialCutoff r x ^ 3) (contDiff_cutoffFlux hr hw)
    (hasCompactSupport_cutoffFlux hr w)
    (((contDiff_radialCutoff hr).pow 3).sub contDiff_const) (sub_self _) ?_ i j
  funext y
  rw [cutoffSource_eq hr hw hdiv y]
  ring

end Breakdown
