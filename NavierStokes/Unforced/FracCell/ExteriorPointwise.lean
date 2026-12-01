/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StExterior
public import NavierStokes.Unforced.FracCell.ModelFormParts

/-!
# A pointwise lower bound of the density of the form outside the cells

## Motivation

To show that the density of the quadratic form has a nonnegative integral over the exterior
of the cells, one first needs a lower bound at each point in terms of `|v|` and `|∇v|` only.
This module proves that bound from the conditions on the exterior. It serves the analogue
with fractional dissipation, in the step from the cells to the cell certificate
(question `unforced`).

## The idea

Outside the cell region the model strain and the model curl gradient are those of the centre
field, and the model actuator gradients vanish. The terms of the density with second
derivatives are nonnegative, because `coercivity ≤ innerWeight ≤ splitVisc`. The term
`-⟨ω, S ω⟩` with `ω = curl v` is at least `-strainBound · |ω|²`, and `|ω|² ≤ 2 |∇v|²`. The
coupling of the curl gradient `Γ` with `v` and `∇v` is at most `√(7/2) ‖Γ‖ |v| |∇v|` in
absolute value, because `Γ` has trace zero. Split `‖Γ‖` into the mean bound `m` and the wave
bound `w`, and use `2 |v| |∇v| ≤ ℓ |∇v|² + |v|²/ℓ` for the wave part, with the split length
`ℓ`. This gives the density at least
`g |∇v|² - (√(7/2)/2)(w/ℓ) |v|² - √(7/2) m |v| |∇v|`, with `g` the gradient coefficient of
the exterior data.

## Main results

* **all** `Breakdown.CellCert.Exterior.exteriorPointwise`: the proposition
  `ExteriorPointwiseStatement`: for `1 < α < 5/4`, form data, exterior data, an admissible
  field and every point `y` outside the cell region, the lower bound above holds for the
  local density at `y`.

## Relations

The proposition is defined in `NavierStokes.Unforced.FracCell.StExterior`, the local density
in `NavierStokes.Unforced.FracCell.AssemblyDefs`. The proof uses the bound of the coupling for
a matrix of trace zero and the bound of the curl from
`NavierStokes.Unforced.FracCell.ModelFormParts`. The result is used by
`NavierStokes.Unforced.FracCell.FinalChain`, as a hypothesis of
`Breakdown.CellCert.Exterior.exteriorNonneg_of`.

## What stays open

Nothing: the bound is proved for all exterior data. That the bound functions dominate the
centre field outside the cell region is a clause of the exterior data.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Exterior

open SteadyCert Assembly ModelFormInternal

theorem exteriorPointwise : ExteriorPointwiseStatement := by
  intro α _ _ k N c hc e he x _ y hy
  unfold CellSplit.localDensity ExteriorData.gradientCoef
  obtain ⟨hS, hGm⟩ := hc.model_outside y hy
  have hA : ∀ i, c.modelActuatorGrad i y = 0 := fun i => (hc.modelActuatorGrad_data i).2.2 y hy
  have hsum : ∑ i, x.2.2.2.1 i * entryInner (x.2.1 y) (c.modelActuatorGrad i y) = 0 := by
    simp [hA, entryInner]
  have hfull : 0 ≤ fullSecondSq (x.2.2.1 y) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcg : 0 ≤ curlGradSq (x.2.2.1 y) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 0 ≤ (c.innerWeight - c.coercivity) * fullSecondSq (x.2.2.1 y) :=
    mul_nonneg (sub_nonneg.2 he.innerWeight_ge) hfull
  have h2 : 0 ≤ (c.splitVisc - c.innerWeight) * curlGradSq (x.2.2.1 y) :=
    mul_nonneg (sub_nonneg.2 he.innerWeight_le) hcg
  have hj : jForm (c.modelStrain y) (c.modelCurlGrad y) (x.2.1 y) (x.1 y) =
      -inner ℝ (curlOf (x.2.1 y)) (c.centreStrain y (curlOf (x.2.1 y)))
        + curlGradPart (c.centreCurlGrad y) (x.2.1 y) (x.1 y) := by
    rw [hS, hGm]
    exact jForm_eq _ _ _ _
  have hst : inner ℝ (curlOf (x.2.1 y)) (c.centreStrain y (curlOf (x.2.1 y)))
      ≤ e.strainBound y * ‖curlOf (x.2.1 y)‖ ^ 2 := by
    rw [real_inner_comm]
    exact he.strain_le y hy _
  have hpart := part_bound (c.centreCurlGrad y) (x.2.1 y) (x.1 y) (he.curlGrad_traceFree y hy)
  have hE := he.curlGrad_le y hy
  have hcurl := curlOf_sq_le (x.2.1 y)
  have hE0 : 0 ≤ entrySq (x.2.1 y) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hss : Real.sqrt (entrySq (x.2.1 y)) ^ 2 = entrySq (x.2.1 y) := Real.sq_sqrt hE0
  have hm0 := he.meanCurlGradBound_nonneg y
  have hw0 := he.waveCurlGradBound_nonneg y
  have hℓ := he.splitLength_pos y hy
  have hT0 : 0 ≤ traceFreeConst := Real.sqrt_nonneg _
  have hTd : traceFreeConst = Real.sqrt (7 / 2) := rfl
  rw [← hTd] at hpart
  rw [hsum, hj]
  set v := x.1 y
  set G := x.2.1 y
  set P := curlGradPart (c.centreCurlGrad y) G v
  set E := entrySq G
  set s := Real.sqrt E
  set m := e.meanCurlGradBound y
  set w := e.waveCurlGradBound y
  set ℓ := e.splitLength y
  set T := traceFreeConst
  set t := 1 - 3 / (4 * α) - c.curlWeight - e.strainBound y with ht
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  have hp : P ≥ -(T * ((m + w) * ‖v‖) * s) := by
    have h := hpart.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE hv0) hT0) hs0)
    exact neg_le_of_abs_le h
  have hmin : 2 * min t 0 * E ≤ t * ‖curlOf G‖ ^ 2 := by
    rcases le_total t 0 with h | h
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right h]
      have := mul_nonneg h (sq_nonneg ‖curlOf G‖)
      linarith
  have key : 2 * ‖v‖ * s ≤ ℓ * s ^ 2 + ‖v‖ ^ 2 / ℓ := by
    rw [← sub_nonneg]
    have : ℓ * s ^ 2 + ‖v‖ ^ 2 / ℓ - 2 * ‖v‖ * s = (ℓ * s - ‖v‖) ^ 2 / ℓ := by
      field_simp
      ring
    rw [this]
    positivity
  have hamgm := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ T / 2 * w)
  rw [hss] at hamgm
  have hdiv : T / 2 * w / ℓ * ‖v‖ ^ 2 = T / 2 * w * (‖v‖ ^ 2 / ℓ) := by ring
  have htc : t * ‖curlOf G‖ ^ 2 = (1 - 3 / (4 * α) - c.curlWeight) * ‖curlOf G‖ ^ 2
      - e.strainBound y * ‖curlOf G‖ ^ 2 := by rw [ht]; ring
  nlinarith

end Exterior

end CellCert

end Breakdown
