/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayRadial
public import PDE.Analysis.Calculus.FDeriv
public import PDE.Analysis.Scalar.Inequalities

/-!
# Decay orders of the chart coordinates, the weight and the frame vectors

The building blocks of a key field each have a decay order at infinity in the sense of `FarBound`.
For `0 < P.chartLength`, `Breakdown.CertCell.GivenShape.Internal.farBound_chartCoord` gives order
zero for the chart time `t = ‖y‖ / (‖y‖ + L)`, and
`Breakdown.CertCell.GivenShape.Internal.farBound_weight` gives order one for
`1 - t = L / (‖y‖ + L)`. The height ratio, the three frame vectors and every `g(t, x)` with `g`
twice continuously differentiable have order zero.
`NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayKey` and
`NavierStokes.Unforced.CellReduction.InstFieldDecayOrder` use these lemmas.

## Motivation

A key field is built from functions of the chart coordinates `(t, x)` and from the three
frame vectors. To find its decay one needs the decay order of each building block. This
module computes them. It serves the shape step of the cell layer (question `unforced`),
namely the decay of the key fields of type two.

## The idea

The chart time is `t = ‖y‖ / (‖y‖ + L)`, a radial function that tends to one; its derivatives
decay like `1 / ‖y‖²` and `1 / ‖y‖³`, so it has order zero. The weight `1 - t = L / (‖y‖ + L)`
has order one. The height ratio `x = y₂ / ‖y‖` and the frame vectors `r̂`, `p̂`, `â` are
homogeneous of degree zero and twice continuously differentiable off the origin, so they
have order zero. The pair `(t, x)` takes values in the unit ball of `ℝ²`, so a function
`g(t, x)` has order zero as soon as `g` is continuously differentiable with a gradient that
is Lipschitz on that ball, in particular if `g` is twice continuously differentiable.
Products of complex functions and of a scalar function with a vector add the orders.

## Main results

* **general lemma** `Breakdown.CertCell.GivenShape.Internal.FarBound.mul`,
  `Breakdown.CertCell.GivenShape.Internal.FarBound.smul`,
  `Breakdown.CertCell.GivenShape.Internal.FarBound.pair`: products of complex functions and
  of a scalar with a vector add the orders; a pair of real functions of order zero has order
  zero.
* **all** `Breakdown.CertCell.GivenShape.Internal.farBound_chartCoord`,
  `Breakdown.CertCell.GivenShape.Internal.farBound_weight`: for `0 < P.chartLength`,
  `chartCoord P` has order zero and `1 - chartCoord P` has order one.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.farBound_heightRatio`,
  `Breakdown.CertCell.GivenShape.Internal.farBound_radialFrame`,
  `Breakdown.CertCell.GivenShape.Internal.farBound_polarFrame`,
  `Breakdown.CertCell.GivenShape.Internal.farBound_azimFrame`: the height ratio and the three
  frame vectors have order zero.
* **all** `Breakdown.CertCell.GivenShape.Internal.farBound_chart`,
  `Breakdown.CertCell.GivenShape.Internal.farBound_chart_smooth`: for `0 < P.chartLength`,
  the function `y ↦ g (chartCoord P y, heightRatio y)` has order zero if `g` is continuously
  differentiable with a gradient that is Lipschitz on the closed unit ball, or if `g` is
  twice continuously differentiable.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.one_sub_chartCoord`:
  `1 - chartCoord P y = P.chartLength / (‖y‖ + P.chartLength)`.

And 7 further lemmas: the invariance of the height ratio, of `yᵢ / ‖y‖` and of the frame
vectors under dilations, their regularity off the origin, and an inequality for quotients.

## Relations

The module uses the rules of `NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayBall` and the
lemmas on radial and homogeneous functions of
`NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayRadial`. Its results are used by
`NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayPhase`,
`NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayKey`,
`NavierStokes.Unforced.CellReduction.InstFieldDecayOrder` and
`NavierStokes.Unforced.CellReduction.PotPressureDecay`.

The module uses the shared lemma `Breakdown.CellCert.GivenFields.height_abs_le` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.GivenFields`.

## What stays open

Nothing: the lemmas are proved for all shape parameters with a positive chart length.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

open CellCert.GivenFields (heightRatio radialVec polarVecQ azimVecQ qOf)

theorem FarBound.pair {f g : Space → ℝ} (hf : FarBound f 0) (hg : FarBound g 0) :
    FarBound (fun z => (f z, g z)) 0 := by
  obtain ⟨M1, R1, hStrain, hR1, h1⟩ := hf
  obtain ⟨M2, R2, hM2, hR2, h2⟩ := hg
  refine ⟨M1 + M2, max R1 R2, by positivity, le_max_of_le_left hR1, fun y hy => ?_⟩
  refine ((h1 y (le_of_max_le_left hy)).pair (h2 y (le_of_max_le_right hy))).mono ?_ ?_ ?_ <;> rw [add_div]

theorem FarBound.mul {f g : Space → ℂ} {a b : ℕ} (hf : FarBound f a) (hg : FarBound g b) :
    FarBound (fun z => f z * g z) (a + b) := by
  have h := FarBound.bilin (ContinuousLinearMap.mul ℝ ℂ) (fun u v => (norm_mul u v).le) hf hg
  simpa only [ContinuousLinearMap.mul_apply'] using h

theorem FarBound.smul {f : Space → ℂ} {g : Space → Fin 3 → ℂ} {a b : ℕ} (hf : FarBound f a)
    (hg : FarBound g b) : FarBound (fun z => f z • g z) (a + b) := by
  have h := FarBound.bilin (ContinuousLinearMap.lsmul ℝ ℂ) (fun u v => (norm_smul u v).le) hf hg
  simpa only [ContinuousLinearMap.lsmul_apply] using h

/-- For `0 < P.chartLength`, `1 - chartCoord P y = P.chartLength / (‖y‖ + P.chartLength)`. -/
theorem one_sub_chartCoord (P : ShapeParams) (hL : 0 < P.chartLength) (y : Space) :
    1 - chartCoord P y = P.chartLength / (‖y‖ + P.chartLength) := by
  have : 0 < ‖y‖ + P.chartLength := by positivity
  rw [chartCoord]
  field_simp
  ring

theorem farBound_chartCoord (P : ShapeParams) (hL : 0 < P.chartLength) :
    FarBound (fun y => chartCoord P y) 0 := by
  set L := P.chartLength with hLdef
  have hpos : ∀ s : ℝ, 1 ≤ s → 0 < s + L := fun s hs => by linarith
  have h := farBound_radial (ρ := fun s : ℝ => s / (s + L)) (ρ1 := fun s => L / (s + L) ^ 2)
    (ρ2 := fun s => -(2 * L) / (s + L) ^ 3) (a := 0) (R0 := 1) (C := 1 + 2 * L) le_rfl (by positivity)
    (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
  · exact h
  · have hd := (hasDerivAt_id s).div ((hasDerivAt_id s).add_const L) (hpos s hs).ne'
    refine hd.congr_deriv ?_
    have := (hpos s hs).ne'
    simp only [id]
    field_simp
    ring
  · have hd := (hasDerivAt_const s L).div (((hasDerivAt_id s).add_const L).pow 2) (pow_ne_zero 2 (hpos s hs).ne')
    refine hd.congr_deriv ?_
    have := (hpos s hs).ne'
    field_simp
    simp
    ring
  · have hs0 : 0 < s := by linarith
    have hsL := hpos s hs
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_zero, div_one, div_le_iff₀ hsL]
      nlinarith
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine (div_add_pow_le hL.le hs hL.le (show 0 + 1 ≤ 2 by norm_num)).trans ?_
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * L),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s + L) ^ 3)]
      refine (div_add_pow_le (by positivity) hs hL.le (show 0 + 2 ≤ 3 by norm_num)).trans ?_
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem farBound_weight (P : ShapeParams) (hL : 0 < P.chartLength) :
    FarBound (fun y => ((1 - chartCoord P y : ℝ) : ℂ)) 1 := by
  set L := P.chartLength with hLdef
  have hpos : ∀ s : ℝ, 1 ≤ s → 0 < s + L := fun s hs => by linarith
  have h := farBound_radial (ρ := fun s : ℝ => ((L / (s + L) : ℝ) : ℂ))
    (ρ1 := fun s => ((-L / (s + L) ^ 2 : ℝ) : ℂ)) (ρ2 := fun s => ((2 * L / (s + L) ^ 3 : ℝ) : ℂ))
    (a := 1) (R0 := 1) (C := 2 * L) le_rfl (by positivity) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
  · refine h.congr (R0 := 0) fun y _ => ?_
    rw [one_sub_chartCoord P hL y]
  · refine HasDerivAt.ofReal_comp ?_
    have hd := (hasDerivAt_const s L).div ((hasDerivAt_id s).add_const L) (hpos s hs).ne'
    refine hd.congr_deriv ?_
    have := (hpos s hs).ne'
    simp only [id]
    field_simp
    ring
  · refine HasDerivAt.ofReal_comp ?_
    have hd := (hasDerivAt_const s (-L)).div (((hasDerivAt_id s).add_const L).pow 2)
      (pow_ne_zero 2 (hpos s hs).ne')
    refine hd.congr_deriv ?_
    have := (hpos s hs).ne'
    field_simp
    simp
    ring
  · have hsL := hpos s hs
    refine ⟨?_, ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine (div_add_pow_le hL.le hs hL.le (k := 1) (m := 1) le_rfl |>.trans_eq' (by simp)).trans ?_
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hL.le,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s + L) ^ 2)]
      refine (div_add_pow_le hL.le hs hL.le (show 1 + 1 ≤ 2 by norm_num)).trans ?_
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_add_pow_le (by positivity) hs hL.le (show 1 + 2 ≤ 3 by norm_num)

theorem coord_div_contDiffAt (i : Fin 3) {y : Space} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (fun z : Space => z i / ‖z‖) y :=
  ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt).div (contDiffAt_norm ℝ hy) (norm_ne_zero_iff.2 hy)

theorem farBound_heightRatio : FarBound (fun y => heightRatio y) 0 :=
  farBound_homog CellCert.GivenFields.heightRatio_smul fun _ hy => CellCert.GivenFields.height2 hy

theorem farBound_chart (P : ShapeParams) (hL : 0 < P.chartLength) {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (hg2 : ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ g) (Metric.closedBall 0 1)) :
    FarBound (fun y => g (chartCoord P y, heightRatio y)) 0 := by
  refine FarBound.comp_unitBall ((farBound_chartCoord P hL).pair farBound_heightRatio) (fun z => ?_) hg hg2
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ?_ (CellCert.GivenFields.height_abs_le z)
  have : 0 < ‖z‖ + P.chartLength := by positivity
  rw [chartCoord, abs_of_nonneg (by positivity), div_le_one this]
  linarith

theorem farBound_chart_smooth (P : ShapeParams) (hL : 0 < P.chartLength) {g : ℝ × ℝ → ℂ}
    (hg : ContDiff ℝ 2 g) : FarBound (fun y => g (chartCoord P y, heightRatio y)) 0 :=
  farBound_chart P hL (exists_lipschitzOnWith_fderiv_closedBall hg).1 (exists_lipschitzOnWith_fderiv_closedBall hg).2

theorem farBound_radialFrame : FarBound (fun y (i : Fin 3) => ((radialVec y i : ℝ) : ℂ)) 0 := by
  refine farBound_homog (fun s hs y => ?_) fun y hy => ?_
  · funext i
    simp only [radialVec]
    rw [coord_div_smul s hs y i]
  · refine contDiffAt_pi.2 fun i => ?_
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp y (coord_div_contDiffAt i hy)

theorem farBound_polarFrame : FarBound (fun y (i : Fin 3) => ((polarVecQ y i : ℝ) : ℂ)) 0 := by
  refine farBound_homog (fun s hs y => by rw [CellCert.GivenFields.polarVecQ_smul s hs y]) fun y hy => ?_
  refine contDiffAt_pi.2 fun i => Complex.ofRealCLM.contDiff.contDiffAt.comp y ?_
  have hx := CellCert.GivenFields.height2 hy
  have e : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun z : Space => heightRatio z * z k / ‖z‖) y := fun k => by
    have := hx.mul (coord_div_contDiffAt k hy)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp only
    ring
  fin_cases i
  · exact e 0
  · exact e 1
  · show ContDiffAt ℝ 2 (fun z : Space => -(1 - heightRatio z ^ 2)) y
    exact (contDiffAt_const.sub (hx.pow 2)).neg

theorem farBound_azimFrame : FarBound (fun y (i : Fin 3) => ((azimVecQ y i : ℝ) : ℂ)) 0 := by
  refine farBound_homog (fun s hs y => by rw [CellCert.GivenFields.azimVecQ_smul s hs y]) fun y hy => ?_
  refine contDiffAt_pi.2 fun i => Complex.ofRealCLM.contDiff.contDiffAt.comp y ?_
  fin_cases i
  · show ContDiffAt ℝ 2 (fun z : Space => -(z 1) / ‖z‖) y
    refine (coord_div_contDiffAt 1 hy).neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp only
    ring
  · exact coord_div_contDiffAt 0 hy
  · exact contDiffAt_const

end Internal

end GivenShape

end CertCell

end Breakdown
