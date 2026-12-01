/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.Defs
public import NavierStokes.Unforced.FracCell.StatementDefs
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.Core
public import PDE.Analysis.Topology.Continuity

/-!
# Spectral data of the blocks of rows: block fields and the conditions on the data

## Motivation

Two clauses of a cell certificate bound the smoothing form of combinations of the rows by
spectral values. In the final chain these values come from finite data: each row belongs to a
block, a ring with a rectangular cross section on which the row has polynomial profiles and
one angular mode, and each block has certificates for an interval and for the axis. This
module defines block fields and the conditions that the spectral data must satisfy. It serves
the analogue with fractional dissipation, in the spectral clauses of the cell certificate
(question `unforced`); the cell layer of the unforced equations uses the definitions too.

## The idea

`angleCoord y` is the angle of `(y₀, y₁)` and `frameVector c y` the moving frame (radial,
angular, axial) at `y`. A field `φ` has `IsBlockField g φ` if there are polynomials `A s c t`
in two variables, of degree at most the degree of the block in each variable, such that almost
everywhere `φ` is the sum over the two solids `s` of the block of the indicator of the solid
times `∑_c (∑_t trigMode t (m θ) · A s c t (r, z)) · frameVector c`, with `m` the mode of the
block; for a block on the axis the radial and the angular profiles are divisible by `r`.
`IsSpectralData c sd` collects the conditions: the rows are orthonormal in `L²`; each row is a
block field of its block; the blocks have positive width and height, lie in `z ≥ 0` and have
degree at least one; a block off the axis has positive inner radius; a block on the axis has
inner radius zero, mode zero and `24 ≤ cutoff · (R - R₀)²`; two different blocks are apart;
the listed certificates for the interval and for the axis hold; the gradient bound of the
axis holds; and the cutoff is positive.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions.

* **definition** `Breakdown.CellCert.Spectral.angleCoord`,
  `Breakdown.CellCert.Spectral.frameVector`: the angle of a point about the axis and the
  moving frame at the point.
* **definition** `Breakdown.CellCert.Spectral.twoVarEval`,
  `Breakdown.CellCert.Spectral.trigMode`: the value at `(r, z)` of a polynomial in two
  variables, and `cos` for `t = 0`, `sin` for `t = 1`.
* **definition** `Breakdown.CellCert.Spectral.IsBlockField`: the fields with the shape of a
  block, as above.
* **definition** `Breakdown.CellCert.Spectral.IsSpectralData`: the ten conditions on spectral
  data `sd` for the rows and block indices of `c`, as above.
* **general lemma** `Breakdown.CellCert.Spectral.frameVector_inner`, in the last section of the
  file: basic facts that several modules use. Each has its own docstring.

## Relations

The blocks, their solids, the spectral data and the certificates `IntervalCertificate`,
`AxisCertificate` and `AxisGradientBound` are defined in
`NavierStokes.Unforced.FracCell.StatementDefs`. `NavierStokes.Unforced.FracCell.StSpectral`
states the spectral propositions for `IsSpectralData`;
`Breakdown.CellCert.Spectral.spectral_of_blocks` proves the two bounds from it.
`NavierStokes.Unforced.FracCell.FinalChain` derives `IsSpectralData` from a cell system.

## What stays open

Apart from the basic lemmas of its last section, the module has only definitions. `IsSpectralData`
is a hypothesis of the spectral theorems; its certificates for the interval and for the axis are
inequalities for all polynomials of a given degree, which a cell system has to supply. -/

open PDE.Analysis

@[expose] public section

open MeasureTheory Polynomial
open scoped Interval

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

namespace SpectralData

variable (sd : SpectralData)

end SpectralData

def angleCoord (y : Space) : ℝ := Complex.arg (⟨y 0, y 1⟩ : ℂ)

def frameVector (c : Fin 3) (y : Space) : Space :=
  match c with
  | 0 => EuclideanSpace.single 0 (Real.cos (angleCoord y)) + EuclideanSpace.single 1 (Real.sin (angleCoord y))
  | 1 => EuclideanSpace.single 0 (-Real.sin (angleCoord y)) + EuclideanSpace.single 1 (Real.cos (angleCoord y))
  | 2 => unitVector 2

def twoVarEval (P : ℝ[X][X]) (r z : ℝ) : ℝ := (P.map (evalRingHom z)).eval r

def trigMode (t : Fin 2) (x : ℝ) : ℝ := if t = 0 then Real.cos x else Real.sin x

def IsBlockField (g : CellBlock) (φ : Space → Space) : Prop :=
  ∃ A : Fin 2 → Fin 3 → Fin 2 → ℝ[X][X],
    (∀ s c t, (A s c t).natDegree ≤ g.degree ∧ ∀ j, ((A s c t).coeff j).natDegree ≤ g.degree) ∧
    (g.onAxis = true → ∀ s t, X ∣ A s 0 t ∧ X ∣ A s 1 t) ∧
    ∀ᵐ y ∂volume, φ y = ∑ s : Fin 2, Set.indicator (cellSolid g s)
      (fun w => ∑ c : Fin 3, (∑ t : Fin 2, trigMode t (g.mode * angleCoord w)
        * twoVarEval (A s c t) (radialCoord w) (w 2)) • frameVector c w) y

structure IsSpectralData {k N : ℕ} (c : FracCellData k N) (sd : SpectralData) : Prop where
  rows_orthonormal : ∀ a b, l2Pair (c.row a) (c.row b) = if a = b then 1 else 0
  rows_in_blocks : ∀ a, IsBlockField (sd.block (c.blockIndex a)) (c.row a)
  block_geometry : ∀ a, (sd.block (c.blockIndex a)).innerRadius < (sd.block (c.blockIndex a)).outerRadius ∧
    (sd.block (c.blockIndex a)).lowerHeight < (sd.block (c.blockIndex a)).upperHeight ∧
    0 ≤ (sd.block (c.blockIndex a)).lowerHeight ∧ 1 ≤ (sd.block (c.blockIndex a)).degree
  off_axis : ∀ a, (sd.block (c.blockIndex a)).onAxis = false → 0 < (sd.block (c.blockIndex a)).innerRadius
  on_axis : ∀ a, (sd.block (c.blockIndex a)).onAxis = true →
    (sd.block (c.blockIndex a)).innerRadius = 0 ∧ (sd.block (c.blockIndex a)).mode = 0 ∧
    24 ≤ c.cutoff * ((sd.block (c.blockIndex a)).outerRadius - (sd.block (c.blockIndex a)).innerRadius) ^ 2
  blocks_apart : ∀ a b, c.blockIndex a ≠ c.blockIndex b →
    volume (⋃ s, cellSolid (sd.block (c.blockIndex a)) s ∩ ⋃ s, cellSolid (sd.block (c.blockIndex b)) s) = 0 ∨
    ((sd.block (c.blockIndex a)).innerRadius = (sd.block (c.blockIndex b)).innerRadius ∧
      (sd.block (c.blockIndex a)).outerRadius = (sd.block (c.blockIndex b)).outerRadius ∧
      (sd.block (c.blockIndex a)).lowerHeight = (sd.block (c.blockIndex b)).lowerHeight ∧
      (sd.block (c.blockIndex a)).upperHeight = (sd.block (c.blockIndex b)).upperHeight ∧
      (sd.block (c.blockIndex a)).mode ≠ (sd.block (c.blockIndex b)).mode)
  interval_bounded : ∀ q, ∀ e ∈ sd.intervalCerts q, IntervalCertificate q e.1 e.2
  axis_bounded : ∀ q, ∀ e ∈ sd.axisCerts q, AxisCertificate q e.1 e.2 (sd.axisCutoff q e)
  axis_gradient : ∀ a, (sd.block (c.blockIndex a)).onAxis = true →
    AxisGradientBound (sd.block (c.blockIndex a)).degree (sd.axisGradient (sd.block (c.blockIndex a)).degree)
  cutoff_pos : 0 < c.cutoff

end Spectral

end CellCert

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.Spectral

open MeasureTheory in
open scoped ContDiff in
/-- For every `P : Polynomial (Polynomial ℝ)`, a real polynomial in two variables, the value
`twoVarEval P r z` is a continuous function of `(r, z)` in `ℝ × ℝ`. It is the finite sum of
the continuous terms `(P.coeff j).eval z * r ^ j`. -/
theorem twoVar_cont (P : Polynomial (Polynomial ℝ)) : Continuous fun p : ℝ × ℝ => Spectral.twoVarEval P p.1 p.2 := by
  have e : ∀ r z : ℝ, Spectral.twoVarEval P r z =
      ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).eval z * r ^ j := by
    intro r z
    rw [Spectral.twoVarEval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    simp
  simp only [e]
  exact continuous_finsetSum _ fun j _ =>
    ((P.coeff j).continuous.comp continuous_snd).mul (continuous_fst.pow j)

open MeasureTheory Polynomial in
/-- The function `angleCoord`, with `angleCoord y = Complex.arg ⟨y 0, y 1⟩`, is measurable on `ℝ³`.
It is the measurable function `Complex.arg` composed with a continuous map. -/
theorem angle_meas : Measurable angleCoord := by
  unfold angleCoord
  have h : Continuous fun y : Breakdown.Space => (⟨y 0, y 1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun y : Breakdown.Space => (y 0, y 1))
  exact Complex.measurable_arg.comp h.measurable

section

open MeasureTheory
open scoped ContDiff

/-- For every `t : Fin 2` and every real `m`, the function `w ↦ trigMode t (m * angleCoord w)` is
measurable on `ℝ³`. With `θ = angleCoord w`, it is `cos (m * θ)` if `t = 0` and `sin (m * θ)`
otherwise. -/
theorem trig_meas (t : Fin 2) (m : ℝ) : Measurable fun w : Space => trigMode t (m * angleCoord w) := by
  unfold trigMode
  split_ifs
  · exact Real.measurable_cos.comp (measurable_const.mul angle_meas)
  · exact Real.measurable_sin.comp (measurable_const.mul angle_meas)

/-- For each `c : Fin 3`, the frame vector field `frameVector c` on `ℝ³` is measurable. The fields
are the radial and the angular unit vector at the angle `angleCoord y` and the constant
`unitVector 2`; the angle is measurable and the other maps involved are continuous. -/
theorem frame_meas : ∀ c : Fin 3, Measurable (frameVector c)
  | 0 => ((continuous_euclideanSpace_single 0).measurable.comp (Real.measurable_cos.comp angle_meas)).add
      ((continuous_euclideanSpace_single 1).measurable.comp (Real.measurable_sin.comp angle_meas))
  | 1 => ((continuous_euclideanSpace_single 0).measurable.comp (Real.measurable_sin.comp angle_meas).neg).add
      ((continuous_euclideanSpace_single 1).measurable.comp (Real.measurable_cos.comp angle_meas))
  | 2 => measurable_const

end

open MeasureTheory in
open scoped ContDiff in
/-- Every vector field `F` on `ℝ³` with `IsBlockField g F` for a block `g` is almost everywhere
strongly measurable for Lebesgue measure. Almost everywhere `F` equals a finite sum of
measurable functions, each cut off to one of the measurable solids `cellSolid g s`. -/
theorem blockField_meas {g : CellBlock} {F : Space → Space} (h : IsBlockField g F) : AEStronglyMeasurable F volume := by
  obtain ⟨A, -, -, hF⟩ := h
  have hS : Measurable fun y => ∑ s : Fin 2, Set.indicator (cellSolid g s)
      (fun w => ∑ c : Fin 3, (∑ t : Fin 2, trigMode t (g.mode * angleCoord w)
        * twoVarEval (A s c t) (radialCoord w) (w 2)) • frameVector c w) y := by
    refine Finset.measurable_sum _ fun s _ => Measurable.indicator ?_ (solid_meas g s)
    refine Finset.measurable_sum _ fun c _ => ?_
    refine Measurable.smul (f := fun w => ∑ t : Fin 2, trigMode t (g.mode * angleCoord w)
      * twoVarEval (A s c t) (radialCoord w) (w 2)) (g := frameVector c) ?_ (frame_meas c)
    refine Finset.measurable_sum _ fun t _ => Measurable.mul (trig_meas t _) ?_
    exact (twoVar_cont (A s c t)).measurable.comp (radial_cont.measurable.prodMk (continuous_coord 2).measurable)
  exact hS.aestronglyMeasurable.congr (hF.mono fun y hy => hy.symm)

end Breakdown.CellCert.Spectral

namespace Breakdown.CellCert.Spectral

open MeasureTheory in
/-- The three frame vectors at a point `w` are orthonormal:
`inner ℝ (frameVector c w) (frameVector c' w)` is `1` if `c = c'` and `0` otherwise. -/
theorem frameVector_inner (c c' : Fin 3) (w : Space) :
    inner ℝ (frameVector c w) (frameVector c' w) = if c = c' then 1 else 0 := by
  fin_cases c <;> fin_cases c' <;>
    simp only [frameVector, unitVector] <;> rw [PiLp.inner_apply] <;>
    simp [Fin.sum_univ_three, PiLp.single_apply] <;> ring

end Breakdown.CellCert.Spectral
