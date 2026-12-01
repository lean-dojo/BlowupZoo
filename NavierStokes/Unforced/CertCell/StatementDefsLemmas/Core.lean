/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.StatementDefs
public import NavierStokes.Unforced.Space.Calculus
public import NavierStokes.Unforced.Space.Coord
public import NavierStokes.Unforced.Cert.CoerciveStatementLemmas
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.GivenFields

/-!
# Basic lemmas on the definitions of `CertCell/StatementDefs.lean`: general part

Labels and their phases, the flip, rotations about the axis and the cylindrical frame come with
small identities that many proofs need, and we prove each of them once. For example,
`Breakdown.CertCell.norm_labelPhase` says that `labelPhase m κ σ θ` has norm one, and
`Breakdown.CertCell.flip_coord` that `flipPoint y i = frameSign i * y i`. The namespaces `Assembly`
and `GivenShape` have their own files, `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Assembly`
and `NavierStokes.Unforced.CertCell.StatementDefsLemmas.GivenShape`.
`NavierStokes.Unforced.CertCell.InstancePairSharesPin` and
`NavierStokes.Unforced.CertCell.GeneratorFlip` are among the many modules that use these lemmas.

## Motivation

Which basic facts about the definitions of `NavierStokes.Unforced.CertCell.StatementDefs` (The
definitions behind a cell system: labels, cell data, entries and the fifteen conditions) do the
proofs of the library use again and again? This module proves each of them once. The statement
module holds its definitions in the order of the statement file and has no lemma of this kind, so
they are collected here (question `unforced`). This part holds the lemmas whose statement is about a
definition of the namespaces not named below.

## The idea

Each lemma is a short consequence of a definition: it unfolds the definition and closes the goal by
`simp`, `positivity`, `fun_prop` or a measurability argument, or by a computation of a few lines.
The definitions that occur most often in the statements are `Breakdown.CertCell.flipPoint`,
`Breakdown.axialRot`, `Breakdown.CertCell.planePoint`, `Breakdown.CertCell.frameUnit`,
`Breakdown.CertCell.labelPhase` and `Breakdown.CertCell.frameSign`.

## Main results

* **general lemma** `Breakdown.CertCell.cellPoly_eval_continuous`: for a cell box `B` and a cell
  polynomial `Q`, the evaluation `p ↦ Q.eval B p` is continuous on `ℝ × ℝ` (used in 13 modules).
* **general lemma** `Breakdown.CertCell.labelPhase_continuous`: for every `m` and `κ`, the phase
  `(σ, θ) ↦ labelPhase m κ σ θ` is continuous on `ℝ × ℝ` (used in 9 modules).
* **general lemma** `Breakdown.CertCell.norm_labelPhase`: for all `m`, `κ`, `σ`, `θ`, the phase
  `labelPhase m κ σ θ` is a complex number of norm one (used in 9 modules).
* **general lemma** `Breakdown.CertCell.labelHarmonic_neg`: for every `m` and every `ι` in `ℤ × ℤ`,
  `labelHarmonic m (-ι) = -labelHarmonic m ι` (used in 8 modules).
* **general lemma** `Breakdown.CertCell.flip_coord`: for `y` in `ℝ³` and `i : Fin 3`,
  `flipPoint y i = frameSign i * y i` (used in 7 modules).
* **general lemma** `Breakdown.CertCell.frameSign_mul_self`: for each `i : Fin 3`,
  `frameSign i * frameSign i = 1`, where `frameSign i` is `1` for `i = 0` and `-1` otherwise (used
  in 7 modules).
* **general lemma** `Breakdown.CertCell.rect_ae_le_halfPlane`: if `B` is a valid cell box
  (`IsCellBox B`), then its rectangle `B.rect` is contained in the open quadrant `halfPlane` up to a
  set of measure zero: `B.rect ≤ᵐ[volume] halfPlane` (used in 7 modules).
* **general lemma** `Breakdown.CertCell.rot_plane`: for `p` in `ℝ × ℝ` and an angle `θ`,
  `axialRot θ (planePoint p) = cylPoint p.1 θ p.2`: rotating the point `(p.1, 0, p.2)` by `θ` about
  the third axis gives the point with cylindrical coordinates `(p.1, θ, p.2)` (used in 7 modules).

There are 66 further lemmas of the same kind. Each has its own docstring.
* **definition** `Breakdown.CertCell.flipConj`, `Breakdown.PotentialShape.angPart`,
  `Breakdown.CertCell.angularPart`, `Breakdown.PotentialShape.allPotComponents`; **general lemma**
  `Breakdown.PotentialShape.scalarValue_time`, `Breakdown.CertCell.norm_angularPart_le_one`, in the
  last section of the file: definitions and basic facts that several modules use. Each has its own
  docstring.

## Relations

The module imports `NavierStokes.Unforced.CertCell.StatementDefs`,
`NavierStokes.Unforced.Space.Calculus`, `NavierStokes.Unforced.Space.Coord`,
`NavierStokes.Unforced.Cert.CoerciveStatementLemmas` and
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.GivenFields`. 123 modules of the library use at
least one of its lemmas; those that use the most are
`NavierStokes.Unforced.CertCell.InstancePairSharesPin`,
`NavierStokes.Unforced.CertCell.InstancePairingFormula` and
`NavierStokes.Unforced.CertCell.GeneratorFlip`.

## What stays open

Nothing is left unproved. The lemmas are specific to the definitions of the statement module and
have no use outside this library.
-/

@[expose] public section

noncomputable section

namespace Breakdown.AdjointDefect

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- If `(σ, y) ↦ f σ y` is of class `C¹` on `ℝ × ℝ³`, then `(σ, y) ↦ timeDerivative f σ y`, the
derivative of `s ↦ f s y` at `σ`, is continuous. It is the derivative of the joint map in the
direction `(1, 0)`. -/
theorem time_deriv_continuous {f : ℝ → Breakdown.Space → Breakdown.Space}
    (hf : ContDiff ℝ 1 (fun z : ℝ × Breakdown.Space => f z.1 z.2)) :
    Continuous (fun z : ℝ × Breakdown.Space => timeDerivative f z.1 z.2) := by
  have h : (fun z : ℝ × Breakdown.Space => timeDerivative f z.1 z.2) =
      fun z => fderiv ℝ (fun z : ℝ × Breakdown.Space => f z.1 z.2) z (1, 0) := by
    funext z
    exact (time_hasDerivAt hf z.1 z.2).deriv
  rw [h]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- For every continuous linear map `K` of `ℝ³` and every `z` in `ℝ³`,
`‖transposeApply K z‖ ≤ 3 * (‖K‖ * ‖z‖)`, where `transposeApply K z` is the sum over `i` of
`inner ℝ (K (unitVector i)) z • unitVector i`. Each of the three terms has norm at most
`‖K‖ * ‖z‖` by Cauchy-Schwarz. -/
theorem norm_transposeApply_le (K : Space →L[ℝ] Space) (z : Space) :
    ‖transposeApply K z‖ ≤ 3 * (‖K‖ * ‖z‖) := by
  unfold transposeApply
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i : Fin 3, ‖inner ℝ (K (Breakdown.unitVector i)) z • Breakdown.unitVector i‖ ≤ ‖K‖ * ‖z‖ := by
    intro i
    rw [norm_smul, norm_unitVector, mul_one, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := K.le_opNorm (Breakdown.unitVector i)
    rw [norm_unitVector, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (norm_nonneg z)
  calc ∑ i : Fin 3, ‖inner ℝ (K (Breakdown.unitVector i)) z • Breakdown.unitVector i‖ ≤ ∑ _i : Fin 3, ‖K‖ * ‖z‖ :=
        Finset.sum_le_sum fun i _ => h i
    _ = 3 * (‖K‖ * ‖z‖) := by simp

end

end Breakdown.AdjointDefect

namespace Breakdown.CellCert

open MeasureTheory Matrix in
open scoped ComplexOrder in
/-- For all `i`, `j`, `l` in `Fin 3`, `alternatingSymbol i j l` and `permSign i j l` are equal as
complex numbers. -/
theorem alternatingSymbol_cast_eq (i j l : Fin 3) :
    (alternatingSymbol i j l : ℂ) = (permSign i j l : ℂ) := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [alternatingSymbol, permSign]

open MeasureTheory Set in
open scoped ENNReal NNReal ComplexConjugate in
/-- For all `i`, `j`, `l` in `Fin 3`, the permutation sign `permSign i j l` equals
`alternatingSymbol i j l = (i - j) * (j - l) * (l - i) / 2`. -/
theorem permSign_eq_alternatingSymbol (i j l : Fin 3) : permSign i j l = alternatingSymbol i j l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [permSign, alternatingSymbol]

end Breakdown.CellCert

namespace Breakdown.CellCert.CellAnalysis

open MeasureTheory Set in
open scoped ContDiff ENNReal in
/-- For an angle `φ`, `u` in `ℝ³` and an index `a`, `axialRot (-φ) u a = frameVec φ u a`: the
coordinates of `u` rotated by `-φ` about the third axis are the inner products of `u` with the
radial, angular and axial unit vectors at the angle `φ`. -/
theorem rot_frame (φ : ℝ) (u : Space) (a : Fin 3) : axialRot (-φ) u a = frameVec φ u a := by
  fin_cases a <;>
    simp [axialRot, frameVec, radialUnit, angularUnit, axialUnit, unitVector, PiLp.inner_apply,
      Fin.sum_univ_three]

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.GivenFields

open scoped ContDiff in
/-- The ratio `heightRatio y = y 2 / ‖y‖` is invariant under the rotation `axialRot φ` about the
third axis: `heightRatio (axialRot φ y) = heightRatio y` for every angle `φ` and `y` in `ℝ³`. -/
theorem rot_heightRatio (φ : ℝ) (y : Space) : heightRatio (axialRot φ y) = heightRatio y := by
  simp only [heightRatio, rot_coord2, rot_norm]

end Breakdown.CellCert.GivenFields

namespace Breakdown.CellReduction.Instantiation

open scoped ContDiff in
/-- If `P` satisfies `IsShapeParams` and `g` satisfies `IsOriginProfile`, then `withOrigin P g`,
the shape parameters `P` with the origin profile replaced by `g`, satisfies `IsShapeParams`. -/
theorem withOrigin_valid {P : CertCell.GivenShape.ShapeParams} {g : CertCell.GivenShape.OriginProfile} (hP : CertCell.GivenShape.IsShapeParams P) (hg : CertCell.GivenShape.IsOriginProfile g) :
    CertCell.GivenShape.IsShapeParams (withOrigin P g) :=
  ⟨hP.chartLength_pos, hP.azimuthOrder_pos, hP.phase, hg⟩

end Breakdown.CellReduction.Instantiation

namespace Breakdown.CertCell

/-- For every `y` in `ℝ³`, the coordinates of `flipPoint y` are `y 0`, `-y 1` and `-y 2`. -/
theorem flipPoint_coord (y : Space) : flipPoint y 0 = y 0 ∧ flipPoint y 1 = -y 1 ∧ flipPoint y 2 = -y 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [flipPoint, unitVector]

/-- For each `i : Fin 3`, `frameSign i * frameSign i = 1`, where `frameSign i` is `1` for `i = 0`
and `-1` otherwise. -/
theorem frameSign_mul_self (i : Fin 3) : frameSign i * frameSign i = 1 := by
  fin_cases i <;> simp [frameSign]

/-- For each `i : Fin 3`, `|frameSign i| = 1`. -/
theorem abs_frameSign (i : Fin 3) : |frameSign i| = 1 := by
  fin_cases i <;> simp [frameSign]

open Filter in
open scoped ContDiff Topology in
/-- For `s > 0` and `v` in `ℝ³`, `pointAngle (s • v) = pointAngle v`: the angle
`arg (v 0 + v 1 * I)` does not change when `v` is multiplied by a positive number. -/
theorem pointAngle_smul {s : ℝ} (hs : 0 < s) (v : Space) : pointAngle (s • v) = pointAngle v := by
  simp only [pointAngle, PiLp.smul_apply, smul_eq_mul]
  rw [show (((s * v 0 : ℝ) : ℂ) + ((s * v 1 : ℝ) : ℂ) * Complex.I) =
      (s : ℂ) * (((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.arg_real_mul _ hs

section

open MeasureTheory

/-- For an angle `φ` and `p` in `ℝ × ℝ`, the coordinates of `axialRot φ (planePoint p)` are
`cos φ * p.1`, `sin φ * p.1` and `p.2`. -/
theorem orbit_coords (φ : ℝ) (p : ℝ × ℝ) :
    axialRot φ (planePoint p) 0 = Real.cos φ * p.1 ∧ axialRot φ (planePoint p) 1 = Real.sin φ * p.1 ∧
      axialRot φ (planePoint p) 2 = p.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [axialRot, planePoint, CellCert.CellAnalysis.cylPoint, unitVector]

/-- For an angle `φ` and `p` in `ℝ × ℝ`, the coordinates of `axialRot φ (planePoint p)` are
`p.1 * cos φ`, `p.1 * sin φ` and `p.2`. -/
theorem rotPlane_coord (φ : ℝ) (p : ℝ × ℝ) :
    (axialRot φ (planePoint p)) 0 = p.1 * Real.cos φ ∧ (axialRot φ (planePoint p)) 1 = p.1 * Real.sin φ ∧
      (axialRot φ (planePoint p)) 2 = p.2 := by
  simp [axialRot, planePoint, CellCert.CellAnalysis.cylPoint, unitVector]
  constructor <;> ring

/-- For all `m`, `ι`, `σ`, `θ`, `labelPhase m (-ι) σ θ` is the complex conjugate of
`labelPhase m ι σ θ`. Both `labelTime` and `labelAzimuth m` change sign with `ι`. -/
theorem phase_neg (m : ℕ) (ι : ℤ × ℤ) (σ θ : ℝ) :
    labelPhase m (-ι) σ θ = starRingEnd ℂ (labelPhase m ι σ θ) := by
  rw [labelPhase, labelPhase, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, labelTime, labelAzimuth, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

/-- If `cos θ = cos φ` and `sin θ = sin φ`, then `frameUnit θ a = axialRot φ (unitVector a)` for
each index `a`. -/
theorem unit_of_angle (θ φ : ℝ) (hc : Real.cos θ = Real.cos φ) (hs : Real.sin θ = Real.sin φ)
    (a : Fin 3) : frameUnit θ a = axialRot φ (unitVector a) := by
  ext k
  fin_cases a <;> fin_cases k <;>
    simp [frameUnit, CellCert.CellAnalysis.radialUnit, CellCert.CellAnalysis.angularUnit, CellCert.CellAnalysis.axialUnit, axialRot, unitVector, hc, hs]

/-- If `cos θ = cos φ` and `sin θ = sin φ`, then `labelPhase m ι σ θ = labelPhase m ι σ φ`. The
phase depends on the angle through an integer power of `exp (θ * I)`. -/
theorem phase_of_angle (m : ℕ) (ι : ℤ × ℤ) (σ θ φ : ℝ) (hc : Real.cos θ = Real.cos φ)
    (hs : Real.sin θ = Real.sin φ) : CertCell.labelPhase m ι σ θ = CertCell.labelPhase m ι σ φ := by
  have he : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, hc, hs]
  have split : ∀ ψ : ℝ, CertCell.labelPhase m ι σ ψ
      = Complex.exp (((2 * Real.pi * (labelTime ι : ℝ) * σ : ℝ) : ℂ) * Complex.I)
        * Complex.exp ((ψ : ℂ) * Complex.I) ^ (labelAzimuth m ι) := by
    intro ψ
    rw [CertCell.labelPhase, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [split, split, he]

/-- If the cell matrix field `F` is conjugate closed for the boxes `box`
(`F.IsConjugateClosed box`), then `F.planeValue box K (-ι) a b p` is the complex conjugate of
`F.planeValue box K ι a b p`, for every cell `K`, label `ι`, indices `a`, `b` and point `p`.
For `p.2 < 0` the value is defined through `labelFlip`, and `labelFlip (-ι) = -labelFlip ι`. -/
theorem planeValue_neg {count : ℕ} (F : CellMatField count) (box : Fin count → CellCert.CellAnalysis.CellBox)
    (hF : F.IsConjugateClosed box) (K : Fin count) (ι : ℤ × ℤ) (a b : Fin 3) (p : ℝ × ℝ) :
    F.planeValue box K (-ι) a b p = starRingEnd ℂ (F.planeValue box K ι a b p) := by
  have hflip : CertCell.labelFlip (-ι) = -CertCell.labelFlip ι := by
    simp only [CertCell.labelFlip, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk, neg_neg]
    congr 1
    ring
  unfold CellMatField.planeValue labelValueAt
  split_ifs with h
  · exact hF.2 K ι a b p
  · rw [hflip, hF.2 K (CertCell.labelFlip ι) a b, map_mul, Complex.conj_ofReal]

/-- The flip preserves the norm: `‖flipPoint y‖ = ‖y‖` for every `y` in `ℝ³`. -/
theorem norm_flipPoint (y : Space) : ‖flipPoint y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_three, flipPoint, unitVector]

/-- For every `m` and every `ι` in `ℤ × ℤ`, `labelHarmonic m (-ι) = -labelHarmonic m ι`. -/
theorem labelHarmonic_neg (m : ℕ) (ι : ℤ × ℤ) : labelHarmonic m (-ι) = -labelHarmonic m ι := by
  refine Prod.ext ?_ ?_ <;> simp [labelHarmonic, labelTime, labelAzimuth]; ring

/-- For `p` in `ℝ × ℝ` and an angle `θ`, `axialRot θ (planePoint p) = cylPoint p.1 θ p.2`: rotating
the point `(p.1, 0, p.2)` by `θ` about the third axis gives the point with cylindrical
coordinates `(p.1, θ, p.2)`. -/
theorem rot_plane (p : ℝ × ℝ) (θ : ℝ) : axialRot θ (planePoint p) = CellCert.CellAnalysis.cylPoint p.1 θ p.2 := by
  ext i
  fin_cases i <;> simp [axialRot, planePoint, CellCert.CellAnalysis.cylPoint, unitVector] <;> ring

/-- For every `ι` in `ℤ × ℤ`, `labelFlip (labelFlip ι) = ι`, where
`labelFlip ι = (-ι.1, ι.2 - ι.1)`. -/
theorem labelFlip_labelFlip (ι : ℤ × ℤ) : labelFlip (labelFlip ι) = ι := by
  refine Prod.ext ?_ ?_ <;> simp [labelFlip]

/-- For all `m`, `ι`, `σ`, `θ`, `labelPhase m ι σ (θ + 2 * π) = labelPhase m ι σ θ`. The phase is
`exp ((2 * π * labelTime ι * σ + labelAzimuth m ι * θ) * I)`, and `labelAzimuth m ι` is an
integer. -/
theorem labelPhase_shift (m : ℕ) (ι : ℤ × ℤ) (σ θ : ℝ) :
    labelPhase m ι σ (θ + 2 * Real.pi) = labelPhase m ι σ θ := by
  unfold labelPhase
  have e : ((((2 * Real.pi * (CertCell.labelTime ι : ℝ) * σ + (CertCell.labelAzimuth m ι : ℝ) * (θ + 2 * Real.pi)) : ℝ) : ℂ)
      * Complex.I) = (((2 * Real.pi * (CertCell.labelTime ι : ℝ) * σ + (CertCell.labelAzimuth m ι : ℝ) * θ : ℝ) : ℂ)
        * Complex.I) + (CertCell.labelAzimuth m ι : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- For every `y` in `ℝ³`, `flipPoint y 0 = y 0`: the flip keeps the coordinate of index `0`. -/
theorem flip_coord_zero (y : Space) : flipPoint y 0 = y 0 := by
  simp [flipPoint, unitVector]

/-- For every `y` in `ℝ³`, `flipPoint y 1 = -y 1`: the flip changes the sign of the coordinate of
index `1`. -/
theorem flip_coord_one (y : Space) : flipPoint y 1 = -y 1 := by
  simp [flipPoint, unitVector]

/-- For each `c : Fin 3`, the sign `frameSign c`, cast to a complex number, has norm one. -/
theorem frameSign_norm (c : Fin 3) : ‖((frameSign c : ℝ) : ℂ)‖ = 1 := by
  unfold frameSign; split_ifs <;> simp

/-- For both values of `b`, `‖rowPartFactor b‖ = 1`: the factor is `1` if `b` is true and `-I`
otherwise. -/
theorem norm_rowPartFactor (b : Bool) : ‖rowPartFactor b‖ = 1 := by
  cases b <;> simp [rowPartFactor]

/-- For a cell box `B` and a cell polynomial `Q`, the evaluation `p ↦ Q.eval B p` is continuous on
`ℝ × ℝ`. -/
theorem cellPoly_eval_continuous (B : CellCert.CellAnalysis.CellBox) (Q : CellPoly) : Continuous (fun p : ℝ × ℝ => Q.eval B p) := by
  unfold CellPoly.eval CellCert.CellAnalysis.CellBox.refR CellCert.CellAnalysis.CellBox.refZ
  fun_prop

end

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- For `y` in `ℝ³` and `i : Fin 3`, `flipPoint y i = frameSign i * y i`. -/
theorem flip_coord (y : Space) (i : Fin 3) : flipPoint y i = frameSign i * y i := by
  fin_cases i <;> simp [flipPoint, frameSign, unitVector]

section

open MeasureTheory
open scoped ENNReal

/-- If `B` is a valid cell box (`IsCellBox B`), then its rectangle `B.rect` is contained in the
open quadrant `halfPlane` up to a set of measure zero: `B.rect ≤ᵐ[volume] halfPlane`. The
points of the rectangle outside `halfPlane` lie on the lines `r = 0` or `z = 0`. -/
theorem rect_ae_le_halfPlane {B : CellCert.CellAnalysis.CellBox} (hB : CellCert.CellAnalysis.IsCellBox B) : B.rect ≤ᵐ[volume] halfPlane := by
  rw [ae_subset]
  refine measure_mono_null (t := ({0} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {0})) ?_ ?_
  · rintro ⟨r, z⟩ ⟨⟨⟨hr1, _⟩, hz1, _⟩, hn⟩
    simp only [halfPlane, Set.mem_prod, Set.mem_Ioi, not_and_or, not_lt] at hn
    rcases hn with h | h
    · exact Or.inl ⟨Set.mem_singleton_iff.2 (le_antisymm h (hB.r_order.1.trans hr1)), trivial⟩
    · exact Or.inr ⟨trivial, Set.mem_singleton_iff.2 (le_antisymm h (hB.z_order.1.trans hz1))⟩
  · refine measure_union_null ?_ ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- For every angle `φ` and `y` in `ℝ³`, `axialRot φ (flipPoint y) = flipPoint (axialRot (-φ) y)`:
rotating the flipped point by `φ` about the third axis is flipping the point rotated by `-φ`. -/
theorem flip_rot (φ : ℝ) (y : Space) : axialRot φ (flipPoint y) = flipPoint (axialRot (-φ) y) := by
  ext i
  fin_cases i <;> simp [axialRot, flipPoint, unitVector, add_comm]

/-- For almost every `y` in `ℝ³`, the first component `√(y 0 ^ 2 + y 1 ^ 2)` of `pointPlane y` is
not zero. The points where it vanishes lie in the plane `y 0 = 0`, which has measure zero. -/
theorem ae_off_axis : ∀ᵐ y : Breakdown.Space, (CertCell.pointPlane y).1 ≠ 0 := by
  have hs : (volume : Measure Breakdown.Space)
      (LinearMap.ker ((EuclideanSpace.proj (0 : Fin 3) : Breakdown.Space →L[ℝ] ℝ) : Breakdown.Space →ₗ[ℝ] ℝ) : Set Breakdown.Space) = 0 := by
    refine Measure.addHaar_submodule _ _ fun h => ?_
    have hmem : (EuclideanSpace.single 0 1 : Breakdown.Space) ∈
        LinearMap.ker ((EuclideanSpace.proj (0 : Fin 3) : Breakdown.Space →L[ℝ] ℝ) : Breakdown.Space →ₗ[ℝ] ℝ) := by
      rw [h]; trivial
    simp at hmem
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) hs
  have h0 : (CertCell.pointPlane y).1 = 0 := not_not.1 hy
  have h1 : y 0 ^ 2 + y 1 ^ 2 ≤ 0 := Real.sqrt_eq_zero'.1 h0
  have h2 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  simpa [LinearMap.mem_ker] using h2

/-- Each vector `frameUnit θ a` of the cylindrical frame at the angle `θ` (radial, angular, axial)
has norm one. -/
theorem norm_frameUnit (θ : ℝ) (a : Fin 3) : ‖frameUnit θ a‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  fin_cases a <;> simp [frameUnit, CellCert.CellAnalysis.radialUnit, CellCert.CellAnalysis.angularUnit, CellCert.CellAnalysis.axialUnit, Fin.sum_univ_three, PiLp.single_apply]

/-- For each index `a`, the frame vector `frameUnit θ a` is a continuous function of the angle `θ`.
-/
theorem continuous_frameUnit (a : Fin 3) : Continuous (fun θ => frameUnit θ a) := by
  fin_cases a <;> simp only [frameUnit, CellCert.CellAnalysis.radialUnit, CellCert.CellAnalysis.angularUnit, CellCert.CellAnalysis.axialUnit, single_eq] <;> fun_prop

end

section

open MeasureTheory
open scoped ENNReal ComplexOrder

/-- For `p` in `ℝ × ℝ`, the coordinates of `planePoint p` are `p.1`, `0` and `p.2`. -/
theorem planePoint_coord (p : ℝ × ℝ) : planePoint p 0 = p.1 ∧ planePoint p 1 = 0 ∧ planePoint p 2 = p.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [planePoint, CellCert.CellAnalysis.cylPoint]

/-- The flip of the zero vector of `ℝ³` is zero: `flipPoint 0 = 0`. -/
theorem flipPoint_zero : flipPoint 0 = 0 := by
  simp [flipPoint]

/-- The cylindrical frame at the angle `θ` is orthonormal: the inner product of `frameUnit θ i` and
`frameUnit θ j` is `1` if `i = j` and `0` otherwise. By `cos θ ^ 2 + sin θ ^ 2 = 1`. -/
theorem frameUnit_orth (θ : ℝ) (i j : Fin 3) :
    inner ℝ (frameUnit θ i) (frameUnit θ j) = if i = j then 1 else 0 := by
  have h := Real.cos_sq_add_sin_sq θ
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [frameUnit, CellCert.CellAnalysis.radialUnit,
      CellCert.CellAnalysis.angularUnit, CellCert.CellAnalysis.axialUnit] <;> nlinarith [h]

end

section

open MeasureTheory Filter
open scoped ENNReal

/-- For every angle `φ` and index `a`, `frameUnit (φ + 2 * π) a = frameUnit φ a`: the frame of
radial, angular and axial unit vectors is `2π`-periodic in the angle. -/
theorem frameUnit_shift (φ : ℝ) (a : Fin 3) : frameUnit (φ + 2 * Real.pi) a = frameUnit φ a := by
  simp only [frameUnit, CellCert.CellAnalysis.radialUnit, CellCert.CellAnalysis.angularUnit, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- For every angle `φ` and index `b`, `axialRot φ (unitVector b) = frameUnit φ b`: the rotation by
`φ` about the third axis sends the standard basis of `ℝ³` to the cylindrical frame at `φ`. -/
theorem rot_unitVector (φ : ℝ) (b : Fin 3) : axialRot φ (unitVector b) = frameUnit φ b := by
  ext i
  fin_cases b <;> fin_cases i <;> simp [axialRot, frameUnit, CellCert.CellAnalysis.radialUnit, CellCert.CellAnalysis.angularUnit, CellCert.CellAnalysis.axialUnit, unitVector]

end

open MeasureTheory Matrix in
/-- For every `ι` in `ℤ × ℤ`, `labelTime (-ι) = -labelTime ι`, where `labelTime ι = 2 * ι.2 - ι.1`.
-/
theorem labelTime_neg (ι : ℤ × ℤ) : labelTime (-ι) = -labelTime ι := by
  simp only [labelTime, Prod.fst_neg, Prod.snd_neg]; ring

section

open MeasureTheory Matrix
open scoped ComplexOrder

/-- If `D.mesh` is a valid cell mesh (`IsCellMesh D.mesh`), then every point `p` of the rectangle
`(D.mesh.box K).rect` of a cell `K` has `0 ≤ p.1`. -/
theorem rect_fst_nonneg {k : ℕ} {C : Type} {nE : ℕ} {nM : ℕ} (D : CellLayerData k C nE nM) (hM : IsCellMesh D.mesh) (K : Fin D.mesh.count)
    (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) : 0 ≤ p.1 :=
  le_trans (hM.box_valid K).r_order.1 hp.1.1

/-- For every `ι` in `ℤ × ℤ`, `labelFlip (-ι) = -labelFlip ι`. -/
theorem flip_neg (ι : ℤ × ℤ) : labelFlip (-ι) = -labelFlip ι := by
  refine Prod.ext ?_ ?_ <;> simp [labelFlip]; ring

end

open MeasureTheory Matrix in
open scoped ENNReal ComplexOrder in
/-- For every `m` and all `ι`, `κ` in `ℤ × ℤ`,
`labelHarmonic m (ι - κ) = labelHarmonic m ι - labelHarmonic m κ`. -/
theorem labelHarmonic_sub (m : ℕ) (ι κ : ℤ × ℤ) : labelHarmonic m (ι - κ) = labelHarmonic m ι - labelHarmonic m κ := by
  simp only [labelHarmonic, labelTime, labelAzimuth, Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk]
  congr 1 <;> ring

section

open MeasureTheory Set
open scoped ENNReal

/-- The map `pointPlane` from `ℝ³` to `ℝ × ℝ`, `y ↦ (√(y 0 ^ 2 + y 1 ^ 2), y 2)`, is measurable. -/
theorem measurable_pointPlane : Measurable pointPlane := by
  unfold pointPlane
  fun_prop

/-- The flip is an involution: `flipPoint (flipPoint y) = y` for every `y` in `ℝ³`. -/
theorem flipPoint_flipPoint (y : Space) : flipPoint (flipPoint y) = y := by
  ext i
  fin_cases i <;> simp [flipPoint, unitVector]

/-- For every `y` in `ℝ³`, `flipPoint y 2 = -y 2`: the flip changes the sign of the coordinate of
index `2`. -/
theorem flip_two (y : Space) : flipPoint y 2 = -y 2 := by
  simp [flipPoint, unitVector]

/-- The open quadrant `halfPlane = Set.Ioi 0 ×ˢ Set.Ioi 0` of `ℝ × ℝ` is a measurable set. -/
theorem measurableSet_halfPlane : MeasurableSet halfPlane :=
  measurableSet_Ioi.prod measurableSet_Ioi

end

section

open MeasureTheory Set
open scoped ENNReal NNReal

/-- For all `m`, `κ`, `σ`, `θ`, the phase `labelPhase m κ σ θ` is a complex number of norm one. -/
theorem norm_labelPhase (m : ℕ) (κ : ℤ × ℤ) (σ θ : ℝ) : ‖labelPhase m κ σ θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The map `pointPlane` from `ℝ³` to `ℝ × ℝ`, `y ↦ (√(y 0 ^ 2 + y 1 ^ 2), y 2)`, is continuous. -/
theorem continuous_pointPlane : Continuous pointPlane := by
  unfold pointPlane; fun_prop

/-- The angle `pointAngle y = arg (y 0 + y 1 * I)` is a measurable function of `y` in `ℝ³`. -/
theorem pointAngle_measurable : Measurable pointAngle := by
  unfold pointAngle; fun_prop

/-- For row values `R`, boxes `box`, a row `a` and a component `c`, the test value
`R.testValue box a c`, the test polynomial of the row `a` in the component `c` evaluated on the
box of the cell of `a`, is a continuous function on `ℝ × ℝ`. -/
theorem continuous_testValue {count rowCount : ℕ} (R : RowValues count rowCount) (box : Fin count → CellCert.CellAnalysis.CellBox)
    (a : Fin rowCount) (c : Fin 3) : Continuous (R.testValue box a c) := by
  unfold RowValues.testValue CellPoly.eval CellCert.CellAnalysis.CellBox.refR CellCert.CellAnalysis.CellBox.refZ; fun_prop

/-- For every `m` and `κ`, the phase `(σ, θ) ↦ labelPhase m κ σ θ` is continuous on `ℝ × ℝ`. -/
theorem labelPhase_continuous (m : ℕ) (κ : ℤ × ℤ) : Continuous fun q : ℝ × ℝ => labelPhase m κ q.1 q.2 := by
  unfold labelPhase; fun_prop

/-- For an angle `φ`, `v` in `ℝ³` and an index `c`, `axialRot (-φ) v c = inner ℝ v (frameUnit φ c)`:
the coordinates of `v` rotated by `-φ` are its components in the cylindrical frame at `φ`. -/
theorem rot_neg_coord (φ : ℝ) (v : Space) (c : Fin 3) :
    axialRot (-φ) v c = inner ℝ v (frameUnit φ c) := by
  fin_cases c <;>
    simp [axialRot, frameUnit, CellCert.CellAnalysis.radialUnit, CellCert.CellAnalysis.angularUnit, CellCert.CellAnalysis.axialUnit, unitVector, inner_add_right,
      EuclideanSpace.inner_single_right]

/-- The complex conjugate of `labelPhase m κ σ θ` is `exp (-((2 * π * n * σ + k * θ) * I))`, where
`(n, k) = labelHarmonic m κ`. -/
theorem conj_phase_eq (m : ℕ) (κ : ℤ × ℤ) (σ θ : ℝ) :
    starRingEnd ℂ (labelPhase m κ σ θ) = Complex.exp (-(((2 * Real.pi * ((labelHarmonic m κ).1 : ℝ) * σ +
      ((labelHarmonic m κ).2 : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by
  unfold labelPhase labelHarmonic
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

end

open MeasureTheory Set Filter in
/-- For every `ι` in `ℤ × ℤ`, the integer `ι.1 + labelTime ι` is even: it equals `ι.2 + ι.2`. -/
theorem even_label (ι : ℤ × ℤ) : Even (ι.1 + labelTime ι) := ⟨ι.2, by simp only [labelTime]; ring⟩

end Breakdown.CertCell

namespace Breakdown.CertCell.Assembly

open MeasureTheory in
/-- For `U : Fin 12 → ℂ` and `i : Fin 3`, `curlComp (strainOfVec U) i = curlOfGrad (gradOf U) i`:
the curl component defined with `permSign` equals the one defined with `alternatingSymbol`. -/
theorem curlComp_strainOfVec (U : Fin 12 → ℂ) (i : Fin 3) :
    CellCert.CellAnalysis.curlComp (strainOfVec U) i = curlOfGrad (gradOf U) i := by
  fin_cases i <;> simp [CellCert.CellAnalysis.curlComp, curlOfGrad, strainOfVec, Fin.sum_univ_three, CellCert.permSign, alternatingSymbol] <;>
    norm_num

end Breakdown.CertCell.Assembly

namespace Breakdown.CertCell.CellCalculus

open Filter Topology Matrix MeasureTheory in
open scoped ComplexConjugate in
/-- For every `W`, `τ` and `x`, `u` in `ℝ³`,
`inner ℝ (strainOf W τ x u) u = inner ℝ u (gradField W τ x u)`: the quadratic form of the
symmetric part of the gradient of `W τ` at `x` equals that of the gradient. The adjoint
contributes the same inner product. -/
theorem inner_strainOf (W : ℝ → Space → Space) (τ : ℝ) (x u : Space) :
    inner ℝ (strainOf W τ x u) u = inner ℝ u (gradField W τ x u) := by
  unfold strainOf gradField
  rw [_root_.smul_apply, _root_.add_apply, inner_smul_left, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm u]
  simp
  ring

open MeasureTheory Matrix Finset in
/-- For cell bases `B` and indices `j`, `l`, the function `basisValue B j l`, the product of the
radial polynomial `B.radialPoly j` at `p.1` and the height polynomial `B.heightPoly l` at
`p.2`, is continuous on `ℝ × ℝ`. -/
theorem basis_cont (B : CellCert.CellAnalysis.CellBases) (j l : ℕ) : Continuous (basisValue B j l) := by
  unfold basisValue CellCert.CellAnalysis.CellBases.radialPoly CellCert.CellAnalysis.CellBases.heightPoly
  fun_prop

section

open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate

/-- If `(σ, y) ↦ W σ y` is of class `C¹` on `ℝ × ℝ³`, then the vorticity
`(σ, y) ↦ vorticityOf W σ y`, the curl of `W σ` at `y`, is continuous. The derivative of `W σ`
at `y` is continuous in `(σ, y)`. -/
theorem continuous_vorticity {W : ℝ → Space → Space} (hW : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2)) :
    Continuous (fun z : ℝ × Space => vorticityOf W z.1 z.2) := by
  have hD := continuous_slice_fderiv hW
  simp only [vorticityOf, curlVec]
  fun_prop

/-- If `W` is periodic in time with period one (`IsTimePeriodic W`), then so is its vorticity
`vorticityOf W`. -/
theorem periodic_vorticity {W : ℝ → Space → Space} (hW : IsTimePeriodic W) : IsTimePeriodic (vorticityOf W) := by
  intro σ y
  simp only [vorticityOf]
  rw [show W (σ + 1) = W σ from funext (hW σ)]

end

end Breakdown.CertCell.CellCalculus

namespace Breakdown.CertCell.Certificate

open Matrix in
/-- For a finite index type `n`, a finite set `P` of indices and `g x : n → ℝ`, the quadratic form
`quadValue` of the diagonal matrix `pivotDiagonal P g` (entry `g j` for `j ∈ P`, zero
otherwise) at `x` is `∑ j ∈ P, g j * x j ^ 2`. The terms with `j ∉ P` vanish. -/
theorem quadValue_pivotDiagonal {n : Type*} [Fintype n] [DecidableEq n] (P : Finset n)
    (g x : n → ℝ) : CellCert.Finite.quadValue (pivotDiagonal P g) x = ∑ j ∈ P, g j * x j ^ 2 := by
  simp only [CellCert.Finite.quadValue, pivotDiagonal, mulVec_diagonal, dotProduct]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ P)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h0 : ∑ x_1 ∈ Finset.univ.filter (fun j => j ∉ P), x x_1 * ((if x_1 ∈ P then g x_1 else 0) * x x_1) = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.1 hj).2]
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun j hj => by simp [hj]; ring

end Breakdown.CertCell.Certificate

namespace Breakdown.CertCell.Coupling

open MeasureTheory Matrix in
open scoped ComplexOrder in
/-- For a finite index type `n`, a complex matrix `G`, positive reals `s i` with `G i i' = 0`
whenever `s i ≠ s i'`, and `t : n → ℂ`, the form `quadForm` of the inverse of the matrix with
entries `G i i' / s i` at `t` equals `quadForm G⁻¹` at the vector with entries `√(s i) * t i`.
The scaled matrix is `T * G * T`, with `T` the diagonal matrix of the `(√(s i))⁻¹`. -/
theorem quadForm_inv_diagonal_scaled {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix n n ℂ) (s : n → ℝ)
    (hs : ∀ i, 0 < s i) (hG : ∀ i i', s i ≠ s i' → G i i' = 0) (t : n → ℂ) :
    quadForm (Matrix.of fun i i' => G i i' / ((s i : ℝ) : ℂ))⁻¹ t
      = quadForm G⁻¹ (fun i => ((Real.sqrt (s i) : ℝ) : ℂ) * t i) := by
  have hsq : ∀ i, Real.sqrt (s i) ≠ 0 := fun i => (Real.sqrt_pos.mpr (hs i)).ne'
  set S : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (s i) : ℝ) : ℂ)) with hS
  set T : Matrix n n ℂ := Matrix.diagonal (fun i => (((Real.sqrt (s i))⁻¹ : ℝ) : ℂ)) with hT
  have hST : S * T = 1 := by
    rw [hT, hS, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hsq i), Complex.ofReal_one]
  have hM : (Matrix.of fun i i' => G i i' / ((s i : ℝ) : ℂ)) = T * G * T := by
    ext i i'
    rw [hT, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    by_cases h : s i = s i'
    · rw [← h]
      have e : ((s i : ℝ) : ℂ) = ((Real.sqrt (s i) : ℝ) : ℂ) * ((Real.sqrt (s i) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs i).le]
      have h0 : ((Real.sqrt (s i) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hsq i)
      rw [e, Complex.ofReal_inv]
      field_simp
    · rw [hG i i' h]
      simp
  have hTinv : T⁻¹ = S := Matrix.inv_eq_left_inv hST
  rw [hM, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hTinv]
  unfold quadForm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have e1 : S *ᵥ t = fun i => ((Real.sqrt (s i) : ℝ) : ℂ) * t i := by
    funext i
    rw [hS, Matrix.mulVec_diagonal]
  have e2 : star t ᵥ* S = star (fun i => ((Real.sqrt (s i) : ℝ) : ℂ) * t i) := by
    funext i
    rw [hS, Matrix.vecMul_diagonal]
    simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  rw [e1, e2]

end Breakdown.CertCell.Coupling

namespace Breakdown.CertCell.Instance

/-- If the chart scalar `S` is joined to order `0` (`IsJoinedScalar 0 S`), then its upper and lower
splines take the same value at `x = 0`: `S.upper.evalHalf t 0 = S.lower.evalHalf t 0` for every
real `t`. The two splines have the same breaks in `t`, and the joining condition of order `0`
equates their first pieces at `x = 0`. -/
theorem plane_eq (S : ChartScalar) (hS : IsJoinedScalar 0 S) (t : ℝ) :
    S.upper.evalHalf t 0 = S.lower.evalHalf t 0 := by
  have hu := hS.upper.mesh
  have hl := hS.lower.mesh
  unfold CellCert.GivenFields.Spline.evalHalf
  rw [CellCert.GivenFields.index_zero _ hu.x_sorted hu.x_first, CellCert.GivenFields.index_zero _ hl.x_sorted hl.x_first, ← hS.same_t]
  have hJ := hS.plane_joins _ (CellCert.GivenFields.index_lt_count _ hu.t_first hu.t_last t) 0 le_rfl
  simp only [CellCert.GivenFields.xDeriv, Function.iterate_zero, id, pow_zero, map_one, one_mul] at hJ
  have := congrArg (MvPolynomial.eval ![(t : ℂ), ((0 : ℝ) : ℂ)]) hJ
  simp only [CellCert.GivenFields.eval_second] at this
  simpa using this

end Breakdown.CertCell.Instance

namespace Breakdown.CertCell.TailBand

open MeasureTheory in
open scoped ENNReal in
/-- The function `planeRadius p = √(p.1 ^ 2 + p.2 ^ 2)` is continuous on `ℝ × ℝ`. -/
theorem continuous_planeRadius : Continuous planeRadius := by
  unfold planeRadius
  exact Real.continuous_sqrt.comp (by fun_prop)

end Breakdown.CertCell.TailBand

namespace Breakdown.CertReduction

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- If `0 < w₀`, then `0 ≤ adjointQuadCoeff w₀ cubic` for both values of `cubic`. The coefficient
is `2 / √3 / w₀` if `cubic` is true and `supBoundFactor w₀ / √w₀` otherwise. -/
theorem coeff_nonneg {w₀ : ℝ} (hw : 0 < w₀) (cubic : Bool) :
    0 ≤ adjointQuadCoeff w₀ cubic := by
  unfold adjointQuadCoeff supBoundFactor
  split_ifs
  · exact div_nonneg (by positivity) hw.le
  · positivity

end Breakdown.CertReduction

namespace Breakdown.CertCell

/-- For every `y` in `ℝ³`, `heightRatio (flipPoint y) = -heightRatio y`. The flip preserves the
norm and changes the sign of the third coordinate. -/
theorem heightRatio_flipPoint (y : Space) : CellCert.GivenFields.heightRatio (flipPoint y) = -CellCert.GivenFields.heightRatio y := by
  unfold CellCert.GivenFields.heightRatio
  rw [norm_flipPoint, (flipPoint_coord y).2.2, neg_div]

section

open MeasureTheory

/-- If `0 ≤ p.1`, then the point `x = axialRot φ (planePoint p)` has `√(x 0 ^ 2 + x 1 ^ 2) = p.1`:
its distance to the third axis is `p.1`. By `cos φ ^ 2 + sin φ ^ 2 = 1`. -/
theorem rotPlane_radius (φ : ℝ) (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    Real.sqrt ((axialRot φ (planePoint p)) 0 ^ 2 + (axialRot φ (planePoint p)) 1 ^ 2) = p.1 := by
  obtain ⟨h0, h1, -⟩ := rotPlane_coord φ p
  rw [h0, h1]
  have : (p.1 * Real.cos φ) ^ 2 + (p.1 * Real.sin φ) ^ 2 = p.1 ^ 2 := by
    have := Real.sin_sq_add_cos_sq φ
    linear_combination p.1 ^ 2 * this
  rw [this, Real.sqrt_sq hp]

/-- If `0 < p.1`, then the angle of the point `x = axialRot φ (planePoint p)` has the cosine and
the sine of `φ`: `cos (pointAngle x) = cos φ` and `sin (pointAngle x) = sin φ`. The complex
number `x 0 + x 1 * I` is `p.1 * (cos φ + sin φ * I)` and has norm `p.1`. -/
theorem rotPlane_angle (φ : ℝ) (p : ℝ × ℝ) (h1 : 0 < p.1) :
    Real.cos (pointAngle (axialRot φ (planePoint p))) = Real.cos φ ∧
      Real.sin (pointAngle (axialRot φ (planePoint p))) = Real.sin φ := by
  obtain ⟨h0, h1', -⟩ := rotPlane_coord φ p
  unfold pointAngle
  rw [h0, h1']
  set z : ℂ := ((p.1 * Real.cos φ : ℝ) : ℂ) + ((p.1 * Real.sin φ : ℝ) : ℂ) * Complex.I with hz
  have hnorm : ‖z‖ = p.1 := by
    rw [hz, Complex.norm_add_mul_I]
    have : (p.1 * Real.cos φ) ^ 2 + (p.1 * Real.sin φ) ^ 2 = p.1 ^ 2 := by
      have := Real.sin_sq_add_cos_sq φ
      linear_combination p.1 ^ 2 * this
    rw [this, Real.sqrt_sq h1.le]
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    linarith
  rw [Complex.cos_arg hz0, Complex.sin_arg, hnorm]
  simp only [hz, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im]
  constructor <;> field_simp <;> ring

end

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- For every real `c` and every `y` in `ℝ³`, `flipPoint (c • y) = c • flipPoint y`, where
`flipPoint y` is the point with the coordinates `(y 0, -y 1, -y 2)`. -/
theorem flipPoint_smul (c : ℝ) (y : Space) : flipPoint (c • y) = c • flipPoint y := by
  ext i
  simp only [flip_coord, PiLp.smul_apply, smul_eq_mul]
  ring

open MeasureTheory in
open scoped ENNReal in
/-- For `a`, `b` in `ℝ³`, `‖(1 / 2) • (a + flipPoint b)‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2`. By the triangle
inequality and `‖flipPoint b‖ = ‖b‖`. -/
theorem norm_sq_average_le (a b : Space) :
    ‖(1 / 2 : ℝ) • (a + CertCell.flipPoint b)‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h1 : ‖(1 / 2 : ℝ) • (a + CertCell.flipPoint b)‖ ≤ (1 / 2) * (‖a‖ + ‖b‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    gcongr
    exact (norm_add_le _ _).trans (le_of_eq (by rw [norm_flipPoint]))
  have h0 : 0 ≤ ‖(1 / 2 : ℝ) • (a + CertCell.flipPoint b)‖ := norm_nonneg _
  have h2 := mul_le_mul h1 h1 h0 (by positivity)
  nlinarith [norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]

section

open MeasureTheory
open scoped ENNReal ComplexOrder

/-- For every angle `θ` and index `a`, `flipPoint (frameUnit θ a) = frameSign a • frameUnit (-θ) a`:
the flip sends the frame vector at `θ` to the frame vector at `-θ` times the sign `frameSign a`. -/
theorem flip_frameUnit (θ : ℝ) (a : Fin 3) :
    flipPoint (frameUnit θ a) = frameSign a • frameUnit (-θ) a := by
  ext i
  rw [flip_coord, PiLp.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases i <;>
    simp [frameUnit, frameSign, CellCert.CellAnalysis.radialUnit, CellCert.CellAnalysis.angularUnit,
      CellCert.CellAnalysis.axialUnit]

/-- For every `y` in `ℝ³`, `pointPlane (flipPoint y) = ((pointPlane y).1, -(pointPlane y).2)`: the
flip keeps the distance to the third axis and changes the sign of the height. -/
theorem pointPlane_flip (y : Space) : pointPlane (flipPoint y) = ((pointPlane y).1, -(pointPlane y).2) := by
  obtain ⟨h0, h1, h2⟩ := flipPoint_coord y
  simp only [pointPlane, h0, h1, h2, neg_sq]

end

end Breakdown.CertCell

namespace Breakdown.CertCell.Assembly

open MeasureTheory in
/-- For `U : Fin 12 → ℂ`, `curlSq (strainOfVec U) = cnormSq (curlOfGrad (gradOf U))`: both are the
sum of the squared moduli of the three curl components of the gradient part of `U`. -/
theorem curlSq_strainOfVec (U : Fin 12 → ℂ) : CellCert.CellAnalysis.curlSq (strainOfVec U) = cnormSq (curlOfGrad (gradOf U)) := by
  simp only [CellCert.CellAnalysis.curlSq, cnormSq, curlComp_strainOfVec]

end Breakdown.CertCell.Assembly

namespace Breakdown.CertCell

section

open MeasureTheory

/-- For a cell box `L`, an angle `φ` and `p` in `ℝ × ℝ` with `0 ≤ p.1` and `0 ≤ p.2`, the point
`axialRot φ (planePoint p)` lies in the solid `L.solid` if and only if `p` lies in the
rectangle `L.rect`. The point has radius `p.1` and height `p.2`. -/
theorem rotPlane_mem_solid (L : CellCert.CellAnalysis.CellBox) (φ : ℝ) (p : ℝ × ℝ) (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2) :
    axialRot φ (planePoint p) ∈ L.solid ↔ p ∈ L.rect := by
  have hr := rotPlane_radius φ p h1
  obtain ⟨-, -, hz⟩ := rotPlane_coord φ p
  simp only [CellCert.CellAnalysis.CellBox.solid, CellCert.CellAnalysis.CellBox.rect, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc,
    CellCert.CellAnalysis.cylRadius, CellCert.CellAnalysis.cylHeight]
  rw [hr, hz, abs_of_nonneg h2]
  tauto

/-- If `0 ≤ p.1`, then `pointPlane (axialRot φ (planePoint p)) = p` for every angle `φ`: the
rotated point has radius `p.1` and height `p.2`. -/
theorem rot_plane_back (φ : ℝ) (p : ℝ × ℝ) (h1 : 0 ≤ p.1) :
    pointPlane (axialRot φ (planePoint p)) = p := by
  unfold pointPlane
  rw [rotPlane_radius φ p h1, (rotPlane_coord φ p).2.2]

end

end Breakdown.CertCell

/-! ### Lemmas shared by several modules -/

namespace Breakdown.PotentialShape

open MeasureTheory Polynomial in
open scoped ContDiff Topology in
/-- The time dependence of a scalar of the potential: `scalarValue P κ M w S σ y` is
`exp (2π i (labelTime κ.label) σ)` times its value at `σ = 0`. -/
theorem scalarValue_time (P : CertCell.GivenShape.ShapeParams) (κ : CertCell.GivenShape.FieldKey) (M : ℤ) (w : Bool) (S : PotScalar) (σ : ℝ)
    (y : Space) : scalarValue P κ M w S σ y =
      Complex.exp (((2 * Real.pi * (CertCell.labelTime κ.label : ℝ) * σ : ℝ) : ℂ) * Complex.I) *
        scalarValue P κ M w S 0 y := by
  unfold scalarValue
  have e : (((2 * Real.pi * (CertCell.labelTime κ.label : ℝ) * σ + (M : ℝ) * CertCell.pointAngle y +
      (κ.phaseIndex : ℝ) * P.radialPhase (‖y‖ ^ 2) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * (CertCell.labelTime κ.label : ℝ) * σ : ℝ) : ℂ) * Complex.I) +
      (((2 * Real.pi * (CertCell.labelTime κ.label : ℝ) * 0 + (M : ℝ) * CertCell.pointAngle y +
      (κ.phaseIndex : ℝ) * P.radialPhase (‖y‖ ^ 2) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [e, Complex.exp_add]
  ring

end Breakdown.PotentialShape

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell

open MeasureTheory Filter in
open scoped ENNReal ContDiff in
/-- The field `φ` conjugated by the flip of `ℝ³`: `flipConj φ σ y = flipPoint (φ σ (flipPoint y))`.
-/
def flipConj (φ : ℝ → Space → Space) : ℝ → Space → Space := fun σ y => flipPoint (φ σ (flipPoint y))

open Set Metric in
open scoped ContDiff NNReal Topology in
/-- The factor `exp (i M θ(y)) * (1 - h(y) ^ 2) ^ a` at a point `y` of `ℝ³`, where `θ = pointAngle`
and `h = heightRatio`. -/
def angularPart (M : ℤ) (a : ℕ) (y : Space) : ℂ :=
  Complex.exp ((((M : ℝ) * pointAngle y : ℝ) : ℂ) * Complex.I) * (((1 - CellCert.GivenFields.heightRatio y ^ 2) ^ a : ℝ) : ℂ)

end Breakdown.CertCell

namespace Breakdown.PotentialShape

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- The three components of a potential, as a finite set: `plus`, `minus` and `axial`. -/
def allPotComponents : Finset PotComponent := {.plus, .minus, .axial}

open Set Filter in
open scoped ContDiff Topology in
/-- The factor `exp (i M θ(y)) * (1 - h(y) ^ 2) ^ a` at a point `y` of `ℝ³`, times `polarSine y`
when the flag `s` is set. Here `θ = pointAngle` and `h = heightRatio`. -/
def angPart (M : ℤ) (s : Bool) (a : ℕ) (y : Space) : ℂ :=
  Complex.exp ((((M : ℝ) * CertCell.pointAngle y : ℝ) : ℂ) * Complex.I) *
    (((1 - CellCert.GivenFields.heightRatio y ^ 2) ^ a * (if s then polarSine y else 1) : ℝ) : ℂ)

end Breakdown.PotentialShape

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell

open Set Metric in
open scoped ContDiff NNReal Topology in
/-- The angular part `angularPart M a y` has norm at most one, for every integer `M`, every natural
`a` and every point `y` of `ℝ³`. -/
theorem norm_angularPart_le_one (M : ℤ) (a : ℕ) (y : Space) : ‖angularPart M a y‖ ≤ 1 := by
  rw [angularPart, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have h1 : CellCert.GivenFields.heightRatio y ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (CellCert.GivenFields.height_abs_le y)
  have h0 : 0 ≤ 1 - CellCert.GivenFields.heightRatio y ^ 2 := by linarith
  rw [abs_of_nonneg (pow_nonneg h0 _)]
  exact pow_le_one₀ h0 (by nlinarith [sq_nonneg (CellCert.GivenFields.heightRatio y)])

end Breakdown.CertCell
