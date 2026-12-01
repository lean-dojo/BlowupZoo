/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.TopStatements

/-!
# A field given by cell polynomials is equivariant under the reflection

The row fields of the instance are given on the mesh by polynomials, one for each cell and label,
and below the plane `z = 0` by reflection. `Breakdown.CertCell.cellVecField_flip_equivariant` shows
that such a field `F` commutes with the flip `y ↦ (y₀, -y₁, -y₂)` at every point with `y₂ ≠ 0`, if
the label set of each cell is closed under `labelFlip`. In symbols, `F.field box m σ (flipPoint y) =
flipPoint (F.field box m σ y)` for every time `σ`.
`NavierStokes.Unforced.CertCell.RowSharesInstance` uses it for the row shares.

## Motivation

The row fields of the instance are given on the mesh by polynomials, one for each cell and
label. Below the plane `z = 0` they are defined by reflection. The row shares of the cells
use the average of a right side with its reflection, so one needs to know that such a field
commutes with the reflection `z ↦ −z`. This module proves it. It serves the row shares of
the cell layer (question `unforced`).

## The idea

The reflection `flipPoint` keeps the first coordinate and changes the sign of the other two.
In cylindrical coordinates it sends the angle `θ` to `−θ` and the height `z` to `−z`, and it
maps the frame vector `e_a(θ)` to `frameSign a · e_a(−θ)`. The value of a cell field below the
plane is defined as `frameSign a` times the value of the label `labelFlip ι` at the mirror
point, and the phase of the label `labelFlip ι` at `−θ` is the phase of `ι` at `θ`. If the set
of labels of each cell is closed under `labelFlip`, the sum over the labels at the reflected
point is the reflection of the sum at the point. The cells themselves are symmetric, since
they are defined with `|z|`.

## Main results

* **all** `Breakdown.CertCell.cellVecField_flip_equivariant`: for a cell vector field `F` whose
  label sets are closed under `labelFlip`, every time `σ` and every point `y` with `y₂ ≠ 0`,
  `F.field box m σ (flipPoint y) = flipPoint (F.field box m σ y)`.
* **general lemma** `Breakdown.CertCell.Internal.GeneratorFlip.planeValue_flip`,
  `Breakdown.CertCell.Internal.GeneratorFlip.cell_sum_flip`: for `z ≠ 0`, the plane value of the
  label `labelFlip ι` at `(r, −z)` is `frameSign a` times that of `ι` at `(r, z)`; and the sum over
  the labels of one cell at the reflected point is the reflection of the sum.
* **general lemma** `Breakdown.CertCell.Internal.GeneratorFlip.labelPhase_labelFlip`,
  `Breakdown.CertCell.flip_frameUnit` (in
  `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`),
  `Breakdown.CertCell.Internal.GeneratorFlip.flip_mem_solid`: the phase of `labelFlip ι` at `−θ` is
  the phase of `ι` at `θ`; the reflection of a frame vector; a point lies in the solid of a cell box
  exactly when its reflection does.
* **general lemma** `Breakdown.CertCell.pointPlane_flip` (in
  `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`),
  `Breakdown.CertCell.Internal.GeneratorFlip.pointAngle_flip`: the half plane coordinates of the
  reflected point are `(r, −z)`, and its angle is `−θ` or `−θ + 2π`.

There are 10 further declarations on the coordinates of the reflection, on the periodicity
of the frame and of the phase, and the reflection as a linear map.

## Relations

`Breakdown.CertCell.CellVecField`, `labelFlip`, `flipPoint` and `frameSign` are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`; the module imports
`NavierStokes.Unforced.CertCell.TopStatements`.
`NavierStokes.Unforced.CertCell.RowSharesInstance` uses `cellVecField_flip_equivariant` and
`labelFlip_involutive`.

The module uses the shared lemma `Breakdown.CertCell.labelFlip_labelFlip` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

## What stays open

Nothing: the statement is proved for all cell fields with label sets closed under
`labelFlip`. The generators of the row fields have such label sets by their definition, which
`NavierStokes.Unforced.CertCell.RowSharesInstance` checks.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace Internal.GeneratorFlip

open CellCert.CellAnalysis (CellBox radialUnit angularUnit axialUnit)

def flipLinear : Space →ₗ[ℝ] Space where
  toFun := flipPoint
  map_add' x y := by
    ext i
    simp only [flip_coord, PiLp.add_apply]
    ring
  map_smul' c x := by
    ext i
    simp only [flip_coord, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem flipLinear_apply (y : Space) : flipLinear y = flipPoint y := rfl

theorem flip_mem_solid (K : CellBox) (y : Space) : flipPoint y ∈ K.solid ↔ y ∈ K.solid := by
  have h1 : CellCert.CellAnalysis.cylRadius (flipPoint y) = CellCert.CellAnalysis.cylRadius y := by
    simp only [CellCert.CellAnalysis.cylRadius, flip_coord_zero, flip_coord_one, neg_sq]
  have h2 : |CellCert.CellAnalysis.cylHeight (flipPoint y)| = |CellCert.CellAnalysis.cylHeight y| := by
    simp only [CellCert.CellAnalysis.cylHeight, flip_two, abs_neg]
  unfold CellBox.solid
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h1, h2]

theorem pointAngle_flip (y : Space) :
    pointAngle (flipPoint y) = -pointAngle y ∨ pointAngle (flipPoint y) = -pointAngle y + 2 * Real.pi := by
  have e : ((flipPoint y 0 : ℝ) : ℂ) + ((flipPoint y 1 : ℝ) : ℂ) * Complex.I
      = starRingEnd ℂ (((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I) := by
    rw [flip_coord_zero, flip_coord_one]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  unfold pointAngle
  rw [e, Complex.arg_conj]
  split_ifs with h
  · right
    rw [h]
    ring
  · left
    rfl

theorem labelPhase_labelFlip (m : ℕ) (ι : ℤ × ℤ) (σ θ : ℝ) :
    labelPhase m (labelFlip ι) σ (-θ) = labelPhase m ι σ θ := by
  unfold labelPhase labelTime labelAzimuth labelFlip
  congr 1
  push_cast
  ring

theorem planeValue_flip {count : ℕ} (F : CellVecField count) (box : Fin count → CellBox)
    (K : Fin count) (ι : ℤ × ℤ) (a : Fin 3) (r z : ℝ) (hz : z ≠ 0) :
    F.planeValue box K (labelFlip ι) a (r, -z) = (frameSign a : ℂ) * F.planeValue box K ι a (r, z) := by
  unfold CellVecField.planeValue labelValueAt
  dsimp only
  rcases lt_or_gt_of_ne hz with h | h
  · have h1 : 0 ≤ -z := by linarith
    have h2 : ¬ 0 ≤ z := by linarith
    rw [ite_eq_left h1, ite_eq_right h2, ← mul_assoc, ← Complex.ofReal_mul, frameSign_mul_self,
      Complex.ofReal_one, one_mul]
  · have h1 : ¬ 0 ≤ -z := by linarith
    have h2 : 0 ≤ z := by linarith
    rw [ite_eq_right h1, ite_eq_left h2, labelFlip_labelFlip, neg_neg]

theorem phase_planeValue_flip {count : ℕ} (F : CellVecField count) (box : Fin count → CellBox)
    (m : ℕ) (K : Fin count) (ι : ℤ × ℤ) (a : Fin 3) (σ θ r z : ℝ) (hz : z ≠ 0) :
    labelPhase m ι σ (-θ) * F.planeValue box K ι a (r, -z)
      = (frameSign a : ℂ) * (labelPhase m (labelFlip ι) σ θ * F.planeValue box K (labelFlip ι) a (r, z)) := by
  have h1 := labelPhase_labelFlip m (labelFlip ι) σ θ
  have h2 := planeValue_flip F box K (labelFlip ι) a r z hz
  rw [labelFlip_labelFlip] at h1 h2
  rw [h1, h2]
  ring

theorem cell_sum_flip {count : ℕ} (F : CellVecField count) (box : Fin count → CellBox) (m : ℕ)
    (hflip : ∀ K ι, ι ∈ F.labels K → labelFlip ι ∈ F.labels K) (σ θ r z : ℝ) (hz : z ≠ 0)
    (K : Fin count) :
    (∑ ι ∈ F.labels K, ∑ a : Fin 3,
      (labelPhase m ι σ (-θ) * F.planeValue box K ι a (r, -z)).re • frameUnit (-θ) a)
      = flipPoint (∑ ι ∈ F.labels K, ∑ a : Fin 3,
      (labelPhase m ι σ θ * F.planeValue box K ι a (r, z)).re • frameUnit θ a) := by
  rw [← flipLinear_apply]
  simp only [map_sum, map_smul, flipLinear_apply, flip_frameUnit, smul_smul]
  refine Finset.sum_nbij' labelFlip labelFlip (fun ι h => hflip K ι h) (fun ι h => hflip K ι h)
    (fun ι _ => labelFlip_labelFlip ι) (fun ι _ => labelFlip_labelFlip ι) ?_
  intro ι _
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [phase_planeValue_flip F box m K ι a σ θ r z hz, Complex.re_ofReal_mul, mul_comm]

end Internal.GeneratorFlip

open Internal.GeneratorFlip in
/-- A cell vector field `F` whose label sets are closed under `labelFlip` commutes with the
reflection `flipPoint` off the plane `z = 0`. For every time `σ` and every point `y` with `y 2 ≠ 0`,
`F.field box m σ (flipPoint y) = flipPoint (F.field box m σ y)`. -/
theorem cellVecField_flip_equivariant {count : ℕ} (F : CellVecField count)
    (box : Fin count → CellCert.CellAnalysis.CellBox) (m : ℕ)
    (hflip : ∀ K ι, ι ∈ F.labels K → labelFlip ι ∈ F.labels K) (σ : ℝ) (y : Space) (hy : y 2 ≠ 0) :
    F.field box m σ (flipPoint y) = flipPoint (F.field box m σ y) := by
  have hz : (pointPlane y).2 ≠ 0 := hy
  have hang : ∀ K, (∑ ι ∈ F.labels K, ∑ a : Fin 3,
      (labelPhase m ι σ (pointAngle (flipPoint y))
        * F.planeValue box K ι a (pointPlane (flipPoint y))).re • frameUnit (pointAngle (flipPoint y)) a)
      = ∑ ι ∈ F.labels K, ∑ a : Fin 3,
      (labelPhase m ι σ (-pointAngle y)
        * F.planeValue box K ι a ((pointPlane y).1, -(pointPlane y).2)).re • frameUnit (-pointAngle y) a := by
    intro K
    rw [pointPlane_flip]
    rcases pointAngle_flip y with h | h
    · rw [h]
    · rw [h]
      simp only [labelPhase_shift, frameUnit_shift]
  unfold CellVecField.field
  conv_rhs => rw [← flipLinear_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun K _ => ?_)
  by_cases hK : y ∈ (box K).solid
  · rw [Set.indicator_of_mem ((flip_mem_solid _ _).2 hK), Set.indicator_of_mem hK]
    beta_reduce
    rw [hang K, cell_sum_flip F box m hflip σ (pointAngle y) _ _ hz K]
    rfl
  · rw [Set.indicator_of_notMem (mt (flip_mem_solid _ _).1 hK), Set.indicator_of_notMem hK, map_zero]

end CertCell

end Breakdown
