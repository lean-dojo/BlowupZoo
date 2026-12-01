/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.AssemblyRowRemovalAlgebra
public import NavierStokes.Unforced.CertCell.LabelRowProfile
public import NavierStokes.Unforced.CertCell.PeriodicSecondOrder
public import NavierStokes.Unforced.CertCell.HarmonicProfiles
public import NavierStokes.Unforced.CertCell.HarmonicPressureLift
public import NavierStokes.Unforced.CertCell.VelocitySixthIntegral
public import NavierStokes.Unforced.CertCell.SixthPower
public import NavierStokes.Unforced.CertCell.SecondDerivEnergyIdentity
import PDE.Analysis.LinearAlgebra.Matrix
import PDE.Analysis.MeasureTheory.AlmostEverywhere
import PDE.Analysis.MeasureTheory.Integrability

/-!
# Removing the tails and the expansion error from the row term

We bound the row vector of a cell, in the inverse of the row weight, by the true row moments in the
inverse of the base weight. `Breakdown.CertCell.Assembly.rowRemoval` proves `RowRemovalHolds`: under
`IsRowValues` and `RowConditions`, the price is the row costs times `tailStrainSq` and `tailVelSq`,
plus the inverse weighted square of `rowMoment - rowVector - tailRow` for `leakGram`. The proof is a
duality argument from the condition `weight_dominates`.
`Breakdown.CertCell.cellResidualFromConditions_of` passes the theorem to
`Breakdown.CertCell.Assembly.rowStage_of_parts`.

## Motivation

The elimination stage leaves a term that measures the row vector of a cell in the inverse of
the row weight. The row share of the cell is the same kind of expression for the true row
moments of the right side, in the inverse of the base weight. This module bounds the first by
the second, at the price of tail norms and of the error of the row moment expansion. It serves
the cell calculus of the chain from a cell system (question `unforced`): the row stage of the
assembly of the form of one cell.

## The idea

Write `r` for the row vector, `m` for the row moments, `t` for the tail row and
`e = m - r - t`, so that `r = m - t - e`. The tail row is a sum over the resolved modes of a
gradient part and a velocity part (`crossRow`): moments of the tail of the mode against the
tail tests of the rows. The condition `weight_dominates` says that the row weight dominates
the base weight plus the Gram matrices of the tail tests divided by the row costs plus the
leak Gram matrix. By duality the form of the inverse row weight at `r` is at most the form of
the inverse base weight at `m`, plus the row costs times the squared tail norms, plus the form
of the inverse leak Gram matrix at `e`. The tail norms that appear are `tailStrainSq` and
`tailVelSq`.

## Main results

* **all** `Breakdown.CertCell.Assembly.rowRemoval`: the proposition `RowRemovalHolds`. Its
  hypotheses are `AssemblyRegular`, `TrueFieldRegular`, row values (`IsRowValues`),
  `RowConditions` and `BandProfileIntegrable`. For every cell and cell tuple the inverse
  weighted square of `rowVector` for `rowWeight` is at most the inverse weighted square of
  `rowMoment` for `rowBaseWeight`, plus `∑_ι (rowStrainCost_ι tailStrainSq_ι +
  rowVelCost_ι tailVelSq_ι)` over the resolved modes, plus the inverse weighted square of
  `rowMoment - rowVector - tailRow` for `leakGram`.
* **all** `Breakdown.CertCell.Assembly.rowRemoval_core`: the same inequality with the
  hypotheses that the proof uses.
* **all** `Breakdown.CertCell.Assembly.Internal.RowRemoval.tailRow_split`: for a periodic
  field of second order with a periodic pressure and bounded tail tests, `tailRow` is the sum
  over the resolved modes of the gradient part and the velocity part of `crossRow`.
* **all** `Breakdown.CertCell.Assembly.Internal.RowRemoval.tail_bound`: for `c > 0` and every
  vector `y`, `-2 Re⟨crossRow, y⟩ - c⁻¹ ⟨y, T y⟩ ≤ c ∫ lineWeight |tail part|²`, where `T` is
  the Gram matrix of the tail tests of that part; the form of `T` is nonnegative.
* **all** `Breakdown.CertCell.Assembly.Internal.RowRemoval.strain_eq`,
  `Breakdown.CertCell.Assembly.Internal.RowRemoval.vel_eq`: `tailStrainSq` and `tailVelSq` are
  the integrals of `lineWeight` times the squares of the gradient and velocity components of
  `tailProfile`.
* **definition** `Breakdown.CertCell.Assembly.Internal.RowRemoval.crossRow`: for each row the
  integral of `lineWeight` times the gradient (or velocity) components of the tail of a mode
  against the tail test of the row.
* **all** `Breakdown.CertCell.Assembly.Internal.RowRemoval.profile_facts`,
  `Breakdown.CertCell.Assembly.Internal.RowRemoval.grad_facts`: the components of the tails
  of a mode are measurable with `lineWeight |·|²` integrable on the cell.

And one further lemma that rewrites the Gram matrix of the tail tests.

## Relations

`Breakdown.CertCell.Assembly.RowRemovalHolds` is stated in
`NavierStokes.Unforced.CertCell.AssemblyStatements`. The duality argument is
`Breakdown.CertCell.Assembly.Internal.RowRemoval.assemble` of
`NavierStokes.Unforced.CertCell.AssemblyRowRemovalAlgebra`; the regularity of the modes comes
from `NavierStokes.Unforced.CertCell.LabelRowProfile` and
`NavierStokes.Unforced.CertCell.PeriodicSecondOrder`.
`NavierStokes.Unforced.CertCell.CellLayerResidualClosed` passes `rowRemoval` to
`Breakdown.CertCell.Assembly.rowStage_of_parts`.

## What stays open

The domination of the weights (`weight_dominates`), the positive row costs and the bounded
tail tests are fields of `RowConditions`, a condition on the entries of a cell system. The
size of the expansion error is the subject of the row moment expansion.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix
open scoped ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCalculus

namespace Internal.RowRemoval

section Apply

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

lemma grad_facts (K : Fin D.mesh.count) (hK : IsCellBox (D.mesh.box K)) {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {Pg : ℝ → Space → Space} (hv : IsPeriodicSecondOrder v G H) (hp : IsPeriodicPressure Pg)
    (ι : ℤ × ℤ) (d : ℕ) :
    (∀ a b, AEStronglyMeasurable (fun p => gradAt D.azimuthOrder ι G a b p
        - (D.mesh.box K).proj d d (fun p' => gradAt D.azimuthOrder ι G a b p') p)
        (volume.restrict (D.mesh.box K).rect) ∧
      Integrable (fun p => (D.mesh.box K).lineWeight p.1 * ‖gradAt D.azimuthOrder ι G a b p
        - (D.mesh.box K).proj d d (fun p' => gradAt D.azimuthOrder ι G a b p') p‖ ^ 2)
        (volume.restrict (D.mesh.box K).rect)) ∧
    (∀ a, AEStronglyMeasurable (fun p => velAt D.azimuthOrder ι v a p
        - (D.mesh.box K).proj d d (fun p' => velAt D.azimuthOrder ι v a p') p)
        (volume.restrict (D.mesh.box K).rect) ∧
      Integrable (fun p => (D.mesh.box K).lineWeight p.1 * ‖velAt D.azimuthOrder ι v a p
        - (D.mesh.box K).proj d d (fun p' => velAt D.azimuthOrder ι v a p') p‖ ^ 2)
        (volume.restrict (D.mesh.box K).rect)) := by
  have hI := CellCalculus.Internal.LabelRowProfile.profile_integrable harmonicLift_holds
    harmonicPressureLift_holds (D.mesh.box K) hK D.azimuthOrder v G H Pg hv hp ι
  obtain ⟨mV, mG, -, -⟩ := CellCalculus.Internal.LabelRowProfile.profile_measurable (D.mesh.box K) hK
    D.azimuthOrder v G H Pg hv hp ι
  have n1 := fun p => cnorm_nonneg (velArray D.azimuthOrder ι v p)
  have n2 := fun p => cnorm_nonneg (fun a => ∑ c, slopeAt D.azimuthOrder ι H a c c p)
  have n3 := fun p => cnorm_nonneg (velArray D.azimuthOrder ι Pg p)
  have n4 := fun p => Finset.sum_nonneg (s := Finset.univ)
    (fun a _ => cnorm_nonneg (gradArray D.azimuthOrder ι G p a))
  refine ⟨fun a b => tail_part hK (mG a b) hI (fun p _ => ?_) d d,
    fun a => tail_part hK (mV a) hI (fun p _ => ?_) d d⟩
  · have h1 : ‖gradAt D.azimuthOrder ι G a b p‖ ^ 2 ≤ cnormSq (gradArray D.azimuthOrder ι G p a) := by
      simp only [cnormSq, gradArray]
      exact Finset.single_le_sum (f := fun b' => ‖gradAt D.azimuthOrder ι G a b' p‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ b)
    have h2 : cnormSq (gradArray D.azimuthOrder ι G p a) ≤ ∑ a', cnormSq (gradArray D.azimuthOrder ι G p a') :=
      Finset.single_le_sum (f := fun a' => cnormSq (gradArray D.azimuthOrder ι G p a'))
        (fun _ _ => cnorm_nonneg _) (Finset.mem_univ a)
    linarith [n1 p, n2 p, n3 p]
  · have h1 : ‖velAt D.azimuthOrder ι v a p‖ ^ 2 ≤ cnormSq (velArray D.azimuthOrder ι v p) := by
      simp only [cnormSq, velArray]
      exact Finset.single_le_sum (f := fun a' => ‖velAt D.azimuthOrder ι v a' p‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ a)
    linarith [n2 p, n3 p, n4 p]

lemma profile_facts (K : Fin D.mesh.count) (hK : IsCellBox (D.mesh.box K)) {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {Pg : ℝ → Space → Space} (hv : IsPeriodicSecondOrder v G H) (hp : IsPeriodicPressure Pg)
    (ι : ℤ × ℤ) (j : Fin 12) :
    AEStronglyMeasurable (fun p => tailProfile D R K ι v G p j) (volume.restrict (D.mesh.box K).rect) ∧
      Integrable (fun p => (D.mesh.box K).lineWeight p.1 * ‖tailProfile D R K ι v G p j‖ ^ 2)
        (volume.restrict (D.mesh.box K).rect) := by
  by_cases hj : j.val < 9
  · obtain ⟨hg, -⟩ := grad_facts D K hK hv hp ι ((R.layouts K).layout ι).degCoef
    have e : ∀ p, tailProfile D R K ι v G p j
        = gradAt D.azimuthOrder ι G ⟨j.val / 3, by omega⟩ ⟨j.val % 3, by omega⟩ p
          - (D.mesh.box K).proj ((R.layouts K).layout ι).degCoef ((R.layouts K).layout ι).degCoef
            (fun p' => gradAt D.azimuthOrder ι G ⟨j.val / 3, by omega⟩ ⟨j.val % 3, by omega⟩ p') p := by
      intro p
      simp only [tailProfile, pairVec, dite_eq_left hj]
    simp only [e]
    exact hg _ _
  · obtain ⟨-, hw⟩ := grad_facts D K hK hv hp ι (((R.layouts K).layout ι).degCoef - 1)
    have e : ∀ p, tailProfile D R K ι v G p j
        = velAt D.azimuthOrder ι v ⟨j.val - 9, by omega⟩ p
          - (D.mesh.box K).proj (((R.layouts K).layout ι).degCoef - 1) (((R.layouts K).layout ι).degCoef - 1)
            (fun p' => velAt D.azimuthOrder ι v ⟨j.val - 9, by omega⟩ p') p := by
      intro p
      simp only [tailProfile, pairVec, dite_eq_right hj]
    simp only [e]
    exact hw _

lemma strain_eq (K : Fin D.mesh.count) (hK : IsCellBox (D.mesh.box K)) {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {Pg : ℝ → Space → Space} (hv : IsPeriodicSecondOrder v G H) (hp : IsPeriodicPressure Pg) (ι : ℤ × ℤ) :
    tailStrainSq D R K ι G = ∫ p in (D.mesh.box K).rect, (D.mesh.box K).lineWeight p.1 *
      ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => decide (j.val < 9) = true),
        ‖tailProfile D R K ι v G p j‖ ^ 2 := by
  obtain ⟨hg, -⟩ := grad_facts D K hK hv hp ι ((R.layouts K).layout ι).degCoef
  have e : ∀ p, (D.mesh.box K).lineWeight p.1 *
      ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => decide (j.val < 9) = true), ‖tailProfile D R K ι v G p j‖ ^ 2
      = ∑ a : Fin 3, ∑ b : Fin 3, (D.mesh.box K).lineWeight p.1 * ‖gradAt D.azimuthOrder ι G a b p
        - (D.mesh.box K).proj ((R.layouts K).layout ι).degCoef ((R.layouts K).layout ι).degCoef
            (fun p' => gradAt D.azimuthOrder ι G a b p') p‖ ^ 2 := by
    intro p
    simp only [tailProfile, pair_strain, Finset.mul_sum]
  simp only [e]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hg a b).2]
  simp only [tailStrainSq, CellBox.tailNormSq, CellBox.normSqOn, CellBox.lineWeightFn]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (hg a b).2]

lemma vel_eq (K : Fin D.mesh.count) (hK : IsCellBox (D.mesh.box K)) {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {Pg : ℝ → Space → Space} (hv : IsPeriodicSecondOrder v G H) (hp : IsPeriodicPressure Pg) (ι : ℤ × ℤ) :
    tailVelSq D R K ι v = ∫ p in (D.mesh.box K).rect, (D.mesh.box K).lineWeight p.1 *
      ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => decide (j.val < 9) = false),
        ‖tailProfile D R K ι v G p j‖ ^ 2 := by
  obtain ⟨-, hw⟩ := grad_facts D K hK hv hp ι (((R.layouts K).layout ι).degCoef - 1)
  have e : ∀ p, (D.mesh.box K).lineWeight p.1 *
      ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => decide (j.val < 9) = false), ‖tailProfile D R K ι v G p j‖ ^ 2
      = ∑ a : Fin 3, (D.mesh.box K).lineWeight p.1 * ‖velAt D.azimuthOrder ι v a p
        - (D.mesh.box K).proj (((R.layouts K).layout ι).degCoef - 1) (((R.layouts K).layout ι).degCoef - 1)
            (fun p' => velAt D.azimuthOrder ι v a p') p‖ ^ 2 := by
    intro p
    simp only [tailProfile, pair_vel, Finset.mul_sum]
  simp only [e]
  rw [integral_finsetSum _ fun a _ => (hw a).2]
  simp only [tailVelSq, CellBox.tailNormSq, CellBox.normSqOn, CellBox.lineWeightFn]

lemma pairMatrix_eq {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (b : Bool) (ι : ℤ × ℤ) :
    tailGramPart D K B b ι = fun i i' => ∫ p in (D.mesh.box K).rect, ((D.mesh.box K).lineWeight p.1 : ℂ) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => decide (j.val < 9) = b),
        (starRingEnd ℂ) (B.rowTailTest i ι p j) * B.rowTailTest i' ι p j := by
  funext i i'
  simp only [tailGramPart, Finset.sum_filter]

/-- For each row the integral of `lineWeight` times the gradient (or velocity) components of the
tail of a mode against the tail test of the row. -/
def crossRow {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (b : Bool) (ι : ℤ × ℤ) : Fin B.rowCount → ℂ :=
  fun i => ∫ p in (D.mesh.box K).rect, ((D.mesh.box K).lineWeight p.1 : ℂ) *
    ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => decide (j.val < 9) = b),
      tailProfile D R K ι v G p j * (starRingEnd ℂ) (B.rowTailTest i ι p j)

end Apply

section Split

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

/-- The tail row `tailRow` of a cell is the sum over the resolved modes of the gradient part and the
velocity part of `crossRow`. This holds on a valid cell box for a periodic field of second order
with a periodic pressure, when the tail tests of the resolved modes are bounded on the cell. -/
lemma tailRow_split {V : Type} (K : Fin D.mesh.count) (hK : IsCellBox (D.mesh.box K)) (B : CellBlocks V)
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {Pg : ℝ → Space → Space}
    (hv : IsPeriodicSecondOrder v G H) (hp : IsPeriodicPressure Pg)
    (hb : ∀ i, ∀ ι ∈ D.mesh.resolved K, ∀ j, IsBoundedOnCell D K (fun p => B.rowTailTest i ι p j)) :
    tailRow D R K B v G = ∑ ι ∈ D.mesh.resolved K, (crossRow D R K B v G true ι + crossRow D R K B v G false ι) := by
  funext i
  simp only [tailRow, Finset.sum_apply, Pi.add_apply, crossRow]
  refine Finset.sum_congr rfl fun ι hι => ?_
  obtain ⟨C0, -, hb0⟩ := exists_nonneg_ae_forall_norm_le (CellCert.CellAnalysis.rect_meas _) (fun i p j => B.rowTailTest i ι p j)
    (fun i j => (hb i ι hι j).2)
  have hcross := fun b : Bool => integrable_ofReal_mul_sum_mul_conj (Finset.univ.filter (fun j : Fin 12 => decide (j.val < 9) = b))
    (fun p => (D.mesh.box K).lineWeight p.1) (tailProfile D R K ι v G) (fun i p j => B.rowTailTest i ι p j)
    (weight_integrable _) (weight_nonneg hK) (fun j _ => (profile_facts D R K hK hv hp ι j).1)
    (fun j _ => (profile_facts D R K hK hv hp ι j).2) (fun i j _ => (hb i ι hι j).1)
    (hb0.mono fun p hp i j _ => hp i j) i
  rw [← integral_add (hcross true) (hcross false)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only
  rw [← mul_add, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  cases decide (j.val < 9) <;> simp

/-- For `c > 0` and every vector `y`, `-2 Re⟨crossRow, y⟩ - c⁻¹ ⟨y, T y⟩ ≤ c ∫ lineWeight |tail
part|²`, and `c⁻¹ ⟨y, T y⟩ ≥ 0`. Here `T = tailGramPart D K B b ι` is the Gram matrix of the tail
tests of the gradient or the velocity part, and the tail part is that part of
`tailProfile D R K ι v G`. The hypotheses are a valid cell box, a periodic field of second order
with a periodic pressure, and tail tests of the mode `ι` that are bounded on the cell. -/
lemma tail_bound {V : Type} (K : Fin D.mesh.count) (hK : IsCellBox (D.mesh.box K)) (B : CellBlocks V)
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {Pg : ℝ → Space → Space}
    (hv : IsPeriodicSecondOrder v G H) (hp : IsPeriodicPressure Pg) (ι : ℤ × ℤ)
    (hb : ∀ i j, IsBoundedOnCell D K (fun p => B.rowTailTest i ι p j)) (b : Bool) {c : ℝ} (hc : 0 < c)
    (y : Fin B.rowCount → ℂ) :
    0 ≤ c⁻¹ * Coupling.quadForm (tailGramPart D K B b ι) y ∧
      -(2 * (star (crossRow D R K B v G b ι) ⬝ᵥ y).re) - c⁻¹ * Coupling.quadForm (tailGramPart D K B b ι) y
        ≤ c * ∫ p in (D.mesh.box K).rect, (D.mesh.box K).lineWeight p.1 *
          ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => decide (j.val < 9) = b),
            ‖tailProfile D R K ι v G p j‖ ^ 2 := by
  obtain ⟨C0, hC0, hb0⟩ := exists_nonneg_ae_forall_norm_le (CellCert.CellAnalysis.rect_meas _) (fun i p j => B.rowTailTest i ι p j)
    (fun i j => (hb i j).2)
  rw [pairMatrix_eq]
  exact tail_piece (Finset.univ.filter (fun j : Fin 12 => decide (j.val < 9) = b))
    (fun p => (D.mesh.box K).lineWeight p.1) (tailProfile D R K ι v G) (fun i p j => B.rowTailTest i ι p j)
    (weight_integrable _) (weight_nonneg hK) (fun j _ => (profile_facts D R K hK hv hp ι j).1)
    (fun j _ => (profile_facts D R K hK hv hp ι j).2) (fun i j _ => (hb i j).1) hC0
    (hb0.mono fun p hp i j _ => hp i j) hc y

end Split

end Internal.RowRemoval

open Internal.RowRemoval in
/-- The row vector in the inverse row weight is bounded by the row moments, the tails and the
expansion error. For row values (`IsRowValues`), `RowConditions` and a cell tuple, the inverse
weighted square of `rowVector` for `rowWeight` is at most that of `rowMoment` for `rowBaseWeight`,
plus the sum over the resolved modes of `rowStrainCost ι * tailStrainSq ι + rowVelCost ι * tailVelSq
ι`, plus that of `rowMoment - rowVector - tailRow` for `leakGram`. The proof splits `tailRow` into
its gradient and velocity parts (`tailRow_split`), bounds each part with `tail_bound`, and concludes
with the duality argument `Internal.RowRemoval.assemble` from the field `weight_dominates` of
`RowConditions`. -/
theorem rowRemoval_core {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)
    (A : AssemblyEntry D R) (tauMax : ℝ) (hT : Instance.IsRowValues D.mesh D.rows D.azimuthOrder tauMax)
    (hC : RowConditions D R A) (K : Fin D.mesh.count) (q : Fin k → ℝ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (g : ℝ → Space → Space) (κ : Fin k → ℝ) (F Pg : ℝ → Space → Space)
    (ht : IsCellTuple D K q v G H g κ F Pg) (ζ : Fin k → ℝ) (η : Fin (R.portCount K) → ℂ) :
    Coupling.inverseWeightedSq (A.blocks K).rowWeight
        (rowVector D K (A.blocks K) (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) (fun ι => bandProfile D ι v G))
      ≤ Coupling.inverseWeightedSq (rowBaseWeight D K (A.blocks K)) (rowMoment D K (A.blocks K) F)
        + ∑ ι ∈ D.mesh.resolved K, ((A.blocks K).rowStrainCost ι * tailStrainSq D R K ι G
            + (A.blocks K).rowVelCost ι * tailVelSq D R K ι v)
        + Coupling.inverseWeightedSq (leakGram D K (A.blocks K))
            (rowMoment D K (A.blocks K) F
              - rowVector D K (A.blocks K) (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η)
                  (fun ι => bandProfile D ι v G)
              - tailRow D R K (A.blocks K) v G) := by
  have hv : IsPeriodicSecondOrder v G H :=
    periodicSecondOrder_of_perturbation (Bridge.velocitySixthIntegral ⟨_, sixthPowerGradientBound_four_thirds⟩)
      Bridge.secondDerivEnergyIdentity _ _ v G H g ht.perturbation
  have hK : IsCellBox (D.mesh.box K) := hC.mesh_valid.box_valid K
  have hsplit := tailRow_split D R K hK (A.blocks K) hv ht.pressure (hC.tail_test_bounded K)
  have hblock : ∀ i i', rowGram D K (A.blocks K) i i' ≠ 0 →
      (A.blocks K).rowLabel i = (A.blocks K).rowLabel i' := by
    intro i i' hne
    by_contra hl
    exact hne (by simp only [rowGram, ite_eq_right hl])
  have hL : (leakGram D K (A.blocks K)).PosDef :=
    posDef_of_apply_eq_div_of_posDef (hC.gram_pos K) (fun i => (A.blocks K).leakWeight ((A.blocks K).rowLabel i))
      (fun i => hC.leak_weight_pos K _ (hC.label_tested K i)) (fun i i' h => by simp only [hblock i i' h])
      (fun i i' => rfl)
  have hW : ((A.blocks K).rowWeight - rowBaseWeight D K (A.blocks K)
      - ∑ ι ∈ D.mesh.resolved K, (((A.blocks K).rowStrainCost ι : ℂ))⁻¹ • tailGramPart D K (A.blocks K) true ι
      - ∑ ι ∈ D.mesh.resolved K, (((A.blocks K).rowVelCost ι : ℂ))⁻¹ • tailGramPart D K (A.blocks K) false ι
      - (((1 : ℝ) : ℂ))⁻¹ • leakGram D K (A.blocks K)).PosSemidef := by
    rw [Complex.ofReal_one, inv_one, one_smul]
    exact hC.weight_dominates K
  rw [← one_mul (Coupling.inverseWeightedSq (leakGram D K (A.blocks K)) _)]
  refine assemble (D.mesh.resolved K) (fun ι => tailGramPart D K (A.blocks K) true ι)
    (fun ι => tailGramPart D K (A.blocks K) false ι) (A.blocks K).rowStrainCost (A.blocks K).rowVelCost
    (rowVector D K (A.blocks K) (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) (fun ι => bandProfile D ι v G))
    (rowMoment D K (A.blocks K) F)
    (rowMoment D K (A.blocks K) F
      - rowVector D K (A.blocks K) (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) (fun ι => bandProfile D ι v G)
      - tailRow D R K (A.blocks K) v G)
    (fun ι => crossRow D R K (A.blocks K) v G true ι) (fun ι => crossRow D R K (A.blocks K) v G false ι)
    (fun ι => tailStrainSq D R K ι G) (fun ι => tailVelSq D R K ι v) ?_ hL one_pos hW ?_ ?_ ?_
  · refine posDef_of_apply_eq_div_of_posDef (hC.gram_pos K) (fun i => D.rows.testWeight K ((A.blocks K).rowLabel i))
      (fun i => hT.weight_pos K _ (hC.label_tested K i)) (fun i i' h => by simp only [hblock i i' h])
      (fun i i' => rfl)
  · intro ι hι y
    have h := tail_bound D R K hK (A.blocks K) hv ht.pressure ι (fun i j => hC.tail_test_bounded K i ι hι j) true
      (hC.costs_pos K ι hι).1 y
    rw [← strain_eq D R K hK hv ht.pressure ι] at h
    exact h
  · intro ι hι y
    have h := tail_bound D R K hK (A.blocks K) hv ht.pressure ι (fun i j => hC.tail_test_bounded K i ι hι j) false
      (hC.costs_pos K ι hι).2 y
    rw [← vel_eq D R K hK hv ht.pressure ι] at h
    exact h
  · rw [hsplit]
    abel

open Internal.RowRemoval in
/-- The row removal inequality holds under the row conditions: this is the proposition
`RowRemovalHolds`. For every cell tuple, under `IsRowValues` and `RowConditions`, the inverse
weighted square of `rowVector` for `rowWeight` is at most that of `rowMoment` for `rowBaseWeight`,
plus the row costs times `tailStrainSq` and `tailVelSq` over the resolved modes, plus that of
`rowMoment - rowVector - tailRow` for `leakGram`. The proof is `rowRemoval_core`, which does not use
the hypotheses `AssemblyRegular`, `TrueFieldRegular` and `BandProfileIntegrable` of the proposition.
-/
theorem rowRemoval : RowRemovalHolds := by
  intro k C nE nM D R A _ _ tauMax hT hC _ K q v G H g κ F Pg ht ζ η
  exact rowRemoval_core D R A tauMax hT hC K q v G H g κ F Pg ht ζ η

end Assembly

end CertCell

end Breakdown
