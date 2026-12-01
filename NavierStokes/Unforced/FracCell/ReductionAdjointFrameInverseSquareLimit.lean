/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquareParts
public import NavierStokes.Unforced.FracCell.ReductionAdjointWeightedInverseSquare
public import PDE.Analysis.ENNReal.Basic

/-!
# The gradient side of one angular mode converges under `L²` convergence of the gradients

The inverse square inequality for one angular mode is proved for smooth fields first and then passed
to a field of second order by approximation. By
`Breakdown.FracInternal.FrameInverseSquareParts.modeGradientLimit` its right side converges: for
measurable matrix fields with `entrySq G` integrable and `∫ entrySq (Gn n - G) → 0`,
`modeGradientSide (Gn n) k → modeGradientSide G k` for every `k`.
`NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquare` and
`NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthalWeak` use it.

## Motivation

The inequality for one angular mode is first proved for smooth fields with compact support. A
field of second order is then approximated by such fields, and the right side of the
inequality, the mode integral of the gradient, has to converge along the approximation. This
module proves that convergence. It serves the analogue with fractional dissipation, in the
bounds for the adjoint fields of the cell certificate (question `unforced`). The module is also
in the import closure of the cell layer of the unforced equations.

## The idea

For a matrix field `G` the gradient side is `modeGradientSide G k = ∫ 2πρ frameModeSq G k dρ dz`
over `ρ > 0`. Here `frameModeSq G k ρ z` adds, over the three vectors `e` of the cylindrical
frame, the squared moduli of the `k`-th Fourier coefficients on the circle `(ρ, z)` of the
horizontal part `(G e)_x + i (G e)_y` and of the vertical part `(G e)_z`. By the inequality of
Bessel on each circle and integration in cylindrical coordinates, the gradient side of `D` is
at most `∫ |D|²`. If `∫ |D|²` is finite, the parts of `D` are square integrable on almost every
circle, so that the modes of `A` are the modes of `B` plus those of `A - B`. With
`|a + b|² ≤ (1 + ε)|a|² + (1 + ε⁻¹)|b|²` this bounds the side of `A` by `(1 + ε)` times the side
of `B` plus `(1 + ε⁻¹)` times the side of `A - B`, and the same with `A` and `B` exchanged. For
`A = Gn n` and `B = G` the last term tends to zero, and `ε → 0` gives the limit.

## Main results

Here measurable means almost everywhere strongly measurable, and the integrals have values in
`[0, ∞]`.

* **general lemma** `Breakdown.FracInternal.FrameInverseSquareParts.modeGradientLimit`:
  `ModeGradientLimitStatement` holds. That is: if `G` and all `Gn n` are measurable matrix fields
  on `ℝ³`, `entrySq G` is integrable and `∫ entrySq (Gn n - G) → 0`, then for every integer `k`,
  `modeGradientSide (Gn n) k → modeGradientSide G k`.
* **general lemma**
  `Breakdown.FracInternal.FrameInverseSquareParts.GradientLimitInternal.coefEnergy_le`: for a
  measurable `D` and every `k`, `modeGradientSide D k ≤ ∫ entrySq D`.
* **general lemma** `Breakdown.FracInternal.FrameInverseSquareParts.GradientLimitInternal.slices`:
  if `D` is measurable and `∫ entrySq D` is finite, then `SliceL2 D (ρ, z)` holds for almost every
  `(ρ, z)` with `ρ > 0`.
* **definition** `Breakdown.FracInternal.FrameInverseSquareParts.GradientLimitInternal.SliceL2`:
  the horizontal and the vertical part of `D e`, for the three frame vectors `e`, are square
  integrable on the circle `(ρ, z)`.
* **general lemma**
  `Breakdown.FracInternal.FrameInverseSquareParts.GradientLimitInternal.side_both`: if `B` and
  `A - B` are measurable with finite `∫ entrySq`, then for `ε > 0` the side of `A` is at most
  `(1 + ε)` times the side of `B` plus `(1 + ε⁻¹)` times the side of `A - B`, and the same with `A`
  and `B` exchanged.
* **general lemma**
  `Breakdown.FracInternal.FrameInverseSquareParts.GradientLimitInternal.point_both`: the same two
  inequalities for `frameModeSq` at a point `(ρ, z)` where `SliceL2` holds for `B` and for `A - B`.
* **general lemma** `Breakdown.FracInternal.FrameInverseSquareParts.GradientLimitInternal.sq_split`:
  for complex `a`, `b` and `ε > 0`, `|a + b|² ≤ (1 + ε)|a|² + (1 + ε⁻¹)|b|²`.

The module has 7 further lemmas: continuity and sign of `entrySq`, the sign and measurability of
the integrand, the bound of one part by `entrySq`, and the additivity of the modes.

## Relations

Uses `Breakdown.FracInternal.FrameInverseSquareParts.ModeGradientLimitStatement` and
`Breakdown.FracInternal.FrameInverseSquareParts.modeGradientSide` of
`NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquareParts`. From
`NavierStokes.Unforced.FracCell.ReductionAdjointWeightedInverseSquare` it uses the inequality of
Bessel on a circle, `Breakdown.CellCert.Reduction.GradientModeSumInternal.circle_coef_sq`, and
the integral in cylindrical coordinates,
`Breakdown.CellCert.Reduction.GradientModeSumInternal.cyl_le`.
`NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquare` and
`NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthalWeak` use
`Breakdown.FracInternal.FrameInverseSquareParts.modeGradientLimit`;
`NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquareLower` reuses `sq_split`,
`coeff_tend` and `tail_tend`.

The module uses the shared lemmas `PDE.Analysis.tendsto_ofReal_one_add_one_div_mul` and
`PDE.Analysis.tendsto_add_ofReal_mul_of_tendsto_zero` of `PDE.Analysis.ENNReal.Basic`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory Filter Topology Set

noncomputable section

namespace Breakdown

namespace FracInternal

namespace FrameInverseSquareParts

namespace GradientLimitInternal

open SteadyCert CellCert.Reduction
open Breakdown.CellCert.Spectral.Internal.CylIntegral CellCert.Reduction.ModeMeasurableInternal
  CellCert.Reduction.WeightedInverseSquareInternal CellCert.Reduction.GradientModeSumInternal
  CellCert.Reduction.ModePairingInternal

theorem frameModeSq_nn (D : Space → (Space →L[ℝ] Space)) (k : ℤ) (ρ z : ℝ) : 0 ≤ frameModeSq D k ρ z := by
  unfold frameModeSq
  positivity

theorem side_meas (D : Space → (Space →L[ℝ] Space)) (hD : AEStronglyMeasurable D volume) (k : ℤ) :
    AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (2 * Real.pi * q.1 * frameModeSq D k q.1 q.2))
      (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) := by
  have hGc : ∀ c, AEStronglyMeasurable (fun y => D y (ringFrame c y)) volume := fun c =>
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hD.prodMk (ringFrame_meas c).aestronglyMeasurable)
  refine AEMeasurable.ennreal_ofReal ?_
  unfold frameModeSq
  refine (aemeasurable_const.mul measurable_fst.aemeasurable).mul ?_
  have hc : ∀ c : Fin 3, AEMeasurable (fun q : ℝ × ℝ =>
      ‖angularMode (horizontalPart fun y => D y (ringFrame c y)) k q.1 q.2‖ ^ 2 +
        ‖angularMode (verticalPart fun y => D y (ringFrame c y)) k q.1 q.2‖ ^ 2)
      (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) := fun c =>
    ((modeMeasurable _ (horizontal_meas (hGc c)) k).aemeasurable.norm.pow_const 2).add
      ((modeMeasurable _ (vertical_meas (hGc c)) k).aemeasurable.norm.pow_const 2)
  simp only [Fin.sum_univ_three]
  exact ((hc 0).add (hc 1)).add (hc 2)

/-- For a matrix field `D` on `ℝ³` that is measurable up to a null set and every integer `k`,
`modeGradientSide D k ≤ ∫ entrySq D`. -/
theorem coefEnergy_le (D : Space → (Space →L[ℝ] Space)) (hD : AEStronglyMeasurable D volume) (k : ℤ) :
    modeGradientSide D k ≤ ∫⁻ y, ENNReal.ofReal (entrySq (D y)) := by
  have hS : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := measurableSet_Ioi.prod MeasurableSet.univ
  have hν : volume.restrict (Ioc (-Real.pi) Real.pi) = volume.restrict (Ioo (-Real.pi) Real.pi) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hGc : ∀ c, AEStronglyMeasurable (fun y => D y (ringFrame c y)) volume := fun c =>
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hD.prodMk (ringFrame_meas c).aestronglyMeasurable)
  have hA : ∀ c, AEStronglyMeasurable (horizontalPart fun y => D y (ringFrame c y)) volume :=
    fun c => horizontal_meas (hGc c)
  have hB : ∀ c, AEStronglyMeasurable (verticalPart fun y => D y (ringFrame c y)) volume :=
    fun c => vertical_meas (hGc c)
  have hslA : ∀ c, ∀ᵐ q ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      AEStronglyMeasurable (fun θ => horizontalPart (fun y => D y (ringFrame c y)) (ringPoint q.1 θ q.2))
        (volume.restrict (Ioo (-Real.pi) Real.pi)) := fun c =>
    ((hA c).comp_quasiMeasurePreserving ringMap_qmp).prodMk_left
  have hslB : ∀ c, ∀ᵐ q ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      AEStronglyMeasurable (fun θ => verticalPart (fun y => D y (ringFrame c y)) (ringPoint q.1 θ q.2))
        (volume.restrict (Ioo (-Real.pi) Real.pi)) := fun c =>
    ((hB c).comp_quasiMeasurePreserving ringMap_qmp).prodMk_left
  have hE : AEMeasurable (fun y => ENNReal.ofReal (entrySq (D y))) volume :=
    (SteadyCert.entry_cont.comp_aestronglyMeasurable hD).aemeasurable.ennreal_ofReal
  calc modeGradientSide D k
      ≤ ∑' j : ℤ, ∫⁻ q in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ENNReal.ofReal (2 * Real.pi * q.1 * frameModeSq D j q.1 q.2) :=
        le_tsum (f := fun j : ℤ => ∫⁻ q in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
          ENNReal.ofReal (2 * Real.pi * q.1 * frameModeSq D j q.1 q.2)) k
    _ = ∫⁻ q in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ∑' j : ℤ, ENNReal.ofReal (2 * Real.pi * q.1 * frameModeSq D j q.1 q.2) :=
        (lintegral_tsum fun j => side_meas D hD j).symm
    _ ≤ ∫⁻ q in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ENNReal.ofReal q.1 *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (entrySq (D (ringPoint q.1 θ q.2))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hS, ae_all_iff.mpr hslA, ae_all_iff.mpr hslB] with q hq h1 h2
        have hρ : 0 < q.1 := hq.1
        have e : ∀ k : ℤ, ENNReal.ofReal (2 * Real.pi * q.1 * frameModeSq D k q.1 q.2) =
            ENNReal.ofReal q.1 * ∑ c : Fin 3,
              (ENNReal.ofReal (2 * Real.pi * ‖angularMode (horizontalPart fun y => D y (ringFrame c y)) k q.1 q.2‖ ^ 2)
                + ENNReal.ofReal (2 * Real.pi * ‖angularMode (verticalPart fun y => D y (ringFrame c y)) k q.1 q.2‖ ^ 2)) := by
          intro k
          rw [Finset.sum_congr rfl fun c _ => (ENNReal.ofReal_add (by positivity) (by positivity)).symm,
            ← ENNReal.ofReal_sum_of_nonneg (fun c _ => by positivity), ← ENNReal.ofReal_mul hρ.le]
          congr 1
          unfold frameModeSq
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
        simp_rw [e]
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun c _ => CompleteLattice.summable)]
        gcongr
        have hR : ∀ θ, ringRadius (ringPoint q.1 θ q.2) ≠ 0 := fun θ => by
          rw [ringRadius_ringPoint _ _ _ hρ.le]; exact hρ.ne'
        have hAm : ∀ c, AEMeasurable (fun θ => ENNReal.ofReal
            (‖horizontalPart (fun y => D y (ringFrame c y)) (ringPoint q.1 θ q.2)‖ ^ 2))
            (volume.restrict (Ioo (-Real.pi) Real.pi)) := fun c =>
          ((h1 c).aemeasurable.norm.pow_const 2).ennreal_ofReal
        have hBm : ∀ c, AEMeasurable (fun θ => ENNReal.ofReal
            (‖verticalPart (fun y => D y (ringFrame c y)) (ringPoint q.1 θ q.2)‖ ^ 2))
            (volume.restrict (Ioo (-Real.pi) Real.pi)) := fun c =>
          ((h2 c).aemeasurable.norm.pow_const 2).ennreal_ofReal
        have hb1 : ∀ c, _ := fun c => circle_coef_sq
          (fun θ => horizontalPart (fun y => D y (ringFrame c y)) (ringPoint q.1 θ q.2)) (by rw [hν]; exact h1 c)
        have hb2 : ∀ c, _ := fun c => circle_coef_sq
          (fun θ => verticalPart (fun y => D y (ringFrame c y)) (ringPoint q.1 θ q.2)) (by rw [hν]; exact h2 c)
        simp only [hν] at hb1 hb2
        calc _ = ∑ c : Fin 3,
              (∑' k : ℤ, ENNReal.ofReal (2 * Real.pi *
                ‖angularMode (horizontalPart fun y => D y (ringFrame c y)) k q.1 q.2‖ ^ 2)
              + ∑' k : ℤ, ENNReal.ofReal (2 * Real.pi *
                ‖angularMode (verticalPart fun y => D y (ringFrame c y)) k q.1 q.2‖ ^ 2)) :=
              Finset.sum_congr rfl fun c _ => tsum_add
          _ ≤ ∑ c : Fin 3,
              ((∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal
                (‖horizontalPart (fun y => D y (ringFrame c y)) (ringPoint q.1 θ q.2)‖ ^ 2))
              + ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal
                (‖verticalPart (fun y => D y (ringFrame c y)) (ringPoint q.1 θ q.2)‖ ^ 2)) :=
              Finset.sum_le_sum fun c _ => add_le_add (hb1 c) (hb2 c)
          _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∑ c : Fin 3,
              (ENNReal.ofReal (‖horizontalPart (fun y => D y (ringFrame c y)) (ringPoint q.1 θ q.2)‖ ^ 2)
              + ENNReal.ofReal (‖verticalPart (fun y => D y (ringFrame c y)) (ringPoint q.1 θ q.2)‖ ^ 2)) := by
              have hsum := lintegral_finsetSum' (μ := volume.restrict (Ioo (-Real.pi) Real.pi)) Finset.univ
                (f := fun c θ => ENNReal.ofReal
                  (‖horizontalPart (fun y => D y (ringFrame c y)) (ringPoint q.1 θ q.2)‖ ^ 2) +
                  ENNReal.ofReal (‖verticalPart (fun y => D y (ringFrame c y)) (ringPoint q.1 θ q.2)‖ ^ 2))
                (fun c _ => (hAm c).add (hBm c))
              rw [hsum]
              exact Finset.sum_congr rfl fun c _ => (lintegral_add_left' (hAm c) _).symm
          _ = _ := by
              refine lintegral_congr fun θ => ?_
              have hf := frame_sum (D (ringPoint q.1 θ q.2)) (ringPoint q.1 θ q.2) (hR θ)
              rw [← hf, ENNReal.ofReal_sum_of_nonneg (fun c _ => by positivity)]
              exact Finset.sum_congr rfl fun c _ => (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ∫⁻ y, ENNReal.ofReal (entrySq (D y)) := cyl_le _ hE


theorem term_le (M : Space →L[ℝ] Space) (y : Space) (hy : ringRadius y ≠ 0) (c : Fin 3) :
    ‖horizontalPart (fun y => M (ringFrame c y)) y‖ ^ 2 ≤ entrySq M ∧
      ‖verticalPart (fun y => M (ringFrame c y)) y‖ ^ 2 ≤ entrySq M := by
  rw [← frame_sum M y hy]
  have hs := Finset.single_le_sum (f := fun c : Fin 3 => ‖horizontalPart (fun y => M (ringFrame c y)) y‖ ^ 2 +
      ‖verticalPart (fun y => M (ringFrame c y)) y‖ ^ 2) (fun c _ => by positivity) (Finset.mem_univ c)
  have h1 := sq_nonneg ‖horizontalPart (fun y => M (ringFrame c y)) y‖
  have h2 := sq_nonneg ‖verticalPart (fun y => M (ringFrame c y)) y‖
  constructor <;> linarith

/-- The horizontal and the vertical part of `D e`, for the three vectors `e` of the cylindrical
frame, are square integrable on the circle `q = (ρ, z)`. The horizontal part of a vector `w` is
`w 0 + i w 1` and the vertical part is `w 2`. -/
def SliceL2 (D : Space → (Space →L[ℝ] Space)) (q : ℝ × ℝ) : Prop :=
  ∀ c : Fin 3,
    MemLp (fun θ => horizontalPart (fun y => D y (ringFrame c y)) (ringPoint q.1 θ q.2)) 2
      (volume.restrict (Ioc (-Real.pi) Real.pi)) ∧
    MemLp (fun θ => verticalPart (fun y => D y (ringFrame c y)) (ringPoint q.1 θ q.2)) 2
      (volume.restrict (Ioc (-Real.pi) Real.pi))

/-- If `D` is measurable up to a null set and `∫ entrySq D` is finite, then `SliceL2 D (ρ, z)` holds
for almost every `(ρ, z)` with `ρ > 0`. So the horizontal and vertical parts of `D` in the
cylindrical frame are square integrable on almost every circle. -/
theorem slices (D : Space → (Space →L[ℝ] Space)) (hD : AEStronglyMeasurable D volume)
    (hfin : ∫⁻ y, ENNReal.ofReal (entrySq (D y)) ≠ ⊤) :
    ∀ᵐ q ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))), SliceL2 D q := by
  have hS : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := measurableSet_Ioi.prod MeasurableSet.univ
  have hν : volume.restrict (Ioc (-Real.pi) Real.pi) = volume.restrict (Ioo (-Real.pi) Real.pi) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hEm : AEStronglyMeasurable (fun y => entrySq (D y)) volume := SteadyCert.entry_cont.comp_aestronglyMeasurable hD
  have hint : Integrable (fun y => entrySq (D y)) :=
    (lintegral_ofReal_ne_top_iff_integrable hEm (ae_of_all _ fun y => SteadyCert.entrySq_nonneg _)).mp hfin
  have hGc : ∀ c, AEStronglyMeasurable (fun y => D y (ringFrame c y)) volume := fun c =>
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hD.prodMk (ringFrame_meas c).aestronglyMeasurable)
  have hslA : ∀ c, ∀ᵐ q ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      AEStronglyMeasurable (fun θ => horizontalPart (fun y => D y (ringFrame c y)) (ringPoint q.1 θ q.2))
        (volume.restrict (Ioo (-Real.pi) Real.pi)) := fun c =>
    ((horizontal_meas (hGc c)).comp_quasiMeasurePreserving ringMap_qmp).prodMk_left
  have hslB : ∀ c, ∀ᵐ q ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      AEStronglyMeasurable (fun θ => verticalPart (fun y => D y (ringFrame c y)) (ringPoint q.1 θ q.2))
        (volume.restrict (Ioo (-Real.pi) Real.pi)) := fun c =>
    ((vertical_meas (hGc c)).comp_quasiMeasurePreserving ringMap_qmp).prodMk_left
  filter_upwards [slice_fin _ hint, ae_restrict_mem hS, ae_all_iff.mpr hslA, ae_all_iff.mpr hslB]
    with q hq hqS h1 h2
  have hρ : 0 < q.1 := hqS.1
  have hR : ∀ θ, ringRadius (ringPoint q.1 θ q.2) ≠ 0 := fun θ => by
    rw [ringRadius_ringPoint _ _ _ hρ.le]; exact hρ.ne'
  intro c
  rw [hν]
  constructor
  · refine (memLp_two_iff_integrable_sq_norm (h1 c)).mpr ?_
    refine (lintegral_ofReal_ne_top_iff_integrable ((h1 c).norm.pow 2) (ae_of_all _ fun θ => sq_nonneg _)).mp ?_
    refine ne_top_of_le_ne_top hq.ne (lintegral_mono fun θ => ENNReal.ofReal_le_ofReal ?_)
    exact (term_le (D (ringPoint q.1 θ q.2)) (ringPoint q.1 θ q.2) (hR θ) c).1
  · refine (memLp_two_iff_integrable_sq_norm (h2 c)).mpr ?_
    refine (lintegral_ofReal_ne_top_iff_integrable ((h2 c).norm.pow 2) (ae_of_all _ fun θ => sq_nonneg _)).mp ?_
    refine ne_top_of_le_ne_top hq.ne (lintegral_mono fun θ => ENNReal.ofReal_le_ofReal ?_)
    exact (term_le (D (ringPoint q.1 θ q.2)) (ringPoint q.1 θ q.2) (hR θ) c).2

/-- For complex `a`, `b` and `ε > 0`, `|a + b|² ≤ (1 + ε)|a|² + (1 + ε⁻¹)|b|²`. -/
theorem sq_split (a b : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ‖a + b‖ ^ 2 ≤ (1 + ε) * ‖a‖ ^ 2 + (1 + ε⁻¹) * ‖b‖ ^ 2 := by
  set x := ‖a‖
  set y := ‖b‖
  have hinv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have h0 : 0 ≤ (ε * x - y) ^ 2 * ε⁻¹ := by positivity
  have e : (ε * x - y) ^ 2 * ε⁻¹ = ε * x ^ 2 - 2 * x * y + ε⁻¹ * y ^ 2 := by
    linear_combination (ε * x ^ 2 - 2 * x * y) * hinv
  have h1 : ‖a + b‖ ^ 2 ≤ (x + y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [h0, e, h1]

theorem mode_add_h (A B : Space → (Space →L[ℝ] Space)) (q : ℝ × ℝ) (hB : SliceL2 B q)
    (hD : SliceL2 (fun y => A y - B y) q) (c : Fin 3) (k : ℤ) :
    angularMode (horizontalPart fun y => A y (ringFrame c y)) k q.1 q.2 =
      angularMode (horizontalPart fun y => B y (ringFrame c y)) k q.1 q.2 +
        angularMode (horizontalPart fun y => (A y - B y) (ringFrame c y)) k q.1 q.2 := by
  rw [← coef_ring, ← coef_ring, ← coef_ring, ← coef_add _ _ (hB c).1 (hD c).1]
  congr 1
  funext θ
  simp only [horizontalPart, sub_apply, PiLp.sub_apply, Complex.ofReal_sub]
  ring

theorem mode_add_v (A B : Space → (Space →L[ℝ] Space)) (q : ℝ × ℝ) (hB : SliceL2 B q)
    (hD : SliceL2 (fun y => A y - B y) q) (c : Fin 3) (k : ℤ) :
    angularMode (verticalPart fun y => A y (ringFrame c y)) k q.1 q.2 =
      angularMode (verticalPart fun y => B y (ringFrame c y)) k q.1 q.2 +
        angularMode (verticalPart fun y => (A y - B y) (ringFrame c y)) k q.1 q.2 := by
  rw [← coef_ring, ← coef_ring, ← coef_ring, ← coef_add _ _ (hB c).2 (hD c).2]
  congr 1
  funext θ
  simp only [verticalPart, sub_apply, PiLp.sub_apply, Complex.ofReal_sub]
  ring

/-- At a point `q` where `SliceL2` holds for `B` and for `A - B`, `frameModeSq A k ≤ (1 + ε)
frameModeSq B k + (1 + ε⁻¹) frameModeSq (A - B) k` for `ε > 0`. The same holds with `A` and `B`
exchanged and the term of `A - B` kept. All three terms are taken at `q.1`, `q.2`. -/
theorem point_both (A B : Space → (Space →L[ℝ] Space)) (q : ℝ × ℝ) (hB : SliceL2 B q)
    (hD : SliceL2 (fun y => A y - B y) q) (k : ℤ) (ε : ℝ) (hε : 0 < ε) :
    frameModeSq A k q.1 q.2 ≤ (1 + ε) * frameModeSq B k q.1 q.2 +
        (1 + ε⁻¹) * frameModeSq (fun y => A y - B y) k q.1 q.2 ∧
      frameModeSq B k q.1 q.2 ≤ (1 + ε) * frameModeSq A k q.1 q.2 +
        (1 + ε⁻¹) * frameModeSq (fun y => A y - B y) k q.1 q.2 := by
  unfold frameModeSq
  simp only [mode_add_h A B q hB hD, mode_add_v A B q hB hD]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  constructor
  · refine Finset.sum_le_sum fun c _ => ?_
    have h1 := sq_split (angularMode (horizontalPart fun y => B y (ringFrame c y)) k q.1 q.2)
      (angularMode (horizontalPart fun y => (A y - B y) (ringFrame c y)) k q.1 q.2) ε hε
    have h2 := sq_split (angularMode (verticalPart fun y => B y (ringFrame c y)) k q.1 q.2)
      (angularMode (verticalPart fun y => (A y - B y) (ringFrame c y)) k q.1 q.2) ε hε
    linarith
  · refine Finset.sum_le_sum fun c _ => ?_
    have h1 := sq_split (angularMode (horizontalPart fun y => B y (ringFrame c y)) k q.1 q.2 +
        angularMode (horizontalPart fun y => (A y - B y) (ringFrame c y)) k q.1 q.2)
      (-angularMode (horizontalPart fun y => (A y - B y) (ringFrame c y)) k q.1 q.2) ε hε
    have h2 := sq_split (angularMode (verticalPart fun y => B y (ringFrame c y)) k q.1 q.2 +
        angularMode (verticalPart fun y => (A y - B y) (ringFrame c y)) k q.1 q.2)
      (-angularMode (verticalPart fun y => (A y - B y) (ringFrame c y)) k q.1 q.2) ε hε
    simp only [add_neg_cancel_right, norm_neg] at h1 h2
    linarith


/-- For `ε > 0`, `modeGradientSide A k ≤ (1 + ε) modeGradientSide B k + (1 + ε⁻¹) modeGradientSide
(A - B) k`. The same holds with `A` and `B` exchanged and the term of `A - B` kept. It assumes that
`B` and `A - B` are measurable up to null sets with finite `∫ entrySq`. -/
theorem side_both (A B : Space → (Space →L[ℝ] Space)) (hB : AEStronglyMeasurable B volume)
    (hBf : ∫⁻ y, ENNReal.ofReal (entrySq (B y)) ≠ ⊤)
    (hD : AEStronglyMeasurable (fun y => A y - B y) volume)
    (hDf : ∫⁻ y, ENNReal.ofReal (entrySq (A y - B y)) ≠ ⊤) (k : ℤ) (ε : ℝ) (hε : 0 < ε) :
    modeGradientSide A k ≤ ENNReal.ofReal (1 + ε) * modeGradientSide B k +
        ENNReal.ofReal (1 + ε⁻¹) * modeGradientSide (fun y => A y - B y) k ∧
      modeGradientSide B k ≤ ENNReal.ofReal (1 + ε) * modeGradientSide A k +
        ENNReal.ofReal (1 + ε⁻¹) * modeGradientSide (fun y => A y - B y) k := by
  have hS : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := measurableSet_Ioi.prod MeasurableSet.univ
  have hpt := (slices B hB hBf).and (slices (fun y => A y - B y) hD hDf)
  have key : ∀ (X Y : Space → (Space →L[ℝ] Space)), AEStronglyMeasurable Y volume →
      (∀ᵐ q ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))), frameModeSq X k q.1 q.2 ≤ (1 + ε) * frameModeSq Y k q.1 q.2 +
        (1 + ε⁻¹) * frameModeSq (fun y => A y - B y) k q.1 q.2) →
      modeGradientSide X k ≤ ENNReal.ofReal (1 + ε) * modeGradientSide Y k +
        ENNReal.ofReal (1 + ε⁻¹) * modeGradientSide (fun y => A y - B y) k := by
    intro X Y hY hXY
    unfold modeGradientSide
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left' ((side_meas Y hY k).const_mul _)]
    refine lintegral_mono_ae ?_
    filter_upwards [hXY, ae_restrict_mem hS] with q hq hqS
    have hρ : 0 ≤ 2 * Real.pi * q.1 := by
      have h0 : 0 < q.1 := hqS.1
      positivity
    have h1 := frameModeSq_nn Y k q.1 q.2
    have h2 := frameModeSq_nn (fun y => A y - B y) k q.1 q.2
    have hinv : 0 ≤ ε⁻¹ := by positivity
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) (mul_nonneg hρ h1)) (mul_nonneg (by linarith) (mul_nonneg hρ h2))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hq hρ
    nlinarith [this]
  constructor
  · refine key A B hB ?_
    filter_upwards [hpt] with q hq
    exact (point_both A B q hq.1 hq.2 k ε hε).1
  · refine key B A ((hD.add hB).congr (ae_of_all _ fun y => by simp)) ?_
    filter_upwards [hpt] with q hq
    exact (point_both A B q hq.1 hq.2 k ε hε).2

end GradientLimitInternal

open SteadyCert GradientLimitInternal in
/-- The gradient side of each angular mode converges when the gradients converge in `L²`. If `G` and
all `Gn n` are measurable matrix fields, `entrySq G` is integrable and `∫ entrySq (Gn n - G) → 0`,
then `modeGradientSide (Gn n) k → modeGradientSide G k` for every integer `k`. The proof bounds the
side of `Gn n - G` by `∫ entrySq (Gn n - G)` with `coefEnergy_le`, compares the sides of `Gn n` and
`G` in both directions with `side_both`, and lets `ε = 1/(j + 1)` tend to zero. -/
theorem modeGradientLimit : ModeGradientLimitStatement := by
  intro G Gn hG hGn hGi hlim k
  have hDm : ∀ n, AEStronglyMeasurable (fun y => Gn n y - G y) volume := fun n => (hGn n).sub hG
  have hGf : ∫⁻ y, ENNReal.ofReal (entrySq (G y)) ≠ ⊤ := hGi.lintegral_lt_top.ne
  have hev : ∀ᶠ n in atTop, ∫⁻ y, ENNReal.ofReal (entrySq (Gn n y - G y)) ≠ ⊤ :=
    ((tendsto_order.1 hlim).2 1 one_pos).mono fun n hn => (hn.trans ENNReal.one_lt_top).ne
  have hd : Tendsto (fun n => modeGradientSide (fun y => Gn n y - G y) k) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => bot_le)
      (fun n => coefEnergy_le _ (hDm n) k)
  have hb : modeGradientSide G k ≠ ⊤ := ne_top_of_le_ne_top hGf (coefEnergy_le G hG k)
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      modeGradientSide (Gn n) k ≤ ENNReal.ofReal (1 + ε) * modeGradientSide G k +
          ENNReal.ofReal (1 + ε⁻¹) * modeGradientSide (fun y => Gn n y - G y) k ∧
        modeGradientSide G k ≤ ENNReal.ofReal (1 + ε) * modeGradientSide (Gn n) k +
          ENNReal.ofReal (1 + ε⁻¹) * modeGradientSide (fun y => Gn n y - G y) k :=
    fun ε hε => hev.mono fun n hn => side_both (Gn n) G hG hGf (hDm n) hn k ε hε
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · have hlt : l ≠ ⊤ := ne_top_of_lt hl
    obtain ⟨j, hj⟩ := ((tendsto_order.1 (tendsto_ofReal_one_add_one_div_mul l hlt)).2 _ hl).exists
    have hε : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    filter_upwards [(tendsto_order.1 (tendsto_add_ofReal_mul_of_tendsto_zero _ (1 + (1 / ((j : ℝ) + 1))⁻¹) _ hd)).2 _ hj, key _ hε]
      with n h1 h2
    by_contra hn
    rw [not_lt] at hn
    have h3 : modeGradientSide G k ≤ ENNReal.ofReal (1 + 1 / ((j : ℝ) + 1)) * l +
        ENNReal.ofReal (1 + (1 / ((j : ℝ) + 1))⁻¹) * modeGradientSide (fun y => Gn n y - G y) k :=
      h2.2.trans (by gcongr)
    exact lt_irrefl _ (h3.trans_lt h1)
  · obtain ⟨j, hj⟩ := ((tendsto_order.1 (tendsto_ofReal_one_add_one_div_mul _ hb)).2 _ hu).exists
    have hε : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    filter_upwards [(tendsto_order.1 (tendsto_add_ofReal_mul_of_tendsto_zero _ (1 + (1 / ((j : ℝ) + 1))⁻¹) _ hd)).2 _ hj, key _ hε]
      with n h1 h2
    exact h2.1.trans_lt h1


end FrameInverseSquareParts

end FracInternal

end Breakdown
