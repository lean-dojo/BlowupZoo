/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.MeshTailCoef
public import NavierStokes.Unforced.FracCell.MeshTailSlice
public import NavierStokes.Unforced.FracCell.MeshTailEnergy
import PDE.Analysis.MeasureTheory.IntervalIntegral

/-!
# The tail bound averaged over the angle

## Motivation

The tail majorant is proved in steps. This step bounds, for a finite set of index pairs, the
average over the angle of the squared far coefficients of the product of the multipliers
with the input, by the majorant. It serves the analogue with fractional dissipation
(question `unforced`), in the cell calculus.

## The idea

At a fixed angle `θ`, `AngleSliceStatement` bounds the squared far coefficients by integrals
of the squared inputs, taken along `z` with the radial index fixed and along `r` with the
height index fixed, with the weights `radialTotal · radialBound` and
`heightTotal · heightBound`. The multipliers are jointly measurable, so at almost every angle
they are measurable in the point, as the slice statement needs. Integrate over the angle. By
`InputEnergyStatement` the average over the angle of an input integral is the sum of the
squares of the coefficients with that index. The result is `T.majorant w`.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.angleTail_holds`: `AngleTailStatement` holds: for a
  cell box with bases, `m ≥ 1`, a tail family with `IsTailRegular` and `IsTailBounds`, an array
  `w` and a finite set `F` of index pairs, the sum over the outputs of `outWeight o` times the
  average over `[0, 2π]` of the squared coefficients of degree above `D` in `F` of
  `T.angleField m B w o · θ` is at most `T.majorant w`.
* **all** `Breakdown.CellCert.CellAnalysis.angleTail_of`: the same from `AngleSliceStatement`
  and `InputEnergyStatement` as hypotheses.

## Relations

The statements are defined in `NavierStokes.Unforced.FracCell.MeshTailSt`. The proof uses
`Breakdown.CellCert.CellAnalysis.angleSlice_holds`,
`Breakdown.CellCert.CellAnalysis.inputEnergy_holds`, and
`Breakdown.CellCert.CellAnalysis.coefMode_holds` for the integrability in the angle. The
result is used by `NavierStokes.Unforced.FracCell.MeshTailFinite`.

The module uses the shared lemmas `PDE.Analysis.intervalIntegrable_finsetSum_real` of
`PDE.Analysis.MeasureTheory.IntervalIntegral`.

## What stays open

Nothing: the statement is proved for every tail family with the two properties.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

namespace MeshTailAngle

end MeshTailAngle

open MeshTailAngle in
theorem angleTail_of (hS : AngleSliceStatement) (hP : InputEnergyStatement) : AngleTailStatement := by
  intro K B hK hB m hm D I O _ _ T hreg hb w F
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hint : ∀ (o : O) (jl : ℕ × ℕ), IntervalIntegrable
      (fun θ => ‖B.coef K (fun p => T.angleField m B w o p θ) jl.1 jl.2‖ ^ 2) volume 0 (2 * Real.pi) := by
    intro o jl
    have hmem := (coefMode_holds K B hK m T hreg w o 0 jl.1 jl.2).2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le]
    exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  have hSo : ∀ o : O, IntervalIntegrable (fun θ => ∑ jl ∈ F,
      (if D < max jl.1 jl.2 then ‖B.coef K (fun p => T.angleField m B w o p θ) jl.1 jl.2‖ ^ 2 else 0))
      volume 0 (2 * Real.pi) := by
    intro o
    refine intervalIntegrable_finsetSum_real F fun jl _ => ?_
    by_cases hf : D < max jl.1 jl.2
    · simpa only [hf, ite_true] using hint o jl
    · simp only [hf, ite_false]; exact intervalIntegrable_const
  have hPr := fun i k => (hP K B hK hB m hm T w i k).1
  have hPh := fun i k => (hP K B hK hB m hm T w i k).2
  have hR : IntervalIntegrable (fun θ => (∑ i, ∑ j ∈ Finset.range (T.inputDeg i + 1), T.radialTotal * T.radialBound i j *
                ∫ z in Set.Icc K.z₁ K.z₂, ∑ c, ‖T.radialInput m B w i j c z θ‖ ^ 2)
            + ∑ i, ∑ l ∈ Finset.range (T.inputDeg i + 1), T.heightTotal * T.heightBound i l *
                ∫ r in Set.Icc K.r₁ K.r₂, K.lineWeight r * ∑ c, ‖T.heightInput m B w i l c r θ‖ ^ 2)
        volume 0 (2 * Real.pi) :=
    (intervalIntegrable_finsetSum_real _ fun i _ => intervalIntegrable_finsetSum_real _ fun j _ => (hPr i j).1.const_mul _).add
      (intervalIntegrable_finsetSum_real _ fun i _ => intervalIntegrable_finsetSum_real _ fun l _ => (hPh i l).1.const_mul _)
  have hall : ∀ᵐ θ ∂(volume : Measure ℝ), ∀ i o c,
      AEStronglyMeasurable (fun p => T.mult i o c p θ) (volume.restrict K.rect) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro o; rw [ae_all_iff]; intro c
    exact (hreg.mult_measurable i o c).prodMk_right
  calc (∑ o, T.outWeight o * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ jl ∈ F,
            (if D < max jl.1 jl.2 then ‖B.coef K (fun p => T.angleField m B w o p θ) jl.1 jl.2‖ ^ 2 else 0)))
        = (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ o, T.outWeight o * ∑ jl ∈ F,
            (if D < max jl.1 jl.2 then ‖B.coef K (fun p => T.angleField m B w o p θ) jl.1 jl.2‖ ^ 2 else 0) := by
          rw [intervalIntegral.integral_finsetSum (fun o _ => (hSo o).const_mul _), Finset.mul_sum]
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [intervalIntegral.integral_const_mul]
          ring
    _ ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((∑ i, ∑ j ∈ Finset.range (T.inputDeg i + 1), T.radialTotal * T.radialBound i j *
                ∫ z in Set.Icc K.z₁ K.z₂, ∑ c, ‖T.radialInput m B w i j c z θ‖ ^ 2)
            + ∑ i, ∑ l ∈ Finset.range (T.inputDeg i + 1), T.heightTotal * T.heightBound i l *
                ∫ r in Set.Icc K.r₁ K.r₂, K.lineWeight r * ∑ c, ‖T.heightInput m B w i l c r θ‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine intervalIntegral.integral_mono_ae hpi.le
            (intervalIntegrable_finsetSum_real _ fun o _ => (hSo o).const_mul _) hR ?_
          filter_upwards [hall] with θ hθ
          exact hS K B hK hB m D T hreg hb w F θ hθ
    _ = T.majorant w := by
          rw [intervalIntegral.integral_add (intervalIntegrable_finsetSum_real _ fun i _ => intervalIntegrable_finsetSum_real _ fun j _ => (hPr i j).1.const_mul _)
            (intervalIntegrable_finsetSum_real _ fun i _ => intervalIntegrable_finsetSum_real _ fun l _ => (hPh i l).1.const_mul _), mul_add,
            intervalIntegral.integral_finsetSum (fun i _ => intervalIntegrable_finsetSum_real _ fun j _ => (hPr i j).1.const_mul _),
            intervalIntegral.integral_finsetSum (fun i _ => intervalIntegrable_finsetSum_real _ fun l _ => (hPh i l).1.const_mul _),
            Finset.mul_sum, Finset.mul_sum]
          have e1 : ∀ i, (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∑ j ∈ Finset.range (T.inputDeg i + 1), T.radialTotal * T.radialBound i j *
                ∫ z in Set.Icc K.z₁ K.z₂, ∑ c, ‖T.radialInput m B w i j c z θ‖ ^ 2
              = ∑ j ∈ Finset.range (T.inputDeg i + 1), T.radialTotal * T.radialBound i j *
                  ∑ n' ∈ T.inModes, ∑ l ∈ Finset.range (T.inputDeg i + 1), ∑ c, ‖w i n' j l c‖ ^ 2 := by
            intro i
            rw [intervalIntegral.integral_finsetSum (fun j _ => (hPr i j).1.const_mul _), Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [intervalIntegral.integral_const_mul, ← (hPr i j).2]
            ring
          have e2 : ∀ i, (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∑ l ∈ Finset.range (T.inputDeg i + 1), T.heightTotal * T.heightBound i l *
                ∫ r in Set.Icc K.r₁ K.r₂, K.lineWeight r * ∑ c, ‖T.heightInput m B w i l c r θ‖ ^ 2
              = ∑ l ∈ Finset.range (T.inputDeg i + 1), T.heightTotal * T.heightBound i l *
                  ∑ n' ∈ T.inModes, ∑ j ∈ Finset.range (T.inputDeg i + 1), ∑ c, ‖w i n' j l c‖ ^ 2 := by
            intro i
            rw [intervalIntegral.integral_finsetSum (fun l _ => (hPh i l).1.const_mul _), Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [intervalIntegral.integral_const_mul, ← (hPh i l).2]
            ring
          simp only [e1, e2]
          unfold TailFamily.majorant
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]

theorem angleTail_holds : AngleTailStatement := angleTail_of angleSlice_holds inputEnergy_holds

end CellAnalysis

end CellCert

end Breakdown
