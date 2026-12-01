/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.MeshTailSt
public import PDE.Analysis.MeasureTheory.Integral

/-!
# The energy of the inputs of a tail family, averaged over the angle

## Motivation

The tail bound at a fixed angle is in terms of integrals of the squared inputs along lines.
To reach the majorant, which is a sum of squares of coefficients, these integrals must be
averaged over the angle. This module computes the averages. It serves the analogue with
fractional dissipation (question `unforced`), in the cell calculus.

## The idea

The radial input at the index `j` is a finite sum of coefficients times height polynomials
times angular phases `e^{i n' m θ}`. The height polynomials are orthonormal on `[z₁, z₂]`, and
for `m ≥ 1` the phases are orthonormal on `(0, 2π]` for the measure `dθ/(2π)`. For an
orthonormal family the integral of the squared norm of a finite combination is the sum of
the squared coefficients. Apply this first in `z`, then in `θ`. The height input is treated
in the same way with the radial polynomials and the weight `lineWeight`.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.inputEnergy_holds`: `InputEnergyStatement` holds: for
  a cell box with bases, `m ≥ 1`, a tail family, an array `w`, an input `i` and an index `k`,
  the integral over `[z₁, z₂]` of the squared radial input is interval integrable in `θ` and
  its average over `[0, 2π]` is the sum over the input modes `n'`, the degrees `l` and the
  components `c` of `‖w i n' k l c‖²`; and the same for the height input, with the integral
  over `[r₁, r₂]` weighted by `lineWeight`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.MeshTailEnergy.exp_orth`: for `m ≥ 1` the
  phases `e^{i n m θ}` are orthonormal on `(0, 2π]` for `dθ/(2π)`.
* **general lemma** `PDE.Analysis.setIntegral_mul_sum_norm_sq_orthonormal` (in
  `PDE.Analysis.MeasureTheory.Integral`), `Breakdown.CellCert.CellAnalysis.MeshTailEnergy.trig_step`:
  the two applications, to orthonormal polynomials on an interval and to the phases.

## Relations

`Breakdown.CellCert.CellAnalysis.InputEnergyStatement`,
`Breakdown.CellCert.CellAnalysis.TailFamily.radialInput` and
`Breakdown.CellCert.CellAnalysis.TailFamily.heightInput` are defined in
`NavierStokes.Unforced.FracCell.MeshTailSt`. `inputEnergy_holds` is used by
`NavierStokes.Unforced.FracCell.MeshTailAngle`; `sq_sum_orth` and `exp_orth` are also used by
`NavierStokes.Unforced.FracCell.ClassRowSq`.

The module uses the shared lemmas `PDE.Analysis.integral_mul_norm_sq_sum_of_orthonormal` of
`PDE.Analysis.MeasureTheory.Integral`.

## What stays open

Nothing: the statement is proved for every tail family.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

namespace MeshTailEnergy

theorem exp_orth {m : ℕ} (hm : 1 ≤ m) (n n' : ℤ) :
    ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (Complex.exp ((azimuth m n * θ : ℝ) * Complex.I) *
          (starRingEnd ℂ) (Complex.exp ((azimuth m n' * θ : ℝ) * Complex.I)))
      = if n = n' then 1 else 0 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set c : ℂ := (((n - n') * m : ℤ) : ℂ) * Complex.I with hc
  have hpt : ∀ θ : ℝ, Complex.exp ((azimuth m n * θ : ℝ) * Complex.I) *
      (starRingEnd ℂ) (Complex.exp ((azimuth m n' * θ : ℝ) * Complex.I)) = Complex.exp (c * θ) := by
    intro θ
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add, hc]
    congr 1
    unfold azimuth
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hpi.le]
  by_cases hnn : n = n'
  · have hc0 : c = 0 := by rw [hc, hnn]; simp
    simp only [hc0, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, hnn, ite_true]
    rw [sub_zero, Complex.real_smul, mul_one]
    push_cast
    field_simp
  · have hk : ((n - n') * m : ℤ) ≠ 0 := by
      refine mul_ne_zero (sub_ne_zero.2 hnn) ?_
      exact_mod_cast (show m ≠ 0 by omega)
    have hc0 : c ≠ 0 := by
      rw [hc]; exact mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc0]
    have h2 : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [hc]
      have := Complex.exp_int_mul_two_pi_mul_I ((n - n') * m)
      rw [← this]
      congr 1
      push_cast
      ring
    push_cast at h2
    simp [h2, hnn]

theorem trig_step {m : ℕ} (hm : 1 ≤ m) {C : Type*} [Fintype C] (L : Finset ℕ) (S : Finset ℤ) (W : C → ℕ → ℤ → ℂ) :
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ c, ∑ l ∈ L,
        ‖∑ n' ∈ S, W c l n' * Complex.exp ((azimuth m n' * θ : ℝ) * Complex.I)‖ ^ 2
      = ∑ c, ∑ l ∈ L, ∑ n' ∈ S, ‖W c l n'‖ ^ 2 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcont : ∀ c l, Continuous (fun θ : ℝ =>
      ‖∑ n' ∈ S, W c l n' * Complex.exp ((azimuth m n' * θ : ℝ) * Complex.I)‖ ^ 2) := by
    intro c l
    exact (continuous_finsetSum _ fun n' _ => continuous_const.mul (by fun_prop)).norm.pow 2
  rw [intervalIntegral.integral_finsetSum (fun c _ => (continuous_finsetSum _ fun l _ => hcont c l).intervalIntegrable _ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun l _ => (hcont c l).intervalIntegrable _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_of_le hpi.le, ← integral_const_mul]
  exact integral_mul_norm_sq_sum_of_orthonormal S (fun _ => 1 / (2 * Real.pi)) (fun n' θ => Complex.exp ((azimuth m n' * θ : ℝ) * Complex.I))
    (W c l) (fun k _ k' _ => Continuous.integrableOn_Ioc (by fun_prop)) (fun k _ k' _ => exp_orth hm k k')

end MeshTailEnergy

open MeshTailEnergy in
theorem inputEnergy_holds : InputEnergyStatement := by
  intro K B hK hB m hm I O _ _ T w i k
  have hlw : Continuous (fun r : ℝ => K.lineWeight r) := by
    by_cases h : K.r₁ = 0
    · simp only [CellBox.lineWeight, h, ite_true]; exact continuous_id
    · simp only [CellBox.lineWeight, h, ite_false]; exact continuous_const
  have hrp : ∀ j, Continuous (fun r : ℝ => B.radialPoly j r) := by
    intro j; unfold CellBases.radialPoly
    exact continuous_finsetSum _ fun i _ => by fun_prop
  have hhp : ∀ l, Continuous (fun z : ℝ => B.heightPoly l z) := by
    intro l; unfold CellBases.heightPoly
    exact continuous_finsetSum _ fun i _ => by fun_prop
  have hcA : ∀ (W : ℤ → ℂ), Continuous (fun θ : ℝ =>
      ‖∑ n' ∈ T.inModes, W n' * Complex.exp ((azimuth m n' * θ : ℝ) * Complex.I)‖ ^ 2) := by
    intro W
    exact (continuous_finsetSum _ fun n' _ => continuous_const.mul (by fun_prop)).norm.pow 2
  have hz : (fun θ => ∫ z in Set.Icc K.z₁ K.z₂, ∑ c, ‖T.radialInput m B w i k c z θ‖ ^ 2)
      = fun θ => ∑ c, ∑ l ∈ Finset.range (T.inputDeg i + 1),
          ‖∑ n' ∈ T.inModes, w i n' k l c * Complex.exp ((azimuth m n' * θ : ℝ) * Complex.I)‖ ^ 2 := by
    funext θ
    rw [← setIntegral_mul_sum_norm_sq_orthonormal K.z₁ K.z₂ (fun _ => 1) continuous_const B.heightPoly hhp
      (fun l l' => by simp only [one_mul]; exact hB.height_orthonormal l l') (Finset.range (T.inputDeg i + 1))
      (fun c l => ∑ n' ∈ T.inModes, w i n' k l c * Complex.exp ((azimuth m n' * θ : ℝ) * Complex.I))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [one_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold TailFamily.radialInput
    rw [Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n' _ => ?_
    ring
  have hr : (fun θ => ∫ r in Set.Icc K.r₁ K.r₂, K.lineWeight r * ∑ c, ‖T.heightInput m B w i k c r θ‖ ^ 2)
      = fun θ => ∑ c, ∑ j ∈ Finset.range (T.inputDeg i + 1),
          ‖∑ n' ∈ T.inModes, w i n' j k c * Complex.exp ((azimuth m n' * θ : ℝ) * Complex.I)‖ ^ 2 := by
    funext θ
    rw [← setIntegral_mul_sum_norm_sq_orthonormal K.r₁ K.r₂ K.lineWeight hlw B.radialPoly hrp
      (fun j j' => hB.radial_orthonormal j j') (Finset.range (T.inputDeg i + 1))
      (fun c j => ∑ n' ∈ T.inModes, w i n' j k c * Complex.exp ((azimuth m n' * θ : ℝ) * Complex.I))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    refine congrArg (K.lineWeight r * ·) ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold TailFamily.heightInput
    rw [Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n' _ => ?_
    ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hz]
    exact (continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun l _ => hcA _).intervalIntegrable _ _
  · rw [hz, trig_step hm (Finset.range (T.inputDeg i + 1)) T.inModes (fun c l n' => w i n' k l c)]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (T.dim i))))]
    rw [Finset.sum_comm]
  · rw [hr]
    exact (continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun l _ => hcA _).intervalIntegrable _ _
  · rw [hr, trig_step hm (Finset.range (T.inputDeg i + 1)) T.inModes (fun c j n' => w i n' j k c)]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (T.dim i))))]
    rw [Finset.sum_comm]

end CellAnalysis

end CellCert

end Breakdown
