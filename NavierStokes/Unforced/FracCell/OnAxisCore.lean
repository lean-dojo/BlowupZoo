/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.OnAxisNorm
public import PDE.Analysis.Topology.Continuity

/-!
# The smoothing bound of a block on the axis, from a bound on a rectangle

## Motivation

This module treats a block that touches the axis of symmetry. There the weight `r` of the
cylindrical volume vanishes, and the competitor needs a radial cutoff. The module reduces the
smoothing bound of a field on the block to a weighted bound for polynomials on a rectangle
`[0, R] × [z₀, z₁]`. It serves the analogue with fractional dissipation, in the spectral bound of
the rows of the cell certificate (question `unforced`).

## The idea

An on-axis block has inner radius `0` and angular mode `0`. So a block field has the components
`A_c(r, z)` in the frame `e_r, e_θ, e_z`, polynomials of degree at most `q` in each variable,
and the radial and the angular component are divisible by `r`. For each component the rectangle
statement gives functions `u_j(z)` of class `C¹` that vanish at the two ends of the interval of
`z`, such that `χ(r/R) Σ_j r^j u_j(z)` approximates `A_c` with the constant `v_a + v_z`. The
approximation is measured with the weight `r`: the squared error, plus `λ⁻¹` times the squared
derivatives in `r` and `z` and the term `i² (...)²/r²`, with `i = 1` for the radial and the
angular component and `i = 0` for the axial one. Here `χ` is the cutoff of the axis certificate,
with `χ(1) = 0`. The competitor `ψ` has these components. The lift statement gives its weak
gradient and bounds its energy by the integrals on the rectangle, and the norm statement gives
`∫ |φ|² = 2π Σ ∫∫ A_c² r dz dr`.

## Main results

* **all** `Breakdown.CellCert.Spectral.onAxisCore_of_parts`: if `RectAxisStatement`,
  `AxisNormStatement` and `AxisLiftStatement` hold, then `OnAxisCoreStatement` holds. That is:
  for an on-axis block with inner radius `0`, mode `0`, outer radius `R > 0` and
  `0 ≤ Z₀ < Z₁`, for `λ > 0`, an axis certificate `AxisCertificate q ν v_a χ` with `ν ≤ λ R²`
  and an interval certificate `v_z` at `λ (Z₁ - Z₀)²/4`, every square integrable block field `φ`
  satisfies `BlockSmoothing g λ (v_a + v_z) φ`.
* **all** `Breakdown.CellCert.Spectral.onAxisCore_of_rect`: the same from `RectAxisStatement` and
  `AxisLiftStatement`; the norm statement is supplied by `axisNorm_holds`.

## Relations

Uses `Breakdown.CellCert.Spectral.RectAxisStatement` of
`NavierStokes.Unforced.FracCell.FieldWitnessRect`, the two statements of
`NavierStokes.Unforced.FracCell.OnAxisLiftSt` and `Breakdown.CellCert.Spectral.axisNorm_holds`.
That `(r, z) ↦ twoVarEval P r z` is continuous for a polynomial `P` in two variables is
`Breakdown.CellCert.Spectral.twoVar_cont` of
`NavierStokes.Unforced.FracCell.SpectralDefs`.
`NavierStokes.Unforced.FracCell.SpectralAssembly` applies
`Breakdown.CellCert.Spectral.onAxisCore_of_rect` to `Breakdown.CellCert.Spectral.rectAxis_holds`
and to `Breakdown.CellCert.Spectral.axisLift_of_parts`.

The module uses the shared lemma `Breakdown.CellCert.Spectral.smoothing_of_everywhere` of
`NavierStokes.Unforced.FracCell.FieldWitnessSt`.

The module uses the shared lemmas `PDE.Analysis.continuous_comp_div_mul_sum_pow_mul` of
`PDE.Analysis.Topology.Continuity`.

## What stays open

The rectangle statement and the lift statement are hypotheses here. The first is proved in
`NavierStokes.Unforced.FracCell.RectAxis`; the second is derived from two further statements in
`NavierStokes.Unforced.FracCell.AxisLiftEnergy`. The axis certificate and the interval
certificate are hypotheses of the conclusion; this module does not produce them.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Polynomial

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

namespace Internal.OnAxisCore

end Internal.OnAxisCore

open Internal.OnAxisCore in
theorem onAxisCore_of_parts (h : RectAxisStatement) (hN : AxisNormStatement) (hL : AxisLiftStatement) :
    OnAxisCoreStatement := by
  intro g lam ν va vz χ hlam hax hin hmode hR hz hlow hν hA hI
  refine smoothing_of_everywhere fun φ hφ hφ2 => ?_
  obtain ⟨A, hdeg, hdiv, hφeq⟩ := hφ
  have hR0 : 0 < g.outerRadius := by rw [hin] at hR; exact hR
  have hνR : ν ≤ lam * g.outerRadius ^ 2 := by rw [hin, sub_zero] at hν; exact hν
  have hrect : ∀ s : Fin 2, ∀ c : Fin 3, ∃ u : ℕ → ℝ → ℝ, (∀ j, ContDiff ℝ 1 (u j)) ∧
      (∀ j, u j (if s = 0 then g.lowerHeight else -g.upperHeight) = 0 ∧
        u j (if s = 0 then g.upperHeight else -g.lowerHeight) = 0) ∧
      ((if c = 2 then 0 else 1 : ℕ) = 1 → u 0 = 0) ∧
      (∫ r in (0 : ℝ)..g.outerRadius,
          ∫ z in (if s = 0 then g.lowerHeight else -g.upperHeight)..(if s = 0 then g.upperHeight else -g.lowerHeight),
          ((twoVarEval (A s c 0) r z - χ (r / g.outerRadius) * ∑ j ∈ Finset.range (g.degree + 1), r ^ j * u j z) ^ 2
            + lam⁻¹ * (deriv (fun t => χ (t / g.outerRadius)
                * ∑ j ∈ Finset.range (g.degree + 1), t ^ j * u j z) r ^ 2
              + (χ (r / g.outerRadius) * ∑ j ∈ Finset.range (g.degree + 1), r ^ j * deriv (u j) z) ^ 2
              + ((if c = 2 then 0 else 1 : ℕ) : ℝ) ^ 2
                * (χ (r / g.outerRadius) * ∑ j ∈ Finset.range (g.degree + 1), r ^ j * u j z) ^ 2 / r ^ 2)) * r)
        ≤ (va + vz) * ∫ r in (0 : ℝ)..g.outerRadius,
          ∫ z in (if s = 0 then g.lowerHeight else -g.upperHeight)..(if s = 0 then g.upperHeight else -g.lowerHeight),
            twoVarEval (A s c 0) r z ^ 2 * r := by
    intro s c
    have hzs : (if s = 0 then g.lowerHeight else -g.upperHeight)
        < (if s = 0 then g.upperHeight else -g.lowerHeight) := by
      split_ifs <;> linarith
    have hIs : IntervalCertificate g.degree (lam * ((if s = 0 then g.upperHeight else -g.lowerHeight)
        - (if s = 0 then g.lowerHeight else -g.upperHeight)) ^ 2 / 4) vz := by
      have e : (if s = 0 then g.upperHeight else -g.lowerHeight)
          - (if s = 0 then g.lowerHeight else -g.upperHeight) = g.upperHeight - g.lowerHeight := by
        split_ifs <;> ring
      rw [e]
      exact hI
    refine h g.degree (if c = 2 then 0 else 1) g.outerRadius _ _ lam ν va vz χ hlam hR0 hzs
      (by split_ifs <;> norm_num) hνR hA hIs (A s c 0) (hdeg s c 0).1 (hdeg s c 0).2 ?_
    intro hi
    have hc : c ≠ 2 := by
      intro hc
      simp [hc] at hi
    fin_cases c
    · exact (hdiv hax s 0).1
    · exact (hdiv hax s 0).2
    · exact absurd rfl hc
  choose u hu1 hu2 hu3 hu4 using hrect
  obtain ⟨K, hK⟩ := hA.2.2.1
  have hχc : Continuous χ := hK.continuous
  obtain ⟨D, hψ2, hDm, hDi, hDw, hDmode, hbound⟩ := hL g χ u
    (fun y => ∑ s : Fin 2, Set.indicator (cellSolid g s)
      (fun w => ∑ c : Fin 3, (χ (radialCoord w / g.outerRadius)
        * ∑ j ∈ Finset.range (g.degree + 1), radialCoord w ^ j * u s c j (w 2)) • frameVector c w) y)
    hin hmode hR0 hz hlow hA.2.1 ⟨K, hK⟩ hu1 hu2 (fun s c hc => hu3 s c (by simp [hc])) (fun y => rfl)
  have hφf : ∀ y, φ y = ∑ s : Fin 2, Set.indicator (cellSolid g s)
      (fun w => ∑ c : Fin 3, twoVarEval (A s c 0) (radialCoord w) (w 2) • frameVector c w) y := by
    intro y
    rw [hφeq y, hmode]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    funext w
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    simp [trigMode]
  have hPc : ∀ s c, Continuous (Function.uncurry (fun r z => twoVarEval (A s c 0) r z)) :=
    fun s c => twoVar_cont (A s c 0)
  refine ⟨_, D, hψ2, hDm, hDi, hDw, hDmode, ?_, ?_⟩
  · refine ⟨fun s c t r z => if t = 0 then twoVarEval (A s c 0) r z
      - χ (r / g.outerRadius) * ∑ j ∈ Finset.range (g.degree + 1), r ^ j * u s c j z else 0, ?_, ?_⟩
    · intro s c t
      by_cases ht : t = 0
      · subst ht
        refine Continuous.measurable ?_
        exact (twoVar_cont (A s c 0)).sub
          (continuous_comp_div_mul_sum_pow_mul χ hχc g.outerRadius g.degree (u s c) fun j => (hu1 s c j).continuous)
      · simp only [ht, ite_false]
        exact measurable_const
    · intro y
      beta_reduce
      rw [hφf y, hmode, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hy : y ∈ cellSolid g s
      · simp only [Set.indicator_of_mem hy]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← sub_smul]
        congr 1
        simp [trigMode]
      · simp [Set.indicator_of_notMem hy]
  · have hφ2' : MemLp (fun y => ∑ s : Fin 2, Set.indicator (cellSolid g s)
        (fun w => ∑ c : Fin 3, twoVarEval (A s c 0) (radialCoord w) (w 2) • frameVector c w) y) 2 volume := by
      have e : φ = fun y => ∑ s : Fin 2, Set.indicator (cellSolid g s)
          (fun w => ∑ c : Fin 3, twoVarEval (A s c 0) (radialCoord w) (w 2) • frameVector c w) y := funext hφf
      rw [← e]
      exact hφ2
    have hb := hbound lam (fun s c r z => twoVarEval (A s c 0) r z) hlam hPc hφ2'
    have hn := hN g (fun s c r z => twoVarEval (A s c 0) r z) hin hR0 hz hlow hPc hφ2'
    simp only [] at hb hn
    simp only [hφf]
    rw [hn]
    refine hb.trans ?_
    have hsum : ∑ s : Fin 2, ∑ c : Fin 3, (va + vz) * ∫ r in (0 : ℝ)..g.outerRadius,
          ∫ z in (if s = 0 then g.lowerHeight else -g.upperHeight)..(if s = 0 then g.upperHeight else -g.lowerHeight),
            twoVarEval (A s c 0) r z ^ 2 * r
        = (va + vz) * ∑ s : Fin 2, ∑ c : Fin 3, ∫ r in (0 : ℝ)..g.outerRadius,
          ∫ z in (if s = 0 then g.lowerHeight else -g.upperHeight)..(if s = 0 then g.upperHeight else -g.lowerHeight),
            twoVarEval (A s c 0) r z ^ 2 * r := by
      simp only [Finset.mul_sum]
    have hle := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
      Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hu4 s c
    rw [hsum] at hle
    have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    calc _ ≤ 2 * Real.pi * ((va + vz) * ∑ s : Fin 2, ∑ c : Fin 3, ∫ r in (0 : ℝ)..g.outerRadius,
          ∫ z in (if s = 0 then g.lowerHeight else -g.upperHeight)..(if s = 0 then g.upperHeight else -g.lowerHeight),
            twoVarEval (A s c 0) r z ^ 2 * r) := mul_le_mul_of_nonneg_left hle h2π
      _ = _ := by ring

theorem onAxisCore_of_rect (h : RectAxisStatement) (hL : AxisLiftStatement) : OnAxisCoreStatement :=
  onAxisCore_of_parts h axisNorm_holds hL

end Spectral

end CellCert

end Breakdown
