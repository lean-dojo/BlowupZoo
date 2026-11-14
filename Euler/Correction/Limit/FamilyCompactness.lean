/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Viscosity.Cauchy
import Euler.Analysis.Sobolev.Limits.CauchyInterpolation
import Euler.Analysis.Sobolev.Limits.PathLimits

/-!
# Compactness of bounded correction families

A family of correction solutions bounded uniformly in a Sobolev space, with viscosities forming a
Cauchy sequence, has a strong limit one Sobolev order lower. The limit keeps the initial trace, the
divergence constraint and the common norm bound.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CorrectionFamilyCompactness

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CorrectionOperators Euler.QuadraticSource Euler.CorrectionStabilityBudget
  Euler.ViscosityCauchy Euler.SobolevCauchyInterpolation Euler.SobolevPathLimits
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The one-order restriction equals the original truncation map. -/
theorem restrict_eq_truncate (q : ℕ) : restrictOperator period
    (Nat.le_succ q)=truncateOperator period q := by rfl

/-- Strong lower-order Sobolev compactness retains the trace, divergence constraint and
common norm bound. -/
private theorem exists_limit_with_constraints {s q : ℕ} (hqs : q < s) (T : ℝ) (hT : 0 ≤ T)
    (κ : ℝ) (m : ℝ^3) (u : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period s)) (M : ℝ)
    (huM : ∀ n, ‖u n‖ ≤ M) (hu0 : ∀ n, u n ⟨0, le_rfl, hT⟩ = 0)
    (hud : ∀ n t, value period (u n t) ∈ divergenceFreeSpace period κ m)
    (hCauchy :
      CauchySeq (fun n ↦ (valueOperator period s).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))) :
    ∃ e : C(Icc (0 : ℝ) T,SobolevSpace period q),
      Filter.Tendsto
        (fun n ↦ (restrictOperator period hqs.le).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))
        Filter.atTop (𝓝 e) ∧
      e ⟨0,le_rfl,hT⟩=0 ∧ (∀ t, value period (e t) ∈ divergenceFreeSpace period κ m) ∧ ‖e‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg (u 0)).trans (huM 0)
  have hex := exists_limit_restrict_of_value period hqs T M hM u huM hCauchy
  obtain ⟨e,hlimit⟩ := hex
  let ul := fun n ↦ (restrictOperator period hqs.le).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n)
  have hul (n : ℕ) : ‖ul n‖ ≤ M := (restrict_path_norm period hqs.le T (u n)).trans (huM n)
  have hi : e ⟨0,le_rfl,hT⟩=0 := limit_zero_trace period T ⟨0,le_rfl,hT⟩ ul e hlimit (fun n ↦ by
    change restrictOperator period hqs.le (u n ⟨0,le_rfl,hT⟩)=0
    rw [hu0 n,map_zero])
  have hd : ∀ t, value period (e t) ∈ divergenceFreeSpace period κ m :=
    limit_divergenceFree period T κ m ul e hlimit hud
  exact ⟨e,hlimit,hi,hd,limit_norm_bound period T M ul e hlimit hul⟩

/-- Uniformly bounded correction solutions with Cauchy viscosities have a strong
lower-Sobolev limit with the original trace and divergence constraint. -/
theorem exists_correction_family_limit {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period q (Icc (0 : ℝ) T)) (B : StabilityBudget period hT D)
    (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (hν1 : ∀ n, ν n ≤ 1) (hνc : CauchySeq ν)
    (u : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) (M : ℝ) (huM : ∀ n, ‖u n‖ ≤ M)
    (hu : ∀ n t, u n t = quadraticDuhamel period (ν n)
      (hν n) hT le_rfl (D.coefficients period hq) 0 (u n) t)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : ∀ n t, value period (u n t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∃ e : C(Icc (0 : ℝ) T,SobolevSpace period q),
      Filter.Tendsto
        (fun n ↦ (truncateOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))
        Filter.atTop (𝓝 e) ∧
      e ⟨0, le_rfl, hT⟩=0 ∧ (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
        ‖e‖ ≤ M := by
  have hu0 (n : ℕ) : u n ⟨0, le_rfl, hT⟩ = 0 := by
    have h := hu n ⟨0, le_rfl, hT⟩
    simp only [quadraticDuhamel, intervalIntegral.integral_same, map_zero, add_zero] at h
    exact h
  have hCauchy := correction_family_cauchy period hq T hT D B ν hν hν1 hνc u M huM hu hz hud
  have h :=
      exists_limit_with_constraints period (Nat.lt_succ_self q) T hT D.κ D.direction u
      M huM hu0 hud hCauchy
  simpa only [restrict_eq_truncate period q] using h

end Euler.CorrectionFamilyCompactness
