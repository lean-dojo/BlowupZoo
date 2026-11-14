/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Heat.Kernel.Basic

/-!
# Time budgets for the parabolic kernel

The heat kernel on the cylinder satisfies the singular bound `1 + C_ν t^{-1/2}` with `C_ν = m₁ /
√(2ν)`, where `m₁` is the first absolute moment of the Gaussian, so its kernel mass on `[0, T]` is
at most `T + 2 C_ν √T`. This mass is continuous and vanishes at `T = 0`. Hence a positive time `T`
satisfies both Picard budgets, ball preservation and contraction, for any given size and Lipschitz
constant of the nonlinearity.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.VolterraConvolution

open MeasureTheory Set
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : ℝ) (hT : 0 ≤ T) (K : ℝ → Y →L[ℝ] X) (k : ℝ → ℝ)
variable (hK : ContinuousOn (fun p : ℝ × Y ↦ K p.1 p.2) (Ioi 0 ×ˢ (univ : Set Y)))
variable (hk : IntegrableOn k (Ioc 0 T)) (hk0 : ∀ r ∈ Ioc 0 T, 0 ≤ k r)
variable (hbound : ∀ r ∈ Ioc 0 T, ∀ y, ‖K r y‖ ≤ k r * ‖y‖)

end Euler.VolterraConvolution

namespace Euler.SobolevHeat

open Set
open scoped Topology

/-- The viscosity-dependent coefficient in the parabolic kernel bound is nonnegative. -/
theorem parabolicConstant_nonneg (ν : ℝ) : 0 ≤ parabolicConstant ν :=
  div_nonneg (Euler.GaussianCylinderHeat.gaussianAbsMoment_nonneg 1) (Real.sqrt_nonneg _)

/-- The explicit parabolic kernel mass is continuous at zero and vanishes there. -/
private theorem parabolic_mass_continuous (ν : ℝ) :
    Continuous (fun T : ℝ ↦ T + 2 * parabolicConstant ν * Real.sqrt T) :=
  continuous_id.add (continuous_const.mul Real.continuous_sqrt)

/-- The parabolic kernel has a strictly positive interval satisfying both Picard budgets. -/
theorem exists_positive_time_budget (ν M L margin Tmax : ℝ) (hmargin : 0 < margin)
    (hTmax : 0 < Tmax) :
    ∃ T : ℝ, 0 < T ∧ T ≤ Tmax ∧
      (T + 2 * parabolicConstant ν * Real.sqrt T) * M < margin ∧
      (T + 2 * parabolicConstant ν * Real.sqrt T) * L < 1 := by
  have hM : Filter.Tendsto (fun T : ℝ ↦ (T + 2 * parabolicConstant ν * Real.sqrt T) * M)
      (𝓝 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, zero_add, zero_mul] using
      ((parabolic_mass_continuous ν).mul_const M).continuousAt.tendsto (x := (0 : ℝ))
  have hL : Filter.Tendsto (fun T : ℝ ↦ (T + 2 * parabolicConstant ν * Real.sqrt T) * L)
      (𝓝 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, zero_add, zero_mul] using
      ((parabolic_mass_continuous ν).mul_const L).continuousAt.tendsto (x := (0 : ℝ))
  have he : {T : ℝ | T < Tmax ∧
      (T + 2 * parabolicConstant ν * Real.sqrt T) * M < margin ∧
      (T + 2 * parabolicConstant ν * Real.sqrt T) * L < 1} ∈ 𝓝 (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hTmax, hM.eventually (Iio_mem_nhds hmargin),
      hL.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht hm hl
    exact ⟨ht, hm, hl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
  have hb : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε / 2)]
    linarith
  obtain ⟨ht, hm, hl⟩ := hball hb
  exact ⟨ε / 2, by positivity, ht.le, hm, hl⟩

end Euler.SobolevHeat
