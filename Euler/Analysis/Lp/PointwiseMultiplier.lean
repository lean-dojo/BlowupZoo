/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Lp.Dominated.Convergence

/-!
# Pointwise operator multipliers on Lᵖ

A measurable field `A(x)` of operators with `‖A(x)‖ ≤ C` acts on `Lᵖ` by `u ↦ A(·) u(·)` with norm
at most `C`, for `1 ≤ p`. If a family `A(t)` of such fields is jointly continuous with a uniform
bound, the multipliers are strongly continuous on L² in `t`, even when the coefficients do not
converge uniformly.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpPointwiseMultiplier

open MeasureTheory Filter
open scoped Topology ENNReal

variable {X E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (μ : Measure X) (A : X → E →L[ℝ] F)
  (hA : AEStronglyMeasurable A μ) (C : ℝ) (hC : ∀ x, ‖A x‖ ≤ C)

section Lp

variable {p : ℝ≥0∞}

include hA hC in
/-- The pointwise product `A(x) u(x)` is in `Lᵖ`. -/
theorem apply_memLp (u : Lp E p μ) : MemLp (fun x ↦ A x (u x)) p μ := by
  apply (Lp.memLp u).of_le_mul (c := C)
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hA.prodMk (Lp.aestronglyMeasurable u))
  · exact Eventually.of_forall (fun x ↦ ((A x).le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg (u x))))

/-- The `Lᵖ` class of `A(x) u(x)`. -/
@[expose] def applyLp (u : Lp E p μ) : Lp F p μ :=
  (apply_memLp μ A hA C hC u).toLp (fun x ↦ A x (u x))

/-- The multiplier acts pointwise almost everywhere. -/
private theorem applyLp_ae (u : Lp E p μ) :
    (applyLp μ A hA C hC u : X → F) =ᵐ[μ] fun x ↦ A x (u x) :=
  (apply_memLp μ A hA C hC u).coeFn_toLp

/-- The multiplier satisfies `‖A u‖ ≤ C ‖u‖`. -/
theorem applyLp_norm_le (u : Lp E p μ) :
    ‖applyLp μ A hA C hC u‖ ≤ C * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [applyLp_ae μ A hA C hC u] with x hx
  rw [hx]
  exact ((A x).le_opNorm (u x)).trans
    (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg (u x)))

/-- The multiplier as a linear map. -/
@[expose] def linear : Lp E p μ →ₗ[ℝ] Lp F p μ where
  toFun := applyLp μ A hA C hC
  map_add' u v := by
    apply Lp.ext
    filter_upwards [applyLp_ae μ A hA C hC (u + v), applyLp_ae μ A hA C hC u,
      applyLp_ae μ A hA C hC v, Lp.coeFn_add u v,
      Lp.coeFn_add (applyLp μ A hA C hC u) (applyLp μ A hA C hC v)]
      with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h4 h5
    rw [h1, h5, h4, h2, h3, map_add]
  map_smul' r u := by
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [applyLp_ae μ A hA C hC (r • u), applyLp_ae μ A hA C hC u,
      Lp.coeFn_smul r u, Lp.coeFn_smul r (applyLp μ A hA C hC u)] with x h1 h2 h3 h4
    simp only [Pi.smul_apply] at h3 h4
    rw [h1, h4, h3, h2, map_smul]

variable [Fact (1 ≤ p)]

/-- Lift pointwise application to Lᵖ while preserving the estimate `‖Au‖ ≤ C * ‖u‖`. -/
@[expose] def operator : Lp E p μ →L[ℝ] Lp F p μ :=
  (linear (p := p) μ A hA C hC).mkContinuous C
    (applyLp_norm_le (p := p) μ A hA C hC)

/-- The bounded multiplier acts pointwise almost everywhere. -/
theorem operator_ae (u : Lp E p μ) :
    (operator μ A hA C hC u : X → F) =ᵐ[μ] fun x ↦ A x (u x) :=
  applyLp_ae μ A hA C hC u

end Lp

variable {K : Type*} [TopologicalSpace K] [FirstCountableTopology K]
  (B : K → X → E →L[ℝ] F) (hB : ∀ t, AEStronglyMeasurable (B t) μ)
  (hBt : ∀ x, Continuous (fun t ↦ B t x)) (hBC : ∀ t x, ‖B t x‖ ≤ C)

include hBt in
/-- For jointly continuous uniformly bounded coefficients, the multipliers are strongly
continuous in the parameter. -/
private theorem operator_strongly_continuous (u : Lp E 2 μ) :
    Continuous (fun t ↦ operator μ (B t) (hB t) C (hBC t) u) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply Euler.LpConvergence.tendsto_of_dominated μ
    (fun t ↦ operator μ (B t) (hB t) C (hBC t) u)
    (operator μ (B t₀) (hB t₀) C (hBC t₀) u)
    (fun t x ↦ B t x (u x)) (fun x ↦ B t₀ x (u x))
    (fun t ↦ operator_ae μ (B t) (hB t) C (hBC t) u)
    (operator_ae μ (B t₀) (hB t₀) C (hBC t₀) u)
    (fun x ↦ (2 * C) * ‖u x‖) ((Lp.memLp u).norm.const_mul (2 * C))
  · apply Eventually.of_forall
    intro t
    apply Eventually.of_forall
    intro x
    calc
      _ ≤ ‖B t x (u x)‖ + ‖B t₀ x (u x)‖ := norm_sub_le _ _
      _ ≤ C * ‖u x‖ + C * ‖u x‖ := add_le_add
        (((B t x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hBC t x) (norm_nonneg _)))
        (((B t₀ x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hBC t₀ x) (norm_nonneg _)))
      _ = _ := by ring
  · exact Eventually.of_forall (fun x ↦ ((hBt x).clm_apply continuous_const).tendsto t₀)

include hBt in
/-- The multipliers applied to a continuous path give a continuous path. -/
theorem operator_path_continuous (u : K → Lp E 2 μ) (hu : Continuous u) :
    Continuous (fun t ↦ operator μ (B t) (hB t) C (hBC t) (u t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₁ : Tendsto (fun t ↦ C * ‖u t - u t₀‖) (𝓝 t₀) (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero, mul_zero]
        using ((hu.tendsto t₀).sub_const (u t₀)).norm.const_mul C
  have h₂ : Tendsto (fun t ↦ ‖operator μ (B t) (hB t) C (hBC t) (u t₀) -
      operator μ (B t₀) (hB t₀) C (hBC t₀) (u t₀)‖) (𝓝 t₀) (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using
      (((operator_strongly_continuous μ C B hB hBt hBC (u t₀)).tendsto t₀).sub_const
        (operator μ (B t₀) (hB t₀) C (hBC t₀) (u t₀))).norm
  apply squeeze_zero (fun _ ↦ norm_nonneg _) _ (by simpa only [add_zero] using h₁.add h₂)
  intro t
  calc
    _ ≤ ‖operator μ (B t) (hB t) C (hBC t) (u t) -
        operator μ (B t) (hB t) C (hBC t) (u t₀)‖ +
      ‖operator μ (B t) (hB t) C (hBC t) (u t₀) -
        operator μ (B t₀) (hB t₀) C (hBC t₀) (u t₀)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * ‖u t - u t₀‖ +
      ‖operator μ (B t) (hB t) C (hBC t) (u t₀) -
        operator μ (B t₀) (hB t₀) C (hBC t₀) (u t₀)‖ := add_le_add (by
      rw [← map_sub]
      exact applyLp_norm_le μ (B t) (hB t) C (hBC t) (u t - u t₀)) le_rfl

end Euler.LpPointwiseMultiplier
