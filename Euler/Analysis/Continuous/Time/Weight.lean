/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Continuous.Time.Integral

/-!
# Normalizing continuous paths by a time profile

A positive continuous profile `g` gives the scaling maps `f ↦ g f` and `f ↦ g⁻¹ f`, which are
inverse bounded linear maps. The norm of a normalized path is bounded directly by its profile
estimate, with no ratio of the largest and smallest profile values. This is the normalization by the
scalar function `g` of Proposition 4.1(4).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

namespace Euler.ContinuousTimeWeight

open Set ContinuousLinearMap Euler.ContinuousTimeIntegral

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiplication by the scalar profile. -/
@[expose] def weight (g : C(K, ℝ)) : C(K, E) →L[ℝ] C(K, E) :=
  multiplier ⟨fun t ↦ g t • ContinuousLinearMap.id ℝ E,
    g.continuous.smul continuous_const⟩

/-- Multiplication by the profile `g` acts pointwise: its value at `t` is `g t • f t`. -/
@[simp] theorem weight_apply (g : C(K, ℝ)) (f : C(K, E)) (t : K) :
    weight g f t = g t • f t := by rfl

/-- The reciprocal of a positive continuous profile is a continuous path. -/
@[expose] def reciprocal (g : C(K, ℝ)) (hg : ∀ t, 0 < g t) : C(K, ℝ) :=
  ⟨fun t ↦ (g t)⁻¹, g.continuous.inv₀ (fun t ↦ (hg t).ne')⟩

/-- Profile division as a bounded linear map. -/
@[expose] def normalize (g : C(K, ℝ)) (hg : ∀ t, 0 < g t) : C(K, E) →L[ℝ] C(K, E) :=
  weight (reciprocal g hg)

/-- Division by the profile `g` acts pointwise: its value at `t` is `(g t)⁻¹ • f t`. -/
@[simp] theorem normalize_apply (g : C(K, ℝ)) (hg : ∀ t, 0 < g t) (f : C(K, E)) (t : K) :
    normalize g hg f t = (g t)⁻¹ • f t := by rfl

/-- Weighting and normalization are inverse operators. -/
theorem normalize_weight (g : C(K, ℝ)) (hg : ∀ t, 0 < g t) (f : C(K, E)) :
    normalize g hg (weight g f) = f := by
  ext t
  simp only [normalize_apply, weight_apply, smul_smul, inv_mul_cancel₀ (hg t).ne', one_smul]

/-- Normalization and weighting are inverse in the other order too. -/
theorem weight_normalize (g : C(K, ℝ)) (hg : ∀ t, 0 < g t) (f : C(K, E)) :
    weight g (normalize g hg f) = f := by
  ext t
  simp only [normalize_apply, weight_apply, smul_smul, mul_inv_cancel₀ (hg t).ne', one_smul]

/-- Pointwise control of a weighted path, with no profile extremum. -/
theorem weight_pointwise_bound (g : C(K, ℝ)) (hg : ∀ t, 0 ≤ g t) (f : C(K, E)) (t : K) :
    ‖weight g f t‖ ≤ g t * ‖f‖ := by
  rw [weight_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg t)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (hg t)

/-- A pointwise profile bound gives the normalized uniform norm directly. -/
theorem normalize_norm_le (g : C(K, ℝ)) (hg : ∀ t, 0 < g t)
    (f : C(K, E)) (D : ℝ) (hD : 0 ≤ D) (hf : ∀ t, ‖f t‖ ≤ D * g t) :
    ‖normalize g hg f‖ ≤ D := by
  apply (ContinuousMap.norm_le _ hD).2
  intro t
  rw [normalize_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hg t))]
  calc
    _ ≤ (g t)⁻¹ * (D * g t) := mul_le_mul_of_nonneg_left (hf t) (inv_nonneg.mpr (hg t).le)
    _ = D := by field_simp [(hg t).ne']

/-- Scalar weighting commutes with every coefficient multiplier. -/
theorem weight_multiplier (g : C(K, ℝ)) (A : C(K, E →L[ℝ] E)) (f : C(K, E)) :
    weight g (multiplier A f) = multiplier A (weight g f) := by
  ext t
  simp only [weight_apply, multiplier_apply, map_smul]

end Euler.ContinuousTimeWeight
