/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.LocalTheory.Limits.Cauchy

import Euler.LocalTheory.Evolution.Rescaling
import Euler.LocalTheory.Evolution.Uniqueness
public import Euler.LocalTheory.Limits.Gradient
import CAS.CEGA

/-!
# A smooth endpoint under a bounded gradient integral

Suppose a datum has Euler evolutions on every `[0, S]` with `S < T`, and their gradient
integrals `∫₀ᵗ ‖∇u‖_∞` are bounded by `G`. By (5.2) their `H³` norms are bounded. The
evolution on `[0, c T]`, `c < 1`, rescales to `c u(c t, x)` on `[0, T]`
(`EulerOrdinarySobolev.Evolution.rescale`). As `c ↑ 1` these rescaled solutions converge to an
evolution on `[0, T]` with the same datum, and uniqueness identifies it with every partial
solution. This is the endpoint step in the contradiction arguments of §6.3. The paper restarts
the solution at a time close to `T` with the uniform local time `δ₀(M₃)` of §5.1. Here the
evolution on the closed interval `[0, T]` comes first, and local existence at time `T`
(`EulerOrdinarySobolev.Evolution.exists_extension`) then continues it past `T`.

## Main results

* `EulerOrdinarySobolev.exists_smooth_endpoint`: the evolution on `[0, T]`.
* `EulerOrdinarySobolev.endpoint_matches_partial`: it agrees with every partial evolution.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.1 and 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.1 and 20.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field
open scoped Topology

/-- The time scales `1 - 1/(n + 2)`, increasing to `1`. -/
def endpointScale (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

/-- The endpoint scales are positive. -/
private theorem endpointScale_pos (n : ℕ) : 0 < endpointScale n := by
  have h : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  dsimp [endpointScale]
  linarith

/-- The endpoint scales are less than one. -/
private theorem endpointScale_lt_one (n : ℕ) : endpointScale n < 1 := by cas

/-- The endpoint scales tend to one. -/
private theorem endpointScale_tendsto : Tendsto endpointScale atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [one_div, sub_zero] using
    (show Tendsto (fun _n : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub hi

/-- The endpoint step of §6.3. If the datum `A` has an evolution on every `[0, S]` with
`0 < S < T`, each with gradient integral `∫₀ᵗ ‖∇u‖_∞ ≤ G`, then it has an evolution on the
closed interval `[0, T]`. By (5.2) the gradient bound gives a uniform `H³` bound. With
`c_n = endpointScale n ↑ 1`, the evolutions on `[0, c_n T]` rescale to `c_n u(c_n t, x)` on
`[0, T]`, and their limit is an evolution starting at `A`. -/
theorem exists_smooth_endpoint (T : ℝ) (hT : 0 < T) (A : SmoothL2Field ℝ^3) (G : ℝ)
    (hpartial : ∀ S (hS : 0 < S), S < T →
      ∃ U : Evolution S hS.le, U.velocity ⟨0, le_rfl, hS.le⟩ = A ∧
        ∀ t, U.gradientIntegral t ≤ G) :
    ∃ U : Evolution T hT.le, U.velocity ⟨0, le_rfl, hT.le⟩ = A := by
  have hsol (n : ℕ) :
      ∃ U : Evolution (endpointScale n * T) (mul_nonneg (endpointScale_pos n).le hT.le),
        U.velocity ⟨0, le_rfl, mul_nonneg (endpointScale_pos n).le hT.le⟩ = A ∧
          ∀ t, U.gradientIntegral t ≤ G := by
    exact hpartial (endpointScale n * T) (mul_pos (endpointScale_pos n) hT)
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right (endpointScale_lt_one n) hT)
  choose U hinit hgrad using hsol
  let V : ℕ → Evolution T hT.le := fun n ↦
    (U n).rescale T hT.le (endpointScale n) (endpointScale_pos n) le_rfl
  have hv0 (n : ℕ) : (V n).velocity ⟨0, le_rfl, hT.le⟩ = scaleField (endpointScale n) A := by
    exact ((U n).rescale_initial T hT.le (endpointScale n) (endpointScale_pos n) le_rfl).trans
      (congrArg (scaleField (endpointScale n)) (hinit n))
  let M := gradientTensorBound (tensorNorm 3 A) G
  have hb (n : ℕ) (t : Icc (0 : ℝ) T) : tensorNorm 3 ((V n).velocity t) ≤ M := by
    apply (tensorNorm_scaleField_le (endpointScale n) (endpointScale_pos n).le
      (endpointScale_lt_one n).le _ 3).trans
    apply (U n).h3_tensorNorm_gradient_uniform (tensorNorm 3 A) G _ (hgrad n)
    rw [hinit]
  have hb0 : ∀ q, ∃ C : ℝ, ∀ n, tensorNorm q ((V n).velocity ⟨0, le_rfl, hT.le⟩) ≤ C := by
    intro q
    refine ⟨tensorNorm q A, fun n ↦ ?_⟩
    rw [hv0]
    exact tensorNorm_scaleField_le (endpointScale n) (endpointScale_pos n).le
      (endpointScale_lt_one n).le A q
  have hc : Tendsto (fun n ↦ ((V n).velocity ⟨0, le_rfl, hT.le⟩).toLp) atTop (𝓝 A.toLp) := by
    simp_rw [hv0, scaleField_toLp]
    simpa only [one_smul] using endpointScale_tendsto.smul_const A.toLp
  let W := limitEvolutionOfH3 V hT M hb hb0 hc.cauchySeq
  refine ⟨W, smoothField_eq_of_toLp_eq _ A ?_⟩
  exact limitEvolutionOfH3_initial V hT M hb hb0 hc.cauchySeq A.toLp hc

/-- An evolution on `[0, T]` agrees with every partial evolution from the same datum. -/
theorem endpoint_matches_partial {T : ℝ} {hT : 0 ≤ T}
    (W : Evolution T hT) (A : SmoothL2Field ℝ^3)
    (hW : W.velocity ⟨0, le_rfl, hT⟩ = A)
    (S : ℝ) (hS : 0 < S) (hST : S ≤ T) (U : Evolution S hS.le)
    (hU : U.velocity ⟨0, le_rfl, hS.le⟩ = A) (t : Icc (0 : ℝ) S) :
    W.velocity ⟨t, t.property.1, t.property.2.trans hST⟩ = U.velocity t ∧
      W.pressureForce ⟨t, t.property.1, t.property.2.trans hST⟩ = U.pressureForce t := by
  let R := W.restrictTime S hS.le hST
  have hi : (U.velocity ⟨0, le_rfl, hS.le⟩).toLp = (R.velocity ⟨0, le_rfl, hS.le⟩).toLp := by
    rw [hU]
    change A.toLp = (W.velocity ⟨0, le_rfl, hT⟩).toLp
    rw [hW]
  exact ⟨(R.velocity_eq_of_initial U hi t).symm, (R.pressure_eq_of_initial U hS hi t).symm⟩

end EulerOrdinarySobolev
