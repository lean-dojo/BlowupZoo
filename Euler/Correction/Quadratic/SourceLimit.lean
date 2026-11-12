/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Quadratic.Coefficients
public import Euler.Analysis.Volterra.FixedPoint

/-!
# The projected source along convergent paths

The limit `ν ↓ 0` in §3.6 passes the equation to the limit term by term. The projected quadratic
source, applied along a continuous Sobolev path, is Lipschitz in the path on bounded sets. So it
converges uniformly when the paths converge uniformly.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.QuadraticSourceLimit

open Set Euler.QuadraticSource Euler.VolterraConvolution
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The quadratic source evaluated along a continuous state path. -/
@[expose] def sourcePath {T : ℝ} (C : Coefficients (Icc (0 : ℝ) T) X Y) (u : C(Icc (0 : ℝ) T, X)) :
    C(Icc (0 : ℝ) T, Y) := pathNonlinearity T C.apply C.continuous u

/-- The nonlinear source map obeys the proved ball Lipschitz bound in uniform path norm. -/
private theorem sourcePath_sub_bound {T : ℝ} (C : Coefficients (Icc (0 : ℝ) T) X Y)
    (R : ℝ) (hR : 0 ≤ R) (u v : C(Icc (0 : ℝ) T, X)) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖sourcePath C u - sourcePath C v‖ ≤ C.ballLipschitz R * ‖u - v‖ := by
  apply (ContinuousMap.norm_le _
      (mul_nonneg (C.ballLipschitz_nonneg R hR) (norm_nonneg (u - v)))).mpr
  intro t
  have h := C.apply_sub_bound R hR t (u t) (v t)
    ((u.norm_coe_le_norm t).trans hu) ((v.norm_coe_le_norm t).trans hv)
  exact h.trans
      (mul_le_mul_of_nonneg_left ((u - v).norm_coe_le_norm t) (C.ballLipschitz_nonneg R hR))

/-- Uniform convergence of bounded state paths gives uniform convergence of the quadratic source
paths. -/
theorem sourcePath_tendsto {T : ℝ} (C : Coefficients (Icc (0 : ℝ) T) X Y)
    (R : ℝ) (hR : 0 ≤ R) (u : ℕ → C(Icc (0 : ℝ) T, X)) (v : C(Icc (0 : ℝ) T, X))
    (hu : ∀ n, ‖u n‖ ≤ R) (hv : ‖v‖ ≤ R) (h : Filter.Tendsto u Filter.atTop (𝓝 v)) :
    Filter.Tendsto (fun n ↦ sourcePath C (u n)) Filter.atTop (𝓝 (sourcePath C v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  apply squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ sourcePath_sub_bound C R hR (u n) v (hu n) hv)
  simpa only [mul_zero] using h.const_mul (C.ballLipschitz R)

end Euler.QuadraticSourceLimit
