/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Physical.Graph.FlowSupBounds

/-!
# Eventual sup bounds for the graph flow

The physical graph displacement and velocity have the same arbitrarily
small exponent losses as the cylinder-to-graph `L²` bounds: for large `k`
both are bounded by `k^(-1/2+ε)` at radius `ell⁻¹ k^(1+ε)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section


namespace Euler.PhysicalGraphFlowBounds

open Set Filter Euler.SmoothFlowGevrey Euler.CylinderGraphGevrey Euler.Gevrey

/-- The flow radius is at least the input radius. -/
private theorem radius_le_flowRadius (B R T : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    R ≤ flowRadius B R T R := by
  have h₁ : (1 : ℝ) ≤ 4*R+1 := by linarith
  have h₂ : R ≤ (1+B*T)*R+2 := by nlinarith [mul_nonneg (mul_nonneg hB hT) hR]
  have h := mul_le_mul h₁ h₂ hR (by positivity : 0 ≤ 4*R+1)
  simpa only [one_mul, flowRadius] using h

variable (P T : ℝ) [Fact (0 < P)]

/-- The graph displacement and velocity sup bounds from the three cost
inequalities of the physical flow, for any amplitude `a` and radius `r`. -/
theorem data_sup_bounds_of_costs (G : Data P T) (k a r : ℝ) (hk0 : 0 ≤ k)
    (m : ℝ^3) (hm : ‖m‖ = 1) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (t : Icc (0 : ℝ) T)
    (hn1 : 1 * (T * G.B) * (1 + flowRadius G.B G.R T G.R) ≤ a)
    (hn2 : 1 * G.B * (1 + flowRadius G.B G.R T G.R) ≤ a)
    (hrad : ell⁻¹ * (4 * flowRadius G.B G.R T G.R * (1 + k)) ≤ r) :
    HasSupBound (G.displacementField k m ell hell t).field a r ∧
    HasSupBound (G.velocityField k m ell hell t).field a r := by
  have hgf : graphFactor k m=1+k := by rw [graphFactor, hm, abs_of_nonneg hk0, mul_one]
  have hB0 := G.B_nonneg
  have hT0 := G.time_nonneg
  have hR0 := G.R_pos.le
  have hf0 := flowRadius_nonneg hB0 hR0 hT0 hR0
  have hRflow := radius_le_flowRadius G.B G.R T hB0 hR0 hT0
  have hg0 := graphFactor_nonneg k m
  have hdisp : G.B*T ≤ a := by
    apply (show G.B*T ≤ T*G.B*(1+flowRadius G.B G.R T G.R) by
      nlinarith [mul_nonneg (mul_nonneg hB0 hT0) hf0]).trans
    simpa only [one_mul] using hn1
  have hvel : G.B ≤ a := by nlinarith
  constructor
  · apply (G.displacement_sup_bound k m ell hell hell1 t).mono (mul_nonneg hB0 hT0)
      (by positivity) hdisp
    rw [hgf]
    apply le_trans _ hrad
    gcongr
  · apply (G.velocity_sup_bound k m ell hell hell1 t).mono hB0 (by positivity) hvel
    rw [hgf]
    apply le_trans _ hrad
    gcongr
    nlinarith

end Euler.PhysicalGraphFlowBounds
