/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Limits.SmoothApproximation

/-!
# Heat regularization to all Sobolev orders

At positive time the Gaussian heat flow on the cylinder maps `L²` data into every Sobolev
space. This gives smooth approximations of a Sobolev field whose derivatives of all orders
lie in `L²`. These approximations are the smoothing step used to justify the energy
estimate of §3.6 through the `H⁻¹`-`H¹` pairing.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevHeat

open MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.GaussianCylinderHeat
  Euler.SpatialSobolevInverse Euler.CylinderSobolev Euler.MollifierRepresentative
  Euler.MetricTransport
open scoped Topology ContDiff NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Positive-time cylinder heat belongs to every finite Sobolev space, for every L² datum. -/
private theorem cylinderHeat_all_orders (q : ℕ) (v : ℝ≥0) (hv : 0 < v) (f : LiftL2 period) :
    ∃ u : SobolevSpace period q, value period u = cylinderHeat period v f := by
  induction q generalizing v with
  | zero => exact ⟨ofJet period (SpatialJet.zero (cylinderHeat period v f)), value_ofJet period _⟩
  | succ q ih =>
    have hh : 0 < v / 2 := div_pos hv (by norm_num)
    obtain ⟨u, hu⟩ := ih (v / 2) hh
    refine ⟨heatGain period q (v / 2) hh u, ?_⟩
    rw [heatGain_value, hu, cylinderHeat_semigroup, add_halves]

/-- Mollified positive-time heat has a smooth representative whose derivatives of every order are in
L². -/
private theorem mollified_heat_all_memLp (n : ℕ) (v : ℝ≥0) (hv : 0 < v) (f : LiftL2 period) :
    ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (smoothMollifier period n (cylinderHeat period v f)))
          2 (liftMeasure period) := by
  intro j w
  obtain ⟨u, hu⟩ := cylinderHeat_all_orders period j v hv f
  have h := sobolevMollifier_word_ae period (le_refl j) n u w
  rw [hu] at h
  exact (Lp.memLp _).ae_eq h

/-- The earlier contractive high-regularity approximations are in fact smooth H∞ fields. -/
theorem smoothApprox_representative_all {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    ∃ f : LiftDomain period → ℝ^3,
      (value period (smoothApprox period q n u) : LiftDomain period → ℝ^3)
          =ᵐ[liftMeasure period] f ∧
      (∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) ∧
      ∀ j, ∀ w :
          Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period) := by
  let v := (3 : ℕ) • smoothingVariance n
  have hv : 0 < v := by
    have h := smoothingVariance_pos n
    dsimp [v]
    positivity
  let f := smoothMollifier period n (cylinderHeat period v (value period u))
  refine ⟨f, ?_, smoothMollifier_smooth period n _,
      mollified_heat_all_memLp period n v hv (value period u)⟩
  have h := sobolevMollifier_representative period n
    (heatGainIterate period q 3 (smoothingVariance n) (smoothingVariance_pos n) u)
  rw [heatGainIterate_value] at h
  exact h

end Euler.SobolevHeat
