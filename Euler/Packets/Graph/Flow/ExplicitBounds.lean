/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Graph.Flow.Frequency

import Euler.Packets.Graph.Flow.FieldBounds
public import Euler.Packets.Graph.Flow.SupBounds
public import Euler.Packets.Scales.Uniform.FrequencyMargin

/-!
# Explicit graph flow bounds

The quarter-power bounds on the physical graph flow follow from the
tiny-power source comparison and one numerical margin that does not depend
on the parent. Under the frequency guards, displacement and velocity have
jet and sup amplitude `k^(-1/4)`, the acceleration `k^(1/4)`, all at radius
`ell⁻¹ k^(5/4)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section

namespace Euler.PacketGraphFlowFrequency

open Real Euler.SmoothFlowGevrey Euler.PacketSourceFrequency

/-- Under the frequency guards `max 71 K ≤ k^(1/24)`, `16 ≤ k^(1/4)` and
`B ≤ 2k^(-1/2)`, with `R`, `T` and `C1` below the small power of `k`, the
displacement and velocity costs are below `k^(-1/4)`, the acceleration cost
is below `k^(1/4)`, and both flow radii are below `ell⁻¹ k^(5/4)`. -/
private theorem physical_bounds_of_costs (K B R T C1 k ell : ℝ)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hT : 0 ≤ T) (hC1 : 0 ≤ C1)
    (hk : 1 ≤ k) (hell : 0 < ell)
    (hw : max 71 K ≤ k ^ (1 / 24 : ℝ)) (hroot : 16 ≤ k ^ (1 / 4 : ℝ))
    (hRk : R ≤ smallPower k) (hTk : T ≤ smallPower k) (hCk : C1 ≤ smallPower k)
    (hsmall : B ≤ 2 * k ^ (-(1 / 2 : ℝ))) :
    K*(T*B)*(1+flowRadius B R T R) ≤ k^(-(1/4 : ℝ)) ∧
    K*B*(1+flowRadius B R T R) ≤ k^(-(1/4 : ℝ)) ∧
    K*(C1+3*B^2*R)*(1+flowRadius B R T (6*R)) ≤ k^(1/4 : ℝ) ∧
    ell⁻¹*(4*flowRadius B R T R*(1+k)) ≤ ell⁻¹*k^(5/4 : ℝ) ∧
    ell⁻¹*(4*flowRadius B R T (6*R)*(1+k)) ≤ ell⁻¹*k^(5/4 : ℝ) := by
  have hs := smallPower_le_power k (1/24) hk (by norm_num [theta])
  have hr : 2 ≤ k^(1/2-(1/24 : ℝ)) :=
    (show 2 ≤ k^(1/4 : ℝ) by linarith).trans
      (Real.rpow_le_rpow_of_exponent_le hk (by norm_num))
  simpa only [show -(1/2 : ℝ)+1/4=-(1/4) by norm_num,
    show (1 : ℝ)+1/4=5/4 by norm_num] using
    physical_bounds_of_power (1/4) (1/24) K k B R T C1 ell
      (by norm_num) (by norm_num) hB hR hT hC1 hk hell
      ((le_max_left _ _).trans hw) ((le_max_right _ _).trans hw)
      (hRk.trans hs) (hTk.trans hs) (hCk.trans hs) hr hsmall

end Euler.PacketGraphFlowFrequency

namespace Euler.PhysicalGraphFlowBounds

open Set Real Euler.SmoothFlowGevrey Euler.PacketGraphFlowFrequency Euler.PacketSourceFrequency
  EulerLpTranslation.SmoothL2Field Euler.Gevrey

variable (P T : ℝ) [Fact (0 < P)]

/-- Explicit jet bounds for the graph displacement, velocity and
acceleration: amplitudes `k^(-1/4)`, `k^(-1/4)`, `k^(1/4)` and radius `ell⁻¹
k^(5/4)`. -/
theorem data_field_bounds_explicit (G : Data P T) (k : ℝ)
    (hC : G.C = G.B) (hS : G.S = G.R) (hS1 : G.S₁ = G.R)
    (hk : 1 ≤ k) (hw : max 71 (Real.sqrt (2 / P + 2 * P)) ≤ k ^ (1 / 24 : ℝ))
    (hroot : 16 ≤ k ^ (1 / 4 : ℝ)) (hB : G.B ≤ 2 * k ^ (-(1 / 2 : ℝ)))
    (hR : G.R ≤ smallPower k) (hC1 : G.C₁ ≤ smallPower k) (hT : T ≤ smallPower k)
    (m : ℝ^3) (hm : ‖m‖ = 1) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (t : Icc (0 : ℝ) T) :
    (G.displacementField k m ell hell t).HasJetBound (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ)) ∧
    (G.velocityField k m ell hell t).HasJetBound (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ)) ∧
    (G.accelerationFieldL2 k m ell hell t).HasJetBound (k^(1/4 : ℝ)) (ell⁻¹*k^(5/4 : ℝ)) := by
  have hn := physical_bounds_of_costs (Real.sqrt (2/P+2*P)) G.B G.R T G.C₁ k ell
    G.B_nonneg G.R_pos.le G.time_nonneg G.C₁_nonneg hk hell
    hw hroot hR hT hC1 hB
  exact data_field_bounds_of_costs P T G k _ _ _ hC hS hS1 (by linarith) m hm ell hell hell1 t hn

/-- Explicit sup bounds for the graph displacement and velocity, with
amplitude `k^(-1/4)` and radius `ell⁻¹ k^(5/4)`. -/
theorem data_sup_bounds_explicit (G : Data P T) (k : ℝ)
    (hk : 1 ≤ k) (hw : 71 ≤ k ^ (1 / 24 : ℝ)) (hroot : 16 ≤ k ^ (1 / 4 : ℝ))
    (hB : G.B ≤ 2 * k ^ (-(1 / 2 : ℝ))) (hR : G.R ≤ smallPower k) (hT : T ≤ smallPower k)
    (m : ℝ^3) (hm : ‖m‖ = 1) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (t : Icc (0 : ℝ) T) :
    HasSupBound (G.displacementField k m ell hell t).field (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ)) ∧
    HasSupBound (G.velocityField k m ell hell t).field (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ)) := by
  have hk0 := zero_le_one.trans hk
  have hn := physical_bounds_of_costs 1 G.B G.R T 0 k ell
    G.B_nonneg G.R_pos.le G.time_nonneg le_rfl hk hell
    (by simpa only [max_eq_left (by norm_num : (1 : ℝ) ≤ 71)] using hw)
    hroot hR hT (Real.rpow_nonneg hk0 _) hB
  exact data_sup_bounds_of_costs P T G k _ _ hk0 m hm ell hell hell1 t hn.1 hn.2.1 hn.2.2.2.1

end Euler.PhysicalGraphFlowBounds
