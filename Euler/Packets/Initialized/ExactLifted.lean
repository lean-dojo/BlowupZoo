/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Initialized.ResidualEquation

/-!
# Exact lifted packets

The drift correction of Lemma 3.3 (§3.6) turns a budget and an approximate residual of the
correction data into an exact corrected lifted packet: velocity and pressure towers that solve
the lifted Euler equation (3.50) on `ℝ³ × 𝕋` and stay close to the approximation in the energy
norm. For the source correction data this gives `Euler.PacketCylinderField.sourceExactPacket`.

## Main definitions

* `Euler.AllOrderDriftCorrection.ExactLiftedPacket`: the exact corrected packet of a budget.
* `Euler.AllOrderDriftCorrection.exactPacketOfResidual`: its construction from a budget and an
  approximate residual.
* `Euler.PacketCylinderField.sourceExactPacket`: the exact packet of the source correction data.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6: Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

section

noncomputable section

namespace Euler.AllOrderDriftCorrection

open Set Euler.AllOrderCorrectionData Euler.LiftedGradientSpace Euler.GevreyMetricEstimate
  Euler.SobolevCoefficientPressure Euler.VolterraConvolution Euler.CorrectionAssembly
  Euler.CylinderReflection Euler.CorrectionResidualCancellation

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} (hT : 0 < T) (A : Data P T)

/-- An exact corrected lifted packet for the budget `B`: a velocity tower equal to the
approximation at time zero, divergence free, within the energy budget of `B`, and solving the
corrected Euler equation on `(0, T)` together with a gradient-valued pressure tower. -/
structure ExactLiftedPacket (B : Budget P hT A) where
  /-- The corrected velocity, as a Sobolev tower on the lifted cylinder. -/
  velocity : FieldTower P T
  /-- The pressure gradient, as a Sobolev tower on the lifted cylinder. -/
  pressure : FieldTower P T
  /-- At time zero the velocity agrees with the approximation in every Sobolev order. -/
  zero_initial_correction : ∀ q,
    velocity.realization q ⟨0, le_rfl, hT.le⟩-A.approximation.realization q ⟨0, le_rfl, hT.le⟩=0
  /-- The velocity is divergence free at every time. -/
  divergence : ∀ t, velocity.field t ∈ divergenceFreeSpace P A.κ A.direction
  /-- The pressure field is a gradient at every time. -/
  gradient : ∀ t, pressure.field t ∈ gradientSpace P A.κ A.direction
  /-- The energy norm of the correction at order `n + 7` is at most `2 ε e^{3γt}`, with `ε` the
  residual budget of `B` and `γ` its growth coefficient, and at most `δ/2`. -/
  energy : ∀ (n : ℕ) t,
    energyNorm P n (by omega : n+6 ≤ (n+6)+1) (B.radius t) (B.metric.operatorPath P t)
        (velocity.realization ((n+6)+1) t-A.approximation.realization ((n+6)+1) t) ≤
      2*(B.spatial (n+6) (by omega)).full.residual*Real.exp (3*B.growthCoefficient*t.val) ∧
    energyNorm P n (by omega : n+6 ≤ (n+6)+1) (B.radius t) (B.metric.operatorPath P t)
        (velocity.realization ((n+6)+1) t-A.approximation.realization ((n+6)+1) t) ≤ B.delta/2
  /-- On `(0, T)` the order `q` velocity realization solves `∂ₜv = -N(v) - G p`, with `N` the
  nonlinearity of the correction data and `G` the metric coefficient operator. -/
  equation : ∀ (q : ℕ) (hq : 6 ≤ q) t (ht : t ∈ Ioo 0 T),
    HasDerivAt (extendPath T hT.le (velocity.realization q))
      (-nonlinearity P (A.atOrder P q) hq ⟨t, ht.1.le, ht.2.le⟩
        (velocity.realization (q+1) ⟨t, ht.1.le, ht.2.le⟩)-
        coefficientSobolevOperator P (A.metric.jet q ⟨t, ht.1.le, ht.2.le⟩)
          (pressure.realization q ⟨t, ht.1.le, ht.2.le⟩)) t

variable {hT A}

/-- The exact lifted packet built from a budget and an approximate residual. -/
@[expose] def exactPacketOfResidual (B : Budget P hT A) (R : ApproximationResidual P hT A) :
    ExactLiftedPacket P hT A B where
  velocity := B.correctedFieldTower P
  pressure := B.correctedPressureTower P R
  zero_initial_correction q := by rw [B.correctedFieldTower_initial P q, sub_self]
  divergence := B.correctedFieldTower_divergence P
  gradient := B.correctedPressureTower_gradient P R
  energy := B.correctedFieldTower_error_energy P
  equation := B.correctedFieldTower_hasDerivAt P R

/-- The velocity of the exact packet is reflection odd. -/
theorem exactPacketOfResidual_velocity_odd (B : Budget P hT A)
    (R : ApproximationResidual P hT A) (E : ParityData P A) (t : Icc (0 : ℝ) T) :
    -reflection P ((exactPacketOfResidual P B R).velocity.field t) =
      (exactPacketOfResidual P B R).velocity.field t := by
  change -reflection P (A.approximation.field t+B.commonPath P t) =
    A.approximation.field t+B.commonPath P t
  rw [map_add, neg_add, E.approximation, B.commonPath_odd P E]

end Euler.AllOrderDriftCorrection

namespace Euler.PacketCylinderField

open Euler.TransversePacketProvider Euler.AllOrderDriftCorrection

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} (hTime : M.T = D.T) (S : Solver P D) (A : Solution P D 0)

/-- The exact lifted packet of the source correction data. -/
@[expose] def sourceExactPacket (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (Q : Budget P D.T_pos (sourceCorrectionData M hTime S A Ag N hN k hk)) :
    ExactLiftedPacket P D.T_pos (sourceCorrectionData M hTime S A Ag N hN k hk) Q :=
  exactPacketOfResidual P Q (sourceApproximationResidual M hTime S A Ag N hN k hk)

end Euler.PacketCylinderField

end

end
