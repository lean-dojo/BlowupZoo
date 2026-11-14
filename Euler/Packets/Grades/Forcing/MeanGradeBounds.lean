/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Field.Unique

public import Euler.Mean
public import Euler.Packets.Time.Profiles
public import Euler.Packets.Scales.Costs.LinearCostAbsorption

/-!
# Grade bounds for the mean solver

At grade `p` the mean forcing is normalized by the constant profile
`H₀^(2p-2)`. The mean solver turns a unit word bound on the normalized
forcing into bounds on the mean velocity, its time derivative and the mean
pressure gradient. Only the fixed source costs are absorbed into the radius,
and the constant amplitude `H₀^(2p-2)` cancels between the normalizations of
the input and the output, so the outputs again satisfy the unit budget.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)
  (hT : 0 ≤ T) (c : ℝ) (hc : 0 < c)

/-- Normalizing by a constant profile `c` is scaling by `c⁻¹`. -/
private theorem normalized_const_path :
    (G.normalized hT (ContinuousMap.const (Icc (0 : ℝ) T) c) (fun _ ↦ hc)).path =
      (G.smul c⁻¹).path := by
  apply path_eq_of_raw_eq
  intro t x θ
  rfl

variable {G} {q d : ℕ} {R A : ℝ}

/-- A word bound with amplitude `A c` becomes amplitude `A` after
normalizing by the constant `c`. -/
private theorem WordBound.normalize_const (hG : G.WordBound q R (A * c) d) :
    (G.normalized hT (ContinuousMap.const (Icc (0 : ℝ) T) c) (fun _ ↦ hc)).WordBound q R A d := by
  have hh := hG.smul c⁻¹
  have he : |c⁻¹| * (A*c) = A := by
    rw [abs_of_pos (inv_pos.mpr hc)]
    field_simp
  rw [he] at hh
  exact hh.of_path_eq _ (G.normalized_const_path hT c hc)

/-- A word bound with amplitude `A` for the field normalized by `c` gives
amplitude `c A` for the field itself. -/
theorem WordBound.of_normalized_const
    (hG : (G.normalized hT (ContinuousMap.const (Icc (0 : ℝ) T) c) (fun _ ↦ hc)).WordBound q R A
      d) :
    G.WordBound q R (c*A) d := by
  have hh := hG.smul c
  rw [abs_of_pos hc] at hh
  apply hh.of_path_eq G
  apply path_eq_of_raw_eq
  intro t x θ
  change c • (c⁻¹ • raw (t, (x, θ))) = raw (t, (x, θ))
  rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

end Euler.PacketCylinderField.Field

namespace Euler.MeanPacketProvider.Budget

open Set Euler.PacketProfileRecursion Euler.PacketShiftArithmetic Euler.PacketCylinderField
  Euler.PacketTimeProfile

variable {P : ℝ} [Fact (0 < P)] {D : Data} {R : ℝ} (L : Budget D 6 R)

/-- The three mean source costs are at most the radius `R`. They are fixed before any grade or
profile is chosen. -/
structure GradeGuards : Prop where
  /-- The mean velocity grade cost is at most the common radius R. -/
  velocity : L.velocityCost ≤ R
  /-- The mean time-derivative grade cost is at most the common radius R. -/
  derivative : L.derivativeCost ≤ R
  /-- The mean pressure-gradient grade cost is at most the common radius R. -/
  pressure_gradient : L.pressureGradientCost ≤ R

variable (W : GradeGuards L) (S : Scales (Icc (0 : ℝ) D.T))
  {raw : VectorField} (G : Forcing D raw) (F : Field P D.T raw)
  (p : ℕ) (hp : 2 ≤ p)
  (hforce : (F.normalized D.T_pos.le (S.mean p) (S.mean_pos p)).WordBound
    6 R 1 (meanForceShift p))

include W hp hforce

/-- The three mean outputs of grade `p` satisfy the unit budget at the
profile `H₀^(2p-2)`, with the same radius as the forcing. -/
theorem grade_bounds :
    ((G.vectorCylinderField P).normalized D.T_pos.le (S.mean p) (S.mean_pos p)).WordBound
      6 R 1 (meanShift p) ∧
    ((G.vectorDerivativeCylinderField P).normalized D.T_pos.le (S.mean p) (S.mean_pos p)).WordBound
      6 R 1 (meanShift p) ∧
    ((G.pressureGradientCylinderField P).normalized D.T_pos.le (S.mean p) (S.mean_pos p)).WordBound
      6 R 1 (meanShift p) := by
  have hc : 0 < S.H0^(2*p-2) := pow_pos S.H0_pos _
  have hf : F.WordBound 6 R (1*S.H0^(2*p-2)) (meanForceShift p) := by
    have hh := hforce.of_normalized_const D.T_pos.le (S.H0^(2*p-2)) hc
    simpa only [mul_one, one_mul] using hh
  obtain ⟨hv, ht, hπ⟩ := L.grade_profile_bounds P G F p (meanForceShift p) 1 S.H0
    zero_le_one S.H0_pos.le hf
  simp only [one_mul] at hv ht hπ
  have hroom : meanForceShift p+3+1 ≤ meanShift p := by
    dsimp only [meanForceShift, meanShift]
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact (hv.normalize_const D.T_pos.le (S.H0^(2*p-2)) hc).absorb_amplitude_to
      L.radius_bounds.1 L.costs_nonneg.1 W.velocity hroom
  · exact (ht.normalize_const D.T_pos.le (S.H0^(2*p-2)) hc).absorb_amplitude_to
      L.radius_bounds.1 L.costs_nonneg.2.1 W.derivative hroom
  · exact (hπ.normalize_const D.T_pos.le (S.H0^(2*p-2)) hc).absorb_amplitude_to
      L.radius_bounds.1 L.costs_nonneg.2.2.2 W.pressure_gradient hroom

end Euler.MeanPacketProvider.Budget
