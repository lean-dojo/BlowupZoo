/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse
import Euler.Transverse.Packets.Parity
public import Euler.Packets.Profile.Step.Budget

/-!
# Grade bounds for the forced transverse grades

At grade `p ≥ 2` the oscillatory coefficient solves (3.38) with the forcing assembled from lower
grades. One source budget closes every such grade. The time profile is kept, its positive scalar
factor `c` cancels exactly (`WordBound.unscale_profile`, `WordBound.scale_profile`), and one spare
derivative shift pays the fixed operator constants. The guards depend only on the source data and
the radius.

## Main definitions

* `Euler.TransversePacketJoin.Budget.GradeGuards`: the four numerical guards on the radius.

## Main results

* `WordBound.unscale_profile`, `WordBound.scale_profile`: moving a positive factor between the
  profile and the amplitude of a word bound.
* `Euler.TransversePacketJoin.Budget.gradeBudget`: the joined solver has the unit grade budget.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketProfileRecursion

/-- A positive multiple of a positive time profile is positive. -/
theorem smul_profile_pos {K : Type*} [TopologicalSpace K]
    (g : C(K, ℝ)) (hg : ∀ t, 0 < g t) (c : ℝ) (hc : 0 < c) (t : K) :
    0 < (c • g) t := mul_pos hc (hg t)

namespace Field

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} {G : Field P T raw}
  (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
  (c : ℝ) (hc : 0 < c) {q d : ℕ} {R A : ℝ}

/-- A word bound normalized by `c • g` is a bound normalized by `g` with amplitude multiplied by
`c`. -/
theorem WordBound.unscale_profile
    (hG : (G.normalized hT (c • g) (smul_profile_pos g hg c hc)).WordBound q R A d) :
    (G.normalized hT g hg).WordBound q R (c*A) d :=
  hG.changeProfile hT g hg c (fun _ ↦ le_rfl)

/-- A word bound normalized by `g` with amplitude `Ac` is a bound normalized by `c • g`. -/
theorem WordBound.scale_profile
    (hG : (G.normalized hT g hg).WordBound q R (A * c) d) :
    (G.normalized hT (c • g) (smul_profile_pos g hg c hc)).WordBound q R A d := by
  have hh := hG.changeProfile hT (c • g) (smul_profile_pos g hg c hc) c⁻¹ (fun t ↦ by
      change g t ≤ c⁻¹*(c*g t)
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])
  have he : c⁻¹*(A*c) = A := by field_simp
  simpa only [he] using hh

end Field
end Euler.PacketCylinderField

namespace Euler.TransversePacketJoin.Budget

open Set Euler.TransversePacketProvider Euler.PacketCylinderField Euler.PacketProfileRecursion
  Euler.PacketShiftArithmetic Euler.ParameterWordGevrey Euler.SourceNormalResidualBounds
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)}
  (L : Budget D τ hτ hτT (Fin 4) 6) (N : NormalBudget D 6 L.R)

/-- The pressure amplitude is nonnegative. -/
theorem pressureAmplitude_nonneg : 0 ≤ L.pressureAmplitude (P := P) N := by
  have hRi := N.Ri_nonneg
  have hC := N.C_nonneg
  have hL := L.commonCost_nonneg
  have hP := (Fact.out : 0 < P).le
  have hm := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) 6 (4*N.Ri) (3*N.Ri*N.C)
    (by positivity) (by positivity)
  have hM := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) 6 (4*N.Ri) N.C
    (by positivity) hC
  unfold pressureAmplitude pressureCost
  positivity

/-- The corrector amplitude is nonnegative. -/
theorem correctorAmplitude_nonneg : 0 ≤ L.correctorAmplitude (P := P) N := by
  have hL := L.commonCost_nonneg
  have hP := (Fact.out : 0 < P).le
  unfold correctorAmplitude
  positivity

/-- The corrector time amplitude is nonnegative. -/
theorem correctorTimeAmplitude_nonneg : 0 ≤ L.correctorTimeAmplitude (P := P) N := by
  have hL := L.commonCost_nonneg
  have hP := (Fact.out : 0 < P).le
  unfold correctorTimeAmplitude
  positivity

/-- Four numerical guards on the radius `R`: it dominates the common cost, the corrector and
corrector-time amplitudes, and three times the pressure amplitude. They depend only on the source
data and the fixed external radius, so they are chosen before the forcing, its amplitude or
grade. -/
structure GradeGuards : Prop where
  /-- The joined common grade cost fits the joined radius R. -/
  common : L.commonCost ≤ L.R
  /-- The joined corrector amplitude at truncation N fits R. -/
  corrector : L.correctorAmplitude (P := P) N ≤ L.R
  /-- The joined corrector time-derivative amplitude at truncation N fits R. -/
  corrector_time : L.correctorTimeAmplitude (P := P) N ≤ L.R
  /-- Three times the joined pressure amplitude at truncation N fits R. -/
  pressure_gradient : 3*L.pressureAmplitude (P := P) N ≤ L.R

/-- At grade `p ≥ 2` the forcing shift leaves room for three and four more derivatives. -/
private theorem grade_shift_room (p : ℕ) (hp : 2 ≤ p) :
    highForceShift p+3+1 ≤ highShift p ∧ highForceShift p+4+1 ≤ highShift p := by
  simp only [highForceShift, highShift]
  omega

/-- The joined solver has the grade budget: the fields `A`, `A_t`, the curl corrector, its time
derivative and the pressure gradient satisfy the unit grade budget with the time profile of the
forcing. -/
theorem gradeBudget (W : GradeGuards (P := P) L N) :
    (Solver.joined (P := P) τ hτ hτT B).GradeBudget L.fullProfile L.fullProfile_pos L.R := by
  intro raw G F c hc p hp hforce
  have hf : (G.forcingField.normalized D.T_pos.le L.fullProfile L.fullProfile_pos).WordBound
      6 L.R c (highForceShift p) := by
    have hh := hforce.unscale_profile D.T_pos.le L.fullProfile L.fullProfile_pos c hc
    have hh' : (F.normalized D.T_pos.le L.fullProfile L.fullProfile_pos).WordBound
        6 L.R c (highForceShift p) := by simpa only [mul_one] using hh
    exact hh'.transfer _
  have hv : ((vectorField τ hτ hτT B G).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R (L.commonCost*c) (highForceShift p+3) :=
    L.velocity_common_bound G c hc.le (highForceShift p) hf
  have ht : ((vectorDerivativeField τ hτ hτT B G).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R (L.commonCost*c) (highForceShift p+3) :=
    L.derivative_common_bound G c hc.le (highForceShift p) hf
  have hC : ((correctorField τ hτ hτT B G).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R (L.correctorAmplitude (P := P) N*c) (highForceShift p+4) :=
    L.corrector_bound N G c hc.le (highForceShift p) hf
  have hCt : ((correctorDerivativeField τ hτ hτT B G).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R (L.correctorTimeAmplitude (P := P) N*c)
          (highForceShift p+4) :=
    L.corrector_time_bound N G c hc.le (highForceShift p) hf
  have hπ : ((scalarGradientField τ hτ hτT B G).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R ((3*L.pressureAmplitude (P := P) N)*c)
          (highForceShift p+4) :=
    L.pressure_gradient_bound N G c hc.le (highForceShift p) hf
  have hroom := grade_shift_room p hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hv.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos c hc).absorb_amplitude_to
      L.radius_bounds.1 L.commonCost_nonneg W.common hroom.1
  · exact (ht.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos c hc).absorb_amplitude_to
      L.radius_bounds.1 L.commonCost_nonneg W.common hroom.1
  · exact (hC.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos c hc).absorb_amplitude_to
      L.radius_bounds.1 (L.correctorAmplitude_nonneg N) W.corrector hroom.2
  · exact (hCt.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos c hc).absorb_amplitude_to
      L.radius_bounds.1 (L.correctorTimeAmplitude_nonneg N) W.corrector_time hroom.2
  · exact (hπ.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos c hc).absorb_amplitude_to
      L.radius_bounds.1
          (mul_nonneg (by norm_num) (L.pressureAmplitude_nonneg N)) W.pressure_gradient hroom.2

end Euler.TransversePacketJoin.Budget
