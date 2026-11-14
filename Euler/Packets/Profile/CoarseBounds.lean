/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Grades.Forcing.MeanGradeBounds
public import Euler.Packets.Grades.CoarseMajorant

/-!
# Coarse bounds without time profiles

The grade `p` time profiles are at most `H0^(2p)`. Removing a bounded time profile from a
normalized word bound multiplies the amplitude by its bound. The final coarse step trades the
shift `d ≤ 110 (p + 1)` for the radius `4R` and the factor `gradeBase R N ^ (p+1)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set Euler.PacketProfileRecursion Euler.Gevrey Euler.PacketCoarseMajorant

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} {G : Field P T raw}
  {q d : ℕ} {R A : ℝ}

/-- A word bound for `G / g` with `g ≤ C` gives one for `G` with amplitude `C A`. -/
theorem WordBound.remove_profile (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    (hG : (G.normalized hT g hg).WordBound q R A d)
    (C : ℝ) (hbound : ∀ t, g t ≤ C) : G.WordBound q R (C*A) d := by
  have h := hG.changeProfile hT (ContinuousMap.const (Icc (0 : ℝ) T) 1) (fun _ ↦ zero_lt_one)
    C (by simpa only [ContinuousMap.const_apply, mul_one] using hbound)
  have hh := h.of_normalized_const hT 1 zero_lt_one
  simpa only [one_mul] using hh

/-- Coarse bound absorbing the shift into the radius `4R` and the factor `gradeBase R N ^ (p+1)`. -/
theorem WordBound.coarse_grade (hG : G.WordBound q R A d) (hR : 1 ≤ R)
    (N p : ℕ) (hN : 1 ≤ N) (hp : p ≤ 2 * N + 2) (hd : d ≤ 110 * (p + 1)) :
    G.WordBound q (4*R) (A*(gradeBase R N)^(p+1)) 0 := by
  -- The amplitude is nonnegative: it bounds a nonnegative block against a positive majorant.
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left
    ((Euler.ParameterWordGevrey.block_nonneg _ _ _ _ _).trans (hG 0))
    (by unfold majorant; exact mul_pos (pow_pos (by linarith) _) (by positivity))
  intro n
  exact (hG n).trans
      ((mul_le_mul_of_nonneg_left (majorant_grade_bound R hR N p d n hN hp hd) hA).trans_eq
    (by ring))

end Euler.PacketCylinderField.Field

namespace Euler.PacketTimeProfile.Scales

variable {K : Type*} [TopologicalSpace K] (S : Scales K)

/-- The mean time profile is at most `H0^(2p)`. -/
theorem mean_le_coarse (p : ℕ) (t : K) : S.mean p t ≤ S.H0^(2*p) :=
  pow_le_pow_right₀ S.H0_one_le (by omega : 2*p-2 ≤ 2*p)

/-- The high time profile is at most `H0^(2p)` for `p ≥ 1`. -/
theorem high_le_coarse (p : ℕ) (hp : 1 ≤ p) (t : K) : S.high p t ≤ S.H0^(2*p) := by
  change S.growth t*S.H0^(2*p-2) ≤ _
  calc
    _ ≤ S.H0*S.H0^(2*p-2) :=
      mul_le_mul_of_nonneg_right (S.growth_le t) (pow_nonneg S.H0_pos.le _)
    _ = S.H0^(2*p-2+1) := by rw [pow_succ, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ S.H0_one_le (by omega)

end Euler.PacketTimeProfile.Scales

namespace Euler.PacketCylinderField.Field

open Set Euler.PacketProfileRecursion Euler.PacketTimeProfile

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} {G : Field P T raw}
  {q d p : ℕ} {R A : ℝ}

/-- Removal of the high time profile. -/
theorem WordBound.remove_high_profile (hT : 0 ≤ T) (S : Scales (Icc (0 : ℝ) T))
    (hG : (G.normalized hT (S.high p) (S.high_pos p)).WordBound q R A d)
    (hp : 1 ≤ p) : G.WordBound q R (S.H0^(2*p)*A) d :=
  hG.remove_profile hT (S.high p) (S.high_pos p)
    (S.H0^(2*p)) (S.high_le_coarse p hp)

/-- Removal of the mean time profile. -/
theorem WordBound.remove_mean_profile (hT : 0 ≤ T) (S : Scales (Icc (0 : ℝ) T))
    (hG : (G.normalized hT (S.mean p) (S.mean_pos p)).WordBound q R A d) :
    G.WordBound q R (S.H0^(2*p)*A) d :=
  hG.remove_profile hT (S.mean p) (S.mean_pos p)
    (S.H0^(2*p)) (S.mean_le_coarse p)

end Euler.PacketCylinderField.Field
