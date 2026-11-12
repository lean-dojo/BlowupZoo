/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.ProfileChange

/-!
# Time profiles of the packet grades

The coefficient induction of §3.5 of the Euler paper weights grade `p` by
the profiles of (3.39): the mean profile `H0^{2p-2}` and the high profile
`γ(t) H0^{2p-2}`, where `γ` is the growth factor and `H0 ≥ max(1, sup γ)`.
When `i + j = p`, the product of two mean profiles leaves a spare factor
`H0²`, and the slow estimates spend it to absorb the growth factors
`γ ≤ H0` (`weighted_mean_mul_le`). The `Scales` record packages a
continuous growth factor with one grade-independent bound `H0`, which
compactness of the time interval supplies.

## Main definitions

* `meanScale`, `highScale`: the mean and high profiles of grade `p`.
* `Scales`: a positive continuous growth factor with a bound `H0 ≥ 1`.
* `Scales.ofGrowth`: the scales of a growth factor on a compact interval.
* `Scales.mean`, `Scales.high`: the profiles as continuous functions of time.

## Main results

* `weighted_mean_mul_le`: growth factors dropped from a product of profiles are absorbed by the
  unused powers of `H0`.
* `fast_mean_high`: for `i + j = p + 1`, a mean profile times a high profile is the high profile of
  grade `p`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

section

namespace Euler.PacketTimeProfile

/-- The mean profile `H^{2p-2}` of grade `p`. -/
@[expose] def meanScale (H : ℝ) (p : ℕ) : ℝ := H^(2*p-2)
/-- The high profile `γ H^{2p-2}` of grade `p`. -/
@[expose] def highScale (γ H : ℝ) (p : ℕ) : ℝ := γ*meanScale H p

/-- The mean profile is positive. -/
theorem meanScale_pos (H : ℝ) (hH : 0 < H) (p : ℕ) : 0 < meanScale H p := pow_pos hH _
/-- The high profile is positive. -/
private theorem highScale_pos (γ H : ℝ) (hγ : 0 < γ) (hH : 0 < H) (p : ℕ) :
    0 < highScale γ H p := mul_pos hγ (meanScale_pos H hH p)

/-- For `H ≥ 1` the mean profile increases with the grade. -/
private theorem meanScale_mono (H : ℝ) (hH : 1 ≤ H) {i j : ℕ} (hij : i ≤ j) :
    meanScale H i ≤ meanScale H j :=
  pow_le_pow_right₀ hH (by omega : 2*i-2 ≤ 2*j-2)

/-- For `H ≥ 1` the high profile increases with the grade. -/
private theorem highScale_mono (γ H : ℝ) (hγ : 0 ≤ γ) (hH : 1 ≤ H) {i j : ℕ} (hij : i ≤ j) :
    highScale γ H i ≤ highScale γ H j :=
  mul_le_mul_of_nonneg_left (meanScale_mono H hH hij) hγ

/-- For `γ ≤ H`, `(γᵃ H^{2i-2}) (γᵇ H^{2j-2}) ≤ γᶜ H^{2p-2}` when the degrees fit: the dropped
`a + b - c` growth factors are absorbed by unused powers of `H`. -/
theorem weighted_mean_mul_le (γ H : ℝ) (hγ : 0 ≤ γ) (hγH : γ ≤ H) (hH : 1 ≤ H)
    (a b c i j p : ℕ) (hc : c ≤ a + b)
    (hdegree : a + b - c + (2 * i - 2) + (2 * j - 2) ≤ 2 * p - 2) :
    (γ^a*meanScale H i)*(γ^b*meanScale H j) ≤ γ^c*meanScale H p := by
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have he : c+(a+b-c) = a+b := by omega
  calc
    _ = γ^(a+b)*H^((2*i-2)+(2*j-2)) := by
      simp only [meanScale, pow_add]
      ring
    _ = γ^c*(γ^(a+b-c)*H^((2*i-2)+(2*j-2))) := by
      rw [← mul_assoc, ← pow_add, he]
    _ ≤ γ^c*(H^(a+b-c)*H^((2*i-2)+(2*j-2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ hγH _)
          (pow_nonneg hH0 _)) (pow_nonneg hγ _)
    _ = γ^c*H^(a+b-c+(2*i-2)+(2*j-2)) := by
      rw [← pow_add, Nat.add_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH hdegree) (pow_nonneg hγ _)

/-- For `i + j = p + 1` the mean profile of grade `i` times the high profile
of grade `j` is the high profile of grade `p`. -/
theorem fast_mean_high (γ H : ℝ) (i j p : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i + j = p + 1) :
    meanScale H i*highScale γ H j = highScale γ H p := by
  unfold highScale meanScale
  rw [mul_left_comm, ← pow_add]
  congr 1
  congr 1
  omega

end Euler.PacketTimeProfile


end

section

/-! The continuous time weights for the high and mean packet grades. -/

noncomputable section

namespace Euler.PacketTimeProfile

open Set

variable (K : Type*) [TopologicalSpace K]

/-- A continuous positive growth factor `γ` on the time interval, with a
grade-independent bound `H0 ≥ 1`. -/
structure Scales where
  /-- The growth factor `γ` as a continuous function of time. -/
  growth : C(K, ℝ)
  /-- The continuous growth profile is strictly positive at every time in K. -/
  growth_pos : ∀ t, 0 < growth t
  /-- The grade-independent bound `H0` of the growth factor. -/
  H0 : ℝ
  /-- The grade-independent growth bound H₀ is at least one. -/
  H0_one_le : 1 ≤ H0
  /-- The growth profile is at most H₀ at every time in K. -/
  growth_le : ∀ t, growth t ≤ H0

namespace Scales

variable {K}

/-- Compactness supplies the single grade-independent upper scale. -/
@[expose] def ofGrowth [CompactSpace K] (g : C(K, ℝ)) (hg : ∀ t, 0 < g t) : Scales K where
  growth := g
  growth_pos := hg
  H0 := max 1 ‖g‖
  H0_one_le := le_max_left _ _
  growth_le t := (le_trans (le_abs_self (g t))
    (by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm t)).trans (le_max_right _ _)

variable (S : Scales K)

/-- The mean profile of grade `p` as a constant continuous function of time. -/
@[expose] def mean (p : ℕ) : C(K, ℝ) := ContinuousMap.const K (meanScale S.H0 p)
/-- The high profile of grade `p` as a continuous function of time. -/
@[expose] def high (p : ℕ) : C(K, ℝ) := S.growth*S.mean p

/-- The mean profile at time `t`. -/
@[simp] theorem mean_apply (p : ℕ) (t : K) : S.mean p t = meanScale S.H0 p := by rfl
/-- The high profile at time `t`. -/
@[simp] theorem high_apply (p : ℕ) (t : K) : S.high p t = highScale (S.growth t) S.H0 p := by rfl

/-- The profile bound `H0` is positive. -/
theorem H0_pos : 0 < S.H0 := zero_lt_one.trans_le S.H0_one_le
/-- The mean profile is positive at every time. -/
theorem mean_pos (p : ℕ) (t : K) : 0 < S.mean p t := meanScale_pos S.H0 S.H0_pos p
/-- The high profile is positive at every time. -/
theorem high_pos (p : ℕ) (t : K) : 0 < S.high p t :=
  highScale_pos (S.growth t) S.H0 (S.growth_pos t) S.H0_pos p

/-- The high profile increases with the grade. -/
theorem high_mono {i j : ℕ} (hij : i ≤ j) (t : K) : S.high i t ≤ S.high j t :=
  highScale_mono (S.growth t) S.H0 (S.growth_pos t).le S.H0_one_le hij

/-- The high profile of grade one is the growth factor. -/
theorem high_one (t : K) : S.high 1 t = S.growth t := by
  simp only [high_apply, highScale, meanScale, show 2*1-2=0 by omega, pow_zero, mul_one]

end Scales
end Euler.PacketTimeProfile

end

end
