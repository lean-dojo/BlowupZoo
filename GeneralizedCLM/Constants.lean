/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import GeneralizedCLM.Blowup
public import Constants.Propagate
public import PDE.Representations.Similarity.Pointwise
import CAS.ExactTactic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The numbers of the explicit blowup at `a = 1 / 2` in the web of constants

## Motivation

The explicit solution of level 3.5 carries a few numbers that do not depend on the member of the
family: its maximum vorticity, its velocity gradient at the centre and its kinetic energy are
`√3`, `8 / 3` and `4 π K / 3` divided by the time `T - t` left before the blowup time
`T = 8 b₀³ / (3 K)`; the vorticity is self-similar with the length scale `(T - t) ^ (1 / 3)`; and
the blowup time is at most `√3 / M` for a datum whose vorticity has maximum `M`. This module
registers them in the web of constants of `Constants.Web`, so that they stand next to the
numbers of the other levels, with their proofs, the values that the sources print, and the
theorem that gives the bound for the blowup time from the bound for the vorticity.

## The idea

Each number is a registered constant whose meaning is a statement about every member of the
family of Theorem 2 of Lushnikov, Silantyev and Siegel: `K > 0` and all real `b₀` and `x₀`, the
fields `(fields K b₀).translate x₀` of `Blowup.lean`, at every time `t < T`. Every statement is a
bound in units of `1 / (T - t)` or of `K / (T - t)`, so the amplitude `(T - t)⁻¹` (the exponent
`c_ω = -1` of Chen) is part of the unit. The lemma `timeLeft_eq` says that the time left is
`8 b³ / (3 K)`, where `b` is the height of the pole; with it the exact sizes of
`isGreatest_abs_vorticity`, `hasDerivAt_velocity` and `integral_sq_velocity` become the proved
values. Where Lean proves the exact value, the constant is registered in both directions, an
upper and a lower bound, as the web has no exact constants.

For the length scale, `IsSelfSimilar β` says that every member is exactly self-similar with
spatial exponent `β` and amplitude `(T - t)⁻¹`, in the form `backwardSelfSimilarAnsatz` of LeanPDE.
`vorticity_eq_profile` gives `β = 1 / 3`, and `isSelfSimilar_iff` shows that no other exponent
works: for `β ≠ 1 / 3` the member `K = 8 / 3`, `b₀ = 1`, `x₀ = 0` would need a profile with the
same value at `1` and at `2`.

## Main results

The constants, with the theorems of their proved values:

* `gclm.vorticity` (upper) and `gclm.vorticityLow` (lower), proved `√3` by `vorticity_le` and
  `vorticity_ge`: `(T - t) |ω (x, t)| ≤ √3` at every point, and `≥ √3` at some point.
* `gclm.strain` (lower), proved `8 / 3` by `strain_ge` from the equality
  `(T - t) u_x (x₀, t) = 8 / 3` of `strain_eq`.
* `gclm.energy` (upper) and `gclm.energyLow` (lower), proved `4 π / 3` by `energy_le` and
  `energy_ge` from `energy_eq`: `u (·, t)²` is integrable and `(T - t) ∫ u² = (4 π / 3) K`, so
  the kinetic energy is finite before `T`, equal to `(4 π / 3) K / (T - t)`.
* `gclm.length` (upper) and `gclm.lengthLow` (lower), proved `1 / 3` by `length_le` and
  `length_ge`, from `isSelfSimilar_iff`.
* `gclm.lifespan` (upper): `T |ω (x, 0)| ≤ v` for every member with `b₀ > 0`, so the blowup
  time is at most `v / M` for a datum whose vorticity has maximum `M`. The derivation
  `lifespan_le` gives it from `gclm.vorticity` at time `0`, for every value of the input.

`propagate_constants` at the end of the module proves `gclm.lifespan` at `173205081 / 10⁸`, the
value `√3` rounded up to nine digits, as `GeneralizedCLM.certified.gclm.lifespan`.

## Relations

The proved values come from the lemmas of `GeneralizedCLM.Blowup` that `GeneralizedCLM.blowup`
uses for its clauses 4 and 5, and they hold for every real `b₀`, the full family of
`isClassicalSolutionOn_translate`, where `blowup` takes `b₀ > 0`. The self-similar form is
LeanPDE's `PDE.Representations.Similarity.backwardSelfSimilarAnsatz`. The level-0 solution
`w = NonlinearHeat.odeSolution 2 (3 K / (8 b₀³))` of the clauses of `blowup` is `(T - t)⁻¹`
(`NonlinearHeat.odeSolution_two`), which is why the units are powers of `T - t`. No module of the
library imports this one; the record of the web (`#constants_json`) reads it.

## What stays open

The web has no exact constants, so the exact values are pairs of an upper and a lower bound, and
the propagated value of `gclm.lifespan` is the rational `173205081 / 10⁸`, slightly weaker than
the bound `√3` that `lifespan_le` gives from `vorticity_le`. The velocity gradient is registered
at the centre only, where `blowup` states it; that it is the maximum of `u_x (·, t)` is not
proved. The transport strength `a = 1 / 2`, the order `2` of the pole and Theorem 3 of
Lushnikov, Silantyev and Siegel, by which `a = 0` and `a = 1 / 2` are the only strengths with a
solution of this form, are not registered: no theorem of the library states them as bounds.

## References

* P. M. Lushnikov, D. A. Silantyev and M. Siegel, "Collapse vs. blow up and global existence in
  the generalized Constantin-Lax-Majda equation", *J. Nonlinear Sci.* 31 (2021), 82; numbering
  of arXiv:2010.01201v2, Section 4, (37), (39), Theorem 2 and Remark 3, pp. 10-11, and (79),
  p. 32. <https://arxiv.org/abs/2010.01201v2>
* J. Chen, "Singularity formation and global well-posedness for the generalized
  Constantin-Lax-Majda equation with dissipation", *Nonlinearity* 33 (2020), no. 5, 2502;
  numbering of arXiv:1908.09385v1, (2.2), p. 4. <https://arxiv.org/abs/1908.09385v1>
-/

@[expose] public noncomputable section

open MeasureTheory
open PDE.Representations.Similarity

namespace GeneralizedCLM

variable {K b₀ t : ℝ}

/-- Before `T = 8 b₀³ / (3 K)` the time left `T - t` is `8 b³ / (3 K)`, where `b` is the height:
the cube of the height decreases at the rate `3 K / 8` and vanishes at `T`. -/
theorem timeLeft_eq (hK : 0 < K) (ht : t < 8 * b₀ ^ 3 / (3 * K)) :
    8 * b₀ ^ 3 / (3 * K) - t = 8 * height K b₀ t ^ 3 / (3 * K) := by
  rw [height_pow_three (cube_pos hK ht)]
  cas using [hK.ne']

/-! ## The sizes of the solution in units of `1 / (T - t)` -/

register_constant gclm.vorticity "an upper bound for the vorticity in units of 1/(T - t): \
  (T - t) |ω(x, t)| ≤ v at every point and every time t < T = 8 b₀³/(3K), for every member \
  K > 0, b₀, x₀ of the family" upper
  mono (fun _ _ hv hvw K b₀ x₀ t x hK ht ↦ (hv K b₀ x₀ t x hK ht).trans hvw)
  := fun v ↦ ∀ K b₀ x₀ t x : ℝ, 0 < K → t < 8 * b₀ ^ 3 / (3 * K) →
    (8 * b₀ ^ 3 / (3 * K) - t) * |((fields K b₀).translate x₀).vorticity x t| ≤ v
register_constant gclm.vorticityLow "a lower bound for the maximum of the vorticity in units of \
  1/(T - t): at every time t < T some point has (T - t) |ω(x, t)| ≥ v, for every member \
  K > 0, b₀, x₀ of the family" lower
  mono (fun _ _ hv hwv K b₀ x₀ t hK ht ↦
    (hv K b₀ x₀ t hK ht).imp fun _ h ↦ hwv.trans h)
  := fun v ↦ ∀ K b₀ x₀ t : ℝ, 0 < K → t < 8 * b₀ ^ 3 / (3 * K) →
    ∃ x : ℝ, v ≤ (8 * b₀ ^ 3 / (3 * K) - t) * |((fields K b₀).translate x₀).vorticity x t|
register_constant gclm.strain "a lower bound for the velocity gradient at the centre in units \
  of 1/(T - t): (T - t) u_x(x₀, t) ≥ v at every time t < T, for every member K > 0, b₀, x₀ of \
  the family" lower
  mono (fun _ _ hv hwv K b₀ x₀ t hK ht ↦ hwv.trans (hv K b₀ x₀ t hK ht))
  := fun v ↦ ∀ K b₀ x₀ t : ℝ, 0 < K → t < 8 * b₀ ^ 3 / (3 * K) →
    v ≤ (8 * b₀ ^ 3 / (3 * K) - t) * deriv (fun x ↦ ((fields K b₀).translate x₀).velocity x t) x₀
register_constant gclm.energy "an upper bound for the kinetic energy in units of K/(T - t): \
  u(·, t)² is integrable and (T - t) ∫ u² ≤ v K at every time t < T, for every member K > 0, \
  b₀, x₀ of the family" upper
  mono (fun _ _ hv hvw K b₀ x₀ t hK ht ↦ ⟨(hv K b₀ x₀ t hK ht).1,
    (hv K b₀ x₀ t hK ht).2.trans (mul_le_mul_of_nonneg_right hvw hK.le)⟩)
  := fun v ↦ ∀ K b₀ x₀ t : ℝ, 0 < K → t < 8 * b₀ ^ 3 / (3 * K) →
    Integrable (fun x ↦ ((fields K b₀).translate x₀).velocity x t ^ 2) ∧
      (8 * b₀ ^ 3 / (3 * K) - t) * ∫ x, ((fields K b₀).translate x₀).velocity x t ^ 2 ≤ v * K
register_constant gclm.energyLow "a lower bound for the kinetic energy in units of K/(T - t): \
  (T - t) ∫ u² ≥ v K at every time t < T, for every member K > 0, b₀, x₀ of the family" lower
  mono (fun _ _ hv hwv K b₀ x₀ t hK ht ↦
    (mul_le_mul_of_nonneg_right hwv hK.le).trans (hv K b₀ x₀ t hK ht))
  := fun v ↦ ∀ K b₀ x₀ t : ℝ, 0 < K → t < 8 * b₀ ^ 3 / (3 * K) →
    v * K ≤ (8 * b₀ ^ 3 / (3 * K) - t) * ∫ x, ((fields K b₀).translate x₀).velocity x t ^ 2

constant_source gclm.vorticity "Lushnikov, Silantyev and Siegel, (38), p. 11, and Chen, (2.2), \
  p. 4: the amplitude (t_c - t)⁻¹, c_ω = -1; no constant printed"
constant_source gclm.vorticityLow "Lushnikov, Silantyev and Siegel, Section 4, p. 11: the \
  maximum amplitude grows until the singularity at t_c; no constant printed"
constant_source gclm.strain "Chen, (2.2), p. 4: U_x = (b² - x²)/(b² + x²)² with b = √(3/8), \
  the member K = √(3/8); the value at x = 0 is not printed"
constant_source gclm.energy "Lushnikov, Silantyev and Siegel, Remark 3, p. 11: the kinetic \
  energy is finite for t < t_c; no constant printed"
constant_source gclm.energyLow "Lushnikov, Silantyev and Siegel, (79), p. 32: the energy of a \
  self-similar solution scales like (t_c - t)^(3α - 2), and α = 1/3 at a = 1/2 by (39); no \
  constant printed"

/-- **The vorticity in units of `1 / (T - t)`, from above.** For every `K > 0` and all real `b₀`,
`x₀`, `t < T = 8 b₀³ / (3 K)` and `x`, `(T - t) |ω (x, t)| ≤ √3`: the maximum of
`isGreatest_abs_vorticity`, with the time left of `timeLeft_eq`. -/
@[bounds gclm.vorticity] theorem vorticity_le : gclm.vorticity.holds √3 := by
  intro K b₀ x₀ t x hK ht
  have hb := height_pos (cube_pos hK ht)
  have hle : |((fields K b₀).translate x₀).vorticity x t| ≤
      √3 * (3 * K / (8 * height K b₀ t ^ 3)) :=
    (isGreatest_abs_vorticity hK hb).2 ⟨x - x₀, rfl⟩
  rw [timeLeft_eq hK ht]
  generalize height K b₀ t = b at hb hle ⊢
  calc 8 * b ^ 3 / (3 * K) * |((fields K b₀).translate x₀).vorticity x t|
      ≤ 8 * b ^ 3 / (3 * K) * (√3 * (3 * K / (8 * b ^ 3))) := by gcongr
    _ = √3 := by cas using [hK.ne', hb.ne']

/-- **The vorticity in units of `1 / (T - t)`, from below.** For every `K > 0` and all real `b₀`,
`x₀` and `t < T = 8 b₀³ / (3 K)` some point `x` has `(T - t) |ω (x, t)| ≥ √3`: the point of the
maximum of `isGreatest_abs_vorticity`. With `vorticity_le`, the maximum of `(T - t) |ω (·, t)|`
is `√3`. -/
@[bounds gclm.vorticityLow] theorem vorticity_ge : gclm.vorticityLow.holds √3 := by
  intro K b₀ x₀ t hK ht
  have hb := height_pos (cube_pos hK ht)
  obtain ⟨y, hy⟩ := (isGreatest_abs_vorticity hK hb).1
  refine ⟨y + x₀, le_of_eq ?_⟩
  have hω : |((fields K b₀).translate x₀).vorticity (y + x₀) t| =
      √3 * (3 * K / (8 * height K b₀ t ^ 3)) := by
    change |vorticity K b₀ (y + x₀ - x₀) t| = _
    rw [add_sub_cancel_right]
    exact hy
  rw [hω, timeLeft_eq hK ht]
  generalize height K b₀ t = b at hb ⊢
  cas using [hK.ne', hb.ne']

/-- The velocity gradient of the translated fields at the centre `x₀`, at a time
`t < T = 8 b₀³ / (3 K)`, for `K > 0`: `(T - t) u_x (x₀, t) = 8 / 3`, the gradient `K / b³` of
`hasDerivAt_velocity` with the time left of `timeLeft_eq`. -/
theorem strain_eq (hK : 0 < K) (x₀ : ℝ) (ht : t < 8 * b₀ ^ 3 / (3 * K)) :
    (8 * b₀ ^ 3 / (3 * K) - t) * deriv (fun x ↦ ((fields K b₀).translate x₀).velocity x t) x₀ =
      8 / 3 := by
  have hb := height_pos (cube_pos hK ht)
  rw [show deriv (fun x ↦ ((fields K b₀).translate x₀).velocity x t) x₀ =
      deriv (fun x ↦ velocity K b₀ x t) (x₀ - x₀) from
      deriv_comp_sub_const (fun x ↦ velocity K b₀ x t) x₀ x₀, sub_self,
    (hasDerivAt_velocity hb).deriv, timeLeft_eq hK ht]
  generalize height K b₀ t = b at hb ⊢
  cas using [hK.ne', hb.ne']

/-- **The velocity gradient at the centre in units of `1 / (T - t)`.** For every `K > 0` and all
real `b₀`, `x₀` and `t < T = 8 b₀³ / (3 K)`, `(T - t) u_x (x₀, t) ≥ 8 / 3`, with equality
(`strain_eq`). -/
@[bounds gclm.strain] theorem strain_ge : gclm.strain.holds (8 / 3) :=
  fun _ _ x₀ _ hK ht ↦ (strain_eq hK x₀ ht).ge

/-- The kinetic energy of the translated fields at a time `t < T = 8 b₀³ / (3 K)`, for `K > 0`:
`u (·, t)²` is integrable and `(T - t) ∫ u² = (4 π / 3) K`, from `integral_sq_velocity` and the
time left of `timeLeft_eq`. -/
theorem energy_eq (hK : 0 < K) (x₀ : ℝ) (ht : t < 8 * b₀ ^ 3 / (3 * K)) :
    Integrable (fun x ↦ ((fields K b₀).translate x₀).velocity x t ^ 2) ∧
      (8 * b₀ ^ 3 / (3 * K) - t) * ∫ x, ((fields K b₀).translate x₀).velocity x t ^ 2 =
        4 * Real.pi / 3 * K := by
  have hb := height_pos (cube_pos hK ht)
  refine ⟨(integral_sq_velocity hb).1.comp_sub_right x₀, ?_⟩
  rw [show ∫ x, ((fields K b₀).translate x₀).velocity x t ^ 2 = ∫ x, velocity K b₀ x t ^ 2
      from integral_sub_right_eq_self (fun x ↦ velocity K b₀ x t ^ 2) x₀,
    (integral_sq_velocity hb).2, timeLeft_eq hK ht]
  generalize height K b₀ t = b at hb ⊢
  cas using [hK.ne', hb.ne']

/-- **The kinetic energy in units of `K / (T - t)`, from above.** For every `K > 0` and all real
`b₀`, `x₀` and `t < T = 8 b₀³ / (3 K)`, `u (·, t)²` is integrable and
`(T - t) ∫ u² ≤ (4 π / 3) K` (`energy_eq`). -/
@[bounds gclm.energy] theorem energy_le : gclm.energy.holds (4 * Real.pi / 3) :=
  fun _ _ x₀ _ hK ht ↦ ⟨(energy_eq hK x₀ ht).1, (energy_eq hK x₀ ht).2.le⟩

/-- **The kinetic energy in units of `K / (T - t)`, from below.** For every `K > 0` and all real
`b₀`, `x₀` and `t < T = 8 b₀³ / (3 K)`, `(T - t) ∫ u² ≥ (4 π / 3) K` (`energy_eq`): the kinetic
energy is at least `(4 π / 3) K / (T - t)`. -/
@[bounds gclm.energyLow] theorem energy_ge : gclm.energyLow.holds (4 * Real.pi / 3) :=
  fun _ _ x₀ _ hK ht ↦ (energy_eq hK x₀ ht).2.ge

/-! ## The length scale -/

/-- Every member of the family is exactly self-similar with spatial exponent `β` and amplitude
`(T - t)⁻¹`: for every `K > 0` and all real `b₀`, `x₀` there is a profile `Ω` with
`ω (x, t) = (T - t)⁻¹ Ω ((T - t) ^ (-β) (x - x₀))` at every time `t < T = 8 b₀³ / (3 K)` and every
point `x`, in LeanPDE's form `backwardSelfSimilarAnsatz Ω 1 β T x₀`. -/
def IsSelfSimilar (β : ℝ) : Prop :=
  ∀ K b₀ x₀ : ℝ, 0 < K → ∃ Ω : ℝ → ℝ, ∀ t x : ℝ, t < 8 * b₀ ^ 3 / (3 * K) →
    ((fields K b₀).translate x₀).vorticity x t =
      backwardSelfSimilarAnsatz Ω 1 β (8 * b₀ ^ 3 / (3 * K)) x₀ x t

/-- **The exponent of the self-similar form is `1 / 3` and no other.** The family is exactly
self-similar with amplitude `(T - t)⁻¹` and spatial exponent `β` if and only if `β = 1 / 3`. The
profile is `profile K` (`vorticity_eq_profile`). For `β ≠ 1 / 3`, the member `K = 8 / 3`, `b₀ = 1`,
`x₀ = 0`, which blows up at `T = 1`, would have `profile (8 / 3) (s ^ (β - 1 / 3)) = Ω 1` for
every `s > 0`, so `profile (8 / 3)` would take the same value at `1` and at `2`. -/
theorem isSelfSimilar_iff {β : ℝ} : IsSelfSimilar β ↔ β = 1 / 3 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨Ω, hΩ⟩ := h (8 / 3) 1 0 (by norm_num)
    have hT : 8 * (1 : ℝ) ^ 3 / (3 * (8 / 3)) = 1 := by norm_num
    have hP (ξ : ℝ) : profile (8 / 3) ξ = -(16 / 3 * ξ) / (ξ ^ 2 + 1) ^ 2 := by
      rw [profile]
      norm_num
    have key (s : ℝ) (hs : 0 < s) : profile (8 / 3) (s ^ (β - 1 / 3)) = Ω 1 := by
      have ht : 1 - s < 8 * (1 : ℝ) ^ 3 / (3 * (8 / 3)) := by
        rw [hT]
        linarith
      have e := hΩ (1 - s) (s ^ β) ht
      change vorticity (8 / 3) 1 (s ^ β - 0) (1 - s) = _ at e
      rw [sub_zero, vorticity_eq_profile (by norm_num) ht] at e
      simp only [backwardSelfSimilarAnsatz, scaledProfileAnsatz, backwardPowerScale,
        centeredDilation, smul_eq_mul, hT, sub_sub_cancel, sub_zero] at e
      rw [Real.rpow_neg_one, Real.rpow_neg hs.le β,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hs β).ne', ← Real.rpow_sub hs] at e
      exact mul_left_cancel₀ (inv_ne_zero hs.ne') e
    have h1 := key 1 one_pos
    rw [Real.one_rpow] at h1
    by_contra hβ
    have h2 := key ((2 : ℝ) ^ (1 / (β - 1 / 3))) (by positivity)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel (sub_ne_zero.2 hβ),
      Real.rpow_one] at h2
    have h21 := h2.trans h1.symm
    rw [hP, hP] at h21
    norm_num at h21
  · rintro rfl K b₀ x₀ hK
    refine ⟨profile K, fun t x ht ↦ ?_⟩
    have hτ : 0 < 8 * b₀ ^ 3 / (3 * K) - t := sub_pos.2 ht
    change vorticity K b₀ (x - x₀) t = _
    rw [vorticity_eq_profile hK ht]
    simp only [backwardSelfSimilarAnsatz, scaledProfileAnsatz, backwardPowerScale,
      centeredDilation, smul_eq_mul]
    rw [Real.rpow_neg_one, Real.rpow_neg hτ.le (1 / 3), div_eq_inv_mul (x - x₀)]

register_constant gclm.length "an upper bound for an exponent β with which every member is \
  exactly self-similar: ω(x, t) = (T - t)⁻¹ Ω((x - x₀)/(T - t)^β) for a profile Ω, at every \
  time t < T" upper
  mono (fun _ _ ⟨β, hβ, h⟩ hvw ↦ ⟨β, hβ.trans hvw, h⟩)
  := fun v ↦ ∃ β ≤ v, IsSelfSimilar β
register_constant gclm.lengthLow "a lower bound for every exponent β with which every member is \
  exactly self-similar: ω(x, t) = (T - t)⁻¹ Ω((x - x₀)/(T - t)^β) for a profile Ω, at every \
  time t < T" lower
  mono (fun _ _ hv hwv β hβ ↦ hwv.trans (hv β hβ))
  := fun v ↦ ∀ β, IsSelfSimilar β → v ≤ β

constant_source gclm.length "Chen, (2.2), p. 4: c_l = 1/3" printed := 1 / 3
constant_source gclm.length "Lushnikov, Silantyev and Siegel, (37), p. 10, and (39), p. 11: \
  v_c = (t_c - t)^(1/3) ṽ_c and ξ = (x - x₀)/(t_c - t)^(1/3)" printed := 1 / 3
constant_source gclm.lengthLow "Chen, (2.2), p. 4: c_l = 1/3" printed := 1 / 3

/-- The exponent `1 / 3` is an exponent of the self-similar form (`isSelfSimilar_iff`), so it is a
value of the upper bound `gclm.length`. -/
@[bounds gclm.length] theorem length_le : gclm.length.holds (1 / 3) :=
  ⟨1 / 3, le_rfl, isSelfSimilar_iff.2 rfl⟩

/-- Every exponent of the self-similar form is `1 / 3` (`isSelfSimilar_iff`), so `1 / 3` is a
value of the lower bound `gclm.lengthLow`. -/
@[bounds gclm.lengthLow] theorem length_ge : gclm.lengthLow.holds (1 / 3) :=
  fun _ h ↦ (isSelfSimilar_iff.1 h).ge

/-! ## The blowup time from the size of the datum -/

register_constant gclm.lifespan "an upper bound for the blowup time in units of the size of the \
  datum: T |ω(x, 0)| ≤ v at every point, so the member K > 0, b₀ > 0, x₀ blows up by \
  v / max |ω(·, 0)|" upper
  mono (fun _ _ hv hvw K b₀ x₀ x hK hb₀ ↦ (hv K b₀ x₀ x hK hb₀).trans hvw)
  := fun v ↦ ∀ K b₀ x₀ x : ℝ, 0 < K → 0 < b₀ →
    8 * b₀ ^ 3 / (3 * K) * |((fields K b₀).translate x₀).vorticity x 0| ≤ v

constant_source gclm.lifespan "Lushnikov, Silantyev and Siegel, Section 4, p. 11: t_c > 0 is the \
  time of the singularity; no value in terms of the datum"

/-- **The blowup time from an upper bound of the vorticity.** If `(T - t) |ω (x, t)| ≤ v` at every
point and every time `t < T` for every member, then `T |ω (x, 0)| ≤ v` at every point for every
member with `b₀ > 0`, whose blowup time `T` is positive: the bound at time `0`. -/
@[derives gclm.lifespan] theorem lifespan_le (v : ℝ) (hv : gclm.vorticity.holds v) :
    gclm.lifespan.holds v := by
  intro K b₀ x₀ x hK hb₀
  have h := hv K b₀ x₀ 0 x hK (by positivity)
  rwa [sub_zero] at h

propagate_constants

end GeneralizedCLM
