/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.Breakdown
import NavierStokes.Robustness.ScalarRigidity
import NavierStokes.Periodic.Periodize.Parabolic
import Questions.NavierStokes

/-!
# Flows with the properties of Theorem 1.1 and another amplitude: the parabolic rescaling

## Motivation

Question `perturbation` (Hou's first question; thought experiment `perturb`): how rigid is the
blowup when the flow is changed? `NavierStokesR3.breakdown_refined` gives, for every viscosity
`ν > 0`, fields `u`, `p`, `f` with the properties of Theorem 1.1 whose force is flat at the
singular point `(t, x) = (1, 0)` and whose velocity at the origin is exactly
`j (1 - t)^(-(1/2 + h)) e_z` for `t` close to `1`. This module asks: do these properties
determine the flow, or at least the amplitude `j`? They do not. The answer also bears on question
`force` (Hou's second question): a flow can differ from `u` at the singular point by an amount
that is not flat, and not even bounded, and still have a force that is smooth and flat there.

## The idea

The Navier–Stokes equations have a scaling symmetry that keeps the viscosity. For `l > 1` the
compressed fields of the proof of Corollary 10.6,

`u_l (t, x) = l u (1 + l² (t - 1), l x)`, `p_l = l² p (…)`, `f_l = l³ f (…)`,

with `u` and `p` extended by zero before time zero, are again fields with the properties of
Theorem 1.1 at the same viscosity, with the same singular point and the same singular time: the
map `(t, x) ↦ (1 + l² (t - 1), l x)` fixes the point `(1, 0)`. Their force is again smooth, of
compact support in positive time and flat at `(1, 0)`, they have all five properties of
`NavierStokesR3.RefinedProperties`, and their velocity at the origin is
`l^(-2h) j (1 - t)^(-(1/2 + h)) e_z`: the same exponent, another amplitude. The amplitude
changes because the exponent `1/2 + h` is not the exponent `1/2` of the scaling:
`l · (l²)^(-(1/2 + h)) = l^(-2h)`. So two flows with the properties of Theorem 1.1, the same
viscosity, singular point and exponent, each with a force that is flat at the singular point,
differ at the origin by `(1 - l^(-2h)) j (1 - t)^(-(1/2 + h))`, which is unbounded as `t ↑ 1`.

A statement of the form "a flow with the same singular point and the same exponent, whose force
is smooth, differs from `u` by a perturbation that is flat at the singular point" is therefore
false unless the class of perturbations excludes this family, for instance by asking that the
difference extends smoothly through the singular point. Whether the statement holds with that
restriction is not known here. For a multiple `c(t) u` with a smooth factor, whose difference
from `u` agrees at the origin with a field that is smooth at the singular point,
`NavierStokesR3.breakdown_scalar_rigid` shows that `c - 1` is flat at the singular time.

## Main results

* **definition** `NavierStokesR3.CompressedProperties`: `CompressedProperties ν u p f K h j l`
  says that the fields compressed by `l` have the properties of Theorem 1.1 at viscosity `ν` with
  the compact set `l⁻¹ K`, their force has no global smooth solution of bounded energy, they have
  `RefinedProperties`, near the singular time the velocities at the origin are
  `j (1 - t)^(-(1/2 + h)) e_z` for `u` and `l^(-2h) j (1 - t)^(-(1/2 + h)) e_z` for the
  compressed velocity, and the norm of their difference at the origin tends to infinity as
  `t ↑ 1`.
* **general lemma** `NavierStokes.FlatAt.comp_add_right`, `NavierStokes.FlatAt.const_smul_comp_add`:
  for functions between real normed spaces, flatness at a point passes to translates and, for smooth
  functions, to `x ↦ a • f (L x + c)` with `L` continuous linear.
* **general lemma** `NavierStokesR3.ParabolicScaling.flatAt_pull`: for every smooth `g` on
  space-time that is flat at `(1, 0)` and all real `a`, `l`, the field `a • g (1 + l² (t - 1), l x)`
  is flat at `(1, 0)`.
* **general lemma** `NavierStokesR3.ParabolicScaling.velocity_origin`: for every velocity field `u`,
  every `l > 0`, every exponent `a`, amplitude `j` and vector `e`: if `u (t, 0) = j (1 - t)^(-a) e`
  for `T < t < 1`, then the compressed velocity at the origin is `l^(1 - 2a) j (1 - t)^(-a) e`
  for `1 - (1 - max T 0) / l² < t < 1`.
  `NavierStokesR3.ParabolicScaling.velocity_origin_half` is the case `a = 1/2 + h`, with the
  factor `l^(-2h)`.
* **general lemma** `NavierStokesR3.tendsto_norm_sub_origin`: for two velocity fields with the
  values `j₁ (1 - t)^(-a) e` and `j₂ (1 - t)^(-a) e` at the origin for `t` close to `1`, with
  `a > 0`, `j₁ ≠ j₂` and `e ≠ 0`, the norm of their difference at the origin tends to infinity as
  `t ↑ 1`.
* **family** `NavierStokesR3.RefinedProperties.compressed`: for all fields with
  `RefinedProperties` and a smooth force, and every `l ≥ 1`, the compressed fields have
  `RefinedProperties`.
* **family** `NavierStokesR3.RefinedProperties.exists_compressed`: for every viscosity `ν > 0`
  and all fields with the properties of Theorem 1.1 at viscosity `ν` and `RefinedProperties`,
  there are `0 < h ≤ 1/1000` and `j > 0` such that `CompressedProperties ν u p f K h j l` holds
  for every `l > 1`.
* **construction** `NavierStokesR3.breakdown_not_rigid`: for every viscosity `ν > 0` there are
  fields with the properties of Theorem 1.1, no global smooth solution of bounded energy and
  `RefinedProperties`, and `0 < h ≤ 1/1000`, `j > 0`, such that
  `CompressedProperties ν u p f K h j l` holds for every `l > 1`.
* **construction** `NavierStokesR3.breakdown_two_flows`: for every viscosity `ν > 0` there are
  two triples of fields with the properties of Theorem 1.1 at viscosity `ν`, both forces flat at
  `(1, 0)`, whose velocities at the origin are `j (1 - t)^(-(1/2 + h)) e_z` and
  `j' (1 - t)^(-(1/2 + h)) e_z` for `t` close to `1`, with one `h > 0` and `j' ≠ j`, both
  positive, and differ by an amount that tends to infinity as `t ↑ 1`.

## Relations

* `NavierStokesR3.breakdown_not_rigid` is a corollary of
  `NavierStokesR3.RefinedProperties.exists_compressed` for the fields of
  `NavierStokesR3.breakdown_refined`, and `NavierStokesR3.breakdown_two_flows` is a corollary
  of `breakdown_not_rigid` with the factor `l = 2`.
* `NavierStokesR3.RefinedProperties.exists_compressed` uses the compressed candidate of the
  library, `NavierStokesR3.ParabolicScaling.compressedCandidate`, the statement
  `NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution` of
  `NavierStokes.Robustness.Breakdown`, `NavierStokesR3.RefinedProperties.compressed` and
  `NavierStokesR3.tendsto_norm_sub_origin`.
* `NavierStokesR3.tendsto_norm_sub_origin` is a case of
  `NavierStokes.ScalarRigidity.tendsto_norm_smul_atTop`.
* `NavierStokes.FlatAt.const_smul_comp_add` generalizes `NavierStokes.FlatAt.const_smul_comp`
  (`NavierStokes.Robustness.Gevrey`), which is its case `c = 0`, and is proved from it.
  `NavierStokesR3.ParabolicScaling.flatAt_pull` is its case for the compression map.
* `NavierStokesR3.breakdown_scalar_rigid` (`NavierStokes.Robustness.ScalarRigidity`) is a
  rigidity statement for the multiples `c(t) u` of the flow.
* `NavierStokes.Experiments.Zoom.exists_zoom_origin` uses
  `NavierStokesR3.ParabolicScaling.velocity_origin_half`.

## What stays open

* The compressed flow solves the equations with the force `f_l`, which is another force (not
  proved here; it follows from the uniqueness Lemma 10.5). Nothing here is about solutions for
  one fixed force. For the force of a flow with the properties of Theorem 1.1, every smooth
  solution of the equations from rest and of bounded energy has the velocity of that flow before
  the singular time (Lemma 10.5 of the paper;
  `NavierStokesR3.WholeSpaceUniqueness.candidate_unique_on_Icc` at viscosity one). So the
  amplitude is fixed by the force; what is not fixed is the amplitude among the flows that have
  the properties of Theorem 1.1 and a flat force.
* The family is the orbit of one flow under the scaling symmetry of the equations that fixes the
  viscosity and the point `(1, 0)`. No two flows that are not rescalings of each other are
  produced, and no rigidity statement modulo this symmetry is refuted.
* The exponent `1/2 + h` is the same for all flows of the family. Nothing is proved about flows
  with another exponent, and `h`, `j` are not computed: they come from existence statements.
* Only `l > 1` is covered, because the theorem of the library for the compressed candidate
  (`NavierStokesR3.ParabolicScaling.compressedCandidate`) asks `l > 1`. The amplitudes
  `l^(-2h) j` reached with `l > 1` are the numbers of the interval `(0, j)`; this is not stated
  as a theorem. For `l < 1` the rescaled velocity at time `0` is `l u (1 - l², l x)`, which
  vanishes only if the flow is still at rest at time `1 - l²`. Factors `l < 1` are not treated
  here.
* The velocities are compared at the origin only. Nothing is proved about the pressure near the
  singular point, about the difference of the two velocities away from the origin, or about the
  difference of the two forces beyond the fact that both are flat at `(1, 0)`.
* `NavierStokesR3.breakdown_not_rigid` and `breakdown_two_flows` are existential, like
  `breakdown_refined`: their proofs take the fields of that theorem.

## Implementation notes

That the compressed force has no global smooth solution of bounded energy follows from
`CandidateProperties.no_global_solution` of `NavierStokes.Robustness.Breakdown`, the statement
for every positive viscosity. The two lemmas on `FlatAt` belong next to
`NavierStokes.FlatAt.const_smul_comp` in `NavierStokes.Robustness.Gevrey`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; the proof of Corollary 10.6, first paragraph: the compressed fields; Lemma 10.5:
  uniqueness; Section 10.4: the rescaling (10.22) to viscosity `ν`, behind
  `breakdown_refined` and `CandidateProperties.no_global_solution`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- If `f` is flat at `x₀ + c`, then its translate `x ↦ f (x + c)` is flat at `x₀`. No
smoothness is asked.

Why it matters: with `FlatAt.const_smul_comp` it gives flatness under affine changes of the
variable, such as the compression that fixes the singular point.
Proof idea: the derivatives of a translate are the translates of the derivatives. -/
theorem FlatAt.comp_add_right {f : E → F} {x₀ : E} (c : E) (hflat : FlatAt f (x₀ + c)) :
    FlatAt (fun x ↦ f (x + c)) x₀ :=
  fun m ↦ (iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) m c x₀).trans (hflat m)

/-- For a continuous linear map `L`, a vector `c` and a smooth function `f` that is flat at
`L x₀ + c`, the function `x ↦ a • f (L x + c)` is flat at `x₀`, for every real `a`. The case
`c = 0` is `FlatAt.const_smul_comp`.

Why it matters: the compressed force is the force composed with an affine map that fixes the
singular point, times a constant (`ParabolicScaling.flatAt_pull`).
Proof idea: `FlatAt.const_smul_comp` for the translate `y ↦ f (y + c)`, which is flat at `L x₀`
by `FlatAt.comp_add_right`. -/
theorem FlatAt.const_smul_comp_add {f : E → F} (L : G →L[ℝ] E) (c : E) {x₀ : G}
    (hflat : FlatAt f (L x₀ + c)) (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    FlatAt (fun x ↦ a • f (L x + c)) x₀ :=
  FlatAt.const_smul_comp (f := fun y ↦ f (y + c)) L (hflat.comp_add_right c)
    (hf.comp (contDiff_id.add contDiff_const)) a

end NavierStokes

namespace NavierStokesR3

open ProblemStatement
open NavierStokes (FlatAt)
open NavierStokes.CylindricalResidual (frame)

/-! ## The compression maps at the singular point -/

namespace ParabolicScaling

/-- `zeroBefore g` vanishes wherever `g` does. -/
theorem zeroBefore_eq_zero {V : Type*} [Zero V] {g : SpaceTime → V} {z : SpaceTime}
    (h : g z = 0) : zeroBefore g z = 0 := by
  rw [zeroBefore, h, ite_self]

/-- The time left on the clock is `l²` times the time left: `1 - clock l t = l² (1 - t)`. -/
theorem one_sub_clock (l t : ℝ) : 1 - clock l t = l ^ 2 * (1 - t) := by
  unfold clock
  ring

/-- For `l > 0` the clock is past `T` after the time `1 - (1 - T) / l²`. -/
theorem lt_clock {l T t : ℝ} (hl : 0 < l) (ht : 1 - (1 - T) / l ^ 2 < t) : T < clock l t := by
  have h : l ^ 2 * (1 - t) < 1 - T := (lt_div_iff₀' (pow_pos hl 2)).1 (by linarith)
  have h' := one_sub_clock l t
  linarith

/-- For `l ≥ 1` the clock is behind the time, up to time one: `clock l t ≤ t` for `t ≤ 1`. -/
theorem clock_le {l t : ℝ} (hl : 1 ≤ l) (ht : t ≤ 1) : clock l t ≤ t := by
  have h : 1 - t ≤ l ^ 2 * (1 - t) :=
    le_mul_of_one_le_left (sub_nonneg.2 ht) (one_le_pow₀ hl)
  have h' := one_sub_clock l t
  linarith

/-- **The compression keeps flatness at the singular point.** For every smooth `g` on space-time
that is flat at `(1, 0)` and all real `a`, `l`, the field `pull a l g`, that is
`(t, x) ↦ a • g (1 + l² (t - 1), l x)`, is flat at `(1, 0)`: the affine map
`(t, x) ↦ (1 + l² (t - 1), l x)` fixes the singular point.

Why it matters: the force of the compressed flow is flat at the singular point when the force
of the given flow is.
Proof idea: write the affine map as a linear map plus the constant `(1 - l², 0)` and apply
`FlatAt.const_smul_comp_add`. -/
theorem flatAt_pull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : SpaceTime → V}
    (hg : ContDiff ℝ ∞ g) (hflat : FlatAt g ((1 : ℝ), (0 : ℝ^3))) (a l : ℝ) :
    FlatAt (pull a l g) ((1 : ℝ), (0 : ℝ^3)) := by
  let L : SpaceTime →L[ℝ] SpaceTime :=
    (l ^ 2 • ContinuousLinearMap.id ℝ ℝ).prodMap (l • ContinuousLinearMap.id ℝ (ℝ^3))
  have hΛ (z : SpaceTime) : L z + ((1 - l ^ 2 : ℝ), (0 : ℝ^3)) = (clock l z.1, l • z.2) := by
    have h1 : (L z).1 = l ^ 2 * z.1 := by simp [L]
    have h2 : (L z).2 = l • z.2 := by simp [L]
    refine Prod.ext ?_ ?_
    · change (L z).1 + (1 - l ^ 2) = l ^ 2 * (z.1 - 1) + 1
      rw [h1]
      ring
    · change (L z).2 + 0 = l • z.2
      rw [h2, add_zero]
  have hL : L ((1 : ℝ), (0 : ℝ^3)) + ((1 - l ^ 2 : ℝ), (0 : ℝ^3)) = ((1 : ℝ), (0 : ℝ^3)) := by
    rw [hΛ]
    refine Prod.ext ?_ ?_
    · change l ^ 2 * (1 - 1) + 1 = (1 : ℝ)
      ring
    · change l • (0 : ℝ^3) = 0
      exact smul_zero l
  have hpull : pull a l g = fun z ↦ a • g (L z + ((1 - l ^ 2 : ℝ), (0 : ℝ^3))) := by
    funext z
    rw [hΛ]
    rfl
  rw [hpull]
  exact NavierStokes.FlatAt.const_smul_comp_add L ((1 - l ^ 2 : ℝ), (0 : ℝ^3)) (by rwa [hL]) hg
    a

/-- **The compressed velocity at the origin.** Let `u` be a velocity field with
`u (t, 0) = j (1 - t)^(-a) e` for `T < t < 1`, for an exponent `a`, an amplitude `j` and a vector
`e`. Then for every `l > 0` the compressed velocity `velocity l u`, that is
`l u (1 + l² (t - 1), l x)` with `u` extended by zero before time zero, satisfies
`velocity l u (t, 0) = l^(1 - 2a) j (1 - t)^(-a) e` for `1 - (1 - max T 0) / l² < t < 1`.

Why it matters: a blowup rate `(1 - t)^(-a)` at the origin is kept by the compression, and the
amplitude is multiplied by `l^(1 - 2a)`, which is `1` only for the scaling exponent `a = 1/2`.
Proof idea: the compressed clock satisfies `1 - clock l t = l² (1 - t)`, so
`l · (l² (1 - t))^(-a) = l^(1 - 2a) (1 - t)^(-a)`. -/
theorem velocity_origin {u : VelocityField} {a j T l : ℝ} {e : ℝ^3} (hl : 0 < l)
    (ho : ∀ t : ℝ, T < t → t < 1 → u (t, 0) = (j * (1 - t) ^ (-a)) • e) {t : ℝ}
    (hTt : 1 - (1 - max T 0) / l ^ 2 < t) (ht : t < 1) :
    velocity l u (t, 0) = (l ^ (1 - 2 * a) * j * (1 - t) ^ (-a)) • e := by
  have hcT : max T 0 < clock l t := lt_clock hl hTt
  have hval : velocity l u (t, 0) = l • u (clock l t, 0) := by
    change l • zeroBefore u (clock l t, l • (0 : ℝ^3)) = l • u (clock l t, 0)
    rw [smul_zero, zeroBefore_eq_of_nonneg u (z := (clock l t, 0))
      ((le_max_right T 0).trans hcT.le)]
  have hpow : (l ^ 2 : ℝ) ^ (-a) = l ^ (-(2 * a)) := by
    rw [show (-(2 * a) : ℝ) = (2 : ℝ) * (-a) by ring, Real.rpow_mul hl.le, Real.rpow_two]
  have h3 : l ^ (1 - 2 * a) = l * l ^ (-(2 * a)) := by
    rw [show (1 : ℝ) - 2 * a = 1 + -(2 * a) by ring, Real.rpow_add hl, Real.rpow_one]
  rw [hval, ho (clock l t) ((le_max_left T 0).trans_lt hcT) (clock_lt_one hl ht), smul_smul,
    one_sub_clock, Real.mul_rpow (pow_pos hl 2).le (sub_pos.2 ht).le, hpow, h3]
  congr 1
  ring

/-- **The compressed velocity at the origin, for the exponent `1/2 + h`.** If
`u (t, 0) = j (1 - t)^(-(1/2 + h)) e` for `T < t < 1`, then for every `l > 0` the compressed
velocity satisfies `velocity l u (t, 0) = l^(-2h) j (1 - t)^(-(1/2 + h)) e` for
`1 - (1 - max T 0) / l² < t < 1`: the exponent is kept and the amplitude is multiplied by
`l^(-2h)`.

Why it matters: for the exponent `1/2 + h` of the constructed flow the amplitude at the origin
changes under the compression, because `h > 0`.
Proof idea: `velocity_origin` with `a = 1/2 + h`, where `1 - 2a = -2h`. -/
theorem velocity_origin_half {u : VelocityField} {h j T l : ℝ} {e : ℝ^3} (hl : 0 < l)
    (ho : ∀ t : ℝ, T < t → t < 1 → u (t, 0) = (j * (1 - t) ^ (-(1 / 2 + h))) • e) {t : ℝ}
    (hTt : 1 - (1 - max T 0) / l ^ 2 < t) (ht : t < 1) :
    velocity l u (t, 0) = (l ^ (-(2 * h)) * j * (1 - t) ^ (-(1 / 2 + h))) • e := by
  rw [velocity_origin hl ho hTt ht, show (1 : ℝ) - 2 * (1 / 2 + h) = -(2 * h) by ring]

end ParabolicScaling

/-! ## Two velocities with different amplitudes at the origin -/

/-- **Different amplitudes give an unbounded difference.** Let `u` and `v` be velocity fields
with `u (t, 0) = j₁ (1 - t)^(-a) e` and `v (t, 0) = j₂ (1 - t)^(-a) e` for `T < t < 1`, where
`a > 0`, `j₁ ≠ j₂`, `e ≠ 0` and `T < 1`. Then `‖v (t, 0) - u (t, 0)‖` tends to infinity as
`t ↑ 1`. This is `NavierStokes.ScalarRigidity.tendsto_norm_smul_atTop` for the function
`(1 - t)^(-a) e` of time and the constant factor `c = j₂ - j₁ + 1`.

Why it matters: two flows with the same exponent and different amplitudes at the origin differ
there by an amount that is unbounded as `t ↑ 1`, so their difference is not continuous at the
singular point. -/
theorem tendsto_norm_sub_origin {u v : VelocityField} {a j₁ j₂ T : ℝ} {e : ℝ^3} (ha : 0 < a)
    (hj : j₁ ≠ j₂) (he : e ≠ 0) (hT : T < 1)
    (hu : ∀ t : ℝ, T < t → t < 1 → u (t, 0) = (j₁ * (1 - t) ^ (-a)) • e)
    (hv : ∀ t : ℝ, T < t → t < 1 → v (t, 0) = (j₂ * (1 - t) ^ (-a)) • e) :
    Tendsto (fun t : ℝ ↦ ‖v (t, 0) - u (t, 0)‖) (𝓝[<] 1) atTop := by
  have hc1 : j₂ - j₁ + 1 ≠ 1 := fun h ↦ sub_ne_zero.2 hj.symm (by linarith)
  have h := NavierStokes.ScalarRigidity.tendsto_norm_smul_atTop
    (w := fun t : ℝ ↦ (1 - t) ^ (-a) • e) (T := T) ha he hT (fun _ _ _ ↦ rfl)
    (c := fun _ ↦ j₂ - j₁ + 1) continuousAt_const hc1
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)] with t ht hTt
  change ‖(j₂ - j₁ + 1 - 1) • (1 - t) ^ (-a) • e‖ = ‖v (t, 0) - u (t, 0)‖
  rw [hu t (mem_Ioi.1 hTt) (mem_Iio.1 ht), hv t (mem_Ioi.1 hTt) (mem_Iio.1 ht), ← sub_smul,
    ← sub_mul, add_sub_cancel_right, smul_smul]

/-! ## The compressed flow -/

open ParabolicScaling

/-- The rest time `1 - 2^(-5 × 10⁶⁹)` of `RefinedProperties` is at most one. -/
private theorem restTime_le_one : (1 : ℝ) - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) ≤ 1 :=
  sub_le_self _ (zpow_pos (by norm_num) _).le

/-- **The compression keeps the five refined properties.** For all fields with
`RefinedProperties` and a smooth force, and every `l ≥ 1`, the compressed fields
`l u (1 + l² (t - 1), l x)`, `l² p (…)`, `l³ f (…)` (velocity and pressure extended by zero
before time zero) have `RefinedProperties`: late rest of the flow and of the force with the same
number, a force that is flat at `(1, 0)`, an axisymmetric core, and an exact velocity at the
origin. The proof gives the core with the same constant `c` and the velocity
`l^(-2h) j (1 - t)^(-(1/2 + h)) e_z` at the origin, with the `h` and `j` of the given fields;
the statement with these values is `RefinedProperties.exists_compressed`.

Why it matters: the five refined properties do not single out one flow: every compression of a
flow that has them has them too.
Proof idea: for `l ≥ 1` the compressed clock is behind the time, so the rest carries over; the
flat force is `flatAt_pull`; the core and the origin formula are read at the compressed time
and the compressed radius (`velocity_origin_half`). -/
theorem RefinedProperties.compressed {u f : VelocityField} {p : PressureField}
    (r : RefinedProperties u p f) (hf : ContDiff ℝ ∞ f) {l : ℝ} (hl : 1 ≤ l) :
    RefinedProperties (ParabolicScaling.velocity l u) (ParabolicScaling.pressure l p)
      (ParabolicScaling.force l f) := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hl2 : 0 < l ^ 2 := pow_pos hl0 2
  refine ⟨fun t ht x ↦ ?_, fun t ht x ↦ ?_, flatAt_pull hf r.force_flat (l ^ 3) l, ?_, ?_⟩
  · have h0 := r.rest _ ((clock_le hl (ht.trans restTime_le_one)).trans ht) (l • x)
    constructor
    · change l • zeroBefore u (clock l t, l • x) = 0
      rw [zeroBefore_eq_zero (g := u) (z := (clock l t, l • x)) h0.1, smul_zero]
    · change l ^ 2 • zeroBefore p (clock l t, l • x) = 0
      rw [zeroBefore_eq_zero (g := p) (z := (clock l t, l • x)) h0.2, smul_zero]
  · change l ^ 3 • f (clock l t, l • x) = 0
    rw [r.force_rest _ ((clock_le hl (ht.le.trans restTime_le_one)).trans_lt ht) (l • x),
      smul_zero]
  · obtain ⟨c, hc, T, hT, hcore⟩ := r.core
    have hT0 : max T 0 < 1 := max_lt hT zero_lt_one
    refine ⟨c, hc, 1 - (1 - max T 0) / l ^ 2, ?_, fun t hTt ht x hx θ ↦ ?_⟩
    · linarith [div_pos (sub_pos.2 hT0) hl2]
    · have hcT : max T 0 < clock l t := lt_clock hl0 hTt
      have h0 : 0 ≤ clock l t := (le_max_right T 0).trans hcT.le
      have hx' : ‖l • x‖ < c * Real.sqrt (1 - clock l t) := by
        rw [one_sub_clock, Real.sqrt_mul hl2.le, Real.sqrt_sq hl0.le, norm_smul,
          Real.norm_eq_abs, abs_of_pos hl0]
        calc
          l * ‖x‖ < l * (c * Real.sqrt (1 - t)) := mul_lt_mul_of_pos_left hx hl0
          _ = c * (l * Real.sqrt (1 - t)) := by ring
      change l • zeroBefore u (clock l t, l • frame θ x) =
        frame θ (l • zeroBefore u (clock l t, l • x))
      rw [zeroBefore_eq_of_nonneg u (z := (clock l t, l • frame θ x)) h0,
        zeroBefore_eq_of_nonneg u (z := (clock l t, l • x)) h0, ← map_smul,
        hcore _ ((le_max_left T 0).trans_lt hcT) (clock_lt_one hl0 ht) _ hx' θ, map_smul]
  · obtain ⟨h, j, hh, hh', hj, T, hT, ho⟩ := r.origin
    have hT0 : max T 0 < 1 := max_lt hT zero_lt_one
    exact ⟨h, l ^ (-(2 * h)) * j, hh, hh', mul_pos (Real.rpow_pos_of_pos hl0 _) hj,
      1 - (1 - max T 0) / l ^ 2, by linarith [div_pos (sub_pos.2 hT0) hl2],
      fun t hTt ht ↦ velocity_origin_half hl0 ho hTt ht⟩

/-- The properties of the flow compressed by the factor `l`, relative to fields `u`, `p`, `f`
with the compact set `K` at viscosity `ν`, an exponent parameter `h` and an amplitude `j`.
`NavierStokesR3.RefinedProperties.exists_compressed` proves them for every `l > 1`. -/
structure CompressedProperties (ν : ℝ) (u : VelocityField) (p : PressureField)
    (f : VelocityField) (K : Set ℝ^3) (h j l : ℝ) : Prop where
  /-- The compressed fields have the properties of Theorem 1.1 at the viscosity `ν`, with the
  compact set `l⁻¹ K`. -/
  candidate : CandidateProperties ν (ParabolicScaling.velocity l u)
    (ParabolicScaling.pressure l p) (ParabolicScaling.force l f)
    ((fun x : ℝ^3 ↦ l⁻¹ • x) '' K)
  /-- The compressed force has no global smooth solution of bounded energy from rest. -/
  no_global_solution : ¬ Nonempty (GlobalFiniteEnergySolution ν (ParabolicScaling.force l f))
  /-- The compressed fields have the five refined properties; in particular the compressed force
  is flat at the singular point `(1, 0)`. -/
  refined : RefinedProperties (ParabolicScaling.velocity l u) (ParabolicScaling.pressure l p)
    (ParabolicScaling.force l f)
  /-- For `t` close to `1` the velocity at the origin is `j (1 - t)^(-(1/2 + h)) e_z` and the
  compressed velocity at the origin is `l^(-2h) j (1 - t)^(-(1/2 + h)) e_z`. -/
  origin : ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
    u (t, 0) = (j * (1 - t) ^ (-(1 / 2 + h))) •
      NavierStokes.ProblemStatement.coordinateVector 2 ∧
    ParabolicScaling.velocity l u (t, 0) = (l ^ (-(2 * h)) * j * (1 - t) ^ (-(1 / 2 + h))) •
      NavierStokes.ProblemStatement.coordinateVector 2
  /-- The norm of the difference of the two velocities at the origin tends to infinity as
  `t ↑ 1`. -/
  difference : Tendsto (fun t : ℝ ↦ ‖ParabolicScaling.velocity l u (t, 0) - u (t, 0)‖)
    (𝓝[<] 1) atTop

/-- **Flows with the properties of Theorem 1.1 and other amplitudes.** Let `u`, `p`, `f`, `K`
have the properties of Theorem 1.1 at a viscosity `ν > 0` and `RefinedProperties`. Then there are
`0 < h ≤ 1/1000` and `j > 0` such that for every `l > 1` the compressed fields
`l u (1 + l² (t - 1), l x)`, `l² p (…)`, `l³ f (…)` have the properties of Theorem 1.1 at the same
viscosity, no global smooth solution of bounded energy for their force, and `RefinedProperties`
(so their force is flat at `(1, 0)`); for `t` close to `1` the velocity at the origin is
`j (1 - t)^(-(1/2 + h)) e_z` for the given flow and `l^(-2h) j (1 - t)^(-(1/2 + h)) e_z` for the
compressed flow; and the norm of the difference of the two velocities at the origin tends to
infinity as `t ↑ 1`. The compressed flow solves the equations with its own force `l³ f (…)`:
this is not a statement about one fixed force.

Why it matters: it holds for every flow with the properties of Theorem 1.1 and
`RefinedProperties`, so the non-rigidity is a property of this class of flows and not of one
example; `breakdown_not_rigid` supplies a flow of the class.
Proof idea: the compressed fields are a candidate by `ParabolicScaling.compressedCandidate`,
have no global solution by `CandidateProperties.no_global_solution` and are refined by
`RefinedProperties.compressed`. The amplitudes `j` and `l^(-2h) j` differ because `l > 1` and
`h > 0`, and `tendsto_norm_sub_origin` gives the unbounded difference. -/
theorem RefinedProperties.exists_compressed {ν : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set ℝ^3} (r : RefinedProperties u p f) (hc : CandidateProperties ν u p f K)
    (hν : 0 < ν) :
    ∃ h j : ℝ, 0 < h ∧ h ≤ 1 / 1000 ∧ 0 < j ∧ ∀ l : ℝ, 1 < l →
      CompressedProperties ν u p f K h j l := by
  obtain ⟨h, j, hh, hh', hj, T, hT, ho⟩ := r.origin
  refine ⟨h, j, hh, hh', hj, fun l hl ↦ ?_⟩
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hcl := compressedCandidate hc (fun t ht x ↦ r.initial_rest ht x) hl
  have hT0 : max T 0 < 1 := max_lt hT zero_lt_one
  have hT' : 1 - (1 - max T 0) / l ^ 2 < 1 := by
    linarith [div_pos (sub_pos.2 hT0) (pow_pos hl0 2)]
  have hTT' : T ≤ 1 - (1 - max T 0) / l ^ 2 := by
    have h1 : (1 - max T 0) / l ^ 2 ≤ 1 - max T 0 :=
      div_le_self (sub_pos.2 hT0).le (one_le_pow₀ hl.le)
    linarith [le_max_left T 0]
  have hu : ∀ t : ℝ, 1 - (1 - max T 0) / l ^ 2 < t → t < 1 → u (t, 0) =
      (j * (1 - t) ^ (-(1 / 2 + h))) • NavierStokes.ProblemStatement.coordinateVector 2 :=
    fun t hTt ht ↦ ho t (hTT'.trans_lt hTt) ht
  have hv : ∀ t : ℝ, 1 - (1 - max T 0) / l ^ 2 < t → t < 1 →
      ParabolicScaling.velocity l u (t, 0) = (l ^ (-(2 * h)) * j * (1 - t) ^ (-(1 / 2 + h))) •
        NavierStokes.ProblemStatement.coordinateVector 2 :=
    fun t hTt ht ↦ velocity_origin_half hl0 ho hTt ht
  have hne : j ≠ l ^ (-(2 * h)) * j :=
    (mul_lt_of_lt_one_left hj
      (Real.rpow_lt_one_of_one_lt_of_neg hl (by linarith))).ne'
  exact ⟨hcl, hcl.no_global_solution hν, r.compressed hc.force_smooth hl.le,
    ⟨_, hT', fun t hTt ht ↦ ⟨hu t hTt ht, hv t hTt ht⟩⟩,
    tendsto_norm_sub_origin (by linarith) hne (coordinateVector_ne_zero 2) hT' hu hv⟩

/-- **The properties of Theorem 1.1 and a flat force do not fix the amplitude of the blowup.**
For every viscosity `ν > 0` there are a velocity, a pressure, a force and a compact set with the
properties of Theorem 1.1, no global smooth solution of bounded energy for this force, and
`RefinedProperties`, and there are `0 < h ≤ 1/1000` and `j > 0`, such that for every `l > 1` the
fields compressed by `l` have the same properties at the same viscosity, with a force that is
again flat at the singular point `(1, 0)`, while for `t` close to `1` the velocities at the
origin are `j (1 - t)^(-(1/2 + h)) e_z` and `l^(-2h) j (1 - t)^(-(1/2 + h)) e_z`, and the norm of
their difference tends to infinity as `t ↑ 1` (`CompressedProperties`).

The proof takes the fields of `NavierStokesR3.breakdown_refined`. The two flows have different
forces (not proved here; it follows from the uniqueness Lemma 10.5). This is an existence
statement whose witness is the flow of the construction and its compressions.

Why it matters: the properties of Theorem 1.1 with a smooth force that is flat at the singular
point do not make a flow close to the constructed one: the compressed flows have these
properties and differ from it at the origin by an amount that tends to infinity. A rigidity
statement for such flows has to exclude this family.
Proof idea: `RefinedProperties.exists_compressed` for the fields of `breakdown_refined`. -/
@[answers perturbation force : construction]
theorem breakdown_not_rigid (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      CandidateProperties ν u p f K ∧
      ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      RefinedProperties u p f ∧
      ∃ h j : ℝ, 0 < h ∧ h ≤ 1 / 1000 ∧ 0 < j ∧ ∀ l : ℝ, 1 < l →
        CompressedProperties ν u p f K h j l := by
  obtain ⟨u, p, f, K, hc, hno, hr⟩ := breakdown_refined ν hν
  exact ⟨u, p, f, K, hc, hno, hr, hr.exists_compressed hc hν⟩

/-- **Two flows with the properties of Theorem 1.1, flat forces and different amplitudes.** For
every viscosity `ν > 0` there are two velocities, pressures, forces and compact sets with the
properties of Theorem 1.1 at viscosity `ν`, both forces flat at the singular point `(1, 0)`, and
numbers `h > 0`, `j > 0`, `j' > 0` with `j' ≠ j`, such that for `t` close to `1` the two
velocities at the origin are `j (1 - t)^(-(1/2 + h)) e_z` and `j' (1 - t)^(-(1/2 + h)) e_z`: the
same direction and the same exponent, another amplitude. The norm of their difference at the
origin tends to infinity as `t ↑ 1`. The proof takes the fields of `breakdown_not_rigid` and
the same fields compressed by the factor `2`, so `j' = 2^(-2h) j`. The two forces are different
(not proved here; it follows from the uniqueness Lemma 10.5).

Why it matters: it states the non-rigidity without the vocabulary of the compression: two flows
of Theorem 1.1 with flat forces, the same exponent and different amplitudes.
Proof idea: `breakdown_not_rigid` with the factor `l = 2`. -/
theorem breakdown_two_flows (ν : ℝ) (hν : 0 < ν) :
    ∃ (u u' : VelocityField) (p p' : PressureField) (f f' : VelocityField) (K K' : Set ℝ^3)
      (h j j' : ℝ),
      CandidateProperties ν u p f K ∧ CandidateProperties ν u' p' f' K' ∧
      FlatAt f ((1 : ℝ), (0 : ℝ^3)) ∧ FlatAt f' ((1 : ℝ), (0 : ℝ^3)) ∧
      0 < h ∧ 0 < j ∧ 0 < j' ∧ j' ≠ j ∧
      (∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
        u (t, 0) = (j * (1 - t) ^ (-(1 / 2 + h))) •
          NavierStokes.ProblemStatement.coordinateVector 2 ∧
        u' (t, 0) = (j' * (1 - t) ^ (-(1 / 2 + h))) •
          NavierStokes.ProblemStatement.coordinateVector 2) ∧
      Tendsto (fun t : ℝ ↦ ‖u' (t, 0) - u (t, 0)‖) (𝓝[<] 1) atTop := by
  obtain ⟨u, p, f, K, hc, -, hr, h, j, hh, -, hj, hl⟩ := breakdown_not_rigid ν hν
  have h2 := hl 2 one_lt_two
  have hlt : (2 : ℝ) ^ (-(2 * h)) * j < j :=
    mul_lt_of_lt_one_left hj (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  exact ⟨u, ParabolicScaling.velocity 2 u, p, ParabolicScaling.pressure 2 p, f,
    ParabolicScaling.force 2 f, K, (fun x : ℝ^3 ↦ (2 : ℝ)⁻¹ • x) '' K, h, j,
    2 ^ (-(2 * h)) * j, hc, h2.candidate, hr.force_flat, h2.refined.force_flat, hh, hj,
    mul_pos (Real.rpow_pos_of_pos two_pos _) hj, hlt.ne, h2.origin, h2.difference⟩

end NavierStokesR3
