/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Regularity.ForceBound
import NavierStokes.Relax.Scaling
import Questions.NavierStokes

/-!
# Necessary force bounds at every singular time

## Motivation

`NavierStokes.Regularity.ForceBound` bounds the force of every flow with the properties of
Theorem 1.1 from below; there the singular time is one. How do these bounds depend on the
singular time, and can a force that is small blow up early? This is a part of question `force`
(Hou's second question; thought experiment `force-size`). This file removes the normalization of
the singular time. The class is `NavierStokesR3.BlowupAt ν T u p f K` of
`NavierStokes.Relax.Scaling`: the properties of Theorem 1.1 with the singular time `T` in place
of one. The singular time of such a flow is positive, so "every `T`" means every `T > 0`. For
every such flow at a viscosity `ν > 0`, with the norms of the force taken in `L²(ℝ³)`,

    ν⁵ < 36 (∫₀ᵀ ‖f(t)‖₂ dt)² ∫₀ᵀ ‖f(t)‖₂² dt   and   ν⁵ < 36 T (∫₀ᵀ ‖f(t)‖₂² dt)².

The second inequality is `‖f‖_{L²(0,T;L²)} > ν^(5/4) T^(-1/4) / √6`. With the norm over all
positive times it is a lower bound for the singular time: `T > ν⁵ / (36 ‖f‖⁴_{L²((0,∞);L²)})`
(`blowupAt_lifetime_gt`). The scaling law of the product also bears on question `unforced` (from
Hou's second question): no rescaling of a flow makes the product small.

## The idea

The parabolic dilation `u_l(t, x) = l u(l² t, l x)`, `f_l(t, x) = l³ f(l² t, l x)` maps a flow
with singular time `T` to a flow with singular time `T / l²`, at the same viscosity. With
`l = √T` it moves the singular time to one (`blowupAt_dilate`), where the bound of
`NavierStokes.Regularity.ForceBound` applies. Under the dilation the first factor `(∫ ‖f‖₂)²` is
multiplied by `l⁻¹` and the second factor `∫ ‖f‖₂²` by `l`, when the time interval is rescaled
with the singular time. So the product of the two norms of the force over the lifetime does not
change under the dilation (`force_product_dilate`): this is the precise sense in which the
product is a critical quantity. The bound for the second factor alone follows from the
Cauchy–Schwarz inequality in time, `(∫₀ᵀ ‖f‖₂)² ≤ T ∫₀ᵀ ‖f‖₂²`. The bound for the singular time
follows because the integral over `[0, T]` is at most the integral over all positive times.

## Main results

Here `f_l(t, x) = l³ f(l² t, l x)`.

* **all** `NavierStokesR3.Regularity.blowupAt_force_product_gt`: for every flow with
  `BlowupAt ν T` at a viscosity `ν > 0` (all such flows, every `T > 0`):
  `ν⁵ < 36 (∫₀ᵀ ‖f‖₂)² ∫₀ᵀ ‖f‖₂²`.
* **all** `NavierStokesR3.Regularity.blowupAt_forceL2Sq_gt`: for every flow with `BlowupAt ν T`
  at `ν > 0`: `ν⁵ < 36 T (∫₀ᵀ ‖f‖₂²)²`, that is `‖f‖_{L²(0,T;L²)} > ν^(5/4) T^(-1/4) / √6`.
* **all** `NavierStokesR3.Regularity.blowupAt_lifetime_gt`: for every flow with `BlowupAt ν T`
  at `ν > 0`: `ν⁵ < 36 T (∫₀^∞ ‖f‖₂²)²`, that is `T > ν⁵ / (36 N⁴)` with `N` the norm of the force
  in `L²((0, ∞) × ℝ³)`, which does not depend on `T`.
* **general lemma** `NavierStokesR3.Regularity.force_product_dilate`: for every field `f`, every
  `l > 0` and every real `T`, the product `(∫₀^{T/l²} ‖f_l‖₂)² ∫₀^{T/l²} ‖f_l‖₂²` of the totalized
  integrals equals `(∫₀ᵀ ‖f‖₂)² ∫₀ᵀ ‖f‖₂²`. No regularity of `f` is assumed: the spatial integrals
  are totalized and the interval integrals oriented. For `T > 0` and finite norms these are the
  squares of the products of the `L¹(0, T; L²)` and `L²(0, T; L²)` norms.
* **general lemma** `NavierStokesR3.Regularity.cumulativeForceNorm_dilate_sq`,
  `integral_l2Sq_dilate`: the two factors, for every field `f`, every `l > 0` and every real `T`:
  `(∫₀^{T/l²} ‖f_l‖₂)² = l⁻¹ (∫₀ᵀ ‖f‖₂)²` and `∫₀^{T/l²} ‖f_l‖₂² = l ∫₀ᵀ ‖f‖₂²`.
* **general lemma** `NavierStokesR3.Regularity.l2Sq_dilate`: for every field `g`, every real `a`,
  every `l > 0` and every time `t`, the totalized spatial square integral of the slice of
  `a g(l² t, l x)` at time `t` is `a² / l³` times that of `g` at time `l² t`.

## Relations

* Everything here is an elementary consequence of `NavierStokes.Regularity.ForceBound`: two
  changes of variables, the dilation to singular time one and the monotonicity of the integral.
* `blowupAt_force_product_gt` generalizes `candidate_force_product_gt` from singular time one
  to every singular time. It is proved from that theorem with `NavierStokesR3.blowupAt_dilate`
  and `NavierStokesR3.blowupAt_one_iff` of `NavierStokes.Relax.Scaling` and with
  `force_product_dilate`.
* `blowupAt_forceL2Sq_gt` is a corollary of `blowupAt_force_product_gt` and of
  `cumulativeForceNorm_sq_le_mul` of `NavierStokes.Regularity.ForceBound`. It generalizes
  `candidate_forceL2Sq_gt`. `blowupAt_lifetime_gt` is a corollary of `blowupAt_forceL2Sq_gt`.
* `NavierStokes.Regularity.Relations` checks that the two bounds at `T = 1` are the statements
  of `candidate_force_product_gt` and `candidate_forceL2Sq_gt`.
* `l2Sq_dilate` is `NavierStokesR3.kineticEnergy_smul_comp` of `NavierStokes.Relax.Scaling` in
  the notation `l2Sq`. `force_product_dilate` is the product of
  `cumulativeForceNorm_dilate_sq` and `integral_l2Sq_dilate`.
* `NavierStokes.Relax.Scaling` has the scaling law of the mixed norms of the dilated force
  (`NavierStokesR3.mixedNorm_dilate_force_restrict_Iio`) and flows of Theorem 1.1, with singular
  time one, whose force is small in the norm of `L¹_t L²_x` over all times
  (`NavierStokesR3.exists_small_force_supercritical`). On paper `∫₀¹ ‖f‖₂` is at most that norm,
  so the first factor alone can be small at singular time one. The product and the second
  factor cannot (`candidate_force_product_gt`, `candidate_forceL2Sq_gt`).
* `blowupAt_forceL2Sq_gt` is a quantitative form, for the norm of `L²_t L²_x` and `ν > 0`, of
  `NavierStokesR3.mixedNorm_Ioo_pos` of `NavierStokes.Relax.Scaling`, which says that the mixed
  norms of the force over `(0, T)` with nonzero exponents are positive (`ν ≥ 0`). The two are
  stated in different notations, and no theorem of this folder derives one from the other.
* `NavierStokes.Experiments.InfimumBound` states `blowupAt_forceL2Sq_gt` and
  `blowupAt_force_product_gt` in the mixed norms (`lt_mixedNorm`, `lt_mixedNorm_mul`) and
  derives that the infimum of the norm of `L²_t L²_x` of the force over the class is positive.
  `NavierStokes.Experiments.NormBridge` identifies the two notations.

## What stays open

* The mathematics is known (see the README of this folder). The constants are those of
  `NavierStokes.Regularity.ForceBound` and are not optimal.
* The unboundedness of the Dirichlet energy and its rate are stated in
  `NavierStokes.Regularity.ForceBound` at singular time one only.
* The bound with the constant of the proof (`candidate_force_product_ge`) is stated at singular
  time one only. At the other singular times only the bounds with the constant `36` are stated.
* The scaling laws of this module and the scaling law of the mixed norms in
  `NavierStokes.Relax.Scaling` are proved separately. Neither is derived from the other.
* No existence theorem is used or proved.
-/

noncomputable section

open Set MeasureTheory

namespace NavierStokesR3.Regularity

open ProblemStatement CompactEnergy

variable {ν T : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}

/-- **The squared `L²` norm of a slice under a dilation.** For every field `g`, every real `a`,
every `l > 0` and every time `t`, the squared `L²(ℝ³)` norm of the slice of `a g(l² t, l x)` at
time `t` is `a² / l³` times that of `g` at time `l² t`. No integrability is assumed (both sides
are zero if the slice is not square integrable). This is `kineticEnergy_smul_comp` of
`NavierStokes.Relax.Scaling` in the notation `l2Sq`.

Why it matters: it is the scaling law behind both factors of the force product.
Proof idea: `kineticEnergy_smul_comp`, which is the change of variables `x ↦ l x` in the spatial
integral. -/
theorem l2Sq_dilate (a : ℝ) {l : ℝ} (hl : 0 < l) (g : VelocityField) (t : ℝ) :
    l2Sq (dilate a l g) t = a ^ 2 / l ^ 3 * l2Sq g (l ^ 2 * t) := by
  have h := kineticEnergy_smul_comp a l (fun s ↦ l ^ 2 * s) g t
  rw [abs_of_pos hl] at h
  have h2 (v : VelocityField) (s : ℝ) : l2Sq v s = 2 * kineticEnergy v s := by
    unfold l2Sq kineticEnergy
    ring
  have hd : dilate a l g = fun z ↦ a • g (l ^ 2 * z.1, l • z.2) := rfl
  rw [h2, h2, hd, h]
  ring

/-- For every field `f`, every `l > 0` and every real `T`, with `f_l(t, x) = l³ f(l² t, l x)`:
`∫₀^{T/l²} l2Sq f_l t dt = l ∫₀ᵀ l2Sq f t dt`. The interval integrals are oriented and the spatial
integrals totalized; for square-integrable slices `l2Sq` is the squared spatial `L²` norm.

Why it matters: it is the scaling law of the second factor of the force product. The factor can
be made small by a dilation with small `l`, which moves the singular time to `T / l²`.
Proof idea: `l2Sq_dilate` and the change of variables `t ↦ l² t` in the interval integral. -/
theorem integral_l2Sq_dilate {l : ℝ} (hl : 0 < l) (f : VelocityField) (T : ℝ) :
    ∫ t in (0 : ℝ)..T / l ^ 2, l2Sq (dilate (l ^ 3) l f) t = l * ∫ t in (0 : ℝ)..T, l2Sq f t := by
  have hq : (l ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hl.ne'
  have hb : l ^ 2 * (T / l ^ 2) = T := by field_simp
  simp_rw [l2Sq_dilate _ hl]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hq,
    mul_zero, hb, smul_eq_mul]
  field_simp

/-- For every field `f`, every `l > 0` and every real `T`, with `f_l(t, x) = l³ f(l² t, l x)`:
`(cumulativeForceNorm f_l (T / l²))² = l⁻¹ (cumulativeForceNorm f T)²`. The time integral is
oriented and the spatial integrals are totalized; for integrable spatial norms this is the
scaling law of `∫₀ᵀ ‖f(t)‖₂ dt`.

Why it matters: it is the scaling law of the first factor of the force product. The factor can
be made small by a dilation with large `l`, which moves the singular time to `T / l²`.
Proof idea: `l2Sq_dilate` under the square root, and the change of variables `t ↦ l² t` in the
interval integral. -/
theorem cumulativeForceNorm_dilate_sq {l : ℝ} (hl : 0 < l) (f : VelocityField) (T : ℝ) :
    cumulativeForceNorm (dilate (l ^ 3) l f) (T / l ^ 2) ^ 2 =
      l⁻¹ * cumulativeForceNorm f T ^ 2 := by
  have hq : (l ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hl.ne'
  have hb : l ^ 2 * (T / l ^ 2) = T := by field_simp
  have h3 : (0 : ℝ) ≤ l ^ 3 := (pow_pos hl 3).le
  have hn (t : ℝ) :
      l2Norm (dilate (l ^ 3) l f) t = Real.sqrt (l ^ 3) * l2Norm f (l ^ 2 * t) := by
    unfold l2Norm
    rw [l2Sq_dilate _ hl, ← Real.sqrt_mul h3]
    congr 1
    field_simp
  unfold cumulativeForceNorm
  simp_rw [hn]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hq,
    mul_zero, hb, smul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt h3]
  field_simp

/-- **The product of the two force integrals is invariant under the parabolic dilation.** For
every field `f`, every `l > 0` and every real `T`, with `f_l(t, x) = l³ f(l² t, l x)`:
`(∫₀^{T/l²} ‖f_l‖₂)² ∫₀^{T/l²} ‖f_l‖₂² = (∫₀ᵀ ‖f‖₂)² ∫₀ᵀ ‖f‖₂²`. The time interval changes with
`l`. No regularity of `f` is assumed: the spatial integrals are totalized and the interval
integrals oriented. For `T > 0` and finite norms the two sides are the squares of the products of
the `L¹(0, T; L²)` and `L²(0, T; L²)` norms. The product scales like a critical norm; it is not
itself a norm of a critical space.

Why it matters: the bound for the product at singular time one passes to every singular time
with the same constant (`blowupAt_force_product_gt`), and no dilation of a flow makes the
product small.
Proof idea: the first factor is multiplied by `l⁻¹` (`cumulativeForceNorm_dilate_sq`) and the
second by `l` (`integral_l2Sq_dilate`). -/
@[answers force unforced : lemma]
theorem force_product_dilate {l : ℝ} (hl : 0 < l) (f : VelocityField) (T : ℝ) :
    cumulativeForceNorm (dilate (l ^ 3) l f) (T / l ^ 2) ^ 2 *
        ∫ t in (0 : ℝ)..T / l ^ 2, l2Sq (dilate (l ^ 3) l f) t =
      cumulativeForceNorm f T ^ 2 * ∫ t in (0 : ℝ)..T, l2Sq f t := by
  rw [cumulativeForceNorm_dilate_sq hl, integral_l2Sq_dilate hl]
  field_simp

/-- **A necessary bound for the force at every singular time.** For every flow with the
properties of Theorem 1.1 at a viscosity `ν > 0`, with the singular time `T` in place of one
(`BlowupAt ν T u p f K`; all such flows, every `T > 0`):
`ν⁵ < 36 (∫₀ᵀ ‖f(t)‖₂ dt)² ∫₀ᵀ ‖f(t)‖₂² dt`,
that is `‖f‖_{L¹(0,T;L²)} ‖f‖_{L²(0,T;L²)} > ν^(5/2) / 6`. The case `T = 1` is
`candidate_force_product_gt`; the general case follows from it by the dilation with `l = √T`.

Why it matters: the bound does not depend on the singular time. A flow of the class that blows
up early and one that blows up late need the same product of the two norms of the force.
Proof idea: the dilation with `l = √T` gives a flow of Theorem 1.1 (`blowupAt_dilate`,
`blowupAt_one_iff`). `candidate_force_product_gt` applies to it, and `force_product_dilate` says
that the product for the dilated force over `[0, 1]` is the product for `f` over `[0, T]`. -/
@[answers force : all]
theorem blowupAt_force_product_gt (hν : 0 < ν) (h : BlowupAt ν T u p f K) :
    ν ^ 5 < 36 * (cumulativeForceNorm f T ^ 2 * ∫ t in (0 : ℝ)..T, l2Sq f t) := by
  have hT := h.pos
  have hl : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have hd := blowupAt_dilate h hl
  have hinv := force_product_dilate hl f T
  rw [hsq, div_self hT.ne'] at hd hinv
  have h1 := candidate_force_product_gt hν (blowupAt_one_iff.mp hd)
  unfold forceL2Sq at h1
  rw [hinv] at h1
  exact h1

/-- **A necessary bound for the `L²` norm of the force on space-time.** For every flow with
`BlowupAt ν T u p f K` at a viscosity `ν > 0`: `ν⁵ < 36 T (∫₀ᵀ ‖f(t)‖₂² dt)²`, that is
`‖f‖_{L²(0,T;L²)} > ν^(5/4) T^(-1/4) / √6`. The case `T = 1` is `candidate_forceL2Sq_gt`. Read as a
bound for the singular time, `T > ν⁵ / (36 ‖f‖⁴_{L²(0,T;L²)})`, it is implicit, because the norm
depends on `T`; the explicit bound is `blowupAt_lifetime_gt`.

Why it matters: it is a lower bound for a norm of the force, with its dependence on the singular
time. A force that is small in `L²((0, T) × ℝ³)` can only blow up late.
Proof idea: `blowupAt_force_product_gt` and the Cauchy–Schwarz inequality in time,
`(∫₀ᵀ ‖f‖₂)² ≤ T ∫₀ᵀ ‖f‖₂²` (`cumulativeForceNorm_sq_le_mul`). -/
@[answers force : all]
theorem blowupAt_forceL2Sq_gt (hν : 0 < ν) (h : BlowupAt ν T u p f K) :
    ν ^ 5 < 36 * T * (∫ t in (0 : ℝ)..T, l2Sq f t) ^ 2 := by
  have h1 := blowupAt_force_product_gt hν h
  have hcs := cumulativeForceNorm_sq_le_mul h.force_smooth.continuous h.force_support.1 h.pos.le
  have hG : 0 ≤ ∫ t in (0 : ℝ)..T, l2Sq f t :=
    intervalIntegral.integral_nonneg h.pos.le fun t _ ↦ l2Sq_nonneg f t
  nlinarith [mul_le_mul_of_nonneg_right hcs hG]

/-- The squared spatial `L²` norm of a compactly supported field vanishes outside a compact set
of times. -/
theorem l2Sq_hasCompactSupport {g : VelocityField} (hg : HasCompactSupport g) :
    HasCompactSupport (l2Sq g) := by
  refine HasCompactSupport.of_support_subset_isCompact (hg.isCompact.image continuous_fst) ?_
  intro t ht
  by_contra hnot
  apply ht
  have hz : ∀ x : ℝ^3, g (t, x) = 0 := fun x ↦ by
    by_contra hx
    exact hnot ⟨(t, x), subset_tsupport g hx, rfl⟩
  simp [l2Sq, hz]

/-- **A lower bound for the singular time in terms of the force.** For every flow with
`BlowupAt ν T u p f K` at a viscosity `ν > 0`: `ν⁵ < 36 T (∫₀^∞ ‖f(t)‖₂² dt)²`, that is
`T > ν⁵ / (36 ‖f‖⁴)` with the norm of the force in `L²((0, ∞) × ℝ³)`, which does not depend on
`T`. A corollary of `blowupAt_forceL2Sq_gt`.

Why it matters: it is an explicit lower bound for the singular time in terms of one number of
the force. A flow of the class with a small force in `L²((0, ∞) × ℝ³)` blows up late.
Proof idea: the integral over `[0, T]` is at most the integral over `(0, ∞)`, because the
integrand is nonnegative and integrable. -/
@[answers force : all]
theorem blowupAt_lifetime_gt (hν : 0 < ν) (h : BlowupAt ν T u p f K) :
    ν ^ 5 < 36 * T * (∫ t in Ioi (0 : ℝ), l2Sq f t) ^ 2 := by
  have h1 := blowupAt_forceL2Sq_gt hν h
  have hint : Integrable (l2Sq f) :=
    (l2Sq_continuous h.force_smooth.continuous h.force_support.1).integrable_of_hasCompactSupport
      (l2Sq_hasCompactSupport h.force_support.1)
  have hmono : ∫ t in (0 : ℝ)..T, l2Sq f t ≤ ∫ t in Ioi (0 : ℝ), l2Sq f t := by
    rw [intervalIntegral.integral_of_le h.pos.le]
    exact setIntegral_mono_set hint.integrableOn
      (Filter.Eventually.of_forall fun t ↦ l2Sq_nonneg f t) Ioc_subset_Ioi_self.eventuallySubset
  have hG : 0 ≤ ∫ t in (0 : ℝ)..T, l2Sq f t :=
    intervalIntegral.integral_nonneg h.pos.le fun t _ ↦ l2Sq_nonneg f t
  have hsq := pow_le_pow_left₀ hG hmono 2
  have h36 : 0 ≤ 36 * T := mul_nonneg (by norm_num) h.pos.le
  linarith [mul_le_mul_of_nonneg_left hsq h36]

end NavierStokesR3.Regularity
