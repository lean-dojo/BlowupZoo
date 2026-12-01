/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.Theorem
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Questions.NavierStokes

/-!
# A multiple of the flow of Theorem 1.1 with the same singular part

## Motivation

Question `perturbation` (Hou's first question): if the force or the starting velocity is changed
a little, does the fluid still blow up? This module answers one narrow form of it (thought
experiment `perturb`): which multiples `c(t) u` of the constructed velocity, with a factor `c`
that is smooth at the singular time, differ from `u` by a field that is smooth at the singular
point `(1, 0)`? Only those whose factor agrees with `1` to infinite order at `t = 1`. So such a
multiple has the same singular part as the flow, in this sense, only if `c - 1` is flat there.

## The idea

At the origin the constructed velocity is a power of the time left. For `t` close to `1` it is
`j (1 - t)^(-(1/2 + h)) e_z` with `j > 0` and `0 < h ≤ 1/1000`, so the exponent `1/2 + h` is not
an integer. Hence at the origin the difference between the multiple and the flow is
`(c(t) - 1) j (1 - t)^(-(1/2 + h)) e_z`. If the first nonzero Taylor coefficient of `c - 1` at
`1` had order `m`, this would be a nonzero multiple of `(1 - t)^(m - 1/2 - h)` to leading order.
No smooth function of `t` has a leading term with an exponent that is not a natural number. So
every Taylor coefficient of `c - 1` at `1` vanishes, and in particular `c(1) = 1`.

The real analysis is proved once, for functions of one variable with values in a normed space.
It is then applied to the time line at the origin, for a velocity `u` with
`NavierStokesR3.RefinedProperties`, as `NavierStokesR3.breakdown_refined` provides at every
viscosity, and a field `δ` that is smooth at `(1, 0)` and equals `(c(t) - 1) u` at the origin
for `t < 1` close to `1`.

## Main results

Real analysis, for functions of one real variable with values in a real normed space:

* **general lemma** `NavierStokes.ScalarRigidity.isLittleO_sub_monomial`: if `f` is `m` times
  continuously differentiable at `x₀` and its derivatives of order less than `m` vanish at `x₀`,
  then `f x = (x - x₀)ᵐ / m! · f⁽ᵐ⁾(x₀) + o((x - x₀)ᵐ)` as `x → x₀`;
  `NavierStokes.ScalarRigidity.tendsto_inv_pow_smul` is the same statement as a limit.
* **general lemma** `NavierStokes.ScalarRigidity.iteratedDeriv_factor_eq_zero`: let `f` and `g` be
  smooth at `x₀` and `g t = |t - x₀|ᵇ • f t` along a nontrivial filter that converges to `x₀` inside
  the punctured line (for example from the left, or from the right), with `b` not an integer. Then
  every derivative of `f` vanishes at `x₀`.
* **general lemma** `NavierStokes.ScalarRigidity.tendsto_one_sub_rpow_neg`: for `a > 0` the power
  `(1 - t)^(-a)` tends to infinity as `t ↑ 1`.

A function of time with a power of `1 - t`. The next two statements are for a function
`w : ℝ → E` with `w t = (1 - t)^(-a) • e` for `T < t < 1`, where `T < 1`, a function `c : ℝ → ℝ`
and a function `d : ℝ → E` with `d t = (c t - 1) • w t` for `t < 1` close to `1`. For the flow,
`w` is the velocity along the time line at the origin and `d` is the perturbation there.

* **general lemma** `NavierStokes.ScalarRigidity.tendsto_norm_smul_atTop`: if `a > 0`, `e ≠ 0`, `c`
  is continuous at `1` and `c 1 ≠ 1`, then `‖(c t - 1) • w t‖` tends to infinity as `t ↑ 1`.
* **general lemma** `NavierStokes.ScalarRigidity.sub_one_flat`: if `a` is not an integer, `e ≠ 0`,
  and `c` and `d` are smooth at `1`, then every derivative of `c - 1` vanishes at `1`.

The flow:

* **general lemma** `NavierStokesR3.coordinateVector_ne_zero`: the coordinate vectors of space are
  not zero.
* **family** `NavierStokesR3.RefinedProperties.origin_rpow`: fields with
  `NavierStokesR3.RefinedProperties` have the form above at the origin, with `a = 1/2 + h`
  strictly between `1/2` and `1` and `e = j e_z`.
* **family** `NavierStokesR3.RefinedProperties.sub_one_flat`: the statement of
  `NavierStokes.ScalarRigidity.sub_one_flat` for fields with `RefinedProperties` and a field `δ`
  on space-time that is smooth at the singular point `(1, 0)`, with `d t = δ (t, 0)`.
* **construction** `NavierStokesR3.breakdown_scalar_rigid`: for every viscosity `ν > 0` there
  are fields with the properties of Theorem 1.1, `RefinedProperties` and the rigidity of
  `RefinedProperties.sub_one_flat`: if `c` is smooth at `1` and a field `δ` that is smooth at
  `(1, 0)` equals `(c(t) - 1) u` at the origin for `t < 1` close to `1`, every derivative of
  `c - 1` vanishes at `1`.

## Relations

* Uses `NavierStokesR3.breakdown_refined` and `NavierStokesR3.RefinedProperties` (module
  `NavierStokes.Robustness.Theorem`) and Taylor's formula `taylor_isLittleO` of Mathlib.
* Inside the module: `NavierStokes.ScalarRigidity.isLittleO_sub_monomial` and
  `NavierStokes.ScalarRigidity.tendsto_inv_pow_smul` are corollaries of `taylor_isLittleO`.
  `NavierStokes.ScalarRigidity.sub_one_flat` is a corollary of
  `NavierStokes.ScalarRigidity.iteratedDeriv_factor_eq_zero`, with `b = -a` and the limit from
  the left. `NavierStokesR3.RefinedProperties.sub_one_flat` is a corollary of
  `NavierStokes.ScalarRigidity.sub_one_flat` and `NavierStokesR3.RefinedProperties.origin_rpow`.
  `NavierStokesR3.breakdown_scalar_rigid` is a corollary of `NavierStokesR3.breakdown_refined`
  and `NavierStokesR3.RefinedProperties.sub_one_flat`.
* Used later: `NavierStokesR3.AxisCurl.sub_one_flat_of_smooth_force` applies
  `NavierStokes.ScalarRigidity.iteratedDeriv_factor_eq_zero` to a condition on the force, and
  `NavierStokesR3.breakdown_scalar_curl` is that statement for the constructed flow.
  `NavierStokesR3.tendsto_norm_sub_origin` (module `NavierStokes.Robustness.Rescaling`) is a case
  of `NavierStokes.ScalarRigidity.tendsto_norm_smul_atTop`. The modules
  `NavierStokes.Precision.Depth` and `NavierStokes.SelfSimilar.NotSelfSimilar` use
  `NavierStokesR3.coordinateVector_ne_zero`.

## What stays open

* The factor must be smooth at `t = 1`. For `c(t) = 1 + (1 - t)^(1/2 + h)`, which is continuous
  but not differentiable at `1`, the difference `(c(t) - 1) u` at the origin is the constant
  `j e_z`.
* The hypothesis is on the perturbation `δ = (c - 1) u`, not on the force. The force that `c u`
  needs is `c f + c' u + (c² - c) (u · ∇) u` up to a pressure gradient
  (`NavierStokesR3.TimeCut.residual_cut`); what a condition on this force implies for `c`, for
  every pressure that is smooth near the origin before the singular time, is the subject of the
  modules `NavierStokes.Robustness.AxisCurl` and `NavierStokes.Robustness.CoreCurl`
  (`NavierStokesR3.breakdown_scalar_curl`).
* Only perturbations of the form `(c(t) - 1) u` are covered, not arbitrary smooth perturbations
  of the velocity.
* Only the velocity at the origin is used. The hypothesis is `δ (t, 0) = (c(t) - 1) u (t, 0)` for
  `t < 1` close to `1`: the equality is asked on the time axis only. The field `δ` is still
  assumed smooth at `(1, 0)` as a field on space-time; the proofs use the smoothness of
  `t ↦ δ (t, 0)` at `1` only. The conclusion is about `c` only; `δ` is not shown to be flat at
  `(1, 0)`.
* The converse is not proved: for a factor `c` with `c - 1` flat at `1`, nothing is said about
  `(c - 1) u` near the singular point.
* The statements about fields with `RefinedProperties` hold for the fields of
  `breakdown_refined`; they are not statements about every flow with the properties of
  Theorem 1.1.

## Implementation notes

The lemmas of the namespace `NavierStokes.ScalarRigidity` are real analysis in one variable. They
are not specific to this library and belong in LeanPDE or in Mathlib form. Mathlib has Taylor's
formula `taylor_isLittleO`, of which the first two lemmas are corollaries; a search by name and
by shape found no statement there on powers that are not integers.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; Section 3.1: the exponent `A = 1/2 + h` of the speed.
-/

noncomputable section

open Set Filter Asymptotics
open scoped Topology ContDiff Nat

namespace NavierStokes.ScalarRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## The leading term of a smooth function of one variable -/

/-- **The leading term of a function whose lower derivatives vanish.** If `f : ℝ → E` is `m`
times continuously differentiable at `x₀` and its derivatives of order less than `m` vanish at
`x₀`, then `f x - (x - x₀)ᵐ / m! • f⁽ᵐ⁾(x₀) = o((x - x₀)ᵐ)` as `x → x₀`. This is
`taylor_isLittleO`, Taylor's theorem, on a ball around `x₀`.

Why it matters: it gives the leading term of a smooth function at a point where its lower
derivatives vanish, which the comparison of leading terms below needs. -/
theorem isLittleO_sub_monomial {f : ℝ → E} {x₀ : ℝ} {m : ℕ} (hf : ContDiffAt ℝ m f x₀)
    (hlow : ∀ i < m, iteratedDeriv i f x₀ = 0) :
    (fun x ↦ f x - ((m ! : ℝ)⁻¹ * (x - x₀) ^ m) • iteratedDeriv m f x₀) =o[𝓝 x₀]
      fun x ↦ (x - x₀) ^ m := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hf.eventually (by simp))
  have hs : IsOpen (Metric.ball x₀ ε) := Metric.isOpen_ball
  have hx₀ : x₀ ∈ Metric.ball x₀ ε := Metric.mem_ball_self hε
  have hon : ContDiffOn ℝ m f (Metric.ball x₀ ε) := fun y hy ↦ (hball y hy).contDiffWithinAt
  have ht := taylor_isLittleO (convex_ball x₀ ε) hx₀ hon
  rw [hs.nhdsWithin_eq hx₀] at ht
  refine ht.congr_left fun x ↦ ?_
  have hsum : ∑ i ∈ Finset.range m, ((i ! : ℝ)⁻¹ * (x - x₀) ^ i) •
      iteratedDerivWithin i f (Metric.ball x₀ ε) x₀ = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [iteratedDerivWithin_of_isOpen hs hx₀, hlow i (Finset.mem_range.1 hi), smul_zero]
  rw [taylor_within_apply, Finset.sum_range_succ, hsum, zero_add,
    iteratedDerivWithin_of_isOpen hs hx₀]

/-- **The leading coefficient as a limit.** If `f : ℝ → E` is `m` times continuously
differentiable at `x₀` and its derivatives of order less than `m` vanish at `x₀`, then
`(x - x₀)⁻ᵐ • f x` tends to `f⁽ᵐ⁾(x₀) / m!` as `x → x₀`, `x ≠ x₀`.

Why it matters: the proof of `iteratedDeriv_factor_eq_zero` compares two limits of this kind.
Proof idea: divide the estimate of `isLittleO_sub_monomial` by `(x - x₀)ᵐ`. -/
theorem tendsto_inv_pow_smul {f : ℝ → E} {x₀ : ℝ} {m : ℕ} (hf : ContDiffAt ℝ m f x₀)
    (hlow : ∀ i < m, iteratedDeriv i f x₀ = 0) :
    Tendsto (fun x ↦ ((x - x₀) ^ m)⁻¹ • f x) (𝓝[≠] x₀)
      (𝓝 ((m ! : ℝ)⁻¹ • iteratedDeriv m f x₀)) := by
  have h0 := ((isLittleO_sub_monomial hf hlow).tendsto_inv_smul_nhds_zero).mono_left
    (nhdsWithin_le_nhds (s := {x₀}ᶜ))
  have h1 := h0.add_const ((m ! : ℝ)⁻¹ • iteratedDeriv m f x₀)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hne : (x - x₀) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.2 (mem_compl_singleton_iff.1 hx))
  have hc : ((x - x₀) ^ m)⁻¹ * ((m ! : ℝ)⁻¹ * (x - x₀) ^ m) = (m ! : ℝ)⁻¹ := by
    rw [mul_comm ((m ! : ℝ)⁻¹), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [smul_sub, smul_smul, hc, sub_add_cancel]

/-! ## A smooth function times a power that is not an integer -/

/-- One comparison of leading terms. Let `g t = |t - x₀|ᵇ • f t` along a nontrivial filter `l`
that converges to `x₀` inside the punctured line, let the derivatives of `f` of order less than
`m` vanish at `x₀` and `f⁽ᵐ⁾(x₀) ≠ 0`, and let the derivatives of `g` of order less than `k` vanish
at `x₀`. Then `m + b - k` is not negative, and if it is positive then `g⁽ᵏ⁾(x₀) = 0`. -/
private theorem step {f g : ℝ → E} {x₀ b : ℝ} {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] x₀)
    {m k : ℕ} (hf : ContDiffAt ℝ m f x₀) (hg : ContDiffAt ℝ k g x₀)
    (hflow : ∀ i < m, iteratedDeriv i f x₀ = 0) (hfm : iteratedDeriv m f x₀ ≠ 0)
    (hglow : ∀ i < k, iteratedDeriv i g x₀ = 0)
    (h : ∀ᶠ t in l, g t = |t - x₀| ^ b • f t) :
    ¬ ((m : ℝ) + b - k < 0) ∧ (0 < (m : ℝ) + b - k → iteratedDeriv k g x₀ = 0) := by
  -- the leading coefficients of `f` (order `m`) and of `g` (order `k`) as limits along `l`
  have hB : Tendsto (fun t ↦ ‖((t - x₀) ^ m)⁻¹ • f t‖) l
      (𝓝 ‖(m ! : ℝ)⁻¹ • iteratedDeriv m f x₀‖) :=
    ((tendsto_inv_pow_smul hf hflow).mono_left hl).norm
  have hA : Tendsto (fun t ↦ ‖((t - x₀) ^ k)⁻¹ • g t‖) l
      (𝓝 ‖(k ! : ℝ)⁻¹ • iteratedDeriv k g x₀‖) :=
    ((tendsto_inv_pow_smul hg hglow).mono_left hl).norm
  have hvpos : 0 < ‖(m ! : ℝ)⁻¹ • iteratedDeriv m f x₀‖ :=
    norm_pos_iff.2 (smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))) hfm)
  have hne : ∀ᶠ t in l, t ≠ x₀ := hl self_mem_nhdsWithin
  -- the distance to `x₀` tends to zero from above along `l`
  have habs : Tendsto (fun t : ℝ ↦ |t - x₀|) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Tendsto (fun t : ℝ ↦ |t - x₀|) (𝓝 x₀) (𝓝 |x₀ - x₀|) :=
        ((continuous_id.sub continuous_const).abs).tendsto x₀
      rw [sub_self, abs_zero] at hc
      exact hc.mono_left (hl.trans nhdsWithin_le_nhds)
    · filter_upwards [hne] with t ht
      exact abs_pos.2 (sub_ne_zero.2 ht)
  -- the normalized `g` is `|t - x₀|^(m + b - k)` times the normalized `f`, in norm
  have hid : ∀ᶠ t in l, ‖((t - x₀) ^ k)⁻¹ • g t‖ =
      |t - x₀| ^ ((m : ℝ) + b - k) * ‖((t - x₀) ^ m)⁻¹ • f t‖ := by
    filter_upwards [h, hne] with t ht htne
    have hσ : 0 < |t - x₀| := abs_pos.2 (sub_ne_zero.2 htne)
    have hm : |t - x₀| ^ m ≠ 0 := (pow_pos hσ m).ne'
    have he : |t - x₀| ^ ((m : ℝ) + b - k) = |t - x₀| ^ m * |t - x₀| ^ b / |t - x₀| ^ k := by
      rw [Real.rpow_sub hσ, Real.rpow_add hσ, Real.rpow_natCast, Real.rpow_natCast]
    have hr : |t - x₀| ^ m * |t - x₀| ^ b / |t - x₀| ^ k * (|t - x₀| ^ m)⁻¹ =
        |t - x₀| ^ m * (|t - x₀| ^ m)⁻¹ * ((|t - x₀| ^ k)⁻¹ * |t - x₀| ^ b) := by ring
    have hscal : (|t - x₀| ^ k)⁻¹ * |t - x₀| ^ b =
        |t - x₀| ^ ((m : ℝ) + b - k) * (|t - x₀| ^ m)⁻¹ := by
      rw [he, hr, mul_inv_cancel₀ hm, one_mul]
    calc ‖((t - x₀) ^ k)⁻¹ • g t‖
      _ = (|t - x₀| ^ k)⁻¹ * (|t - x₀| ^ b * ‖f t‖) := by
        rw [ht, norm_smul, norm_smul, norm_inv, norm_pow, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hσ b)]
      _ = |t - x₀| ^ ((m : ℝ) + b - k) * ((|t - x₀| ^ m)⁻¹ * ‖f t‖) := by
        rw [← mul_assoc, hscal, mul_assoc]
      _ = |t - x₀| ^ ((m : ℝ) + b - k) * ‖((t - x₀) ^ m)⁻¹ • f t‖ := by
        rw [norm_smul, norm_inv, norm_pow, Real.norm_eq_abs]
  refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
  -- a negative exponent makes the normalized `g` unbounded, but it has a finite limit
  · have htop : Tendsto (fun t ↦ |t - x₀| ^ ((m : ℝ) + b - k) * ‖((t - x₀) ^ m)⁻¹ • f t‖) l
        atTop :=
      ((tendsto_rpow_neg_nhdsGT_zero hneg).comp habs).atTop_mul_pos hvpos hB
    exact not_tendsto_atTop_of_tendsto_nhds hA (htop.congr' (hid.mono fun t ht ↦ ht.symm))
  -- a positive exponent makes the normalized `g` tend to zero, so `g⁽ᵏ⁾(x₀) = 0`
  · have h0 : Tendsto (fun τ : ℝ ↦ τ ^ ((m : ℝ) + b - k)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun τ : ℝ ↦ τ ^ ((m : ℝ) + b - k)) (𝓝 0)
          (𝓝 ((0 : ℝ) ^ ((m : ℝ) + b - k))) :=
        (Real.continuousAt_rpow_const 0 _ (Or.inr hpos.le)).tendsto
      rw [Real.zero_rpow hpos.ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun t ↦ |t - x₀| ^ ((m : ℝ) + b - k) * ‖((t - x₀) ^ m)⁻¹ • f t‖) l
        (𝓝 (0 * ‖(m ! : ℝ)⁻¹ • iteratedDeriv m f x₀‖)) :=
      (h0.comp habs).mul hB
    have hw : ‖(k ! : ℝ)⁻¹ • iteratedDeriv k g x₀‖ =
        0 * ‖(m ! : ℝ)⁻¹ • iteratedDeriv m f x₀‖ :=
      tendsto_nhds_unique hA (hmul.congr' (hid.mono fun t ht ↦ ht.symm))
    rw [zero_mul, norm_eq_zero] at hw
    exact (smul_eq_zero.1 hw).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)))

/-- **A smooth function times a power that is not an integer is smooth only if the function is
flat.** Let `f, g : ℝ → E` be smooth at `x₀`, let `b` be a real number that is not an integer,
and let `g t = |t - x₀|ᵇ • f t` along a nontrivial filter `l` that converges to `x₀` inside the
punctured line (for example `𝓝[<] x₀` or `𝓝[>] x₀`). Then every derivative of `f` vanishes at
`x₀`.

Why it matters: on the time line at the origin it shows that a factor `c` whose difference
`(c - 1) u` is smooth has `c - 1` flat (`sub_one_flat`), and
`NavierStokesR3.AxisCurl.sub_one_flat_of_smooth_force` uses it for a condition on the force.
Proof idea: strong induction on the order. If `f⁽ᵐ⁾(x₀)` were the first nonzero derivative of
`f`, then `g` would be of the exact size `|t - x₀|^(m + b)` near `x₀`. A smooth `g` whose
derivatives below order `k` vanish is of size at most `|t - x₀|ᵏ`, and of that exact size if the
`k`-th one does not vanish. Since `m + b` is not a natural number, the two cannot agree
(`step`). -/
@[answers perturbation : lemma]
theorem iteratedDeriv_factor_eq_zero {f g : ℝ → E} {x₀ b : ℝ} {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝[≠] x₀) (hb : ∀ n : ℤ, b ≠ n) (hf : ContDiffAt ℝ ∞ f x₀)
    (hg : ContDiffAt ℝ ∞ g x₀) (h : ∀ᶠ t in l, g t = |t - x₀| ^ b • f t) (m : ℕ) :
    iteratedDeriv m f x₀ = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_contra hne
    have hfm : ContDiffAt ℝ m f x₀ := hf.of_le (mod_cast le_top)
    have hgk (k : ℕ) : ContDiffAt ℝ k g x₀ := hg.of_le (mod_cast le_top)
    have hvan : ∀ k : ℕ, (k : ℝ) < m + b → iteratedDeriv k g x₀ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        intro hk
        exact (step hl hfm (hgk k) ih hne
          (fun i hi ↦ ihk i hi (((Nat.cast_lt (α := ℝ)).2 hi).trans hk)) h).2 (by linarith)
    have hlow : ∀ i < ⌈(m : ℝ) + b⌉₊, iteratedDeriv i g x₀ = 0 :=
      fun i hi ↦ hvan i (Nat.lt_ceil.1 hi)
    have hle : (m : ℝ) + b ≤ ⌈(m : ℝ) + b⌉₊ := Nat.le_ceil _
    have hneq : (m : ℝ) + b ≠ ⌈(m : ℝ) + b⌉₊ := by
      intro heq
      apply hb ((⌈(m : ℝ) + b⌉₊ : ℤ) - m)
      push_cast
      linarith
    have hlt : (m : ℝ) + b < ⌈(m : ℝ) + b⌉₊ := lt_of_le_of_ne hle hneq
    exact (step hl hfm (hgk _) ih hne hlow h).1 (by linarith)

/-! ## A function of time with a power of `1 - t` -/

/-- For `a > 0`, the power `(1 - t)^(-a)` tends to infinity as `t ↑ 1`.

Why it matters: this is the growth of the velocity at the origin as the singular time is
approached.
Proof idea: `1 - t` tends to zero from above, and a negative power tends to infinity there. -/
theorem tendsto_one_sub_rpow_neg {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ (1 - t) ^ (-a)) (𝓝[<] 1) atTop := by
  have h0 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 (mem_Iio.1 ht)
  exact (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 ha)).comp h0

section Power

variable {w : ℝ → E} {a T : ℝ} {e : E}

/-- **The difference is unbounded if the factor is not one at the singular time.** Let
`w t = (1 - t)^(-a) • e` for `T < t < 1`, with `a > 0`, `e ≠ 0` and `T < 1`. If `c` is continuous
at `1` and `c 1 ≠ 1`, then `‖(c t - 1) • w t‖` tends to infinity as `t ↑ 1`.

Why it matters: a multiple whose factor is not one at the singular time differs from the flow
by an unbounded field at the origin, so `c 1 = 1` is necessary for a bounded difference.
Proof idea: the norm is `|c t - 1| ‖e‖ (1 - t)^(-a)`. The first two factors have a positive
limit and the power tends to infinity. -/
theorem tendsto_norm_smul_atTop (ha : 0 < a) (he : e ≠ 0) (hT : T < 1)
    (ho : ∀ t : ℝ, T < t → t < 1 → w t = (1 - t) ^ (-a) • e)
    {c : ℝ → ℝ} (hc : ContinuousAt c 1) (hc1 : c 1 ≠ 1) :
    Tendsto (fun t : ℝ ↦ ‖(c t - 1) • w t‖) (𝓝[<] 1) atTop := by
  have hcl : Tendsto (fun t : ℝ ↦ |c t - 1| * ‖e‖) (𝓝[<] 1) (𝓝 (|c 1 - 1| * ‖e‖)) :=
    (((hc.tendsto.sub_const 1).abs).mul_const ‖e‖).mono_left nhdsWithin_le_nhds
  have hpos : 0 < |c 1 - 1| * ‖e‖ :=
    mul_pos (abs_pos.2 (sub_ne_zero.2 hc1)) (norm_pos_iff.2 he)
  refine (hcl.pos_mul_atTop hpos (tendsto_one_sub_rpow_neg ha)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)]
    with t ht hTt
  have ht : t < 1 := mem_Iio.1 ht
  rw [ho t (mem_Ioi.1 hTt) ht, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (sub_pos.2 ht) _)]
  ring

/-- With `w t = (1 - t)^(-a) • e` for `T < t < 1`, a function `d` with `d t = (c t - 1) • w t`
for `t < 1` close to `1` is `|t - 1|^(-a)` times `(c t - 1) • e` there. -/
private theorem eventually_eq_rpow_smul (hT : T < 1)
    (ho : ∀ t : ℝ, T < t → t < 1 → w t = (1 - t) ^ (-a) • e) {c : ℝ → ℝ} {d : ℝ → E}
    (heq : ∀ᶠ t in 𝓝[<] (1 : ℝ), d t = (c t - 1) • w t) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), d t = |t - 1| ^ (-a) • (c t - 1) • e := by
  filter_upwards [heq, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)]
    with t ht hlt hTt
  have hlt : t < 1 := mem_Iio.1 hlt
  rw [ht, ho t (mem_Ioi.1 hTt) hlt, abs_sub_comm, abs_of_pos (sub_pos.2 hlt), smul_comm]

/-- **A multiple with the same singular part: the factor.** Let `w t = (1 - t)^(-a) • e` for
`T < t < 1`, with `a` not an integer, `e ≠ 0` and `T < 1`. If `c` is smooth at `1` and a function
`d : ℝ → E` that is smooth at `1` satisfies `d t = (c t - 1) • w t` for all `t < 1` close to `1`,
then every derivative of `c - 1` vanishes at `1`.

Why it matters: this is the rigidity for one function of time;
`NavierStokesR3.RefinedProperties.sub_one_flat` applies it at the origin.
Proof idea: for `t < 1` close to `1`, `d t = |t - 1|^(-a) • (c t - 1) • e`. So
`iteratedDeriv_factor_eq_zero` with `b = -a` shows that `(c - 1) • e` is flat at `1`, and
`e ≠ 0`. -/
theorem sub_one_flat (ha : ∀ n : ℤ, a ≠ n) (he : e ≠ 0) (hT : T < 1)
    (ho : ∀ t : ℝ, T < t → t < 1 → w t = (1 - t) ^ (-a) • e)
    {c : ℝ → ℝ} (hc : ContDiffAt ℝ ∞ c 1) {d : ℝ → E} (hd : ContDiffAt ℝ ∞ d 1)
    (heq : ∀ᶠ t in 𝓝[<] (1 : ℝ), d t = (c t - 1) • w t) (m : ℕ) :
    iteratedDeriv m (fun t ↦ c t - 1) 1 = 0 := by
  have hsub : ContDiffAt ℝ ∞ (fun t : ℝ ↦ c t - 1) 1 := hc.sub contDiffAt_const
  have hfac : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (c t - 1) • e) 1 := hsub.smul contDiffAt_const
  have h := iteratedDeriv_factor_eq_zero (l := 𝓝[<] (1 : ℝ)) (b := -a) (nhdsLT_le_nhdsNE 1)
    (fun n hn ↦ ha (-n) (by rw [Int.cast_neg, ← hn, neg_neg])) hfac hd
    (eventually_eq_rpow_smul hT ho heq) m
  have hm : ContDiffAt ℝ m (fun t : ℝ ↦ c t - 1) 1 := hsub.of_le (mod_cast le_top)
  exact (smul_eq_zero.1 ((iteratedDeriv_smul_const hm e).symm.trans h)).resolve_right he

end Power

end NavierStokes.ScalarRigidity

namespace NavierStokesR3

open ProblemStatement
open NavierStokes

/-! ## The flow of Theorem 1.1 -/

/-- The coordinate vectors of space are not zero.

Why it matters: the velocity at the origin is a nonzero multiple of `e_z`.
Proof idea: a coordinate vector has norm one. -/
theorem coordinateVector_ne_zero (i : Fin 3) :
    NavierStokes.ProblemStatement.coordinateVector i ≠ 0 := by
  intro h0
  have hnorm : ‖NavierStokes.ProblemStatement.coordinateVector i‖ = 1 := by
    simp [NavierStokes.ProblemStatement.coordinateVector]
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- A field that is smooth at the singular point `(1, 0)` is smooth in time at the origin:
`t ↦ δ (t, 0)` is smooth at `1`. -/
theorem contDiffAt_origin_line {δ : VelocityField}
    (hδ : ContDiffAt ℝ ∞ δ ((1 : ℝ), (0 : ℝ^3))) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ δ (t, (0 : ℝ^3))) 1 :=
  ContDiffAt.comp (g := δ) (f := fun t : ℝ ↦ (t, (0 : ℝ^3))) (1 : ℝ) hδ
    (contDiffAt_id.prodMk contDiffAt_const)

/-- The origin formula of `RefinedProperties` with the exponent and the vector named: there are
`a` with `1/2 < a < 1`, a vector `e ≠ 0` and `T < 1` with `u (t, 0) = (1 - t)^(-a) • e` for
`T < t < 1`. Here `a = 1/2 + h` and `e = j e_z`.

Why it matters: this is the only property of the flow that the rigidity uses.
Proof idea: the origin formula of `RefinedProperties`; `0 < h ≤ 1/1000` puts `a = 1/2 + h`
strictly between `1/2` and `1`. -/
theorem RefinedProperties.origin_rpow {u f : VelocityField} {p : PressureField}
    (r : RefinedProperties u p f) :
    ∃ a : ℝ, 1 / 2 < a ∧ a < 1 ∧ ∃ e : ℝ^3, e ≠ 0 ∧ ∃ T : ℝ, T < 1 ∧
      ∀ t : ℝ, T < t → t < 1 → u (t, 0) = (1 - t) ^ (-a) • e := by
  obtain ⟨h, j, hh, hh', hj, T, hT, ho⟩ := r.origin
  refine ⟨1 / 2 + h, by linarith, by linarith,
    j • NavierStokes.ProblemStatement.coordinateVector 2,
    smul_ne_zero hj.ne' (coordinateVector_ne_zero 2), T, hT, fun t hTt ht ↦ ?_⟩
  rw [ho t hTt ht, smul_smul, mul_comm]

/-- A real number strictly between `1/2` and `1` is not an integer. -/
private theorem ne_intCast {a : ℝ} (h0 : 1 / 2 < a) (h1 : a < 1) (n : ℤ) : a ≠ n := by
  intro hn
  have h2 : (0 : ℝ) < (n : ℝ) := by
    rw [← hn]
    linarith
  have h3 : (n : ℝ) < 1 := by
    rw [← hn]
    exact h1
  have h4 : (0 : ℤ) < n := by exact_mod_cast h2
  have h5 : n < (1 : ℤ) := by exact_mod_cast h3
  omega

/-- **A multiple of the flow with the same singular part.** For fields with `RefinedProperties`:
if `c` is smooth at `1` and a field `δ` that is smooth at the singular point `(1, 0)` satisfies
`δ (t, 0) = (c t - 1) • u (t, 0)` for all `t < 1` close to `1`, then every derivative of `c - 1`
vanishes at `1`: the factor agrees with `1` to infinite order at the singular time. The equality
is asked on the time axis only; `δ` is still assumed smooth at `(1, 0)` as a field on
space-time.

Why it matters: it is the rigidity for every flow with `RefinedProperties`;
`breakdown_scalar_rigid` states it for the constructed flow.
Proof idea: `ScalarRigidity.sub_one_flat` on the time line at the origin. There the velocity is
`(1 - t)^(-a) • e` with `a` strictly between `1/2` and `1`, so `a` is not an integer. -/
theorem RefinedProperties.sub_one_flat {u f : VelocityField} {p : PressureField}
    (r : RefinedProperties u p f) {c : ℝ → ℝ} (hc : ContDiffAt ℝ ∞ c 1) {δ : VelocityField}
    (hδ : ContDiffAt ℝ ∞ δ ((1 : ℝ), (0 : ℝ^3)))
    (heq : ∀ᶠ t in 𝓝[<] (1 : ℝ), δ (t, 0) = (c t - 1) • u (t, 0)) (m : ℕ) :
    iteratedDeriv m (fun t ↦ c t - 1) 1 = 0 := by
  obtain ⟨a, ha, ha1, e, he, T, hT, ho⟩ := r.origin_rpow
  exact ScalarRigidity.sub_one_flat (w := fun t : ℝ ↦ u (t, (0 : ℝ^3))) (ne_intCast ha ha1) he
    hT ho hc (contDiffAt_origin_line hδ) heq m

/-- **Theorem 1.1 with the rigidity of multiples whose difference is smooth.** For every
viscosity `ν > 0` there are a velocity `u`, a pressure, a force and a compact set with the
properties of Theorem 1.1, no global smooth solution of bounded energy for this force,
`RefinedProperties`, and: for every function `c` that is smooth at `1` and every field `δ` that
is smooth at the singular point `(1, 0)` with `δ (t, 0) = (c(t) - 1) u (t, 0)` for all `t < 1`
close to `1`, every derivative of `c - 1` vanishes at `1`. The equality with `(c - 1) u` is
asked on the time axis only. The field `δ` is still assumed smooth at `(1, 0)` as a field on
space-time. Nothing is said about the force that `c u` needs.

Why it matters: for the constructed flow, a multiple `c(t) u` with a factor that is smooth at
the singular time differs from the flow by a field that is smooth at the singular point only
if `c - 1` is flat there. This is a statement about the velocity difference, for the witness
of this theorem, not about every flow with the properties of Theorem 1.1.
Proof idea: the fields of `breakdown_refined` and `RefinedProperties.sub_one_flat`. -/
@[answers perturbation : construction]
theorem breakdown_scalar_rigid (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      CandidateProperties ν u p f K ∧
      ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      RefinedProperties u p f ∧
      ∀ (c : ℝ → ℝ) (δ : VelocityField), ContDiffAt ℝ ∞ c 1 →
        ContDiffAt ℝ ∞ δ ((1 : ℝ), (0 : ℝ^3)) →
        (∀ᶠ t in 𝓝[<] (1 : ℝ), δ (t, 0) = (c t - 1) • u (t, 0)) →
        ∀ m : ℕ, iteratedDeriv m (fun t ↦ c t - 1) 1 = 0 := by
  obtain ⟨u, p, f, K, hc, hno, r⟩ := breakdown_refined ν hν
  exact ⟨u, p, f, K, hc, hno, r, fun c δ hcs hδ heq m ↦ r.sub_one_flat hcs hδ heq m⟩

end NavierStokesR3
