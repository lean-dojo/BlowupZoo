/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Evolution.Core.Gronwall.Absorption
public import Upstream.PDEAtlas.Analysis.Evolution.WeakStrong.CrossIdentity

/-!
# Weak-strong uniqueness for an abstract quadratic evolution equation

## Motivation

Hou, Wang and Yang (arXiv:2509.25116v3) construct infinitely many Leray–Hopf solutions with
one datum, and say that they "just miss the Prodi–Serrin condition that guarantees a unique
solution, see (1.3)" (Theorem 1, p. 1). The guarantee is the theorem of Prodi and Serrin: a
Leray–Hopf solution in `Lˢ_t L^q_x` with `3/q + 2/s ≤ 1`, `q > 3`, is the only Leray–Hopf
solution with its datum. Which properties of the Navier–Stokes equations does the proof use?
This module proves the critical case `3/q + 2/s = 1` in an abstract form; on a bounded time
interval the case `< 1` follows, and the instance for Definition 1 of the paper does that.

## The idea

It uses the structure `∂ₜ (ι u) + A u + B(u, u) = 0` with a nonnegative form `a`, a trilinear
form `b` that is skew on the constraint subspace `K`, and the critical bound. Let `u` be a weak
solution in the critical class, `v` any weak solution with the same datum, both with the
energy inequality, and `w = v - u`. The cross identity from the initial time,

`⟨ι u(t), ι v(t)⟩ = ‖u₀‖² + ∫₀ᵗ (g(u)(v) + g(v)(u))`,

and the two energy inequalities add up to

`½ ‖ι w(t)‖² + ∫₀ᵗ a(w, w) ≤ ∫₀ᵗ b(w, w, u)`,

because `b(u, u, v) + b(v, v, u) = b(w, w, u)` on `K`. The critical bound gives
`|b(w, w, u)| ≤ C ‖U‖ ‖ι w‖^{1-α} a(w, w)^{(1+α)/2}`, and the closing step (Young's inequality
and Gronwall's lemma with the integrable coefficient `‖U‖^{2/(1-α)}`) gives `ι w = 0`.

## Main results

All four have the same hypotheses on the equation: `E` second countable, the span of the test
set `𝒟` dense in `K`, the form `a` nonnegative on the diagonal, the form `b` skew on `K` and
with the critical bound for some `0 < α < 1` and `C ≥ 0`.

* `IsWeakSolution.ae_inner_eq_inner_add` (**all** pairs of a weak solution and a weak solution
  in the critical class, any two data in the closure of `ι K`, both with the energy
  inequality): the cross identity from the initial time.
* `IsWeakSolution.energy_equality` (**all** weak solutions in the critical class with the
  energy inequality and a datum in the closure of `ι K`): the energy inequality is an equality.
* `ae_norm_sub_sq_add_le` (**all** such pairs with one datum): the energy inequality of the
  difference.
* `ae_eq_of_isWeakSolution` (**all** such pairs with one datum): `ι u(t) = ι v(t)` for almost
  every `t ∈ (0, T)`.

## Relations

Uses the staged `IsWeakSolution.exists_cross_identity`,
`IsWeakSolution.exists_ae_norm_sub_le` and `ae_eq_zero_of_add_dissipation_le` (the closing
step). The instance for the Navier–Stokes equations on `ℝ³` is
`NavierStokes.WeakStrong.ae_eq_of_isWeakSolution`. The uniqueness proof does not use
`IsWeakSolution.energy_equality`: it uses the energy inequality of the solution in the
critical class, for the strong convergence to the datum and in the sum of the two
inequalities.

## What stays open

The two endpoints are not covered: `α = 1` (for the Navier–Stokes equations `q = 3`, `s = ∞`)
and `α = 0` (`q = ∞`, `s = 2`). The subcritical case, a companion in `Lˢ` with
`s > 2/(1-α)`, is not stated here; on a bounded interval it is contained in the critical
case, and the instance for Definition 1 uses that.
-/

@[expose] public section

open MeasureTheory Set Filter PDE.Analysis
open scoped Topology

namespace PDE.Analysis.Evolution.WeakStrong

set_option linter.missingDocs true

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {ι : E →L[ℝ] H} {a : E →L[ℝ] E →L[ℝ] ℝ} {b : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
  {K : Submodule ℝ E} {R : Submodule ℝ (E × X)} {𝒟 : Set E} {α C T : ℝ} {u₀ v₀ : H}
  {u v : ℝ → E} {U : ℝ → X}

/-- The dissipation `a(v - u, v - u)` of the difference of two weak solutions is integrable on
`(0, T)`. -/
theorem IsWeakSolution.integrableOn_apply_sub_self (hu : IsWeakSolution ι a b K 𝒟 T u₀ u)
    (hv : IsWeakSolution ι a b K 𝒟 T v₀ v) :
    IntegrableOn (fun s ↦ a (v s - u s) (v s - u s)) (Ioo 0 T) :=
  memLp_one_iff_integrable.1 (a.memLp_of_bilin 1 (hv.memLp_two.sub hu.memLp_two)
    (hv.memLp_two.sub hu.memLp_two))

/-- `‖ι (y - x)‖² ≤ (My + Mx)²` when `‖ι x‖ ≤ Mx` and `‖ι y‖ ≤ My`. -/
theorem norm_map_sub_sq_le {x y : E} {Mx My : ℝ} (hx : ‖ι x‖ ≤ Mx) (hy : ‖ι y‖ ≤ My) :
    ‖ι (y - x)‖ ^ 2 ≤ (My + Mx) ^ 2 := by
  rw [map_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hy hx)) 2

/-- **The cross identity from the initial time.** Let `E` be second countable and the span of
the test set `𝒟` dense in `K`. Let the form `a` be nonnegative on the diagonal, and the form
`b` skew on `K`, with the critical bound for some `0 < α < 1` and `C ≥ 0`.
Let `u` and `v` be weak solutions with the energy inequality and with data `u₀`, `v₀` in the
closure of `ι K`, and let `u` be in the critical class. Then for almost every `t ∈ (0, T)`

`⟨ι u(t), ι v(t)⟩ = ⟨u₀, v₀⟩ + ∫₀ᵗ (g(u(s))(v(s)) + g(v(s))(u(s))) ds`.

Proof: `IsWeakSolution.exists_cross_identity` between two good times `c ≤ t`, and `c → 0`:
both solutions take their data strongly (`IsWeakSolution.exists_ae_norm_sub_le`). -/
theorem IsWeakSolution.ae_inner_eq_inner_add [SecondCountableTopology E]
    (hu : IsWeakSolution ι a b K 𝒟 T u₀ u) (hv : IsWeakSolution ι a b K 𝒟 T v₀ v)
    (hdense : (K : Set E) ⊆ closure (Submodule.span ℝ 𝒟 : Set E))
    (hskew : ContinuousTrilinearForm.IsSkewInLastTwoOn b K) (ha : ∀ x, 0 ≤ a x x)
    (hu₀ : u₀ ∈ closure (ι '' (K : Set E))) (hv₀ : v₀ ∈ closure (ι '' (K : Set E)))
    (hEu : HasEnergyInequality ι a T u₀ u) (hEv : HasEnergyInequality ι a T v₀ v)
    (hbR : CriticalBound ι a b K R α C) (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hcp : IsCriticalPath R T α u U) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), inner ℝ (ι (u t)) (ι (v t)) = inner ℝ u₀ v₀ +
      ∫ s in (0 : ℝ)..t, (quadraticDual a b (u s) (v s) + quadraticDual a b (v s) (u s)) := by
  obtain ⟨hAint, hBint, L, hL, hid⟩ :=
    hu.exists_cross_identity hv hdense hskew ha hbR hα0 hα1 hC hcp
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ → ℝ,
      D = fun s ↦ quadraticDual a b (u s) (v s) + quadraticDual a b (v s) (u s) := ⟨_, rfl⟩
  have hD : IntegrableOn D (Ioo 0 T) := by
    rw [hDdef]
    exact hAint.add hBint
  rw [← hDdef] at hid
  simp only [← hDdef]
  -- both solutions take their data strongly
  have hcu : ∀ n : ℕ, ∃ δ > 0, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      t < δ → ‖ι (u t) - u₀‖ ≤ 1 / ((n : ℝ) + 1) := fun n ↦
    hu.exists_ae_norm_sub_le hdense ha hEu hu₀ (by positivity)
  have hcv : ∀ n : ℕ, ∃ δ > 0, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      t < δ → ‖ι (v t) - v₀‖ ≤ 1 / ((n : ℝ) + 1) := fun n ↦
    hv.exists_ae_norm_sub_le hdense ha hEv hv₀ (by positivity)
  choose δu hδu hδu' using hcu
  choose δv hδv hδv' using hcv
  -- the primitive of the diagonal is small near `0`
  have hDind : Integrable ((Ioo 0 T).indicator D) volume :=
    hD.integrable_indicator measurableSet_Ioo
  have hΓ0 : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, (Ioo 0 T).indicator D s) (𝓝 0) (𝓝 0) := by
    have h0 := (hDind.continuous_primitive 0).tendsto 0
    rwa [intervalIntegral.integral_same] at h0
  have hsame : ∀ t ∈ Ioo 0 T,
      ∫ s in (0 : ℝ)..t, (Ioo 0 T).indicator D s = ∫ s in (0 : ℝ)..t, D s := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsm : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
    exact indicator_of_mem hsm D
  -- the good times
  have hG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ {t | t ∈ L ∧ t ∈ Ioo 0 T ∧
      (∀ n, t < δu n → ‖ι (u t) - u₀‖ ≤ 1 / ((n : ℝ) + 1)) ∧
      ∀ n, t < δv n → ‖ι (v t) - v₀‖ ≤ 1 / ((n : ℝ) + 1)} := by
    filter_upwards [hL, ae_restrict_mem measurableSet_Ioo, ae_all_iff.mpr hδu',
      ae_all_iff.mpr hδv'] with t h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  filter_upwards [hG] with d hd
  obtain ⟨hdL, hdm, -, -⟩ := hd
  refine eq_of_abs_sub_le_all fun η hη ↦ ?_
  -- the accuracy at the small time
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (‖u₀‖ + ‖v₀‖ + 1) / η)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (‖u₀‖ + ‖v₀‖ + 1) * (1 / ((n : ℝ) + 1)) ≤ η / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hη).mp hn
    nlinarith
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hΓ0 (η / 2) (half_pos hη))
  -- a small good time
  have hδpos : 0 < min (min (δu n) (δv n)) (min δ₂ d) :=
    lt_min (lt_min (hδu n) (hδv n)) (lt_min hδ₂ hdm.1)
  have hδT : min (min (δu n) (δv n)) (min δ₂ d) ≤ T :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans hdm.2.le
  obtain ⟨c, ⟨hc0, hcδ⟩, hcL, hcm, hcu, hcv⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (by rw [Real.volume_Ioo, sub_zero]; exact (ENNReal.ofReal_pos.mpr hδpos).ne')
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hδT) hG)
  have hcd : c ≤ d := (hcδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have h1 := hid c hcL d hdL hcd
  have hεu := hcu n (hcδ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hεv := hcv n (hcδ.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hΓc : |∫ s in (0 : ℝ)..c, D s| < η / 2 := by
    have h2 := hball (y := c) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc0]
      exact hcδ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [Real.dist_eq, sub_zero, hsame c hcm] at h2
  -- the integral from `0` to `d`
  have i0c : IntervalIntegrable D volume 0 c :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hc0.le).mpr
      (hD.mono_set fun s hs ↦ ⟨hs.1, hs.2.trans_lt hcm.2⟩)
  have icd : IntervalIntegrable D volume c d :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr
      (hD.mono_set fun s hs ↦ ⟨hcm.1.trans hs.1, hs.2.trans_lt hdm.2⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals i0c icd
  -- the pairing at the small time
  have hone : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hvc : ‖ι (v c)‖ ≤ ‖v₀‖ + 1 := by
    calc ‖ι (v c)‖ = ‖v₀ + (ι (v c) - v₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v₀‖ + ‖ι (v c) - v₀‖ := norm_add_le _ _
      _ ≤ ‖v₀‖ + 1 := by linarith
  have hpc : |inner ℝ (ι (u c)) (ι (v c)) - inner ℝ u₀ v₀| ≤
      (‖u₀‖ + ‖v₀‖ + 1) * (1 / ((n : ℝ) + 1)) := by
    have e : inner ℝ (ι (u c)) (ι (v c)) - inner ℝ u₀ v₀ =
        inner ℝ (ι (u c) - u₀) (ι (v c)) + inner ℝ u₀ (ι (v c) - v₀) := by
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [e]
    calc |inner ℝ (ι (u c) - u₀) (ι (v c)) + inner ℝ u₀ (ι (v c) - v₀)|
        ≤ |inner ℝ (ι (u c) - u₀) (ι (v c))| + |inner ℝ u₀ (ι (v c) - v₀)| := abs_add_le _ _
      _ ≤ ‖ι (u c) - u₀‖ * ‖ι (v c)‖ + ‖u₀‖ * ‖ι (v c) - v₀‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ 1 / ((n : ℝ) + 1) * (‖v₀‖ + 1) + ‖u₀‖ * (1 / ((n : ℝ) + 1)) := by gcongr
      _ = (‖u₀‖ + ‖v₀‖ + 1) * (1 / ((n : ℝ) + 1)) := by ring
  have hdiff : inner ℝ (ι (u d)) (ι (v d)) - (inner ℝ u₀ v₀ + ∫ s in (0 : ℝ)..d, D s) =
      inner ℝ (ι (u c)) (ι (v c)) - inner ℝ u₀ v₀ - ∫ s in (0 : ℝ)..c, D s := by
    linarith
  rw [hdiff]
  calc |inner ℝ (ι (u c)) (ι (v c)) - inner ℝ u₀ v₀ - ∫ s in (0 : ℝ)..c, D s|
      ≤ |inner ℝ (ι (u c)) (ι (v c)) - inner ℝ u₀ v₀| + |∫ s in (0 : ℝ)..c, D s| := abs_sub _ _
    _ ≤ η / 2 + η / 2 := add_le_add (hpc.trans hn1) hΓc.le
    _ = η := by ring

/-- **The energy equality of a weak solution in the critical class.** Let the equation be as
in `IsWeakSolution.ae_inner_eq_inner_add`: `E` second countable, the span of `𝒟` dense in `K`,
`a` nonnegative on the diagonal, `b` skew on `K` and with the critical bound for
`0 < α < 1`, `C ≥ 0`. Let `u` be a weak solution in the critical class, with the energy
inequality and a datum in the closure of `ι K`. Then the energy inequality is an equality: for
almost every `t ∈ (0, T)`

`½ ‖ι u(t)‖² + ∫₀ᵗ a(u, u) = ½ ‖u₀‖²`.

Proof: the cross identity from the initial time with `v = u`, and `b(u, u, u) = 0` on `K`. -/
theorem IsWeakSolution.energy_equality [SecondCountableTopology E]
    (hu : IsWeakSolution ι a b K 𝒟 T u₀ u)
    (hdense : (K : Set E) ⊆ closure (Submodule.span ℝ 𝒟 : Set E))
    (hskew : ContinuousTrilinearForm.IsSkewInLastTwoOn b K) (ha : ∀ x, 0 ≤ a x x)
    (hu₀ : u₀ ∈ closure (ι '' (K : Set E))) (hEu : HasEnergyInequality ι a T u₀ u)
    (hbR : CriticalBound ι a b K R α C) (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hcp : IsCriticalPath R T α u U) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      2⁻¹ * ‖ι (u t)‖ ^ 2 + ∫ s in (0 : ℝ)..t, a (u s) (u s) = 2⁻¹ * ‖u₀‖ ^ 2 := by
  have hcross := hu.ae_inner_eq_inner_add hu hdense hskew ha hu₀ hu₀ hEu hEu hbR hα0 hα1 hC
    hcp
  have hident : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      quadraticDual a b (u s) (u s) + quadraticDual a b (u s) (u s) = -2 * a (u s) (u s) := by
    filter_upwards [hu.mem] with s hs
    simp only [quadraticDual_apply, hskew.diagonal_eq_zero hs (u s)]
    ring
  filter_upwards [hcross, ae_restrict_mem measurableSet_Ioo] with t ht htm
  have hsub : Ioc 0 t ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt htm.2⟩
  have e : ∫ s in (0 : ℝ)..t, (quadraticDual a b (u s) (u s) + quadraticDual a b (u s) (u s)) =
      -2 * ∫ s in (0 : ℝ)..t, a (u s) (u s) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le htm.1.le,
      intervalIntegral.integral_of_le htm.1.le]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hident)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, e] at ht
  linarith

/-- For a form `b` that is skew on the constraint subspace `K`, and `x, y ∈ K`,
`a(y, y) + a(x, x) + g(x)(y) + g(y)(x) = a(w, w) - b(w, w, x)` with `w = y - x`. The trilinear
part is PDEAtlas's `IsSkewInLastTwo.quadratic_difference`, here on a submodule. -/
theorem apply_add_quadraticDual_eq (hskew : ContinuousTrilinearForm.IsSkewInLastTwoOn b K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    a y y + a x x + (quadraticDual a b x y + quadraticDual a b y x) =
      a (y - x) (y - x) - b (y - x) (y - x) x := by
  have h1 : b y x x = 0 := hskew.diagonal_eq_zero hy x
  have h2 : b x x x = 0 := hskew.diagonal_eq_zero hx x
  have h3 : b x y x = -b x x y := hskew x hx y x
  simp only [quadraticDual_apply, map_sub, sub_apply]
  linarith

/-- **The energy inequality of the difference.** Let the equation be as in
`IsWeakSolution.ae_inner_eq_inner_add`: `E` second countable, the span of `𝒟` dense in `K`,
`a` nonnegative on the diagonal, `b` skew on `K` and with the critical bound for
`0 < α < 1`, `C ≥ 0`. Let `u` and `v` be weak solutions with the same datum `u₀` in the
closure of `ι K`, both with the energy inequality, and let `u` be in the critical class with
companion `U`. Then, with `w = v - u`, for almost every `t ∈ (0, T)`

`‖ι w(t)‖² + 2 ∫₀ᵗ a(w, w) ≤ 2 C ∫₀ᵗ ‖U‖ (‖ι w‖²)^{(1-α)/2} a(w, w)^{(1+α)/2}`.

Proof: add the two energy inequalities and subtract twice the cross identity. On `K` the
integrands combine to `a(w, w) - b(w, w, u)`, and the critical bound estimates
`b(w, w, u)`. -/
theorem ae_norm_sub_sq_add_le [SecondCountableTopology E]
    (hu : IsWeakSolution ι a b K 𝒟 T u₀ u) (hv : IsWeakSolution ι a b K 𝒟 T u₀ v)
    (hdense : (K : Set E) ⊆ closure (Submodule.span ℝ 𝒟 : Set E))
    (hskew : ContinuousTrilinearForm.IsSkewInLastTwoOn b K) (ha : ∀ x, 0 ≤ a x x)
    (hu₀ : u₀ ∈ closure (ι '' (K : Set E)))
    (hEu : HasEnergyInequality ι a T u₀ u) (hEv : HasEnergyInequality ι a T u₀ v)
    (hbR : CriticalBound ι a b K R α C) (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hcp : IsCriticalPath R T α u U) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖ι (v t - u t)‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..t, a (v s - u s) (v s - u s) ≤
        2 * C * ∫ s in (0 : ℝ)..t, ‖U s‖ * (‖ι (v s - u s)‖ ^ 2) ^ ((1 - α) / 2) *
          a (v s - u s) (v s - u s) ^ ((1 + α) / 2) := by
  have h1α : 0 < 1 - α := by linarith
  obtain ⟨hAint, hBint, -⟩ := hu.exists_cross_identity hv hdense hskew ha hbR hα0 hα1 hC hcp
  have hcross := hu.ae_inner_eq_inner_add hv hdense hskew ha hu₀ hu₀ hEu hEv hbR hα0 hα1 hC
    hcp
  obtain ⟨Mu, hMu⟩ := hu.bound
  obtain ⟨Mv, hMv⟩ := hv.bound
  have hwm : AEStronglyMeasurable (fun s ↦ v s - u s) (volume.restrict (Ioo 0 T)) :=
    hv.aestronglyMeasurable.sub hu.aestronglyMeasurable
  -- integrability on `(0, T)`
  have iav := hv.integrableOn_apply_self
  have iau := hu.integrableOn_apply_self
  have iw := hu.integrableOn_apply_sub_self hv
  -- the identity of the integrands
  have hident : ∀ᵐ s ∂volume.restrict (Ioo 0 T), a (v s) (v s) + a (u s) (u s) +
      (quadraticDual a b (u s) (v s) + quadraticDual a b (v s) (u s)) =
        a (v s - u s) (v s - u s) - b (v s - u s) (v s - u s) (u s) := by
    filter_upwards [hu.mem, hv.mem] with s h1 h2 using apply_add_quadraticDual_eq hskew h1 h2
  have isum : IntegrableOn (fun s ↦ a (v s) (v s) + a (u s) (u s) +
      (quadraticDual a b (u s) (v s) + quadraticDual a b (v s) (u s))) (Ioo 0 T) :=
    (iav.add iau).add (hAint.add hBint)
  have ib : IntegrableOn (fun s ↦ b (v s - u s) (v s - u s) (u s)) (Ioo 0 T) := by
    refine (iw.sub isum).congr ?_
    filter_upwards [hident] with s hs
    simp only [Pi.sub_apply, hs]
    ring
  -- the right side: measurable, bounded by the critical bound, integrable
  have hym : AEStronglyMeasurable (fun s ↦ ‖ι (v s - u s)‖ ^ 2) (volume.restrict (Ioo 0 T)) :=
    (ι.continuous.comp_aestronglyMeasurable hwm).norm.pow 2
  have hFm : AEStronglyMeasurable (fun s ↦ ‖U s‖ * (‖ι (v s - u s)‖ ^ 2) ^ ((1 - α) / 2) *
      a (v s - u s) (v s - u s) ^ ((1 + α) / 2)) (volume.restrict (Ioo 0 T)) :=
    (hcp.aestronglyMeasurable.norm.mul
      ((Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable hym)).mul
      ((Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
        iw.aestronglyMeasurable)
  have iF : IntegrableOn (fun s ↦ ‖U s‖ * (‖ι (v s - u s)‖ ^ 2) ^ ((1 - α) / 2) *
      a (v s - u s) (v s - u s) ^ ((1 + α) / 2)) (Ioo 0 T) := by
    refine (((hcp.integrable_rpow.add iw).const_mul
      (((Mv + Mu) ^ 2) ^ ((1 - α) / 2)))).mono' hFm ?_
    filter_upwards [hMu, hMv] with s h1 h2
    have hy : ‖ι (v s - u s)‖ ^ 2 ≤ (Mv + Mu) ^ 2 := norm_map_sub_sq_le h1 h2
    have hyp : (‖ι (v s - u s)‖ ^ 2) ^ ((1 - α) / 2) ≤ ((Mv + Mu) ^ 2) ^ ((1 - α) / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) hy (by positivity)
    have hY := Real.mul_rpow_half_le hα0 hα1 (norm_nonneg (U s)) (ha (v s - u s))
    have h4 : 0 ≤ (‖ι (v s - u s)‖ ^ 2) ^ ((1 - α) / 2) := Real.rpow_nonneg (sq_nonneg _) _
    have h5 : 0 ≤ a (v s - u s) (v s - u s) ^ ((1 + α) / 2) := Real.rpow_nonneg (ha _) _
    have h6 : 0 ≤ ‖U s‖ * a (v s - u s) (v s - u s) ^ ((1 + α) / 2) :=
      mul_nonneg (norm_nonneg _) h5
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) h4) h5)]
    calc ‖U s‖ * (‖ι (v s - u s)‖ ^ 2) ^ ((1 - α) / 2) *
          a (v s - u s) (v s - u s) ^ ((1 + α) / 2)
        = (‖ι (v s - u s)‖ ^ 2) ^ ((1 - α) / 2) *
          (‖U s‖ * a (v s - u s) (v s - u s) ^ ((1 + α) / 2)) := by ring
      _ ≤ ((Mv + Mu) ^ 2) ^ ((1 - α) / 2) *
          (‖U s‖ ^ (2 / (1 - α)) + a (v s - u s) (v s - u s)) :=
          mul_le_mul hyp hY h6 (Real.rpow_nonneg (sq_nonneg _) _)
  have hbound : ∀ᵐ s ∂volume.restrict (Ioo 0 T), b (v s - u s) (v s - u s) (u s) ≤
      C * (‖U s‖ * (‖ι (v s - u s)‖ ^ 2) ^ ((1 - α) / 2) *
        a (v s - u s) (v s - u s) ^ ((1 + α) / 2)) := by
    filter_upwards [hu.mem, hv.mem, hcp.rel] with s h1 h2 h3
    have hw : v s - u s ∈ K := K.sub_mem h2 h1
    have h4 := hbR (u s, U s) h3 (v s - u s) hw (v s - u s) hw
    have e1 : √(a (v s - u s) (v s - u s)) ^ α * √(a (v s - u s) (v s - u s)) =
        a (v s - u s) (v s - u s) ^ ((1 + α) / 2) := by
      rw [← Real.rpow_add_one' (Real.sqrt_nonneg _) (by linarith),
        ← Real.rpow_div_two_eq_sqrt _ (ha _), add_comm α 1]
    have e2 : (‖ι (v s - u s)‖ ^ 2) ^ ((1 - α) / 2) = ‖ι (v s - u s)‖ ^ (1 - α) := by
      rw [Real.rpow_div_two_eq_sqrt _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    rw [mul_assoc (C * ‖U s‖ * ‖ι (v s - u s)‖ ^ (1 - α)), e1, ← e2] at h4
    calc b (v s - u s) (v s - u s) (u s) ≤ |b (v s - u s) (v s - u s) (u s)| := le_abs_self _
      _ ≤ C * ‖U s‖ * (‖ι (v s - u s)‖ ^ 2) ^ ((1 - α) / 2) *
          a (v s - u s) (v s - u s) ^ ((1 + α) / 2) := h4
      _ = C * (‖U s‖ * (‖ι (v s - u s)‖ ^ 2) ^ ((1 - α) / 2) *
          a (v s - u s) (v s - u s) ^ ((1 + α) / 2)) := by ring
  -- at a good time
  filter_upwards [hcross, hEu, hEv, ae_restrict_mem measurableSet_Ioo] with t hct hEut hEvt htm
  have hsub : Ioc 0 t ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt htm.2⟩
  have ii : ∀ {f : ℝ → ℝ}, IntegrableOn f (Ioo 0 T) → IntervalIntegrable f volume 0 t :=
    fun hf ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le htm.1.le).mpr (hf.mono_set hsub)
  have e1 : ‖ι (v t - u t)‖ ^ 2 =
      ‖ι (v t)‖ ^ 2 - 2 * inner ℝ (ι (u t)) (ι (v t)) + ‖ι (u t)‖ ^ 2 := by
    rw [map_sub, norm_sub_sq_real, real_inner_comm]
  have e2 : ∫ s in (0 : ℝ)..t, (a (v s) (v s) + a (u s) (u s) +
      (quadraticDual a b (u s) (v s) + quadraticDual a b (v s) (u s))) =
      (∫ s in (0 : ℝ)..t, a (v s) (v s)) + (∫ s in (0 : ℝ)..t, a (u s) (u s)) +
        ∫ s in (0 : ℝ)..t, (quadraticDual a b (u s) (v s) + quadraticDual a b (v s) (u s)) := by
    have i₁ : IntervalIntegrable (fun s ↦ a (v s) (v s) + a (u s) (u s)) volume 0 t :=
      ii (iav.add iau)
    have i₂ : IntervalIntegrable (fun s ↦ quadraticDual a b (u s) (v s) +
        quadraticDual a b (v s) (u s)) volume 0 t := ii (hAint.add hBint)
    rw [intervalIntegral.integral_add i₁ i₂, intervalIntegral.integral_add (ii iav) (ii iau)]
  have e3 : ∫ s in (0 : ℝ)..t, (a (v s) (v s) + a (u s) (u s) +
      (quadraticDual a b (u s) (v s) + quadraticDual a b (v s) (u s))) =
      (∫ s in (0 : ℝ)..t, a (v s - u s) (v s - u s)) -
        ∫ s in (0 : ℝ)..t, b (v s - u s) (v s - u s) (u s) := by
    rw [← intervalIntegral.integral_sub (ii iw) (ii ib),
      intervalIntegral.integral_of_le htm.1.le, intervalIntegral.integral_of_le htm.1.le]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hident)
  have e4 : ∫ s in (0 : ℝ)..t, b (v s - u s) (v s - u s) (u s) ≤
      C * ∫ s in (0 : ℝ)..t, ‖U s‖ * (‖ι (v s - u s)‖ ^ 2) ^ ((1 - α) / 2) *
        a (v s - u s) (v s - u s) ^ ((1 + α) / 2) := by
    have iCF : IntegrableOn (fun s ↦ C * (‖U s‖ * (‖ι (v s - u s)‖ ^ 2) ^ ((1 - α) / 2) *
        a (v s - u s) (v s - u s) ^ ((1 + α) / 2))) (Ioo 0 T) := iF.const_mul C
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le htm.1.le,
      intervalIntegral.integral_of_le htm.1.le]
    exact setIntegral_mono_ae_restrict (ib.mono_set hsub) (iCF.mono_set hsub)
      (ae_restrict_of_ae_restrict_of_subset hsub hbound)
  rw [real_inner_self_eq_norm_sq] at hct
  nlinarith

/-- **Weak-strong uniqueness.** Let `E` be second countable and let the span of the test set
`𝒟` be dense in the constraint subspace `K`. Let the form `a` be nonnegative on the diagonal.
Let the form `b` be skew on `K`, with the critical bound for some
`0 < α < 1` and `C ≥ 0`. Let `u` and `v` be weak solutions of
`∂ₜ (ι u) + A u + B(u, u) = 0` on `(0, T)` with the same datum `u₀` in the closure of `ι K`,
both with the energy inequality, and let `u` be in the critical class. Then
`ι u(t) = ι v(t)` for almost every `t ∈ (0, T)`.

Why it matters: for the Navier–Stokes equations this is the uniqueness theorem of Prodi and
Serrin, the condition (1.3) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 2), with
`3/q + 2/s = 1`. The density of the span of `𝒟` cannot be dropped: with `𝒟 = ∅` the weak form
says nothing.

Proof: `ae_norm_sub_sq_add_le` and the closing step `ae_eq_zero_of_add_dissipation_le`. -/
theorem ae_eq_of_isWeakSolution [SecondCountableTopology E]
    (hu : IsWeakSolution ι a b K 𝒟 T u₀ u) (hv : IsWeakSolution ι a b K 𝒟 T u₀ v)
    (hdense : (K : Set E) ⊆ closure (Submodule.span ℝ 𝒟 : Set E))
    (hskew : ContinuousTrilinearForm.IsSkewInLastTwoOn b K) (ha : ∀ x, 0 ≤ a x x)
    (hu₀ : u₀ ∈ closure (ι '' (K : Set E)))
    (hEu : HasEnergyInequality ι a T u₀ u) (hEv : HasEnergyInequality ι a T u₀ v)
    (hbR : CriticalBound ι a b K R α C) (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hcp : IsCriticalPath R T α u U) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ι (u t) = ι (v t) := by
  have hIoc : volume.restrict (Ioc 0 T) = volume.restrict (Ioo 0 T) :=
    (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm
  obtain ⟨Mu, hMu⟩ := hu.bound
  obtain ⟨Mv, hMv⟩ := hv.bound
  have hwm : AEStronglyMeasurable (fun s ↦ v s - u s) (volume.restrict (Ioo 0 T)) :=
    hv.aestronglyMeasurable.sub hu.aestronglyMeasurable
  have hym : AEStronglyMeasurable (fun s ↦ ‖ι (v s - u s)‖ ^ 2) (volume.restrict (Ioo 0 T)) :=
    (ι.continuous.comp_aestronglyMeasurable hwm).norm.pow 2
  have hDint := hu.integrableOn_apply_sub_self hv
  have hyM : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖ι (v t - u t)‖ ^ 2 ≤ (Mv + Mu) ^ 2 := by
    filter_upwards [hMu, hMv] with s h1 h2 using norm_map_sub_sq_le h1 h2
  have hDint' : IntegrableOn (fun s ↦ a (v s - u s) (v s - u s)) (Ioc 0 T) := by
    rw [IntegrableOn, hIoc]
    exact hDint
  have hUint' : IntegrableOn (fun t ↦ ‖U t‖ ^ (2 / (1 - α))) (Ioc 0 T) := by
    rw [IntegrableOn, hIoc]
    exact hcp.integrable_rpow
  have key := ae_eq_zero_of_add_dissipation_le (y := fun t ↦ ‖ι (v t - u t)‖ ^ 2)
    (D := fun s ↦ a (v s - u s) (v s - u s)) (K := fun s ↦ ‖U s‖) (T := T) hα0 hα1 hC
    (hIoc ▸ hym) (hIoc ▸ Eventually.of_forall fun t ↦ sq_nonneg _) (hIoc ▸ hyM)
    (hIoc ▸ Eventually.of_forall fun s ↦ ha _) hDint'
    (hIoc ▸ hcp.aestronglyMeasurable.norm) (hIoc ▸ Eventually.of_forall fun s ↦ norm_nonneg _)
    hUint'
    (hIoc ▸ ae_norm_sub_sq_add_le hu hv hdense hskew ha hu₀ hEu hEv hbR hα0 hα1 hC hcp)
  rw [hIoc] at key
  filter_upwards [key] with t ht
  have h0 : ι (v t - u t) = 0 := by
    rw [← norm_eq_zero]
    exact pow_eq_zero_iff two_ne_zero |>.mp ht
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

end PDE.Analysis.Evolution.WeakStrong
