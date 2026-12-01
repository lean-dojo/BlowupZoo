/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.SphericalBessel.Uniqueness
public import PDE.Analysis.SpecialFunctions.SphericalBessel.Zeros
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Topology.Compactness.Compact

/-!
# The positive zeros of a spherical Bessel function form an increasing sequence

## Motivation

Lemma 5 of Hou, Wang and Yang starts with "let `0 = β_{l,0} < β_{l,1} < β_{l,2} < ⋯` denote the
zeros of `J_{l+1/2}`". Is there such a sequence, that is, can the positive zeros of `j_l` be
listed in increasing order by the natural numbers?

## The idea

A set of real numbers can be listed as `β 0 < β 1 < ⋯` when it is infinite and has finitely
many points below every bound: take the least point, then the least point above it, and
so on; a point that the list misses would lie above the whole list, and then infinitely many
points would lie below it. The zeros of `j_l` have both properties. They are finitely many below
every bound because `j_l` is analytic and not identically zero, so its zeros cannot accumulate.
They are infinitely many by induction on `l`: `j_0 = sin x / x` vanishes at the multiples of
`π`, and between two positive zeros of `j_l` there is a zero of `j_{l+1}`, by Rolle's theorem
for `j_l / x^l`, whose derivative is `-j_{l+1} / x^l`.

## Main results

* `Set.exists_strictMono_range_eq` (all sets of reals): an infinite set with finitely many points
  below every bound is the range of a strictly increasing sequence.
* `AnalyticOnNhd.finite_zeros_inter_of_isCompact` (all analytic functions of one variable):
  finitely many zeros in a compact subset of a preconnected domain, unless the function vanishes
  identically.
* `exists_sphericalBesselJ_succ_eq_zero` (all `l`): between two positive zeros of `j_l` there is
  a zero of `j_{l+1}`.
* `exists_gt_sphericalBesselJ_eq_zero`, `infinite_sphericalBesselJ_zeros`,
  `finite_sphericalBesselJ_zeros_inter_Iic` (all `l`): zeros beyond every bound, infinitely many,
  finitely many below every bound.
* `exists_strictMono_range_eq_sphericalBesselJ_zeros` (all `l`): the positive zeros of `j_l` are
  the range of a strictly increasing sequence.

## Relations

The interlacing uses `hasDerivAt_reducedSphericalBesselJ` of LeanPDE, and the finiteness uses
`analyticOnNhd_sphericalBesselJ` and `exists_sphericalBesselJ_pos` with Mathlib's principle of
isolated zeros. `NavierStokes.Nonuniqueness.Exact.Ball.exists_strictMono_range_eq_besselZeros`
and `exists_strictMono_range_eq_breakpoints` use the last result to show that the sequences
`β_{l,j}` and `β̃_{l,j}` in the premises of Lemma 5 exist.

## What stays open

Only half of the interlacing is proved: a zero of `j_{l+1}` between two zeros of `j_l`, not
that there is exactly one. No spacing of the zeros (for instance that consecutive zeros are more
than `π` apart) is proved here.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3), Lemma 5, p. 63.
-/

@[expose] public section

open Set Filter Topology

/-- **An infinite set of reals with finitely many points below every bound is the range of an
increasing sequence.** If `S ⊆ ℝ` is infinite and has finitely many points below every bound,
then `S = {β 0 < β 1 < ⋯}` for a strictly increasing `β : ℕ → ℝ`. The proof uses only the order
of `ℝ`. -/
theorem Set.exists_strictMono_range_eq {S : Set ℝ} (hinf : S.Infinite)
    (hfin : ∀ M, (S ∩ Iic M).Finite) : ∃ β : ℕ → ℝ, StrictMono β ∧ range β = S := by
  -- every nonempty subset of `S` has a least element
  have hleast : ∀ T ⊆ S, T.Nonempty → ∃ m, IsLeast T m := by
    rintro T hT ⟨t, ht⟩
    obtain ⟨m, hm, hmin⟩ := Set.exists_min_image (T ∩ Iic t) id
      ((hfin t).subset (inter_subset_inter_left _ hT)) ⟨t, ht, le_rfl⟩
    exact ⟨m, hm.1, fun x hx ↦ (le_total x t).elim (fun h ↦ hmin x ⟨hx, h⟩) fun h ↦ hm.2.trans h⟩
  -- beyond every point there is a point of `S`
  have hbeyond : ∀ x, (S ∩ Ioi x).Nonempty := by
    intro x
    by_contra h
    refine hinf ((hfin x).subset fun s hs ↦ ⟨hs, not_lt.mp fun hlt ↦ h ⟨s, hs, hlt⟩⟩)
  choose next hnext using fun x ↦ hleast (S ∩ Ioi x) inter_subset_left (hbeyond x)
  obtain ⟨b, hb⟩ := hleast S subset_rfl hinf.nonempty
  let β : ℕ → ℝ := fun n ↦ Nat.rec b (fun _ y ↦ next y) n
  have hmem : ∀ n, β n ∈ S := by
    rintro (_ | n)
    · exact hb.1
    · exact (hnext (β n)).1.1
  have hmono : StrictMono β := strictMono_nat_of_lt_succ fun n ↦ (hnext (β n)).1.2
  refine ⟨β, hmono, Subset.antisymm (range_subset_iff.mpr hmem) fun s hs ↦ ?_⟩
  -- a point of `S` outside the range would lie above the whole sequence
  by_contra hns
  have hall : ∀ n, β n < s := by
    intro n
    induction n with
    | zero => exact lt_of_le_of_ne (hb.2 hs) fun h ↦ hns ⟨0, h⟩
    | succ n ih => exact lt_of_le_of_ne ((hnext (β n)).2 ⟨hs, ih⟩) fun h ↦ hns ⟨n + 1, h⟩
  exact (Set.infinite_range_of_injective hmono.injective).mono
    (range_subset_iff.mpr fun n ↦ (⟨hmem n, (hall n).le⟩ : β n ∈ S ∩ Iic s)) (hfin s)

/-- **Finitely many zeros on a compact set.** A function that is analytic on a preconnected set
`U` and not identically zero there has finitely many zeros in every compact subset of `U`. -/
theorem AnalyticOnNhd.finite_zeros_inter_of_isCompact {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {U K : Set 𝕜}
    (hf : AnalyticOnNhd 𝕜 f U) (hU : IsPreconnected U) (hne : ∃ x ∈ U, f x ≠ 0)
    (hK : IsCompact K) (hKU : K ⊆ U) : (K ∩ {x | f x = 0}).Finite := by
  by_contra hinf
  obtain ⟨x, hxK, hx⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf hK inter_subset_left
  obtain ⟨y, hyU, hy⟩ := hne
  exact hy (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hU (hKU hxK)
    ((accPt_iff_frequently_nhdsNE.mp hx).mono fun _ h ↦ h.2) hyU)

namespace PDE.Analysis.SpecialFunctions

/-- **Interlacing.** Between two positive zeros of `j_l` there is a zero of `j_{l+1}`: by Rolle's
theorem for `g_l = j_l / x^l`, whose derivative is `-x g_{l+1}`. -/
theorem exists_sphericalBesselJ_succ_eq_zero {l : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hja : sphericalBesselJ l a = 0) (hjb : sphericalBesselJ l b = 0) :
    ∃ c ∈ Ioo a b, sphericalBesselJ (l + 1) c = 0 := by
  have hg : ∀ {x : ℝ}, 0 < x → sphericalBesselJ l x = 0 → reducedSphericalBesselJ l x = 0 :=
    fun hx h ↦ (mul_eq_zero.mp (sphericalBesselJ_eq_pow_mul l _ ▸ h)).resolve_left
      (pow_ne_zero l hx.ne')
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hab
    (differentiable_reducedSphericalBesselJ l).continuous.continuousOn
    ((hg ha hja).trans (hg (ha.trans hab) hjb).symm)
    fun x _ ↦ hasDerivAt_reducedSphericalBesselJ l x
  refine ⟨c, hc, ?_⟩
  rw [sphericalBesselJ_eq_pow_mul,
    (mul_eq_zero.mp hc0).resolve_left (neg_ne_zero.mpr (ha.trans hc.1).ne'), mul_zero]

/-- Beyond every bound `j_l` has a zero: `j_0 = sin x / x` vanishes at the multiples of `π`, and
the zeros of `j_{l+1}` interlace those of `j_l`. -/
theorem exists_gt_sphericalBesselJ_eq_zero (l : ℕ) (M : ℝ) :
    ∃ x, M < x ∧ 0 < x ∧ sphericalBesselJ l x = 0 := by
  induction l generalizing M with
  | zero =>
    obtain ⟨n, hn⟩ := exists_nat_gt (max M 0)
    have hn0 : (0 : ℝ) < n := (le_max_right M 0).trans_lt hn
    have hx : (n : ℝ) < n * Real.pi := by nlinarith [Real.two_le_pi]
    refine ⟨n * Real.pi, ((le_max_left M 0).trans_lt hn).trans hx, hn0.trans hx, ?_⟩
    rw [sphericalBesselJ_zero_eq (hn0.trans hx).ne', Real.sin_nat_mul_pi, zero_div]
  | succ l ih =>
    obtain ⟨a, hMa, ha, hja⟩ := ih M
    obtain ⟨b, hab, -, hjb⟩ := ih a
    obtain ⟨c, hc, hjc⟩ := exists_sphericalBesselJ_succ_eq_zero ha hab hja hjb
    exact ⟨c, hMa.trans hc.1, ha.trans hc.1, hjc⟩

/-- `j_l` has infinitely many positive zeros. -/
theorem infinite_sphericalBesselJ_zeros (l : ℕ) :
    {x : ℝ | 0 < x ∧ sphericalBesselJ l x = 0}.Infinite :=
  Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ ↦ by
    obtain ⟨x, hMx, hx, hjx⟩ := exists_gt_sphericalBesselJ_eq_zero l M
    exact (hM ⟨hx, hjx⟩).not_gt hMx

/-- `j_l` has finitely many positive zeros below every bound: it is analytic and not identically
zero. -/
theorem finite_sphericalBesselJ_zeros_inter_Iic (l : ℕ) (M : ℝ) :
    ({x : ℝ | 0 < x ∧ sphericalBesselJ l x = 0} ∩ Iic M).Finite := by
  obtain ⟨δ, hδ, hpos⟩ := exists_sphericalBesselJ_pos l
  refine ((analyticOnNhd_sphericalBesselJ l).finite_zeros_inter_of_isCompact isPreconnected_univ
    ⟨δ / 2, mem_univ _, (hpos _ ⟨by positivity, by linarith⟩).ne'⟩ (isCompact_Icc (a := 0) (b := M))
    (subset_univ _)).subset fun x hx ↦ ⟨⟨hx.1.1.le, hx.2⟩, hx.1.2⟩

/-- **The positive zeros of `j_l` as an increasing sequence**: they are `z 0 < z 1 < ⋯` for a
strictly increasing `z : ℕ → ℝ`, for every `l`. -/
theorem exists_strictMono_range_eq_sphericalBesselJ_zeros (l : ℕ) :
    ∃ z : ℕ → ℝ, StrictMono z ∧ range z = {x : ℝ | 0 < x ∧ sphericalBesselJ l x = 0} :=
  Set.exists_strictMono_range_eq (infinite_sphericalBesselJ_zeros l)
    (finite_sphericalBesselJ_zeros_inter_Iic l)

end PDE.Analysis.SpecialFunctions
