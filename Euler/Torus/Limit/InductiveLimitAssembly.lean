/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveLimitAssembly.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Limit.OffOriginLimits
public import Euler.Torus.Limit.UniformSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The limit velocity and the convergence of its spatial derivatives

The stages `U n` converge uniformly on `[0, T] × ℝ³` if each increment is an oscillation `O (n+1)`
plus a remainder, both at most `1/freq (n+1)`, where `freq 0 ≥ 2` and `freq n ^ 2 ≤ freq (n+1)`.
`TorusEuler.exists_inductive_velocity_limit_and_spatial_jets` gives the limit `w`, with uniform
convergence of all spatial derivatives on each `I × s` where the late oscillations vanish.
Derivatives of the remainder up to an order `q (n+1) → ∞` must obey the same bound.
`Euler.Torus.Limit.PeriodicEulerLimit` and `Euler.Torus.Limit.InductiveStages` use it,
before `T` and off the lattice.

## Motivation

Do the stages of the induction converge, and where do their spatial derivatives converge? The
increment estimates (7.4) of Theorem 7.1 hold on the common closed time interval `[0, T]`. This
module derives from them the limit velocity and the convergence of all spatial derivatives in
the two situations of Section 8 of the paper: on `[0, S]` for `S < T`, which is the convergence in
Proposition 8.1, and up to the final time `T` on compact sets away from the lattice, which is the
spatial part of Proposition 8.4. The second gives the limits of the velocity away from the
singular point in Theorem 1.1.
Question `euler-singular-time` of the site.

## The idea

The frequencies satisfy `λ₀ ≥ 2` and `λ_{n+1} ≥ λ_n²`, so the tail `∑_{k ≥ 0} 1/λ_{j+k}` is at
most `2/λ_j`. By (7.4) the increment `U_{n+1} - U_n` is the oscillation `O_{n+1}` plus a
remainder, each at most `1/λ_{n+1}` in the sup norm on `[0, T] × ℝ³`. So the stages converge
uniformly to a continuous field `w`.

The oscillation is not small in `C^m`, so the derivatives need not converge everywhere. But on a
set of times `I` and an open set `s` of space where `O_{n+1}` vanishes for all large `n`, the
derivatives of order `m` of the increment are those of the remainder, and (7.4) bounds them by
`1/λ_{n+1}` as soon as the order `q_{n+1}` of the step is at least `m`. There the derivatives of
every order converge uniformly, the limits are the derivatives of `w`, and they are continuous in
time and space.

Two such sets occur. Before the final time: the oscillation `O_n` vanishes on `[0, t_n]` and
`t_n → T`, so all late oscillations vanish on `[0, S] × ℝ³` for `S < T`. Away from the lattice:
the supports of the oscillations lie in balls about the lattice points whose radii tend to zero,
so all late oscillations vanish on a neighbourhood of a given compact set `K` that avoids the
lattice, at all times of `[0, T]`. In the second case the derivatives of `w` are continuous on
`[0, T] × K`, hence uniformly continuous, and they converge uniformly on `K` as `t ↑ T`.

## Main results

* **lemma** `TorusEuler.reciprocal_inductive_frequency_tail`: for every real sequence with
  `freq 0 ≥ 2` and `freq n ^ 2 ≤ freq (n + 1)`, the series `∑_k 1/freq (j + k)` converges and its
  sum is at most `2/freq j`.
* **family** `TorusEuler.exists_inductive_velocity_limit_and_spatial_jets`: let the stages `U n`
  be smooth on `[0, slab n] × ℝ³` with `T ≤ slab n`, `T > 0`, let the frequencies be as above
  and the orders `q n` tend to infinity, and let `‖O (n+1)‖ ≤ 1/freq (n+1)` and
  `‖D^m (U (n+1) - U n - O (n+1))‖ ≤ 1/freq (n+1)` for `m ≤ q (n+1)` on `[0, slab (n+1)] × ℝ³`.
  Then there is `w`, continuous on `[0, T] × ℝ³`, with `U n → w` uniformly there. For every
  `I ⊆ [0, T]` and every open `s` on which the oscillations vanish from some index on, at all
  times of `I`: `w t` is smooth on `s` for `t ∈ I`, and for every `m` the derivatives of order `m`
  of the stages converge to those of `w` uniformly on `I × s`, with error at most `2/freq (n+1)`
  for large `n`, and the limit is continuous on `I × s`.
* **family** `TorusEuler.inductive_oscillations_eventually_zero_on_prefix`: if `O n` vanishes on
  `[0, activation n]` for `n ≥ 2` and `activation n → T`, then for `S < T` all late oscillations
  vanish on `[0, S] × ℝ³`.
* **family** `TorusEuler.inductive_oscillations_eventually_zero_near_offOrigin_compact`: if on
  `[0, T]` the support of `O (n+1)` lies within `radius n` of the lattice and `radius n → 0`,
  then every compact `K` in the complement of the lattice has an open neighbourhood in that
  complement on which all late oscillations vanish at all times of `[0, T]`.
* **family** `TorusEuler.hasOffOriginLimits_of_inductive_velocity_jets`: under the same support
  hypothesis, if `w T` is smooth and the derivatives of `w` are continuous on `[0, T] × s` for
  every open `s` on which the oscillations vanish from some index on, then
  `HasOffOriginLimits T w` holds: `w t` converges to `w T` with all derivatives, uniformly on
  compact sets away from the lattice, as `t ↑ T`.
* **lemma** `TorusEuler.stage_spatial_jets_of_joint_smoothness`: a field that is smooth in
  `(t, x)` on `[0, S] × ℝ³`, `S > 0`, has smooth time slices on `[0, S]`, and each of its spatial
  derivatives is continuous in `(t, x)` on `[0, S] × ℝ³`.

## Relations

The limits are built with `TorusEuler.exists_uniformLimit_of_summable_increments` and
`TorusEuler.exists_continuousOn_uniformLimit_of_summable_increments`
(`Euler.Torus.Limit.UniformSeries`). The derivatives of the limit are identified by
`TorusEuler.contDiffOn_slice_of_uniform_spatial_derivatives` (`Euler.Torus.Limit.Derivatives`).
The neighbourhood of a compact set and the limit at the final time are
`TorusEuler.exists_offOrigin_compact_neighborhood` and
`TorusEuler.tendstoUniformlyOn_terminal_of_continuousOn` (`Euler.Torus.Limit.OffOriginLimits`).

`TorusEuler.exists_inductive_periodicEulerProjectedLimit` (`Euler.Torus.Limit.PeriodicEulerLimit`)
uses the limit on the sets `[0, S] × ℝ³` to pass to the limit in the equation.
`TorusEuler.inductiveEuler_terminal_trace_of_stage_limits`
(`Euler.Torus.Limit.InductiveStages`) uses it near compact sets away from the
lattice, with `hasOffOriginLimits_of_inductive_velocity_jets`. The tail bound is also used in
`Euler.Torus.Limit.InductiveVorticityBounds` and in `Euler.Torus.Terminal.MixedStageLimits`.

## What stays open

The bounds (7.4), the vanishing of the oscillations before their activation times and their
supports are hypotheses. The stages of the induction provide them through the record
`TorusEuler.InductiveEulerStages` of `Euler.Torus.Limit.InductiveStages`. This module
does not say that the limit solves an equation; that is `Euler.Torus.Limit.PeriodicEulerLimit`.
Derivatives converge only where the oscillations vanish from some index on. Nothing is claimed
for them at the final time near the lattice, where the gradient of the solution is unbounded.
The limits of the time derivative away from the lattice are in
`Euler.Torus.Limit.OffOriginMomentumLimits`.
-/

@[expose] public section

open Filter Metric Set
open scoped ContDiff Pointwise Topology

namespace TorusEuler

/-- The schedule (1.14) has the reciprocal-frequency tail used in §8.1.
The schedule can grow faster than the quadratic lower bound.

For every real sequence with `freq 0 ≥ 2` and `freq n ^ 2 ≤ freq (n + 1)` for all `n`, and for
every `j`, the series `∑_k 1/freq (j + k)` converges and its sum is at most `2/freq j`. This is
the bound that makes the increments of the stages summable, with the tail that the paper writes
`2 λ_{n+1}⁻¹`. The proof: `freq (n + 1) ≥ 2 freq n`, so the terms are dominated by the geometric
series with ratio `1/2`. -/
theorem reciprocal_inductive_frequency_tail {freq : ℕ → ℝ} (hinit : 2 ≤ freq 0)
    (hstep : ∀ n, freq n ^ 2 ≤ freq (n + 1)) (j : ℕ) :
    Summable (fun k => (freq (j + k))⁻¹) ∧
      (∑' k : ℕ, (freq (j + k))⁻¹) ≤ 2 * (freq j)⁻¹ := by
  have hfreq : ∀ n, 2 ≤ freq n := by
    intro n
    induction n with
    | zero => exact hinit
    | succ n ih => exact (by nlinarith : (2 : ℝ) ≤ freq n ^ 2).trans (hstep n)
  have hdouble (n : ℕ) : 2 * freq n ≤ freq (n + 1) :=
    (by nlinarith [hfreq n] : 2 * freq n ≤ freq n ^ 2).trans (hstep n)
  have hinv (n : ℕ) : (freq (n + 1))⁻¹ ≤ (freq n)⁻¹ * (1 / 2) := by
    have hp : 0 < freq n := by linarith [hfreq n]
    simpa only [mul_inv_rev, div_eq_mul_inv, one_mul, mul_comm] using
      (inv_anti₀ (by positivity : 0 < 2 * freq n) (hdouble n))
  have hmajor (k : ℕ) : (freq (j + k))⁻¹ ≤ (freq j)⁻¹ * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k hk =>
      calc
        _ ≤ (freq (j + k))⁻¹ * (1 / 2) := hinv (j + k)
        _ ≤ ((freq j)⁻¹ * (1 / 2 : ℝ) ^ k) * (1 / 2) :=
          mul_le_mul_of_nonneg_right hk (by norm_num)
        _ = _ := by rw [pow_succ, mul_assoc]
  have hg := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hs : Summable (fun k => (freq (j + k))⁻¹) :=
    (hg.mul_left (freq j)⁻¹).of_nonneg_of_le
      (fun k => inv_nonneg.mpr (by linarith [hfreq (j + k)])) hmajor
  refine ⟨hs, (hs.tsum_le_tsum hmajor (hg.mul_left (freq j)⁻¹)).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

/-- On each preterminal prefix, all sufficiently late oscillations vanish
at every spatial point. The increment at grade `n + 1` has parent `n`.

If `O n t = 0` for all `n ≥ 2` and `t ∈ [0, activation n]`, and `activation n → T`, then for every
`S < T` there is `N` such that `O (n + 1) t` vanishes on `ℝ³` for all `n ≥ N` and `t ∈ [0, S]`.
`exists_inductive_periodicEulerProjectedLimit` uses it to obtain the convergence of all spatial
derivatives of the stages on `[0, S] × ℝ³`. The proof: for large `n` the activation time
`activation (n + 1)` is larger than `S`. -/
theorem inductive_oscillations_eventually_zero_on_prefix {activation : ℕ → ℝ}
    {T S : ℝ} {O : ℕ → Velocity}
    (hactivation : Tendsto activation atTop (𝓝 T)) (hST : S < T)
    (hO : ∀ n ≥ 2, ∀ t ∈ Icc 0 (activation n), O n t = 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 S, EqOn (O (n + 1) t) 0 univ := by
  have he : ∀ᶠ n in atTop, S < activation n := hactivation.eventually (Ioi_mem_nhds hST)
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine ⟨max N 1, fun n hn t ht x _ => ?_⟩
  have h := hN (n + 1) ((le_max_left N 1).trans (hn.trans (Nat.le_succ n)))
  have hge : 2 ≤ n + 1 := Nat.succ_le_succ ((le_max_right N 1).trans hn)
  exact congrFun (hO (n + 1) hge t ⟨ht.1, ht.2.trans h.le⟩) x

/-- Joint smoothness of a stage on its closed slab gives smooth spatial
slices and continuity of all their spatial derivatives, including at the
two temporal endpoints.

If `u` is smooth in `(t, x)` on `[0, S] × ℝ³` with `S > 0`, then `u t` is smooth on `ℝ³` for every
`t ∈ [0, S]`, and for every `m` the spatial derivative of order `m` of `u t` at `x` is continuous
in `(t, x)` on `[0, S] × ℝ³`. The limit argument applies it to every stage, so that the spatial
derivatives of the stages are continuous functions to which uniform limits apply. The proof: the
spatial derivative of order `m` is the joint derivative of order `m` within the slab, restricted
to the space directions, and the joint derivative is continuous on the slab. -/
theorem stage_spatial_jets_of_joint_smoothness {S : ℝ} {u : Velocity} (hS : 0 < S)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 S ×ˢ (univ : Set Vec3))) :
    (∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (u t)) ∧
    ∀ m : ℕ, ContinuousOn
      (fun z : ℝ × Vec3 => iteratedFDeriv ℝ m (u z.1) z.2) (Icc 0 S ×ˢ (univ : Set Vec3)) := by
  let slab := Icc (0 : ℝ) S ×ˢ (univ : Set Vec3)
  have hUnique : UniqueDiffOn ℝ slab := (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ
  constructor
  -- a time slice is the composition with the smooth map `x ↦ (t, x)`
  · intro t ht
    have hemb : ContDiff ℝ ∞ (fun x : Vec3 => (t, x)) := contDiff_const.prodMk contDiff_id
    exact contDiffOn_univ.mp (hu.comp hemb.contDiffOn (fun _ _ => ⟨ht, mem_univ _⟩))
  · intro m
    -- the joint derivative of order `m` within the slab, restricted to the space directions `L`,
    -- is continuous on the slab; it remains to identify it with the spatial derivative
    let L := ContinuousLinearMap.inr ℝ ℝ Vec3
    let C := ContinuousMultilinearMap.compContinuousLinearMapL (F := Vec3) (fun _ : Fin m => L)
    refine (C.continuous.comp_continuousOn
      (hu.continuousOn_iteratedFDerivWithin (by simp) hUnique)).congr ?_
    rintro ⟨t, x⟩ ht
    -- translate the time `t` to zero, so that the slice is a composition with the linear map `L`
    let a : ℝ × Vec3 := (t, 0)
    let D := Icc (-t) (S - t) ×ˢ (univ : Set Vec3)
    have htrans : MapsTo (fun z => a + z) D slab := by
      intro z hz
      exact ⟨⟨by change 0 ≤ t + z.1; linarith [hz.1.1],
        by change t + z.1 ≤ S; linarith [hz.1.2]⟩, mem_univ _⟩
    have hD : a +ᵥ D = slab := by
      change (fun z => a + z) '' D = slab
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact htrans hy
      · intro hz
        refine ⟨(z.1 - t, z.2), ⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩
        · linarith [hz.1.1]
        · linarith [hz.1.2]
        · ext <;> simp [a]
    have hf : ContDiffOn ℝ ∞ (fun z => Function.uncurry u (a + z)) D :=
      hu.comp (contDiff_const.add contDiff_id).contDiffOn htrans
    have hDiffD : UniqueDiffOn ℝ D :=
      (uniqueDiffOn_Icc (by linarith : -t < S - t)).prod uniqueDiffOn_univ
    have hpre : (⇑L ⁻¹' D) = univ := by
      apply eq_univ_iff_forall.mpr
      intro y
      exact ⟨⟨neg_nonpos.mpr ht.1.1, sub_nonneg.mpr ht.1.2⟩, mem_univ y⟩
    have hx : L x ∈ D := by rw [← mem_preimage, hpre]; exact mem_univ x
    have hDiffPre : UniqueDiffOn ℝ (⇑L ⁻¹' D) := hpre ▸ uniqueDiffOn_univ
    have hslice : (fun z => Function.uncurry u (a + z)) ∘ ⇑L = u t := by
      funext y
      change u (t + 0) (0 + y) = u t y
      simp
    have hd := L.iteratedFDerivWithin_comp_right hf hDiffD hDiffPre hx (i := m) (by simp)
    rw [hpre, iteratedFDerivWithin_univ, hslice, iteratedFDerivWithin_comp_add_left, hD] at hd
    change iteratedFDeriv ℝ m (u t) x =
      (iteratedFDerivWithin ℝ m (Function.uncurry u) slab (t, x)).compContinuousLinearMap
        (fun _ => L)
    simpa only [a, L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using hd

/-- The increment estimates in Theorem 7.1 give a continuous velocity limit
on the common slab. On every open spatial region and time set where the
oscillations eventually vanish, the actual spatial derivatives converge
uniformly with the reciprocal-frequency tail and are jointly continuous.

The hypotheses: `T > 0` and `T ≤ slab n` for all `n`; `freq 0 ≥ 2` and
`freq n ^ 2 ≤ freq (n + 1)`; the orders `q n` tend to infinity; every stage `U n` is smooth in
`(t, x)` on `[0, slab n] × ℝ³`; and on `[0, slab (n + 1)] × ℝ³` the oscillation satisfies
`‖O (n + 1)‖ ≤ 1/freq (n + 1)` and the remainder `U (n + 1) - U n - O (n + 1)` has all spatial
derivatives of order `m ≤ q (n + 1)` bounded by `1/freq (n + 1)`. These are the bounds (7.4).

The conclusion: there is a field `w` that is continuous on `[0, T] × ℝ³` and to which the stages
converge uniformly there. Moreover, let `I ⊆ [0, T]` and let `s` be an open set such that
`O (n + 1) t` vanishes on `s` for all `t ∈ I` and all `n` from some index on. Then `w t` is smooth
on `s` for `t ∈ I`, and for every `m` the spatial derivatives of order `m` of the stages converge
to those of `w` uniformly on `I × s`, the limit is continuous on `I × s`, and the error is at most
`2/freq (n + 1)` for all large `n`.

This is the convergence in Propositions 8.1 and 8.4 of the paper. The proof sums the increments:
in the sup norm for the velocity, and for the derivative of order `m` on `I × s` from the index
at which the oscillations vanish there and the order of the step is at least `m`. The limits of
the derivatives are the derivatives of `w` by
`contDiffOn_slice_of_uniform_spatial_derivatives`. -/
theorem exists_inductive_velocity_limit_and_spatial_jets
    {T : ℝ} {slab freq : ℕ → ℝ} {q : ℕ → ℕ} {U O : ℕ → Velocity}
    (hT : 0 < T) (hslab : ∀ n, T ≤ slab n) (hinit : 2 ≤ freq 0)
    (hfreq : ∀ n, freq n ^ 2 ≤ freq (n + 1)) (hq : Tendsto q atTop atTop)
    (hUstage : ∀ n, ContDiffOn ℝ ∞ (Function.uncurry (U n))
      (Icc 0 (slab n) ×ˢ (univ : Set Vec3)))
    (hO : ∀ n t, t ∈ Icc 0 (slab (n + 1)) → ∀ x,
      ‖O (n + 1) t x‖ ≤ (freq (n + 1))⁻¹)
    (hB : ∀ n m, m ≤ q (n + 1) → ∀ t ∈ Icc 0 (slab (n + 1)), ∀ x,
      ‖iteratedFDeriv ℝ m (U (n + 1) t - U n t - O (n + 1) t) x‖ ≤ (freq (n + 1))⁻¹) :
    ∃ w : Velocity,
      ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ (univ : Set Vec3)) ∧
      TendstoUniformlyOn (fun n => Function.uncurry (U n)) (Function.uncurry w)
        atTop (Icc 0 T ×ˢ (univ : Set Vec3)) ∧
      ∀ (I : Set ℝ) (s : Set Vec3), I ⊆ Icc 0 T → IsOpen s →
        (∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ I, EqOn (O (n + 1) t) 0 s) →
        (∀ t ∈ I, ContDiffOn ℝ ∞ (w t) s) ∧
        ∀ m : ℕ,
          TendstoUniformlyOn (fun n (z : ℝ × Vec3) => iteratedFDeriv ℝ m (U n z.1) z.2)
            (fun z : ℝ × Vec3 => iteratedFDeriv ℝ m (w z.1) z.2) atTop (I ×ˢ s) ∧
          ContinuousOn (fun z : ℝ × Vec3 => iteratedFDeriv ℝ m (w z.1) z.2) (I ×ˢ s) ∧
          ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ I, ∀ x ∈ s,
            ‖iteratedFDeriv ℝ m (U n t) x - iteratedFDeriv ℝ m (w t) x‖ ≤
              2 * (freq (n + 1))⁻¹ := by
  have hspatial (n : ℕ) := stage_spatial_jets_of_joint_smoothness
    (hT.trans_le (hslab n)) (hUstage n)
  have hU (n : ℕ) := (hspatial n).1
  have hUjet (n : ℕ) := (hspatial n).2
  -- the bounds `b n = 1/freq (n + 1)` of the increments are summable, with tail `2/freq (n + 1)`
  let b (n : ℕ) := (freq (n + 1))⁻¹
  have hb : Summable b := by
    simpa only [b, Nat.add_comm] using (reciprocal_inductive_frequency_tail hinit hfreq 1).1
  have hbTail (n : ℕ) : (∑' k, b (n + k)) ≤ 2 * (freq (n + 1))⁻¹ := by
    have heq (k : ℕ) : n + k + 1 = n + 1 + k := by omega
    simp only [b, heq]
    exact (reciprocal_inductive_frequency_tail hinit hfreq (n + 1)).2
  have hStage (n : ℕ) : Icc 0 T ⊆ Icc 0 (slab n) := Icc_subset_Icc_right (hslab n)
  -- the velocity increment is the remainder plus the oscillation: at most `2 b n` in the sup norm
  have hVelStep (n : ℕ) (_ : 0 ≤ n) (z : ℝ × Vec3)
      (hz : z ∈ Icc 0 T ×ˢ (univ : Set Vec3)) :
      dist (Function.uncurry (U n) z) (Function.uncurry (U (n + 1)) z) ≤ 2 * b n := by
    have ht := hStage (n + 1) hz.1
    have hB₀ := hB n 0 (Nat.zero_le _) z.1 ht z.2
    rw [norm_iteratedFDeriv_zero] at hB₀
    have hO₀ := hO n z.1 ht z.2
    rw [dist_comm, dist_eq_norm]
    change ‖U (n + 1) z.1 z.2 - U n z.1 z.2‖ ≤ 2 * b n
    calc
      _ = ‖U (n + 1) z.1 z.2 - U n z.1 z.2 - O (n + 1) z.1 z.2 +
          O (n + 1) z.1 z.2‖ := by rw [sub_add_cancel]
      _ ≤ ‖U (n + 1) z.1 z.2 - U n z.1 z.2 - O (n + 1) z.1 z.2‖ +
          ‖O (n + 1) z.1 z.2‖ := norm_add_le _ _
      _ ≤ b n + b n := add_le_add hB₀ hO₀
      _ = 2 * b n := (two_mul _).symm
  have hUcont (n : ℕ) : ContinuousOn (Function.uncurry (U n))
      (Icc 0 T ×ˢ (univ : Set Vec3)) := by
    have h := ((continuousMultilinearCurryFin0 ℝ Vec3 Vec3).continuous.comp_continuousOn
      (hUjet n 0)).mono (prod_mono_left (hStage n))
    refine h.congr fun z _ => ?_
    change U n z.1 z.2 =
      continuousMultilinearCurryFin0 ℝ Vec3 Vec3 (iteratedFDeriv ℝ 0 (U n z.1) z.2)
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  -- the continuous uniform limit `w` of the stages on `[0, T] × ℝ³`
  obtain ⟨v, hvcont, hv, _⟩ := exists_continuousOn_uniformLimit_of_summable_increments
    0 (hb.mul_left 2) hVelStep hUcont
  let w (t : ℝ) (x : Vec3) := v (t, x)
  refine ⟨w, hvcont, hv, ?_⟩
  -- from here on: a set `I × s` on which the oscillations vanish from the index `N₀` on
  intro I s hI hs
  rintro ⟨N₀, hvanish⟩
  have hprod : I ×ˢ s ⊆ Icc 0 T ×ˢ (univ : Set Vec3) := prod_mono hI (subset_univ s)
  have happrox (n m : ℕ) : ContinuousOn
      (fun z : ℝ × Vec3 => iteratedFDeriv ℝ m (U n z.1) z.2) (I ×ˢ s) :=
    (hUjet n m).mono (prod_mono (hI.trans (hStage n)) (subset_univ s))
  -- for each order `m` the derivatives of the stages converge uniformly on `I × s`: once the
  -- oscillation vanishes and `q (n + 1) ≥ m`, their increment is that of the remainder
  have hjet (m : ℕ) : ∃ p : ℝ × Vec3 → ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec3) Vec3,
      TendstoUniformlyOn (fun n (z : ℝ × Vec3) => iteratedFDeriv ℝ m (U n z.1) z.2) p
        atTop (I ×ˢ s) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ I ×ˢ s,
        ‖iteratedFDeriv ℝ m (U n z.1) z.2 - p z‖ ≤ 2 * (freq (n + 1))⁻¹ := by
    obtain ⟨Nq, hNq⟩ := eventually_atTop.1 (hq.eventually_ge_atTop m)
    let N := max N₀ Nq
    have hstep (n : ℕ) (hn : N ≤ n) (z : ℝ × Vec3) (hz : z ∈ I ×ˢ s) :
        dist (iteratedFDeriv ℝ m (U n z.1) z.2) (iteratedFDeriv ℝ m (U (n + 1) z.1) z.2) ≤
          b n := by
      have ht := hI hz.1
      have hEq : (U (n + 1) z.1 - U n z.1) =ᶠ[𝓝 z.2]
          (U (n + 1) z.1 - U n z.1 - O (n + 1) z.1) := by
        filter_upwards [hs.mem_nhds hz.2] with x hx
        simp only [Pi.sub_apply, hvanish n ((le_max_left _ _).trans hn) z.1 hz.1 hx,
          Pi.zero_apply, sub_zero]
      have hderiv := ((hEq.iteratedFDeriv ℝ m).eq_of_nhds)
      rw [dist_comm, dist_eq_norm, ← iteratedFDeriv_sub_apply
        (((hU (n + 1) z.1 (hStage (n + 1) ht)).of_le (by simp)).contDiffAt)
        (((hU n z.1 (hStage n ht)).of_le (by simp)).contDiffAt), hderiv]
      exact hB n m (hNq (n + 1) ((le_max_right _ _).trans (hn.trans (Nat.le_succ n))))
        z.1 (hStage (n + 1) ht) z.2
    obtain ⟨p, hp, htail⟩ := exists_uniformLimit_of_summable_increments N hb hstep
    exact ⟨p, hp, N, fun n hn z hz => by
      rw [← dist_eq_norm]
      exact (htail n hn z hz).trans (hbTail n)⟩
  choose p hp using hjet
  -- the limits `p m` are the spatial derivatives of `w` on each time slice
  let P (t : ℝ) (x : Vec3) : FormalMultilinearSeries ℝ Vec3 Vec3 := fun m => p m (t, x)
  have hslice (m : ℕ) (t : ℝ) (ht : t ∈ I) :=
    contDiffOn_slice_of_uniform_spatial_derivatives (u := w) (p := P) hs m
      (fun n r hr => ((hU n r (hStage n (hI hr))).of_le (by simp)).contDiffOn)
      (hv.mono hprod) (fun k _ => (hp k).1) ht
  refine ⟨fun t ht => contDiffOn_infty.mpr (fun m => (hslice m t ht).1), ?_⟩
  intro m
  have hId (z : ℝ × Vec3) (hz : z ∈ I ×ˢ s) :
      p m z = iteratedFDeriv ℝ m (w z.1) z.2 :=
    ((hslice m z.1 hz.1).2 m le_rfl hz.2).symm
  have hm := (hp m).1.congr_right hId
  obtain ⟨N, hN⟩ := (hp m).2
  refine ⟨hm, hm.continuousOn (Frequently.of_forall (fun n => happrox n m)),
    N, fun n hn t ht x hx => ?_⟩
  simpa only [hId (t, x) ⟨ht, hx⟩] using hN n hn (t, x) ⟨ht, hx⟩

/-- The first spatial jet supplies the ordinary Fréchet derivative convergence
used in the prefix momentum limit. -/
theorem tendstoUniformlyOn_spatial_fderiv_of_first_jet
    {P : Set (ℝ × Vec3)} {U : ℕ → Velocity} {w : Velocity}
    (h : TendstoUniformlyOn (fun n (z : ℝ × Vec3) => iteratedFDeriv ℝ 1 (U n z.1) z.2)
      (fun z : ℝ × Vec3 => iteratedFDeriv ℝ 1 (w z.1) z.2) atTop P) :
    TendstoUniformlyOn (fun n (z : ℝ × Vec3) => fderiv ℝ (U n z.1) z.2)
      (fun z : ℝ × Vec3 => fderiv ℝ (w z.1) z.2) atTop P := by
  let C := continuousMultilinearCurryFin1 ℝ Vec3 Vec3
  have hC (f : Vec3 → Vec3) (x : Vec3) : C (iteratedFDeriv ℝ 1 f x) = fderiv ℝ f x := by
    ext y : 1
    change iteratedFDeriv ℝ 1 f x (fun _ => y) = fderiv ℝ f x y
    rw [iteratedFDeriv_one_apply]
  simpa only [Function.comp_def, hC] using C.isometry.uniformContinuous.comp_tendstoUniformlyOn h

/-- Shrinking periodic ball supports exclude a whole neighborhood of
each compact subset of the punctured lift.

Let `K` be a compact set in the complement of the lattice. Suppose that for `t ∈ [0, T]` every
point where `O (n + 1) t` does not vanish is within `radius n` of a lattice point, and that
`radius n → 0`. Then there are an open set `s` with `K ⊆ s` that avoids the lattice and an index
`N` such that `O (n + 1) t` vanishes on `s` for all `n ≥ N` and all `t ∈ [0, T]`. This places
compact sets away from the lattice in the scope of
`exists_inductive_velocity_limit_and_spatial_jets` up to the final time. The proof: `K` has a
distance `r > 0` to the lattice, `s` is the open `r/2`-neighbourhood of `K`, and the supports are
within `r/2` of the lattice once `radius n < r/2`. -/
theorem inductive_oscillations_eventually_zero_near_offOrigin_compact
    {K : Set Vec3} (hK : IsCompact K) (hKo : K ⊆ offOrigin)
    {T : ℝ} {radius : ℕ → ℝ} {O : ℕ → Velocity}
    (hradius : Tendsto radius atTop (𝓝 0))
    (hsupport : ∀ n t, t ∈ Icc 0 T → ∀ x, O (n + 1) t x ≠ 0 →
      ∃ z : Fin 3 → ℤ, dist (latticeVector z) x ≤ radius n) :
    ∃ s : Set Vec3, IsOpen s ∧ K ⊆ s ∧ s ⊆ offOrigin ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T, EqOn (O (n + 1) t) 0 s := by
  obtain ⟨r, hr, _, _, _, hL, hsep⟩ := exists_offOrigin_compact_neighborhood hK hKo
  have hr₂ : 0 < r / 2 := by positivity
  have hsmall : ∀ᶠ n in atTop, radius n < r / 2 := hradius.eventually (Iio_mem_nhds hr₂)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  refine ⟨thickening (r / 2) K, isOpen_thickening, self_subset_thickening hr₂ K,
    (thickening_subset_cthickening_of_le (by linarith) K).trans hL, N, ?_⟩
  intro n hn t ht x hx
  change O (n + 1) t x = 0
  by_contra hne
  obtain ⟨z, hz⟩ := hsupport n t ht x hne
  obtain ⟨y, hy, hdist⟩ := mem_thickening_iff.mp hx
  have htriangle := dist_triangle (latticeVector z) x y
  linarith [hsep y hy z, hN n hn]

/-- The spatial part of Proposition 8.4 follows by combining the jets of
the common-slab velocity limit with the shrinking supports.

The hypotheses: `T ≥ 0`; for `t ∈ [0, T]` the support of `O (n + 1) t` lies within `radius n` of
the lattice, and `radius n → 0`; and for every open set `s` on which the oscillations vanish from
some index on, at all times of `[0, T]`, the field `w T` is smooth on `s` and every spatial
derivative of `w` is continuous on `[0, T] × s`. The conclusion is `HasOffOriginLimits T w`: for
every compact `K` away from the lattice and every `m`, the spatial derivatives of `w t` up to the
order `m` converge to those of `w T`, uniformly on `K`, as `t ↑ T`. This is the limit of the
velocity away from the singular point in Theorem 1.1;
`inductiveEuler_terminal_trace_of_stage_limits` applies it to the limit of the stages. The proof
takes the neighbourhood `s` of `K` from
`inductive_oscillations_eventually_zero_near_offOrigin_compact` and uses that a function
continuous on the compact set `[0, T] × K` converges uniformly to its values at `t = T`. -/
theorem hasOffOriginLimits_of_inductive_velocity_jets
    {T : ℝ} (hT : 0 ≤ T) {radius : ℕ → ℝ} {O : ℕ → Velocity} {w : Velocity}
    (hradius : Tendsto radius atTop (𝓝 0))
    (hsupport : ∀ n t, t ∈ Icc 0 T → ∀ x, O (n + 1) t x ≠ 0 →
      ∃ z : Fin 3 → ℤ, dist (latticeVector z) x ≤ radius n)
    (hjets : ∀ (s : Set Vec3), IsOpen s →
      (∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T, EqOn (O (n + 1) t) 0 s) →
      ContDiffOn ℝ ∞ (w T) s ∧
        ∀ m : ℕ, ContinuousOn
          (fun z : ℝ × Vec3 => iteratedFDeriv ℝ m (w z.1) z.2) (Icc 0 T ×ˢ s)) :
    HasOffOriginLimits T w := by
  intro K hK hKo m
  obtain ⟨s, hs, hKs, hso, hcut⟩ :=
    inductive_oscillations_eventually_zero_near_offOrigin_compact hK hKo hradius hsupport
  obtain ⟨hsmooth, hcont⟩ := hjets s hs hcut
  refine ⟨s, w T, hs, hKs, hso, hsmooth.of_le (by simp), fun j _ => ?_⟩
  exact tendstoUniformlyOn_terminal_of_continuousOn hT hK
    (w := fun t x => iteratedFDeriv ℝ j (w t) x)
    ((hcont j).mono (prod_mono_right hKs))

end TorusEuler
