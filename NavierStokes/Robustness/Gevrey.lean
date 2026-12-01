/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PDE.Analysis.Calculus.AnalyticIdentity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Questions.NavierStokes

/-!
# Flat points and Gevrey bounds

## Motivation

Question `analytic` (Hou's third question; thought experiment `analytic-force`): could the forced
blowup be built with a real-analytic force? The force of `NavierStokesR3.breakdown_refined` is
flat at the singular point: all its derivatives vanish there. This module asks what flatness
implies for an arbitrary function: how small must a flat function with bounds for its
derivatives be near the flat point, and which lower bounds near the point exclude
real-analyticity and every Gevrey class? It is a module of general lemmas for functions between
real normed spaces. The statements on the force and on its curl that use it answer the question
`analytic`.

## The idea

A function is *flat* at a point when all its derivatives vanish there. It has *Gevrey bounds* of
order `s` on a set when `‖Dᵐ f‖ ≤ C Rᵐ (m!)ˢ` there for every `m`; for `s = 1` these are the
bounds of a real-analytic function. At a flat point Taylor's inequality has no polynomial part:
on a set that is star-shaped around the point, the function is at most the supremum of its
derivative of order `m` times the `m`-th power of the distance, divided by `m!`. So a lower bound
for the function at one point is a lower bound for the supremum of the derivative of every order.
Take points at distance at most `C₀ rˡ` from the flat point where the function is at least
`exp (-K l²)`. For a given order `m` the best of these points has `l` near
`m log (1 / r) / (2 K)`, and it forces the supremum of the derivative of order `m` to be at least
`m!` times `exp (c m²)` up to a geometric factor. The bounds of a Gevrey class allow only
`C Rᵐ (m!)ˢ`, which grows more slowly for every `s`. So such a function is of no Gevrey class near
the flat point; for this conclusion the lower bound at infinitely many `l` is enough. For
real-analytic functions no lower bound is needed: by the identity theorem a flat analytic
function vanishes near the point.

## Main results

All statements are for every pair of real normed spaces and every function with the stated
properties. `U` is an open set that is star-shaped around `x₀`.

* **definition** `NavierStokes.FlatAt`: all derivatives vanish at the point.
* **definition** `NavierStokes.GevreyBound`: the bounds `‖Dᵐ f y‖ ≤ C Rᵐ (m!)ˢ` for all `m` and
  all `y` in a set.
* **definition** `NavierStokes.GevreyAt`: smooth with Gevrey bounds of order `s` on some ball
  around the point.
* **general lemma** `NavierStokes.norm_le_of_iteratedFDeriv_eq_zero`: Taylor's inequality at a point
  where the derivatives of order less than `m` vanish: if `f` is `Cᵐ` on `U` and `‖Dᵐ f‖ ≤ C` on
  `U`, then `‖f x‖ ≤ C ‖x - x₀‖ᵐ / m!` for `x ∈ U`.
* **general lemma** `NavierStokes.FlatAt.exists_norm_le`: for a function that is smooth on a ball
  around a flat point and for every `m` there is a smaller ball, which depends on `m`, on which
  `‖f x‖ ≤ ‖x - x₀‖ᵐ / m!`.
* **general lemma** `NavierStokes.GevreyBound.norm_le_of_flatAt`: a function that is smooth on `U`,
  flat at `x₀` and has Gevrey bounds on `U` satisfies `‖f x‖ ≤ C (R ‖x - x₀‖)ᵐ (m!)^(s - 1)` for
  `x ∈ U` and every `m`.
* **general lemma** `NavierStokes.FlatAt.le_iteratedFDeriv_bound`: let `f` be smooth on `U` and flat
  at `x₀`, and let `x l ∈ U` satisfy `‖x l - x₀‖ ≤ C₀ rˡ` and `exp (-K l²) ≤ ‖f (x l)‖` for all
  `l ≥ l₁`, with `r > 0`, `K > 0`, `C₀ > 0`. Then every bound `B` for `‖Dᵐ f‖` on `U` is at least
  `m! C₀⁻ᵐ exp ((log r)² m² / (4 K) - K / 4)`, for every `m` with
  `l₁ + 1/2 ≤ m log (1 / r) / (2 K)` (a sufficient condition).
* **general lemma** `NavierStokes.FlatAt.not_gevreyAt`: if `f` is flat at `x₀` and the two
  inequalities hold for infinitely many `l`, with `0 < r < 1`, then `f` is of Gevrey class `s` near
  `x₀` for no real `s`.
* **general lemma** `NavierStokes.FlatAt.eventuallyEq_zero_of_analyticAt`,
  `NavierStokes.FlatAt.not_analyticAt`: a function with values in a complete space that is flat
  and real-analytic at `x₀` vanishes on a neighbourhood of `x₀`; so a flat function that does
  not vanish at points `x l → x₀`, for infinitely many `l`, is not real-analytic at `x₀`.
* **family** `NavierStokes.gevreyBound_const`, `NavierStokes.gevreyAt_const`: instances of the
  definitions: every constant has Gevrey bounds of every order `s`, so `GevreyAt` is satisfied.
* **one example** `NavierStokes.flatAt_zero`: the zero function is flat at every point.
* **general lemma** `NavierStokes.FlatAt.smul`, `NavierStokes.FlatAt.const_smul_comp`: for a smooth
  function, flatness passes to the product with a smooth scalar function and to
  `x ↦ a • f (L x)` for a continuous linear map `L`.
* **general lemma** `NavierStokes.flatAt_of_mem_closure`: a smooth function that vanishes on an open
  set is flat at every point of the closure of that set.

## Relations

* Inside the module, `NavierStokes.FlatAt.exists_norm_le`,
  `NavierStokes.GevreyBound.norm_le_of_flatAt` and `NavierStokes.FlatAt.le_iteratedFDeriv_bound`
  are consequences of `NavierStokes.norm_le_of_iteratedFDeriv_eq_zero`.
  `NavierStokes.FlatAt.not_gevreyAt` uses `NavierStokes.GevreyBound.norm_le_of_flatAt`.
  `NavierStokes.FlatAt.not_analyticAt` is a corollary of
  `NavierStokes.FlatAt.eventuallyEq_zero_of_analyticAt`, which applies the identity theorem
  `AnalyticAt.eventuallyEq_of_iteratedFDeriv_eq` of PDEAtlas.
* `NavierStokes.FlatAt.le_iteratedFDeriv_bound` is the quantitative form of
  `NavierStokes.FlatAt.not_gevreyAt` under the stronger hypothesis that the lower bound holds for
  every `l ≥ l₁`. The two have separate proofs from Taylor's inequality.
* `NavierStokes.FlatAt.not_gevreyAt` is used by
  `NavierStokes.ForceGevrey.not_gevreyAt_of_band_lower` (the bands of the construction) and by
  `NavierStokes.FlatExample.bandSum_not_gevreyAt`, which gives a smooth flat function that
  satisfies its hypotheses.
* `NavierStokes.FlatAt.le_iteratedFDeriv_bound` is used by
  `NavierStokes.GappedFlow.exists_le_iteratedFDeriv_bound`, and through it by
  `NavierStokesR3.QuantitativeProperties.force_derivative_ge` (the force) and
  `NavierStokes.ForceCurl.CurlLowerAt.derivativeGrowth` (the curl of the force).
* `NavierStokes.FlatAt.exists_norm_le` is used by
  `NavierStokesR3.RefinedProperties.force_origin_le`,
  `NavierStokes.Experiments.Zoom.exists_residual_zoom_le` and
  `NavierStokes.Experiments.FlatCut.exists_norm_iteratedFDeriv_le`.
* `NavierStokes.FlatAt.eventuallyEq_zero_of_analyticAt` is used by
  `NavierStokes.ForceGevrey.not_analyticAt_of_band_ne_zero` and
  `NavierStokes.AnalyticForce.spatialCurl_eventuallyEq_zero_of_analyticAt`.
* `NavierStokes.FlatAt.smul` and `NavierStokes.FlatAt.const_smul_comp` are used by
  `NavierStokes.LateRest.flatAt_compactForce` and `NavierStokes.LateRest.flatAt_rescale`, and
  `NavierStokes.flatAt_of_mem_closure` by `NavierStokes.FlatExample.bandSum_flatAt` and
  `NavierStokes.ForceCurl.flatAt_spatialCurl_congr_of_candidate`.

## What stays open

The module proves no lower bound for a particular function: the points `x l` and the bounds
`exp (-K l²)` are hypotheses of its theorems. The condition on `m` in
`NavierStokes.FlatAt.le_iteratedFDeriv_bound` is sufficient, not sharp. No theorem derives
`NavierStokes.FlatAt.not_gevreyAt`, under the hypothesis for every `l ≥ l₁`, from
`NavierStokes.FlatAt.le_iteratedFDeriv_bound`. That a real-analytic function is of Gevrey class
one is not proved in this module; `NavierStokes.AnalyticForce.gevreyAt_one_of_analyticAt` proves
it for maps into a Banach space.

## Implementation notes

The Taylor inequality is proved along the segment from `x₀` to `x`: the functions
`t ↦ Dᵏ f (x₀ + t (x - x₀)) (x - x₀, …, x - x₀)` form a chain of derivatives with values in the
target space, and the fencing theorem of the mean value inequality integrates the bound of the
last one `m` times. PDEAtlas has the inequality at `0` for a function that is `Cⁿ` on the whole
space, with constant `1` in place of `1 / n!` (`PDE.Analysis.norm_le_mul_pow_of_vanishing`); the
statement here is local and has the factorial. Mathlib has the Taylor formula with integral
remainder in several variables for complete targets
(`map_add_eq_sum_add_integral_iteratedFDeriv`); the inequality here needs no completeness. The
constants `C`, `R` of `GevreyBound` are arbitrary reals. `FlatAt` and
`GevreyBound` do not ask `f` to be smooth; Mathlib's derivative of a function that is not
differentiable is zero, so the theorems that use them ask smoothness where it matters, and
`GevreyAt` contains it. In finite dimension and for `s ≥ 1`, `GevreyAt s f x₀` is the usual local
Gevrey class; that `GevreyAt 1` follows from real-analyticity is not proved here
(`FlatAt.eventuallyEq_zero_of_analyticAt` proves directly, from PDEAtlas' identity theorem, that a
flat analytic function vanishes near the point). The predicate
`‖Dⁿ f‖ ≤ A · Euler.Gevrey.majorant R 0 n` of the Euler library is `GevreyBound 2` on the whole
space. The lemmas are general and can move to PDEAtlas.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff Nat

namespace NavierStokes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function is flat at `x₀`: its Fréchet derivatives of every order `m ≥ 0` vanish at `x₀`.
For `m = 0` this says `f x₀ = 0`. The definition does not ask `f` to be smooth; the theorems
that use it do. -/
def FlatAt (f : E → F) (x₀ : E) : Prop :=
  ∀ m : ℕ, iteratedFDeriv ℝ m f x₀ = 0

/-- The Gevrey bounds of order `s` with constants `C` and `R` on the set `U`:
`‖Dᵐ f y‖ ≤ C Rᵐ (m!)ˢ` for every order `m` and every `y ∈ U`. The definition does not ask `f` to
be smooth; the theorems that use it do. -/
def GevreyBound (s C R : ℝ) (f : E → F) (U : Set E) : Prop :=
  ∀ m : ℕ, ∀ y ∈ U, ‖iteratedFDeriv ℝ m f y‖ ≤ C * R ^ m * (m ! : ℝ) ^ s

/-- The function `f` is of Gevrey class `s` near `x₀`: it is smooth on a ball around `x₀` and has
Gevrey bounds of order `s` there, for some constants. For `s = 1` these are the bounds of a
real-analytic function. -/
def GevreyAt (s : ℝ) (f : E → F) (x₀ : E) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ContDiffOn ℝ ∞ f (Metric.ball x₀ ρ) ∧
    ∃ C R : ℝ, GevreyBound s C R f (Metric.ball x₀ ρ)

/-- The zero function is flat at every point.

Why it matters: it is an instance of `FlatAt`, and the function to which `flatAt_of_mem_closure`
compares a function that vanishes on an open set.
Proof idea: every derivative of the zero function is zero. -/
theorem flatAt_zero (x₀ : E) : FlatAt (fun _ : E ↦ (0 : F)) x₀ := fun m ↦ by
  simp [iteratedFDeriv_fun_zero]

/-- **Flat on the closure of a zero set.** A smooth function that vanishes on an open set `U` is
flat at every point of the closure of `U`.

Why it matters: this is how the flatness of a concrete function is proved: a smooth function
that vanishes before a time, or outside a region, is flat on the boundary.
Proof idea: the derivative of order `m` is continuous, so the set where it vanishes is closed;
this set contains `U`, because near a point of `U` the function agrees with the zero function. -/
theorem flatAt_of_mem_closure {f : E → F} (hf : ContDiff ℝ ∞ f) {U : Set E} (hU : IsOpen U)
    (h0 : ∀ x ∈ U, f x = 0) {x₀ : E} (hx : x₀ ∈ closure U) : FlatAt f x₀ := by
  intro m
  have hclosed : IsClosed {x : E | iteratedFDeriv ℝ m f x = 0} :=
    isClosed_eq (hf.continuous_iteratedFDeriv (m := m) (mod_cast le_top)) continuous_const
  refine closure_minimal (fun x hxU ↦ ?_) hclosed hx
  have hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : F) :=
    eventuallyEq_of_mem (hU.mem_nhds hxU) fun y hy ↦ h0 y hy
  exact (hev.iteratedFDeriv ℝ m).eq_of_nhds.trans (flatAt_zero x m)

/-- A constant has the Gevrey bounds of every order `s`, with `C = ‖c‖` and `R = 1`, on every
set.

Why it matters: it is an instance of `GevreyBound` for every order `s`.
Proof idea: the derivatives of positive order of a constant vanish, and the derivative of order
zero has the norm `‖c‖`. -/
theorem gevreyBound_const (s : ℝ) (c : F) (U : Set E) :
    GevreyBound s ‖c‖ 1 (fun _ : E ↦ c) U := by
  intro m y _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [iteratedFDeriv_const_of_ne hm.ne']
    simp only [Pi.zero_apply, norm_zero, one_pow, mul_one]
    positivity

/-- A constant is of every Gevrey class near every point.

Why it matters: it is an instance of `GevreyAt` for every `s`, so no class is empty.
Proof idea: a constant is smooth on the unit ball and has the bounds of `gevreyBound_const`
there. -/
theorem gevreyAt_const (s : ℝ) (c : F) (x₀ : E) : GevreyAt s (fun _ : E ↦ c) x₀ :=
  ⟨1, one_pos, contDiffOn_const, ‖c‖, 1, gevreyBound_const s c _⟩

/-- The product of a smooth scalar function and a smooth function that is flat at `x₀` is flat at
`x₀`.

Why it matters: a smooth weight or cutoff keeps flatness;
`NavierStokes.LateRest.flatAt_compactForce` uses it.
Proof idea: the Leibniz bound for the derivative of order `m` of a product is a sum of terms,
each with a factor `‖Dᵏ f x₀‖ = 0`. -/
theorem FlatAt.smul {g : E → ℝ} {f : E → F} {x₀ : E} (hflat : FlatAt f x₀)
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) : FlatAt (fun x ↦ g x • f x) x₀ := by
  intro m
  have h := norm_iteratedFDeriv_smul_le hg hf x₀ (n := m) (mod_cast le_top)
  have hz : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x₀‖ *
      ‖iteratedFDeriv ℝ (m - i) f x₀‖ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hflat (m - i), norm_zero, mul_zero]
  exact norm_le_zero_iff.1 (h.trans_eq hz)

/-- For a continuous linear map `L` and a smooth function `f` that is flat at `L x₀`, the
function `x ↦ a • f (L x)` is flat at `x₀`, for every real `a`.

Why it matters: the rescalings of space-time that fix the singular point are continuous linear
maps, so they keep flatness there; `NavierStokes.LateRest.flatAt_rescale` uses it.
Proof idea: the derivative of order `m` of `f ∘ L` at `x₀` is the derivative of `f` at `L x₀`
with `L` applied to each argument, and that derivative is zero. -/
theorem FlatAt.const_smul_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} (L : G →L[ℝ] E) {x₀ : G} (hflat : FlatAt f (L x₀)) (hf : ContDiff ℝ ∞ f)
    (a : ℝ) : FlatAt (fun x ↦ a • f (L x)) x₀ := by
  intro m
  have hcomp : ContDiff ℝ ∞ (f ∘ L) := hf.comp L.contDiff
  have h1 : iteratedFDeriv ℝ m (fun x ↦ a • f (L x)) x₀ = a • iteratedFDeriv ℝ m (f ∘ L) x₀ :=
    iteratedFDeriv_const_smul_apply' (hcomp.contDiffAt.of_le (mod_cast le_top))
  have hz : (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F).compContinuousLinearMap
      (fun _ ↦ L) = 0 := by
    ext v
    simp
  rw [h1, L.iteratedFDeriv_comp_right hf x₀ (mod_cast le_top), hflat m, hz, smul_zero]

/-- A chain `g 0, …, g m` of functions on `[0, 1]`, each the derivative of the one before, with
`g k 0 = 0` for `k < m` and `‖g m‖ ≤ C`, has `‖g 0 t‖ ≤ C tᵐ / m!`. -/
private theorem norm_le_of_derivative_chain {m : ℕ} {C : ℝ} : ∀ g : ℕ → ℝ → F,
    (∀ k < m, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (g k) (g (k + 1) t) t) →
    (∀ k < m, g k 0 = 0) → (∀ t ∈ Icc (0 : ℝ) 1, ‖g m t‖ ≤ C) →
    ∀ t ∈ Icc (0 : ℝ) 1, ‖g 0 t‖ ≤ C * t ^ m / m ! := by
  induction m with
  | zero =>
    intro g _ _ hC t ht
    simpa using hC t ht
  | succ m ih =>
    intro g hd h0 hC t ht
    have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖g 1 s‖ ≤ C * s ^ m / m ! :=
      ih (fun k ↦ g (k + 1)) (fun k hk s hs ↦ hd (k + 1) (by omega) s hs)
        (fun k hk ↦ h0 (k + 1) (by omega)) hC
    have hcont : ContinuousOn (g 0) (Icc 0 1) := fun s hs ↦
      (hd 0 (by omega) s hs).continuousAt.continuousWithinAt
    have hB (s : ℝ) : HasDerivAt (fun s : ℝ ↦ C * s ^ (m + 1) / (m + 1)!)
        (C * s ^ m / m !) s := by
      have h := ((hasDerivAt_pow (m + 1) s).const_mul C).div_const ((m + 1)! : ℝ)
      convert h using 1
      have hfac : ((m + 1)! : ℝ) = (m + 1) * m ! := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hm : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
      rw [hfac, Nat.add_sub_cancel]
      push_cast
      field_simp
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont
      (fun s hs ↦ (hd 0 (by omega) s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
      (by simp [h0 0 (by omega)]) hB (fun s hs ↦ h1 s ⟨hs.1, hs.2.le⟩) ht

/-- **Taylor's inequality at a point of vanishing jets.** Let `f` be `Cᵐ` on an open set `U`
that is star-shaped around `x₀`. If the derivatives of `f` of every order `k < m` vanish at `x₀`
and `‖Dᵐ f y‖ ≤ C` for all `y ∈ U`, then `‖f x‖ ≤ C ‖x - x₀‖ᵐ / m!` for all `x ∈ U`.

Why it matters: every estimate of this module at a flat point is this inequality with a
particular bound `C`.
Proof idea: on the segment from `x₀` to `x` the functions
`t ↦ Dᵏ f (x₀ + t (x - x₀)) (x - x₀, …, x - x₀)` form a chain of derivatives that vanish at
`t = 0` for `k < m`. The mean value inequality integrates the bound of the last one `m` times
(`norm_le_of_derivative_chain`). -/
theorem norm_le_of_iteratedFDeriv_eq_zero {f : E → F} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hstar : StarConvex ℝ x₀ U) {m : ℕ} (hf : ContDiffOn ℝ m f U)
    (hflat : ∀ k < m, iteratedFDeriv ℝ k f x₀ = 0) {C : ℝ}
    (hC : ∀ y ∈ U, ‖iteratedFDeriv ℝ m f y‖ ≤ C) {x : E} (hx : x ∈ U) :
    ‖f x‖ ≤ C * ‖x - x₀‖ ^ m / m ! := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • (x - x₀) ∈ U := by
    intro t ht
    have h := hstar hx (sub_nonneg.2 ht.2) ht.1 (by ring : 1 - t + t = 1)
    convert h using 1
    simp only [smul_sub, sub_smul, one_smul]
    abel
  let g : ℕ → ℝ → F := fun k t ↦ iteratedFDeriv ℝ k f (x₀ + t • (x - x₀)) fun _ ↦ x - x₀
  have hd : ∀ k < m, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (g k) (g (k + 1) t) t := by
    intro k hk t ht
    have hfy : ContDiffAt ℝ m f (x₀ + t • (x - x₀)) := hf.contDiffAt (hU.mem_nhds (hmem t ht))
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (x₀ + t • (x - x₀)) :=
      hfy.differentiableAt_iteratedFDeriv (by exact_mod_cast hk)
    have hγ : HasDerivAt (fun s : ℝ ↦ x₀ + s • (x - x₀)) (x - x₀) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - x₀)).const_add x₀
    exact HasFDerivAt.comp_hasDerivAt t (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) F
      fun _ ↦ x - x₀).hasFDerivAt (HasFDerivAt.comp_hasDerivAt t hdiff.hasFDerivAt hγ)
  have h0 : ∀ k < m, g k 0 = 0 := fun k hk ↦ by simp [g, hflat k hk]
  have hCg : ∀ t ∈ Icc (0 : ℝ) 1, ‖g m t‖ ≤ C * ‖x - x₀‖ ^ m := by
    intro t ht
    calc
      ‖g m t‖ ≤ ‖iteratedFDeriv ℝ m f (x₀ + t • (x - x₀))‖ * ∏ _i : Fin m, ‖x - x₀‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ m f (x₀ + t • (x - x₀))‖ * ‖x - x₀‖ ^ m := by simp
      _ ≤ C * ‖x - x₀‖ ^ m :=
        mul_le_mul_of_nonneg_right (hC _ (hmem t ht)) (by positivity)
  have key := norm_le_of_derivative_chain g hd h0 hCg 1 (right_mem_Icc.2 zero_le_one)
  have hx1 : g 0 1 = f x := by simp [g]
  rw [hx1] at key
  simpa using key

/-- **A flat function is smaller than every power of the distance.** If `f` is smooth on a ball
around `x₀` and flat at `x₀`, then for every `m` there is a smaller ball on which
`‖f x‖ ≤ ‖x - x₀‖ᵐ / m!`.

Why it matters: this is the upper bound that flatness and smoothness give without any other
information; `NavierStokesR3.RefinedProperties.force_origin_le` applies it to the force.
Proof idea: the derivative of order `m` is continuous and vanishes at `x₀`, so its norm is below
`1` on a small ball. Taylor's inequality `norm_le_of_iteratedFDeriv_eq_zero` on that ball, with
`C = 1`, is the claim. -/
theorem FlatAt.exists_norm_le {f : E → F} {x₀ : E} (hflat : FlatAt f x₀) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball x₀ ρ₀)) (m : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ x ∈ Metric.ball x₀ ρ, ‖f x‖ ≤ ‖x - x₀‖ ^ m / m ! := by
  have hx₀ : ContDiffAt ℝ ∞ f x₀ :=
    hf.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ₀))
  have hcont : ContinuousAt (iteratedFDeriv ℝ m f) x₀ :=
    (hx₀.iteratedFDeriv_right (m := 0) (i := m) (mod_cast le_top)).continuousAt
  have hev : ∀ᶠ y in 𝓝 x₀, ‖iteratedFDeriv ℝ m f y‖ < 1 := by
    have h := hcont.norm
    rw [ContinuousAt, hflat m, norm_zero] at h
    exact h.eventually (gt_mem_nhds one_pos)
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min ρ₁ ρ₀, lt_min hρ₁ hρ₀, min_le_right _ _, fun x hx ↦ ?_⟩
  have hsub : Metric.ball x₀ (min ρ₁ ρ₀) ⊆ Metric.ball x₀ ρ₀ :=
    Metric.ball_subset_ball (min_le_right _ _)
  have h := norm_le_of_iteratedFDeriv_eq_zero Metric.isOpen_ball
    ((convex_ball x₀ (min ρ₁ ρ₀)).starConvex (Metric.mem_ball_self (lt_min hρ₁ hρ₀)))
    ((hf.mono hsub).of_le (mod_cast le_top)) (fun k _ ↦ hflat k) (C := 1)
    (fun y hy ↦ (hball y (Metric.ball_subset_ball (min_le_left _ _) hy)).le) hx
  simpa using h

/-- **Gevrey bounds at a flat point.** A smooth function that is flat at `x₀` and has the Gevrey
bounds of order `s` with constants `C`, `R` on an open set `U`, star-shaped around `x₀`, satisfies
`‖f x‖ ≤ C (R ‖x - x₀‖)ᵐ (m!)^(s - 1)` for every `x ∈ U` and every `m`.

Why it matters: this is the upper bound that a Gevrey class gives near a flat point; the lower
bounds of `FlatAt.not_gevreyAt` contradict it.
Proof idea: Taylor's inequality `norm_le_of_iteratedFDeriv_eq_zero` with the Gevrey bound
`C Rᵐ (m!)ˢ` for the derivative of order `m`. -/
theorem GevreyBound.norm_le_of_flatAt {s C R : ℝ} {f : E → F} {U : Set E} {x₀ : E}
    (hG : GevreyBound s C R f U) (hU : IsOpen U) (hstar : StarConvex ℝ x₀ U)
    (hf : ContDiffOn ℝ ∞ f U) (hflat : FlatAt f x₀) {x : E} (hx : x ∈ U) (m : ℕ) :
    ‖f x‖ ≤ C * (R * ‖x - x₀‖) ^ m * (m ! : ℝ) ^ (s - 1) := by
  have h := norm_le_of_iteratedFDeriv_eq_zero hU hstar (hf.of_le (mod_cast le_top))
    (fun k _ ↦ hflat k) (hG m) hx
  have hfac : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
  calc
    ‖f x‖ ≤ C * R ^ m * (m ! : ℝ) ^ s * ‖x - x₀‖ ^ m / m ! := h
    _ = C * (R * ‖x - x₀‖) ^ m * (m ! : ℝ) ^ (s - 1) := by
      rw [Real.rpow_sub_one hfac.ne', mul_pow]
      ring

/-- **Growth of the derivatives of a flat function with a lower bound.** Let `f` be smooth on an
open set `U`, star-shaped around `x₀`, and flat at `x₀`. Let `x l ∈ U` be points with
`‖x l - x₀‖ ≤ C₀ rˡ` and `exp (-K l²) ≤ ‖f (x l)‖` for all `l ≥ l₁`, where `0 < r`, `0 < K`
and `0 < C₀`. Then for every order `m` with `l₁ + 1/2 ≤ m log (1 / r) / (2 K)`, every bound `B`
for `‖Dᵐ f‖` on `U` satisfies `m! C₀⁻ᵐ exp ((log r)² m² / (4 K) - K / 4) ≤ B`. The condition on
`m` is sufficient, not sharp; it implies `r < 1`.

Why it matters: it turns lower bounds for a flat function into an explicit growth of its
derivatives, `exp (c m²)` beyond the factorial, which is faster than the bounds `C Rᵐ (m!)ˢ` of
every Gevrey class. `NavierStokes.GappedFlow.exists_le_iteratedFDeriv_bound` applies it on the
bands of the construction.
Proof idea: Taylor's inequality at the point `x l` and the lower bound there give
`exp (-K l²) ≤ B (C₀ rˡ)ᵐ / m!`. With `b = m log (1 / r)` the exponent `-K l² + b l` is largest
at `l = b / (2 K)`; the natural number nearest to it loses at most `K / 4`. -/
@[answers analytic : lemma]
theorem FlatAt.le_iteratedFDeriv_bound {f : E → F} {U : Set E} {x₀ : E} (hflat : FlatAt f x₀)
    (hU : IsOpen U) (hstar : StarConvex ℝ x₀ U) (hf : ContDiffOn ℝ ∞ f U)
    {x : ℕ → E} {C₀ r K : ℝ} {l₁ : ℕ} (hC₀ : 0 < C₀) (hr : 0 < r) (hK : 0 < K)
    (hx : ∀ l ≥ l₁, x l ∈ U ∧ ‖x l - x₀‖ ≤ C₀ * r ^ l ∧
      Real.exp (-K * (l : ℝ) ^ 2) ≤ ‖f (x l)‖)
    {m : ℕ} (hm : (l₁ : ℝ) + 1 / 2 ≤ m * Real.log (1 / r) / (2 * K))
    {B : ℝ} (hB : ∀ y ∈ U, ‖iteratedFDeriv ℝ m f y‖ ≤ B) :
    (m ! : ℝ) / C₀ ^ m * Real.exp (Real.log r ^ 2 * (m : ℝ) ^ 2 / (4 * K) - K / 4) ≤ B := by
  set b : ℝ := m * Real.log (1 / r) with hb
  -- The band `l` nearest to the maximizer `b / (2 K)` of `-K l² + b l`.
  set l : ℕ := ⌊b / (2 * K) + 1 / 2⌋₊ with hl
  have hpos : 0 ≤ b / (2 * K) + 1 / 2 := by
    have : (0 : ℝ) ≤ l₁ := Nat.cast_nonneg _
    linarith
  have hl_le : (l : ℝ) ≤ b / (2 * K) + 1 / 2 := Nat.floor_le hpos
  have hl_gt : b / (2 * K) + 1 / 2 < l + 1 := Nat.lt_floor_add_one _
  have hl1 : l₁ ≤ l := Nat.le_floor (by linarith)
  obtain ⟨hxU, hdist, hlow⟩ := hx l hl1
  have hfac : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
  have hrl : 0 < r ^ l := pow_pos hr l
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ hxU)
  -- Taylor's inequality at `x l` and the lower bound there: `exp (-K l²) ≤ B (C₀ rˡ)ᵐ / m!`.
  have hT := norm_le_of_iteratedFDeriv_eq_zero hU hstar (hf.of_le (mod_cast le_top))
    (fun k _ ↦ hflat k) hB hxU
  have hpow : ‖x l - x₀‖ ^ m ≤ (C₀ * r ^ l) ^ m := pow_le_pow_left₀ (norm_nonneg _) hdist m
  have hchain : Real.exp (-K * (l : ℝ) ^ 2) ≤ B * (C₀ * r ^ l) ^ m / m ! :=
    hlow.trans (hT.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB0) hfac.le))
  -- `r^(l m) = exp (-b l)`.
  have hrexp : (r ^ l) ^ m = Real.exp (-(b * l)) := by
    rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hr]
    congr 1
    rw [hb, one_div, Real.log_inv]
    push_cast
    ring
  -- At the chosen band the exponent `-K l² + b l` is within `K / 4` of its maximum `b² / (4 K)`.
  have hquad : Real.log r ^ 2 * (m : ℝ) ^ 2 / (4 * K) - K / 4 ≤ -K * (l : ℝ) ^ 2 + b * l := by
    have hbsq : Real.log r ^ 2 * (m : ℝ) ^ 2 = b ^ 2 := by
      rw [hb, one_div, Real.log_inv]; ring
    have hdev : |(l : ℝ) - b / (2 * K)| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hsq : ((l : ℝ) - b / (2 * K)) ^ 2 ≤ (1 / 2) ^ 2 :=
      sq_le_sq' (abs_le.1 hdev).1 (abs_le.1 hdev).2
    have hid : -K * (l : ℝ) ^ 2 + b * l = b ^ 2 / (4 * K) - K * ((l : ℝ) - b / (2 * K)) ^ 2 := by
      field_simp
      ring
    rw [hbsq, hid]
    nlinarith
  -- Multiply by `exp (b l)`: the factor `rˡᵐ` cancels and `B` stays alone on the right.
  have hfinal : Real.exp (-K * (l : ℝ) ^ 2 + b * l) ≤ B * C₀ ^ m / m ! := by
    have h := mul_le_mul_of_nonneg_right hchain (Real.exp_pos (b * l)).le
    rw [← Real.exp_add] at h
    refine h.trans (le_of_eq ?_)
    rw [mul_pow, hrexp, div_mul_eq_mul_div, mul_assoc, mul_assoc, ← Real.exp_add]
    simp
  have hC₀m : 0 < C₀ ^ m := pow_pos hC₀ m
  calc
    (m ! : ℝ) / C₀ ^ m * Real.exp (Real.log r ^ 2 * (m : ℝ) ^ 2 / (4 * K) - K / 4) ≤
        (m ! : ℝ) / C₀ ^ m * Real.exp (-K * (l : ℝ) ^ 2 + b * l) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hquad) (by positivity)
    _ ≤ (m ! : ℝ) / C₀ ^ m * (B * C₀ ^ m / m !) :=
      mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = B := by field_simp

/-- For `A ≥ 0`, `a ≥ 0` and `δ > 0`, eventually `Aˡ (a l)^(j l) < exp (δ l²)`. -/
private theorem eventually_pow_mul_pow_lt_exp_sq {A a δ : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (j : ℕ)
    (hδ : 0 < δ) :
    ∀ᶠ l : ℕ in atTop, A ^ l * (a * l) ^ (j * l) < Real.exp (δ * (l : ℝ) ^ 2) := by
  have hlin : Tendsto (fun l : ℕ ↦ δ * (l : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hδ
  have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp hlin).const_mul
    (A * a ^ j / δ ^ j)
  rw [mul_zero] at h0
  filter_upwards [h0.eventually (gt_mem_nhds one_pos), eventually_ne_atTop 0] with l hl hl0
  have hδj : δ ^ j ≠ 0 := (pow_pos hδ j).ne'
  have hbase : A * (a * l) ^ j < Real.exp (δ * l) := by
    have h : A * (a * l) ^ j * Real.exp (-(δ * l)) < 1 := by
      refine lt_of_eq_of_lt ?_ hl
      simp only [Function.comp_apply]
      field_simp
      ring
    have hexp := Real.exp_pos (δ * (l : ℝ))
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one hexp] at h
    exact h
  calc
    A ^ l * (a * l) ^ (j * l) = (A * (a * l) ^ j) ^ l := by rw [pow_mul, ← mul_pow]
    _ < Real.exp (δ * l) ^ l := pow_lt_pow_left₀ hbase (by positivity) hl0
    _ = Real.exp (δ * (l : ℝ) ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- **No Gevrey class.** Let `f` be flat at `x₀`, and let `x l` be points with
`‖x l - x₀‖ ≤ C₀ rˡ` and `exp (-K l²) ≤ ‖f (x l)‖` for infinitely many `l`, where `0 < r < 1`.
Then `f` is of Gevrey class `s` near `x₀` for no real `s`: on no ball around `x₀` is `f` smooth
with bounds `‖Dᵐ f‖ ≤ C Rᵐ (m!)ˢ`. For `s = 1` these are the bounds of a real-analytic function.

Why it matters: this is the general statement behind the results of the library that a force,
or its curl, is of no Gevrey class near the singular point
(`NavierStokes.ForceGevrey.not_gevreyAt_of_band_lower`).
Proof idea: Gevrey bounds at a flat point give `‖f x‖ ≤ C (R ‖x - x₀‖)ᵐ (m!)^(s - 1)` for every
`m`. At `x l` with `m = N l`, where `N log (1 / r) > K`, the factor `rˡᵐ = exp (-N log (1 / r) l²)`
makes the right side smaller than `exp (-K l²)` for large `l`, although `(m!)^(s - 1)` grows. -/
@[answers analytic : lemma]
theorem FlatAt.not_gevreyAt {f : E → F} {x₀ : E} (hflat : FlatAt f x₀)
    {x : ℕ → E} {C₀ r K : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hx : ∃ᶠ l in atTop, ‖x l - x₀‖ ≤ C₀ * r ^ l ∧
      Real.exp (-K * (l : ℝ) ^ 2) ≤ ‖f (x l)‖) (s : ℝ) : ¬ GevreyAt s f x₀ := by
  rintro ⟨ρ, hρ, hf, C, R, hG⟩
  have hlog : 0 < -Real.log r := neg_pos.2 (Real.log_neg hr hr1)
  -- A natural exponent `k ≥ s - 1` and a multiple `N` with `K < N log (1 / r)`.
  obtain ⟨k, hk⟩ := exists_nat_ge (s - 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (K / -Real.log r)
  have hNK : K < N * -Real.log r := (div_lt_iff₀ hlog).1 hN
  set δ : ℝ := N * -Real.log r - K with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hsmall : ∀ᶠ l : ℕ in atTop, |C₀| * r ^ l < ρ := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul |C₀|
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds hρ)
  have hev := eventually_pow_mul_pow_lt_exp_sq
    (A := max |C| 1 * (|R| * |C₀|) ^ N) (a := N) (by positivity) (Nat.cast_nonneg N) (N * k) hδ0
  -- A band `l ≠ 0` with the two inequalities, with `x l` in the ball, beyond the growth threshold.
  obtain ⟨l, ⟨hdist, hlow⟩, hlρ, hlt, hl0⟩ :=
    (hx.and_eventually (hsmall.and (hev.and (eventually_ne_atTop 0)))).exists
  have hdist' : ‖x l - x₀‖ ≤ |C₀| * r ^ l :=
    hdist.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_pos hr l).le)
  have hxl : x l ∈ Metric.ball x₀ ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hdist'.trans_lt hlρ
  -- The upper bound of the Gevrey class at `x l`, with the order `m = N l`.
  set m : ℕ := N * l with hm
  have hT := hG.norm_le_of_flatAt Metric.isOpen_ball
    ((convex_ball x₀ ρ).starConvex (Metric.mem_ball_self hρ)) hf hflat hxl m
  have hfac1 : (1 : ℝ) ≤ m ! := by exact_mod_cast m.factorial_pos
  -- The factorial power is at most `m^(m k)`.
  have hfact : (m ! : ℝ) ^ (s - 1) ≤ (m : ℝ) ^ (m * k) := by
    calc
      (m ! : ℝ) ^ (s - 1) ≤ (m ! : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hfac1 hk
      _ = (m ! : ℝ) ^ k := Real.rpow_natCast _ _
      _ ≤ ((m : ℝ) ^ m) ^ k :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast m.factorial_le_pow) k
      _ = (m : ℝ) ^ (m * k) := (pow_mul _ _ _).symm
  have hRd : |R * ‖x l - x₀‖| ≤ |R| * |C₀| * r ^ l := by
    rw [abs_mul, abs_norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left hdist' (abs_nonneg R)
  have hupper : ‖f (x l)‖ ≤ |C| * (|R| * |C₀| * r ^ l) ^ m * (m : ℝ) ^ (m * k) := by
    have hpow0 : 0 ≤ (m ! : ℝ) ^ (s - 1) := Real.rpow_nonneg (by positivity) _
    calc
      ‖f (x l)‖ ≤ C * (R * ‖x l - x₀‖) ^ m * (m ! : ℝ) ^ (s - 1) := hT
      _ ≤ |C * (R * ‖x l - x₀‖) ^ m| * (m ! : ℝ) ^ (s - 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hpow0
      _ = |C| * |R * ‖x l - x₀‖| ^ m * (m ! : ℝ) ^ (s - 1) := by rw [abs_mul, abs_pow]
      _ ≤ |C| * (|R| * |C₀| * r ^ l) ^ m * (m : ℝ) ^ (m * k) := by
        apply mul_le_mul _ hfact hpow0 (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hRd m) (abs_nonneg C)
  -- `r^(l m) = exp (-(N log (1 / r)) l²)`.
  set e : ℝ := N * -Real.log r * (l : ℝ) ^ 2 with he
  have hrexp : (r ^ l) ^ m = Real.exp (-e) := by
    rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hr, hm, he]
    congr 1
    push_cast
    ring
  have hCl : |C| ≤ max |C| 1 ^ l :=
    (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) hl0)
  have hm' : (m : ℝ) = (N : ℝ) * l := by rw [hm]; push_cast; ring
  have hpowm : (|R| * |C₀|) ^ m = ((|R| * |C₀|) ^ N) ^ l := by rw [hm, pow_mul]
  have hpowk : (m : ℝ) ^ (m * k) = ((N : ℝ) * l) ^ (N * k * l) := by
    rw [hm']; congr 1; rw [hm]; ring
  -- The lower and the upper bound together contradict the choice of `l`.
  have hcontra : Real.exp (δ * (l : ℝ) ^ 2) ≤
      (max |C| 1 * (|R| * |C₀|) ^ N) ^ l * ((N : ℝ) * l) ^ (N * k * l) := by
    calc
      Real.exp (δ * (l : ℝ) ^ 2) = Real.exp (-K * (l : ℝ) ^ 2) * Real.exp e := by
        rw [← Real.exp_add, hδ, he]
        congr 1
        ring
      _ ≤ |C| * (|R| * |C₀| * r ^ l) ^ m * (m : ℝ) ^ (m * k) * Real.exp e :=
        mul_le_mul_of_nonneg_right (hlow.trans hupper) (Real.exp_pos e).le
      _ = |C| * (|R| * |C₀|) ^ m * (m : ℝ) ^ (m * k) * (Real.exp (-e) * Real.exp e) := by
        rw [mul_pow, hrexp]
        ring
      _ = |C| * ((|R| * |C₀|) ^ N) ^ l * ((N : ℝ) * l) ^ (N * k * l) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, hpowm, hpowk]
      _ ≤ (max |C| 1 * (|R| * |C₀|) ^ N) ^ l * ((N : ℝ) * l) ^ (N * k * l) := by
        rw [mul_pow (max |C| 1)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCl (by positivity)) (by positivity)
  exact absurd hcontra (not_le.2 hlt)

/-! ## Flat analytic functions -/

/-- **A flat analytic function vanishes near the point.** A function with values in a complete
space that is flat at `x₀` and real-analytic at `x₀` vanishes on a neighbourhood of `x₀`.

Why it matters: a flat function that is not zero near the point is not real-analytic there, and
this needs no lower bound.
Proof idea: the identity theorem `AnalyticAt.eventuallyEq_of_iteratedFDeriv_eq` for two analytic
functions with the same derivatives of every order at a point, applied to `f` and the zero
function. -/
theorem FlatAt.eventuallyEq_zero_of_analyticAt [CompleteSpace F] {f : E → F} {x₀ : E}
    (hflat : FlatAt f x₀) (ha : AnalyticAt ℝ f x₀) : f =ᶠ[𝓝 x₀] fun _ ↦ 0 :=
  ha.eventuallyEq_of_iteratedFDeriv_eq analyticAt_const fun k ↦ by
    rw [hflat k, iteratedFDeriv_fun_zero]
    rfl

/-- **A flat function that is not zero near the point is not analytic.** If `f`, with values in a
complete space, is flat at `x₀` and `f (x l) ≠ 0` for infinitely many `l` along a sequence
`x l → x₀`, then `f` is not real-analytic at `x₀`.

Why it matters: it excludes analyticity from nonzero values alone, where `FlatAt.not_gevreyAt`
needs a lower bound `exp (-K l²)`.
Proof idea: by `FlatAt.eventuallyEq_zero_of_analyticAt` an analytic `f` would vanish near `x₀`,
hence at `x l` for every large `l`. -/
theorem FlatAt.not_analyticAt [CompleteSpace F] {f : E → F} {x₀ : E} (hflat : FlatAt f x₀)
    {x : ℕ → E} (hx : Tendsto x atTop (𝓝 x₀)) (hne : ∃ᶠ l in atTop, f (x l) ≠ 0) :
    ¬ AnalyticAt ℝ f x₀ := fun ha ↦
  hne ((hx.eventually (hflat.eventuallyEq_zero_of_analyticAt ha)).mono fun _ h ↦ not_not.2 h)

end NavierStokes
