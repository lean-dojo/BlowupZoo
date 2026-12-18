/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/SmoothPeriodicHolder.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.PeriodicLift
public import Euler.Torus.Fourier.HolderTail
public import Euler.Torus.Hierarchy.PhaseJetBounds
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Smooth periodic fields have finite norms `C^{m,1/2}`, uniformly on a closed time slab

A smooth periodic field `f` has bounded derivatives, and bounds for `Dʲf` and `D^{j+1}f` control the
half-Hölder seminorm of `Dʲf`, so its norms `C^{m,1/2}` are finite.
`TorusEuler.exists_spatialHolderHalfNorm_bound_of_contDiffOn_periodic`: if `F` is jointly smooth on
`[a, b] × ℝ³`, `a < b`, and periodic at each time, then for every `m` some `K` bounds
`‖F(t)‖_{C^{m,1/2}}` on `[a, b]`. `Euler.Torus.Paper.PhysicalCutoff` and
`Euler.Torus.Endpoint.PhysicalJetData` use it, and eleven modules use
`TorusEuler.spatialHolderHalf_of_contDiff_periodic`, the case of a field without time.

## Motivation

Proposition 5.11 of the paper measures the approximate solution `V` in `C_t C^{P,1/2}` and its
residual in `C_t C^{1,1/2}`. Are these norms finite for a field of which one only knows that it is
smooth and periodic on a closed time slab? This module proves uniform spatial Hölder bounds for such
fields: the norms are finite, with a bound that does not depend on the time. So the quantity `ε_Λ`
of (5.55) is a finite number, and the estimates of the truncation step apply to smooth periodic
fields without further hypotheses.

## The idea

A Hölder quotient of exponent one half is controlled by the supremum of the function and the
supremum of its derivative. Indeed `|g(x) - g(y)|` is at most `2 sup|g|` and at most
`sup|Dg| |x - y|`, hence at most `(2 sup|g| sup|Dg|)^{1/2} |x - y|^{1/2}`; this is the inequality
before (D.2) in Appendix D of the paper. So bounds for the derivatives of the orders `j` and `j + 1`
give the Hölder seminorm of the derivative of order `j`. For a field that is jointly smooth on
`[a, b] × ℝ³`, each spatial derivative is jointly continuous up to the ends of the time interval. It
is therefore bounded on the compact set `[a, b] × [-1/2, 1/2]³`, and by periodicity on all of
`[a, b] × ℝ³`.

## Main results

* **lemma** `TorusEuler.spatialHolderHalf_of_bounded_jets`: a smooth field on `ℝ³` whose derivatives
  of the orders `j ≤ m + 1` are bounded by `B j` is of class `C^{m,1/2}`, with norm at most
  `Σ_{j ≤ m} (B j + (2 B j B (j + 1))^{1/2})`.
* **lemma** `TorusEuler.continuousOn_spatial_jet_of_contDiffOn_Icc`: for a field that is jointly
  smooth on `[a, b] × ℝ³`, `a < b`, each spatial derivative is jointly continuous on `[a, b] × ℝ³`.
* **lemma** `TorusEuler.exists_bound_spatial_jet_of_contDiffOn_periodic`: if moreover the field is
  periodic at each time of `[a, b]`, each spatial derivative is bounded on `[a, b] × ℝ³`.
* **lemma** `TorusEuler.exists_spatialHolderHalfNorm_bound_of_contDiffOn_periodic`: under the same
  hypotheses, for every `m` there is `K` with `‖F(t)‖_{C^{m,1/2}} ≤ K` for all `t ∈ [a, b]`.
* **lemma** `TorusEuler.spatialHolderHalf_of_contDiff_periodic`: every smooth periodic field on `ℝ³`
  is of class `C^{m,1/2}`, for every `m`.

## Relations

The module uses `norm_iteratedFDeriv_sub_le_sqrt` of `Euler.Torus.Hierarchy.PhaseJetBounds`, the
centered cell and `exists_sub_latticeVector_mem_centeredCell` of `Euler.Torus.Flow.PeriodicLift`,
and the norms of `Euler.Torus.Fourier.HolderTail`. `spatialHolderHalf_of_contDiff_periodic` is used
in the folders `Induction`, `Limit`, `Terminal` and `Endpoint` to place the smooth fields of the
construction in the Hölder classes. `Euler.Torus.Paper.PhysicalCutoff` uses
`exists_spatialHolderHalfNorm_bound_of_contDiffOn_periodic` for Proposition 5.11, and
`Euler.Torus.Endpoint.PhysicalJetData` uses the bounds for the data of the endpoint problem.
`spatialHolderHalf_of_bounded_jets` is used in `Euler.Torus.Limit.PeriodicEulerLimit` and
`Euler.Torus.Limit.PeriodicEulerMomentumJets`.

## What stays open

The uniform bounds are existence statements. The constant is the supremum of a continuous function
on a compact set, and it is not related to the parameters of the construction. The quantitative
bounds for the stages are proved in the folders `Hierarchy` and `Induction`. The time slab is closed
with `a < b`.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform adjacent spatial jet bounds control the lift half-Hölder norm. Let `f` be smooth on `ℝ³`
and let `B j` bound the derivative of order `j` of `f` everywhere, for `j ≤ m + 1`. Then `f` is of
class `C^{m,1/2}`, and its norm is at most the sum over `j ≤ m` of `B j + (2 B j B (j + 1))^{1/2}`.
This is the passage from supremum bounds to Hölder norms at the cost of one derivative, as before
(D.2) in Appendix D of the paper. The modules on the limit use it for the convergence in
`C^{m,1/2}`. The increments of the `j`-th derivative are bounded both by `2 B j` and by
`B (j + 1) |v|`, which bounds its Hölder quotient. -/
theorem spatialHolderHalf_of_bounded_jets {f : Vec3 → E} {m : ℕ}
    (hf : ContDiff ℝ ∞ f) (B : ℕ → ℝ)
    (hB : ∀ j ≤ m + 1, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B j) :
    SpatialHolderHalf m f ∧ spatialHolderHalfNorm m f ≤
      ∑ j ∈ Finset.range (m + 1), (B j + Real.sqrt (2 * B j * B (j + 1))) := by
  have hb (j : ℕ) (hj : j ≤ m + 1) : 0 ≤ B j := (norm_nonneg _).trans (hB j hj 0)
  have hsup (j : ℕ) (hj : j ≤ m) (x : Vec3) : ‖iteratedFDeriv ℝ j f x‖ ≤ B j :=
    hB j (hj.trans (Nat.le_succ _)) x
  have hquot (j : ℕ) (hj : j ≤ m) (p : Vec3 × Vec3) :
      spatialHolderHalfQuotient (iteratedFDeriv ℝ j f) p ≤ Real.sqrt (2 * B j * B (j + 1)) := by
    rcases p with ⟨x, v⟩
    by_cases hv : v = 0
    · simp [spatialHolderHalfQuotient, hv]
    · apply (div_le_iff₀ (Real.sqrt_pos.2 (norm_pos_iff.2 hv))).2
      simpa only [add_sub_cancel_left] using norm_iteratedFDeriv_sub_le_sqrt hf
        (hb j (hj.trans (Nat.le_succ _))) (hb (j + 1) (Nat.succ_le_succ hj))
        (hsup j hj) (hB (j + 1) (Nat.succ_le_succ hj)) (x + v) x
  refine ⟨⟨hf.of_le (by simp), fun j hj =>
    ⟨⟨B j, forall_mem_range.mpr (hsup j hj)⟩, ⟨_, forall_mem_range.mpr (hquot j hj)⟩⟩⟩, ?_⟩
  unfold spatialHolderHalfNorm
  apply Finset.sum_le_sum
  intro j hj
  exact add_le_add (ciSup_le (hsup j (Finset.mem_range_succ_iff.mp hj)))
    (ciSup_le (hquot j (Finset.mem_range_succ_iff.mp hj)))

/-- Restricting the joint Taylor series to the spatial directions gives the joint continuity of each
spatial jet, including at the time endpoints: for `F` jointly smooth on `[a, b] × ℝ³` with `a < b`
and every `j`, the map `(t, x) ↦ Dʲ(F t)(x)` is continuous on `[a, b] × ℝ³`. This makes the spatial
derivatives bounded on a compact part of the slab. -/
theorem continuousOn_spatial_jet_of_contDiffOn_Icc {a b : ℝ} (hab : a < b)
    {F : ℝ → Vec3 → E}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc a b ×ˢ (univ : Set Vec3))) (j : ℕ) :
    ContinuousOn (fun p : ℝ × Vec3 => iteratedFDeriv ℝ j (F p.1) p.2)
      (Icc a b ×ˢ (univ : Set Vec3)) := by
  let S : Set (ℝ × Vec3) := Icc a b ×ˢ univ
  let i := ContinuousLinearMap.inr ℝ ℝ Vec3
  let C := ContinuousMultilinearMap.compContinuousLinearMapL (F := E) (fun _ : Fin j => i)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  -- the spatial derivative of a time slice is the joint derivative within the slab, restricted to
  -- the spatial directions
  have hEq : EqOn (fun p : ℝ × Vec3 => iteratedFDeriv ℝ j (F p.1) p.2)
      (fun p => C (iteratedFDerivWithin ℝ j (Function.uncurry F) S p)) S := by
    rintro ⟨t, x⟩ hp
    let g : Vec3 →ᴬ[ℝ] (ℝ × Vec3) := i.toContinuousAffineMap + ContinuousAffineMap.const ℝ Vec3 (t, 0)
    have hg (y : Vec3) : g y = (t, y) := by
      change (0 + t, y + 0) = (t, y)
      simp
    have hgi : g.contLinear = i := by
      simp [g, ContinuousAffineMap.add_contLinear]
    have hpre : g ⁻¹' S = univ := by
      apply eq_univ_of_forall
      intro y
      change g y ∈ S
      rw [hg]
      exact ⟨hp.1, mem_univ y⟩
    have hx : x ∈ g ⁻¹' S := hpre ▸ mem_univ x
    have hpreDiff : UniqueDiffOn ℝ (g ⁻¹' S) := hpre ▸ uniqueDiffOn_univ
    have HG := (hF.ftaylorSeriesWithin hS).comp_continuousAffineMap g
    have H := HG.eq_iteratedFDerivWithin_of_uniqueDiffOn (show (j : ℕ∞ω) ≤ ∞ by simp) hpreDiff hx
    change (iteratedFDerivWithin ℝ j (Function.uncurry F) S (g x)).compContinuousLinearMap
      (fun _ => g.contLinear) = iteratedFDerivWithin ℝ j (Function.uncurry F ∘ g) (g ⁻¹' S) x at H
    rw [hpre, iteratedFDerivWithin_univ, hg, hgi, show Function.uncurry F ∘ g = F t from
      funext fun y => by rw [Function.comp_apply, hg]; rfl] at H
    exact H.symm
  exact (C.continuous.comp_continuousOn (hF.continuousOn_iteratedFDerivWithin (by simp) hS)).congr hEq

/-- Each spatial jet of a jointly smooth periodic field is uniformly bounded on the closed slab: for
`F` jointly smooth on `[a, b] × ℝ³`, `a < b`, and periodic at each time of `[a, b]`, and for every
`j`, there is `B` with `|Dʲ(F t)(x)| ≤ B` for all `t ∈ [a, b]` and all `x`.
`Euler.Torus.Endpoint.PhysicalJetData` and `Euler.Torus.Endpoint.PhysicalMeanEstimate` use it for
the data of the endpoint problem. The derivative is continuous on the compact set
`[a, b] × [-1/2, 1/2]³`, and periodicity carries the bound to all of `ℝ³`. -/
theorem exists_bound_spatial_jet_of_contDiffOn_periodic {a b : ℝ} (hab : a < b)
    {F : ℝ → Vec3 → E}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc a b ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc a b, SpatiallyPeriodic (F t)) (j : ℕ) :
    ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, ‖iteratedFDeriv ℝ j (F t) x‖ ≤ B := by
  let f := fun p : ℝ × Vec3 => iteratedFDeriv ℝ j (F p.1) p.2
  have hK : IsCompact (Icc a b ×ˢ centeredCell) := isCompact_Icc.prod isCompact_centeredCell
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := f)
    ((continuousOn_spatial_jet_of_contDiffOn_Icc hab hF j).mono (prod_mono_right (subset_univ _)))
  refine ⟨B, fun t ht x => ?_⟩
  obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell x
  have hj : iteratedFDeriv ℝ j (F t) x = iteratedFDeriv ℝ j (F t) (x - latticeVector n) := by
    calc
      _ = iteratedFDeriv ℝ j (F t) (x - latticeVector n + latticeVector n) := by rw [sub_add_cancel]
      _ = iteratedFDeriv ℝ j (fun y => F t (y + latticeVector n)) (x - latticeVector n) :=
        (iteratedFDeriv_comp_add_right j (latticeVector n) (x - latticeVector n)).symm
      _ = _ := by rw [show (fun y => F t (y + latticeVector n)) = F t from funext (hper t ht n)]
  rw [hj]
  exact hB (t, x - latticeVector n) ⟨ht, hn⟩

/-- Smooth spatially periodic fields on a nondegenerate compact time slab have a uniform spatial
half-Hölder norm at every finite order: for `F` jointly smooth on `[a, b] × ℝ³`, `a < b`, and
periodic at each time of `[a, b]`, and for every `m`, there is `K` such that `F t` is of class
`C^{m,1/2}` with norm at most `K` for all `t ∈ [a, b]`. So the norms `C_t C^{m,1/2}` of the paper
are finite for an approximate solution and its residual; `Euler.Torus.Paper.PhysicalCutoff` uses
this for Proposition 5.11. It combines `exists_bound_spatial_jet_of_contDiffOn_periodic` with
`spatialHolderHalf_of_bounded_jets`. -/
theorem exists_spatialHolderHalfNorm_bound_of_contDiffOn_periodic {a b : ℝ} (hab : a < b)
    {F : ℝ → Vec3 → E}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc a b ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc a b, SpatiallyPeriodic (F t)) (m : ℕ) :
    ∃ K : ℝ, ∀ t ∈ Icc a b, SpatialHolderHalf m (F t) ∧ spatialHolderHalfNorm m (F t) ≤ K := by
  choose B hB using exists_bound_spatial_jet_of_contDiffOn_periodic hab hF hper
  refine ⟨∑ j ∈ Finset.range (m + 1), (B j + Real.sqrt (2 * B j * B (j + 1))), fun t ht => ?_⟩
  have hslice : ContDiff ℝ ∞ (F t) := contDiffOn_univ.mp
    (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht, mem_univ x⟩))
  exact spatialHolderHalf_of_bounded_jets hslice B (fun j _ x => hB j t ht x)

/-- A smooth periodic lift has finite spatial half-Hölder norm at every order: every smooth periodic
field `f` on `ℝ³` is of class `C^{m,1/2}`, for every `m`. Many modules use it to apply the Hölder
estimates of this folder to the smooth fields of the construction. It is the case of a field that
does not depend on time of `exists_spatialHolderHalfNorm_bound_of_contDiffOn_periodic`. -/
theorem spatialHolderHalf_of_contDiff_periodic {f : Vec3 → E}
    (hf : ContDiff ℝ ∞ f) (hper : SpatiallyPeriodic f) (m : ℕ) : SpatialHolderHalf m f := by
  have hF : ContDiffOn ℝ ∞ (Function.uncurry (fun _ : ℝ => f))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set Vec3)) := (hf.comp contDiff_snd).contDiffOn
  obtain ⟨_, h⟩ := exists_spatialHolderHalfNorm_bound_of_contDiffOn_periodic
    (by norm_num) hF (fun _ _ => hper) m
  exact (h 0 (by norm_num)).1

end

end TorusEuler
