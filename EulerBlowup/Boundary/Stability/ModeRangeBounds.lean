/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankSpan
public import EulerBlowup.Boundary.Stability.AxisBounds
public import EulerBlowup.Boundary.Velocity.SourceBounds
public import BoussinesqBlowup.Boundary.Stability.NonlinearVanishing
public import PDE.Analysis.Calculus.Taylor.Quadratic
public import BoussinesqBlowup.Boundary.Stability.HolderEstimate
import BoussinesqBlowup.Boundary.Stability.VelocityModes

/-!
# The ranges of the linear modes in the weights of `E_{4,m}` (the field `modeRange`)

## Motivation

In the Euler estimate the coefficients of the linear modes are taken at the 3D source `Ω(ω₁)`
and not at `ω₁`. The difference `(aᵢ(Ω(ω₁)) - aᵢ(ω₁)) F̄ᵢ` is small in the energy only if the
ranges `F̄ᵢ` of the modes are finite in the weights of `E_{4,m}`. Are they? (step 4 of the
Euler outline, the comparison of Part I, Section 6.4.6; question `bb-euler`)

## The idea

The one-point components of the Euler inner estimate bound the differences
`(aᵢ(Ω(ω₁)) - aᵢ(ω₁)) F̄ᵢ` of the linear modes by `InnerComparisons.linearModes` times the
weighted sizes of the ranges `F̄ᵢ = P.modeRange D.approx i` (Chen and Hou, Part I, (4.13), (4.16)
and Section 6.4.6). This file proves that these sizes are finite, the field `modeRange` of
`OnePointComparisons`: `|F̄ᵢⱼ| φⱼ`, `|F̄ᵢⱼ| φ_{g,j}` and `|F̄ᵢ,ω| φ₄` are bounded on the quadrant.
The weighted Hölder quotients of the ranges are bounded in the same way.

The range itself is not compactly supported, and the velocity approximation carries no parity
or decay hypothesis. The hypotheses on the approximate space-time solutions
(`Certificates.spaceTime`) provide both ingredients: `F̄ᵢ = F̂_m(0) - (F̂_m(0) - F̄ᵢ)` for the mode
`m` of the `i`-th functional, where

* the initial mismatch `F̂_m(0) - F̄ᵢ` is bounded in all three norms of the components by a
  hypothesis (`SpaceTimeBounds.initial_le`), the decaying and the growing sup norms and the
  weighted Hölder seminorm, so its vorticity is bounded in `X₁` and the axis weight follows
  (`IsComponentBounded.abs_mul_axisWeight_le`, which needs neither parity nor continuity);
* the solution `F̂_m(0)` is `C⁴`, vanishes on the closed upper half-plane outside the box of the
  modes, is odd in `x₀` or vanishes on the axis, and vanishes to third order at the origin, since
  it has the jets of the range (`SpaceTimeCertificates.vanishesToOrder_solution_zero`, from the
  amplitudes of its second correction at time zero) and these vanish
  (`FrozenProfile.Spec.originJet_modeRange_eq_zero`, from `VelocityApproximation.IsRegular`).
  Its jets of order at most two therefore vanish
  (`VanishesToOrder.iteratedFDeriv_eq_zero`, a Taylor expansion along rays), so
  `|F̂_m(0)(x)| ≤ δ x₀ |x|²` near the origin, which every sup weight absorbs
  (`exists_abs_mul_le_of_jets`).

## Main results

* `exists_abs_modeRange_mul_le`: the field `modeRange` of `OnePointComparisons`. There is `K ≥ 0`
  with `|F̄ᵢⱼ| φⱼ ≤ K`, `|F̄ᵢⱼ| φ_{g,j} ≤ K` and `|F̄ᵢ,ω| φ₄ ≤ K` on the quadrant for all `i`, `j`
  (all profiles with `P.Spec`, data and budgets with the bundle).
* `exists_holder_modeRange_le`: there is `M ≥ 0` that bounds the two-point quotients
  `|F̄ᵢⱼ ψⱼ (x) - F̄ᵢⱼ ψⱼ (z)| gⱼ(x - z)` on the quadrant (the same scope).
* `VanishesToOrder.iteratedFDeriv_eq_zero`: a `C²` function that is `O(|x|³)` at the origin on
  the closed upper half-plane has vanishing derivatives of order at most two there (all such
  functions).
* `exists_abs_mul_le_of_jets`: the sup weights of a compactly supported `C³` function with
  vanishing jets of order at most two that vanishes on the axis (all such functions and all
  weights `ρ` with `|ρ(x)| ≤ B (|x₀|^{-1/2} + 1) |x|^{-5/2}` on the disc of the support).

## Relations

The module takes from the bundle the theorem `Certificates.spaceTime` (regularity, parity,
support, the jets at time zero and the norms of the initial mismatch, with
`SpaceTimeCertificates.vanishesToOrder_solution_zero` of `FiniteRank/Corrections.lean`) and the
field `approximation` of `FiniteRankData.Spec` (the ranges vanish to third order, so their jets
vanish: `FrozenProfile.Spec.originJet_modeRange_eq_zero`, `Stability/JetDefect.lean`). The bounds
of the weights on a disc, `exists_decayWeight_le`, `exists_growWeight_le`, `exists_axisWeight_le`,
the Taylor bound `abs_le_and_norm_fderiv_le_of_vanishing` and the Hölder bound
`exists_holder_sub_le` are in `BoussinesqBlowup/Boundary/Analysis/EnergyContinuity.lean`. The
axis weight of a function bounded in `X₁` is `IsComponentBounded.abs_mul_axisWeight_le`
(`AxisBounds.lean`).

`exists_onePointComparisons` (`InnerInputs.lean`) uses `exists_abs_modeRange_mul_le` for the
field `modeRange`, and `InnerInputs.lean` passes `exists_holder_modeRange_le` to
`InnerComparisons.exists_tendencyComparison`. `exists_isComponentBounded_modeRange`
(`ComponentEnvelope.lean`) puts the two bounds together. `FiniteRankNearOrigin.lean` uses
`VanishesToOrder.iteratedFDeriv_eq_zero`.

## What stays open

The constants `K` and `M` are not computed: they contain a bound of the third derivative of
`F̂_m(0)` on a disc, which exists by compactness. The hypotheses on the approximate space-time
solutions are taken from the bundle.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (4.13), (4.16), (4.22),
  Section 6.4.6.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Asymptotics Boussinesq Boussinesq.BoundaryBlowup
open scoped Topology ENNReal

set_option linter.missingDocs true

/-! ### Third-order vanishing and the jets at the origin -/

/-- **Third-order vanishing gives vanishing jets of order at most two**: a `C²` function that is
`O(|x|³)` at the origin within the closed upper half-plane has `g(0) = 0`, `∇g(0) = 0` and
`D²g(0) = 0`. Along each ray `s ↦ s v` with `v₁ ≥ 0` the Peano remainder gives
`s² D²g(0)(v, v)/2 = o(s²)`, so the quadratic form vanishes on the closed upper half-plane, hence
everywhere (`D²g(0)(-v, -v) = D²g(0)(v, v)`), and the symmetric bilinear form `D²g(0)` vanishes
by polarization. -/
theorem _root_.Boussinesq.BoundaryBlowup.VanishesToOrder.iteratedFDeriv_eq_zero {g : ℝ^2 → ℝ}
    (hv : VanishesToOrder 3 g) (hg : ContDiff ℝ 2 g) : ∀ j < 3, iteratedFDeriv ℝ j g 0 = 0 := by
  have hg0 : g 0 = 0 := by
    have h : g =O[𝓝[{x : ℝ^2 | 0 ≤ x 1}] 0] fun x ↦ ‖x - 0‖ ^ 3 := by
      simp only [sub_zero]; exact hv
    exact h.eq_zero_of_norm_pow_within (by simp) (by norm_num)
  have hdg : fderiv ℝ g 0 = 0 :=
    (hv.mono (by norm_num)).fderiv_eq_zero (hg.differentiable (by norm_num) 0)
  set Q := fderiv ℝ (fderiv ℝ g) 0 with hQ
  -- the quadratic form vanishes on the closed upper half-plane
  have hray : ∀ v : ℝ^2, 0 ≤ v 1 → Q v v = 0 := by
    intro v hv1
    by_contra hne
    have hT := PDE.Analysis.quadratic_taylor_isLittleO (hg.contDiffAt (x := 0))
    simp only [zero_add, hg0, hdg, sub_zero, zero_apply] at hT
    set γ : ℝ → ℝ^2 := fun s ↦ s • v with hγdef
    have hγc : Continuous γ := by simp only [hγdef]; fun_prop
    have hγ : Tendsto γ (𝓝[>] 0) (𝓝 0) := by
      simpa [hγdef] using (hγc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hγH : Tendsto γ (𝓝[>] 0) (𝓝[{x : ℝ^2 | 0 ≤ x 1}] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hγ ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 ≤ (s • v) 1
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (le_of_lt hs) hv1
    have h1 := hT.comp_tendsto hγ
    have h2 : (g ∘ γ) =O[𝓝[>] 0] fun s ↦ ‖γ s‖ ^ 3 := hv.comp_tendsto hγH
    have h3 : (fun s ↦ ‖γ s‖ ^ 3) =o[𝓝[>] 0] fun s ↦ ‖γ s‖ ^ 2 := by
      have hn : (fun s ↦ ‖γ s‖) =o[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
        (isLittleO_one_iff ℝ).2 (by simpa using hγ.norm)
      exact (hn.mul_isBigO (isBigO_refl (fun s ↦ ‖γ s‖ ^ 2) (𝓝[>] 0))).congr
        (fun s ↦ by ring) (fun s ↦ by ring)
    have h4 : (fun s ↦ Q (γ s) (γ s) / 2) =o[𝓝[>] 0] fun s ↦ ‖γ s‖ ^ 2 := by
      refine ((h2.trans_isLittleO h3).sub h1).congr_left fun s ↦ ?_
      simp only [Function.comp_apply]
      ring
    have hc : 0 < |Q v v| / (4 * (‖v‖ ^ 2 + 1)) := by
      have := abs_pos.2 hne
      positivity
    obtain ⟨s, hs, hspos⟩ := ((h4.bound hc).and self_mem_nhdsWithin).exists
    have hspos : 0 < s := hspos
    have hQs : Q (γ s) (γ s) / 2 = s ^ 2 * (Q v v / 2) := by
      simp only [hγdef, map_smul, smul_apply, smul_eq_mul]; ring
    have hns : ‖γ s‖ ^ 2 = s ^ 2 * ‖v‖ ^ 2 := by
      simp only [hγdef, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hQs, hns, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg s),
      abs_of_nonneg (by positivity : 0 ≤ s ^ 2 * ‖v‖ ^ 2)] at hs
    have hs2 : 0 < s ^ 2 := by positivity
    have key : |Q v v / 2| ≤ |Q v v| / (4 * (‖v‖ ^ 2 + 1)) * ‖v‖ ^ 2 := by
      have := hs
      rw [show |Q v v| / (4 * (‖v‖ ^ 2 + 1)) * (s ^ 2 * ‖v‖ ^ 2) =
        s ^ 2 * (|Q v v| / (4 * (‖v‖ ^ 2 + 1)) * ‖v‖ ^ 2) by ring] at this
      exact le_of_mul_le_mul_left this hs2
    have hpos := abs_pos.2 hne
    rw [abs_div, abs_two] at key
    have hfrac : |Q v v| / (4 * (‖v‖ ^ 2 + 1)) * ‖v‖ ^ 2 ≤ |Q v v| / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ‖v‖]
    linarith
  -- everywhere, by symmetry of `v ↦ -v`
  have hall : ∀ v : ℝ^2, Q v v = 0 := by
    intro v
    by_cases hv : 0 ≤ v 1
    · exact hray v hv
    · have h := hray (-v) (by simp only [PiLp.neg_apply]; linarith)
      simpa only [map_neg, neg_apply, neg_neg] using h
  -- polarization
  have hsymm : IsSymmSndFDerivAt ℝ g 0 :=
    (hg.contDiffAt (x := 0)).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hQ0 : Q = 0 := by
    ext v w
    have h := hall (v + w)
    simp only [map_add, add_apply, hall v, hall w, zero_add,
      add_zero] at h
    have hs : Q v w = Q w v := hsymm v w
    simp only [zero_apply]
    linarith
  intro j hj
  interval_cases j
  · ext m; simp [hg0]
  · ext m; rw [iteratedFDeriv_one_apply, hdg]; simp
  · ext m; rw [iteratedFDeriv_two_apply, ← hQ, hQ0]; simp

/-! ### Mode-like functions in the sup weights -/

/-- **A mode-like function is bounded in the sup weights**: if `g` is `C³` with vanishing jets of
order at most two at the origin, vanishes on the axis of the closed upper half-plane and vanishes
on the closed upper half-plane beyond the radius `R`, then there is `δ` (a bound of `D³g` on the
disc of radius `R`) with `|g ρ| ≤ B (1 + R^{1/2}) δ` on the quadrant for every weight `ρ` with
`|ρ(x)| ≤ B (|x₀|^{-1/2} + 1) |x|^{-5/2}` on that disc: near the origin `|g(x)| ≤ δ x₀ |x|²`
(`abs_le_and_norm_fderiv_le_of_vanishing`). -/
theorem exists_abs_mul_le_of_jets {g : ℝ^2 → ℝ} (hg : ContDiff ℝ 3 g)
    (h0 : ∀ j < 3, iteratedFDeriv ℝ j g 0 = 0)
    (haxis : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → g y = 0) {R : ℝ} (hR : 0 ≤ R)
    (hfar : ∀ y : ℝ^2, 0 ≤ y 1 → R ≤ ‖y‖ → g y = 0) :
    ∃ δ, 0 ≤ δ ∧ ∀ {ρ : ℝ^2 → ℝ} {B : ℝ}, 0 ≤ B → (∀ y : ℝ^2, y ≠ 0 → ‖y‖ ≤ R →
      |ρ y| ≤ B * (|y 0| ^ (-(1 / 2 : ℝ)) + 1) * ‖y‖ ^ (-(5 / 2 : ℝ))) →
      ∀ x ∈ quadrant, |g x * ρ x| ≤ B * (1 + R ^ (1 / 2 : ℝ)) * δ := by
  obtain ⟨δ, hδ⟩ := (isCompact_closedBall (0 : ℝ^2) R).exists_bound_of_continuousOn
    (hg.continuous_iteratedFDeriv (m := 3) (by norm_num)).continuousOn
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 (Metric.mem_closedBall_self hR))
  refine ⟨δ, hδ0, fun {ρ B} hB hρ x hx ↦ ?_⟩
  have hv : |g x - 0| ≤ δ * (x 0 * ‖x‖ ^ 2) := by
    rw [sub_zero]
    by_cases hxR : R ≤ ‖x‖
    · rw [hfar x hx.2.le hxR, abs_zero]
      have := hx.1
      positivity
    · push Not at hxR
      exact (abs_le_and_norm_fderiv_le_of_vanishing hg h0 haxis
        (fun z _ _ hz ↦ hδ z (mem_closedBall_zero_iff.2 hz)) hx hxR.le).1
  have h := abs_mul_sub_mul_le_of_abs_sub_le hB hR hδ0 hρ hx
    (fun hxR ↦ hfar x hx.2.le hxR) hv
  simpa only [zero_mul, sub_zero] using h

/-! ### The ranges of the linear modes -/

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- The solution `F̂_m(0)` of the mode of the `i`-th functional, component `j`, is bounded in the
sup weights: it is `C⁴`, vanishes to third order at the origin (it is odd or vanishes on the
axis, and has the jets of the range, which vanish), vanishes on the axis and outside the box of
the modes. -/
private theorem exists_abs_solution_mul_le (hP : P.Spec) (C : Certificates P D B)
    (i : Fin D.approx.rank) (j : Fin 3) :
    ∃ δ R, 0 ≤ δ ∧ 0 ≤ R ∧ ∀ {ρ : ℝ^2 → ℝ} {B' : ℝ}, 0 ≤ B' →
      (∀ y : ℝ^2, y ≠ 0 → ‖y‖ ≤ R →
        |ρ y| ≤ B' * (|y 0| ^ (-(1 / 2 : ℝ)) + 1) * ‖y‖ ^ (-(5 / 2 : ℝ))) →
      ∀ x ∈ quadrant, |(D.solution (.inl (some i)) 0).component j x * ρ x| ≤
        B' * (1 + R ^ (1 / 2 : ℝ)) * δ := by
  set m : D.Mode := .inl (some i)
  set g := (D.solution m 0).component j with hgdef
  have hC := C.spaceTime
  have hg4 : ContDiff ℝ 4 g := (hC.regular m 0 j le_rfl).1
  have hv : VanishesToOrder 3 g :=
    hC.vanishesToOrder_solution_zero (m := m)
      (hP.originJet_modeRange_eq_zero (C.approximation hP) i) j
  have h0 := hv.iteratedFDeriv_eq_zero (hg4.of_le (by norm_num))
  have haxis : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → g y = 0 := by
    intro y hy0 hy1
    obtain ⟨hω, hη⟩ := hC.odd m 0 le_rfl
    fin_cases j
    · exact eq_zero_of_apply_zero_eq_zero hω hy1 hy0
    · exact eq_zero_of_apply_zero_eq_zero hη hy1 hy0
    · exact (hC.even m 0 le_rfl).2 y hy0 hy1
  set L := max B.spaceTime.support 0 with hL
  have hfar : ∀ y : ℝ^2, 0 ≤ y 1 → 2 * L + 1 ≤ ‖y‖ → g y = 0 := by
    intro y hy1 hyR
    have h2 : 2 * B.spaceTime.support < ‖y‖ := by
      have : B.spaceTime.support ≤ L := le_max_left _ _
      linarith
    exact hC.support.2 m 0 j y le_rfl hy1 (lt_abs_or_lt_of_two_mul_lt_norm hy1 h2)
  have hR : 0 ≤ 2 * L + 1 := by have : 0 ≤ L := le_max_right _ _; linarith
  obtain ⟨δ, hδ0, hδ⟩ := exists_abs_mul_le_of_jets (hg4.of_le (by norm_num)) h0 haxis hR hfar
  exact ⟨δ, 2 * L + 1, hδ0, hR, fun hB hρ x hx ↦ hδ hB hρ x hx⟩

/-- The initial mismatch of the mode of the `i`-th functional in the sup weights and, for the
vorticity, in the axis weight, from the bounds of its mode norms in the bundle
(`SpaceTimeBounds.initial_le`). -/
private theorem abs_mismatch_mul_le (C : Certificates P D B) (i : Fin D.approx.rank) (j : Fin 3)
    {x : ℝ^2} (hx : x ∈ quadrant) :
    |(D.solution (.inl (some i)) 0 - D.range P (.inl (some i))).component j x| *
        decayWeight j x ≤ max (B.spaceTime.initial (.inl (some i)) 0 j) 0 ∧
      |(D.solution (.inl (some i)) 0 - D.range P (.inl (some i))).component j x| *
        growWeight j x ≤ max (B.spaceTime.initial (.inl (some i)) 1 j) 0 ∧
      |(D.solution (.inl (some i)) 0 - D.range P (.inl (some i))).omega x| * axisWeight x ≤
        max (B.spaceTime.initial (.inl (some i)) 0 0) 0 +
          max (B.spaceTime.initial (.inl (some i)) 1 0) 0 +
          max (B.spaceTime.initial (.inl (some i)) 2 0) 0 := by
  set m : D.Mode := .inl (some i)
  set f := fun j : Fin 3 ↦ (D.solution m 0 - D.range P m).component j
  have hnorm : ∀ n j, modeNorm n j (f j) ≤ ENNReal.ofReal (max (B.spaceTime.initial m n j) 0) :=
    fun n j ↦ (C.spaceTime.initial_le m n j).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hsup : ∀ (n : Fin 3) (ρ : ℝ^2 → ℝ) (j : Fin 3), (∀ y, 0 ≤ ρ y) →
      modeNorm n j (f j) = weightedNorm (f j) ρ → ∀ y ∈ quadrant,
        |f j y| * ρ y ≤ max (B.spaceTime.initial m n j) 0 := by
    intro n ρ j hρ hn y hy
    have h := abs_mul_le_of_weightedNorm_le (le_max_right _ _) ((hn.symm.le).trans (hnorm n j)) hy
    rwa [abs_mul, abs_of_nonneg (hρ y)] at h
  have hdecay := hsup 0 (decayWeight j) j (decayWeight_nonneg j) (by simp [modeNorm])
  refine ⟨hdecay x hx, hsup 1 (growWeight j) j
    (fun y ↦ (decayWeight_nonneg j y).trans (decayWeight_le_growWeight j y))
    (by simp [modeNorm]) x hx, ?_⟩
  -- the axis weight from the bound of the vorticity of the mismatch in `X₁`
  have hd0 := hsup 0 (decayWeight 0) 0 (decayWeight_nonneg 0) (by simp [modeNorm])
  have hg0 := hsup 1 (growWeight 0) 0
    (fun y ↦ (decayWeight_nonneg 0 y).trans (decayWeight_le_growWeight 0 y)) (by simp [modeNorm])
  have hH : ∀ y ∈ quadrant, ∀ z ∈ quadrant, y ≠ z →
      |f 0 y * holderWeight 0 y - f 0 z * holderWeight 0 z| * holderGap 0 (y - z) ≤
        max (B.spaceTime.initial m 2 0) 0 := fun y hy z hz _ ↦
    abs_sub_mul_le_of_weightedHolder_le (le_max_right _ _)
      ((show modeNorm 2 0 (f 0) = weightedHolder 0 (f 0) by simp [modeNorm]) ▸ hnorm 2 0) hy hz
  have h0 := le_max_right (B.spaceTime.initial m 0 0) 0
  have h1 := le_max_right (B.spaceTime.initial m 1 0) 0
  have h2 := le_max_right (B.spaceTime.initial m 2 0) 0
  have hX : IsComponentBounded 0 0 (f 0) (max (B.spaceTime.initial m 0 0) 0 +
      max (B.spaceTime.initial m 1 0) 0 + max (B.spaceTime.initial m 2 0) 0) :=
    { decay := fun y hy ↦ by
        have := hd0 y hy
        simp only [componentDecayWeight, Matrix.cons_val_zero]
        linarith
      grow := fun y hy ↦ by
        have := hg0 y hy
        simp only [componentGrowWeight, Matrix.cons_val_zero]
        linarith
      holder := fun y hy z hz hyz ↦ by
        have := hH y hy z hz hyz
        linarith }
  exact hX.abs_mul_axisWeight_le hx

/-- **The field `modeRange` of `OnePointComparisons`**: the ranges `F̄ᵢ` of the linear modes are
bounded in the decaying and growing weights of their components, and their vorticity components
in the axis weight `φ₄`, on the quadrant. It matters because the difference of the linear modes
of the Euler and the Boussinesq estimates is a small coefficient times a range, so the ranges
must be finite in these weights. Proof: with `m` the mode of `aᵢ`,
`F̄ᵢ = F̂_m(0) - (F̂_m(0) - F̄ᵢ)`: the solution is bounded by `exists_abs_solution_mul_le` (with the
weight bounds `exists_decayWeight_le`, `exists_growWeight_le`, `exists_axisWeight_le` on the disc
of the modes), the mismatch by the bounds of its mode norms in the bundle. -/
theorem exists_abs_modeRange_mul_le (hP : P.Spec) (C : Certificates P D B) :
    ∃ K, 0 ≤ K ∧ ∀ i j, ∀ x ∈ quadrant,
      |(P.modeRange D.approx i).component j x| * decayWeight j x ≤ K ∧
        |(P.modeRange D.approx i).component j x| * growWeight j x ≤ K ∧
        |(P.modeRange D.approx i).omega x| * axisWeight x ≤ K := by
  -- the constant of one range component
  have hone : ∀ i j, ∃ k, 0 ≤ k ∧ ∀ x ∈ quadrant,
      |(P.modeRange D.approx i).component j x| * decayWeight j x ≤ k ∧
        |(P.modeRange D.approx i).component j x| * growWeight j x ≤ k ∧
        |(P.modeRange D.approx i).omega x| * axisWeight x ≤ k := by
    intro i j
    obtain ⟨δ, R, hδ, hR, hsol⟩ := exists_abs_solution_mul_le hP C i j
    obtain ⟨δ₀, R₀, hδ₀, hR₀, hsol₀⟩ := exists_abs_solution_mul_le hP C i 0
    obtain ⟨Bd, hBd, hd⟩ := exists_decayWeight_le j hR
    obtain ⟨Bg, hBg, hgw⟩ := exists_growWeight_le j hR
    obtain ⟨Ba, hBa, ha⟩ := exists_axisWeight_le hR₀
    set m : D.Mode := .inl (some i)
    set k := Bd * (1 + R ^ (1 / 2 : ℝ)) * δ + Bg * (1 + R ^ (1 / 2 : ℝ)) * δ +
      Ba * (1 + R₀ ^ (1 / 2 : ℝ)) * δ₀ + (max (B.spaceTime.initial m 0 j) 0 +
        max (B.spaceTime.initial m 1 j) 0 + (max (B.spaceTime.initial m 0 0) 0 +
          max (B.spaceTime.initial m 1 0) 0 + max (B.spaceTime.initial m 2 0) 0)) with hk
    have hk0 : 0 ≤ k := by positivity
    refine ⟨k, hk0, fun x hx ↦ ?_⟩
    obtain ⟨hm₁, hm₂, hm₃⟩ := abs_mismatch_mul_le C i j hx
    have hsplit : ∀ j, (P.modeRange D.approx i).component j x =
        (D.solution m 0).component j x - (D.solution m 0 - D.range P m).component j x := by
      intro j
      simp only [m, PerturbationState.sub_component, FiniteRankData.range, Pi.sub_apply]
      ring
    have hρd := decayWeight_nonneg j x
    have hρg := (decayWeight_nonneg j x).trans (decayWeight_le_growWeight j x)
    have hρa := (axisWeight_pos hx).le
    have htri : ∀ (j : Fin 3) (ρ : ℝ), 0 ≤ ρ →
        |(P.modeRange D.approx i).component j x| * ρ ≤
          |(D.solution m 0).component j x * ρ| +
            |(D.solution m 0 - D.range P m).component j x| * ρ := by
      intro j ρ hρ
      rw [hsplit j, abs_mul _ ρ, abs_of_nonneg hρ, ← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_sub _ _) hρ
    have e1 := hsol hBd hd x hx
    have e2 := hsol hBg hgw x hx
    have e3 := hsol₀ hBa ha x hx
    have hmax : 0 ≤ max (B.spaceTime.initial m 0 j) 0 ∧ 0 ≤ max (B.spaceTime.initial m 1 j) 0 ∧
        0 ≤ max (B.spaceTime.initial m 0 0) 0 ∧ 0 ≤ max (B.spaceTime.initial m 1 0) 0 ∧
        0 ≤ max (B.spaceTime.initial m 2 0) 0 :=
      ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
    have p1 : 0 ≤ Bd * (1 + R ^ (1 / 2 : ℝ)) * δ := by positivity
    have p2 : 0 ≤ Bg * (1 + R ^ (1 / 2 : ℝ)) * δ := by positivity
    have p3 : 0 ≤ Ba * (1 + R₀ ^ (1 / 2 : ℝ)) * δ₀ := by positivity
    refine ⟨?_, ?_, ?_⟩
    · have := htri j _ hρd
      linarith
    · have := htri j _ hρg
      linarith
    · have := htri 0 _ hρa
      simp only [PerturbationState.component_zero] at this e3
      linarith
  choose k hk0 hk using hone
  refine ⟨∑ i, ∑ j, k i j, Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hk0 i j,
    fun i j x hx ↦ ?_⟩
  have hle : k i j ≤ ∑ i, ∑ j, k i j :=
    (Finset.single_le_sum (f := fun j ↦ k i j) (fun j _ ↦ hk0 i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, k i j)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hk0 i j) (Finset.mem_univ i))
  obtain ⟨h1, h2, h3⟩ := hk i j x hx
  exact ⟨h1.trans hle, h2.trans hle, h3.trans hle⟩

/-- The solution `F̂_m(0)` of the mode of the `i`-th functional, component `j`, has a finite
weighted Hölder seminorm: it is `C⁴`, its jets of order at most two vanish at the origin and it
vanishes on the closed upper half-plane outside the box of the modes, so `|F̂| ≤ δ |x|³` and
`‖DF̂‖ ≤ δ |x|²` on the quadrant (`abs_le_and_norm_fderiv_le_of_jets`), which bounds the
two-point quotients of `F̂ ψⱼ` (`exists_holder_sub_le`). -/
private theorem exists_holder_solution_le (hP : P.Spec) (C : Certificates P D B)
    (i : Fin D.approx.rank) (j : Fin 3) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ quadrant, ∀ z ∈ quadrant,
      |((D.solution (.inl (some i)) 0).component j x * holderWeight j x -
          (D.solution (.inl (some i)) 0).component j z * holderWeight j z) *
        holderGap j (x - z)| ≤ M := by
  set m : D.Mode := .inl (some i)
  set g := (D.solution m 0).component j with hgdef
  have hC := C.spaceTime
  have hg4 : ContDiff ℝ 4 g := (hC.regular m 0 j le_rfl).1
  have hv : VanishesToOrder 3 g :=
    hC.vanishesToOrder_solution_zero (m := m)
      (hP.originJet_modeRange_eq_zero (C.approximation hP) i) j
  have h0 := hv.iteratedFDeriv_eq_zero (hg4.of_le (by norm_num))
  set L := max B.spaceTime.support 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  set R := 2 * L + 1 with hR
  have hR0 : 0 < R := by linarith
  have hfar : ∀ y : ℝ^2, 0 ≤ y 1 → R ≤ ‖y‖ → g y = 0 := by
    intro y hy1 hyR
    have h2 : 2 * B.spaceTime.support < ‖y‖ := by
      have : B.spaceTime.support ≤ L := le_max_left _ _
      linarith
    exact hC.support.2 m 0 j y le_rfl hy1 (lt_abs_or_lt_of_two_mul_lt_norm hy1 h2)
  obtain ⟨δ, hδ⟩ := (isCompact_closedBall (0 : ℝ^2) (R + 1)).exists_bound_of_continuousOn
    (hg4.continuous_iteratedFDeriv (m := 3) (by norm_num)).continuousOn
  have hδ0 : 0 ≤ δ :=
    (norm_nonneg _).trans (hδ 0 (Metric.mem_closedBall_self (by linarith)))
  have hjets : ∀ y ∈ quadrant, ‖y‖ ≤ R + 1 → |g y| ≤ δ * ‖y‖ ^ 3 ∧
      ‖fderiv ℝ g y‖ ≤ δ * ‖y‖ ^ 2 := fun y hy hyR ↦
    abs_le_and_norm_fderiv_le_of_jets (hg4.of_le (by norm_num)) h0
      (fun w _ _ hw ↦ hδ w (mem_closedBall_zero_iff.2 hw)) hy.1.le hy.2.le hyR
  have hzero : ∀ y ∈ quadrant, R + 1 < ‖y‖ → g =ᶠ[𝓝 y] fun _ ↦ 0 := by
    intro y hy hyR
    have hopen : IsOpen {w : ℝ^2 | w ∈ quadrant ∧ R < ‖w‖} :=
      isOpen_quadrant.inter (isOpen_lt continuous_const continuous_norm)
    filter_upwards [hopen.mem_nhds ⟨hy, by linarith⟩] with w hw
    exact hfar w hw.1.2.le hw.2.le
  obtain ⟨M, hM0, hM⟩ := exists_holder_sub_le j hR0
  refine ⟨M * δ, mul_nonneg hM0 hδ0, fun x hx z hz ↦ hM g δ hδ0
    (hg4.differentiable (by norm_num)).differentiableOn
    (fun y hy hyR ↦ hfar y hy.2.le hyR) (fun y hy ↦ ?_) (fun y hy ↦ ?_) x hx z hz⟩
  · by_cases hyR : ‖y‖ ≤ R + 1
    · exact (hjets y hy hyR).1
    · rw [(hzero y hy (not_le.1 hyR)).self_of_nhds, abs_zero]
      positivity
  · by_cases hyR : ‖y‖ ≤ R + 1
    · exact (hjets y hy hyR).2
    · rw [(hzero y hy (not_le.1 hyR)).fderiv_eq, (hasFDerivAt_const (0 : ℝ) y).fderiv,
        norm_zero]
      positivity

/-- **The Hölder bound of the ranges of the linear modes**, the input `hF` of
`InnerComparisons.exists_tendencyComparison`: the two-point quotients
`|F̄ᵢⱼ ψⱼ (x) - F̄ᵢⱼ ψⱼ (z)| gⱼ(x - z)` of the ranges `F̄ᵢ = P.modeRange D.approx i` are bounded
on the quadrant. Proof: with `m` the mode of `aᵢ`, `F̄ᵢ = F̂_m(0) - (F̂_m(0) - F̄ᵢ)`: the initial
mismatch is bounded by the hypothesis on its weighted Hölder norm (`SpaceTimeBounds.initial_le`),
the solution by `exists_holder_solution_le`. -/
theorem exists_holder_modeRange_le (hP : P.Spec) (C : Certificates P D B) :
    ∃ M, 0 ≤ M ∧ ∀ i j, ∀ x ∈ quadrant, ∀ z ∈ quadrant,
      |(P.modeRange D.approx i).component j x * holderWeight j x -
          (P.modeRange D.approx i).component j z * holderWeight j z| * holderGap j (x - z) ≤ M := by
  have hone : ∀ i j, ∃ k, 0 ≤ k ∧ ∀ x ∈ quadrant, ∀ z ∈ quadrant,
      |(P.modeRange D.approx i).component j x * holderWeight j x -
          (P.modeRange D.approx i).component j z * holderWeight j z| * holderGap j (x - z) ≤ k := by
    intro i j
    set m : D.Mode := .inl (some i)
    obtain ⟨M, hM0, hM⟩ := exists_holder_solution_le hP C i j
    set f := (D.solution m 0 - D.range P m).component j with hf
    have hfH : weightedHolder j f ≤ ENNReal.ofReal (B.spaceTime.initial m 2 j) :=
      (show modeNorm 2 j f = weightedHolder j f by simp [modeNorm]) ▸ C.spaceTime.initial_le m 2 j
    refine ⟨M + max (B.spaceTime.initial m 2 j) 0, add_nonneg hM0 (le_max_right _ _),
      fun x hx z hz ↦ ?_⟩
    have hsplit : ∀ y, (P.modeRange D.approx i).component j y =
        (D.solution m 0).component j y - f y := by
      intro y
      simp only [hf, m, PerturbationState.sub_component, FiniteRankData.range, Pi.sub_apply]
      ring
    have hs := hM x hx z hz
    have hm := abs_sub_mul_holderGap_le_of_weightedHolder_le hfH hx hz
    have hg := holderGap_nonneg j (x - z)
    rw [hsplit, hsplit, ← abs_of_nonneg hg, ← abs_mul]
    have heq : (((D.solution m 0).component j x - f x) * holderWeight j x -
          ((D.solution m 0).component j z - f z) * holderWeight j z) * holderGap j (x - z) =
        ((D.solution m 0).component j x * holderWeight j x -
            (D.solution m 0).component j z * holderWeight j z) * holderGap j (x - z) -
          (f x * holderWeight j x - f z * holderWeight j z) * holderGap j (x - z) := by ring
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add hs hm)
  choose k hk0 hk using hone
  refine ⟨∑ i, ∑ j, k i j, Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hk0 i j,
    fun i j x hx z hz ↦ (hk i j x hx z hz).trans ?_⟩
  exact (Finset.single_le_sum (f := fun j ↦ k i j) (fun j _ ↦ hk0 i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i ↦ ∑ j, k i j)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hk0 i j) (Finset.mem_univ i))

end Euler.BoundaryBlowup
