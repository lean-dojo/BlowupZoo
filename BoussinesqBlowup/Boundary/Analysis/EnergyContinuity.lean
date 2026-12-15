/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Analysis.EnergyBootstrap
public import PDE.Analysis.Calculus.Radial.PowerSum
public import PDE.Analysis.Calculus.Taylor.Vanishing
public import PDE.Analysis.Topology.UniformConvergence.Supremum
public import PDE.Spaces.Holder.Homogeneous
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import BoussinesqBlowup.Boundary.Analysis.AnisotropicWeight
import BoussinesqBlowup.Boundary.Analysis.HolderGap
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.Analysis.MeasureTheory.Integral.PlanarInverseRadius

/-!
# Continuity in time of the energy `E₄`

## Motivation

Why is `t ↦ E₄(W₁(t), W(t))` continuous, as the bootstrap lemma requires, and which regularity in
time of the perturbation gives it? (step 4 of the outline, the bootstrap; question `bb-steps`)

## The idea

Chen and Hou apply their bootstrap lemma (Part I, Lemmas A.1 and A.2) to `E₄(W₁(t), W(t))`. The
version of 9 December 2026 asks in Lemmas A.1 and A.2 that the functions be continuous in time
with values in `L^∞` and uses that the energy is continuous. The bootstrap only uses this
continuity (`energy₄_lt_of_bootstrap_of_pos` takes it as the hypothesis `hE`). The energy combines
weighted sup norms with weights singular at the origin and on the axis `x₁ = 0`, weighted Hölder
seminorms with the weight `ψ₂ ~ |x|^{-5/2}`, growing weights at infinity and six scalar
functionals, so continuity needs the qualitative regularity of Part I, Lemma 4.7: the time
differences of `W₁` vanish to third order at the origin and to first order on the axis, and they
vanish beyond a fixed radius.

`IsEnergyRegularOn W₁ W I R` collects what is used:

* beyond the radius `R` the states do not change in time (Lemma 4.7: `Ŵ₂` has compact support
  and the total solution has compact support on `[0, t̄]`, so there `W₁ = -W̄`);
* the time differences `D = W₁(s) - W₁(t)` satisfy `|D(x)| ≤ ε x₁ |x|²` and
  `|∇D(x)| ≤ ε |x|²` on the quadrant for `s` near `t`;
* the time differences of the vorticity `ω` of the full perturbation satisfy `|Δω(x)| ≤ ε x₁`;
* the jets `θ_xxy(0)` and `ω_xy(0)` of `W` are continuous in time.

Under these hypotheses every one of the sixteen components of `energy₄_eq_iSup` converges
uniformly over its points, and a finite supremum of suprema that converge uniformly is continuous.
The weighted sup parts use `x₁ |x|² ρ(x) ≤ C` near the origin for every sup weight `ρ` (all
exponents are at least `-5/2`, and the axis factor is `|x₁|^{-1/2}`). The Hölder parts use
`HolderSpace.norm_sub_le_of_rpow_bounds` for `D ψᵢ`, which is `O(ε |x|^{1/2})` with gradient
`O(ε |x|^{-1/2})`, and `gᵢ(h) |h|^{1/2} ≤ 1 + gᵢ(0, 1)`. The strain functionals are compared
through the integrable bound of `f_* D`, which also covers the case where the integrand at one
time is not integrable (then both Bochner integrals vanish).

Only the sup parts with the axis factor use the vanishing on the axis: the Hölder parts and the
strain functionals of `W₁` only need `|D(x)| ≤ ε |x|³` (`exists_holder_sub_le`,
`abs_strainAtOrigin_mul_sub_le`), and the pointwise form of the sup parts
(`abs_mul_sub_mul_le_of_abs_sub_le`) lets the 3D Euler energy `E_{4,m}`, whose `ξ₁` vanishes on
the axis only near the origin, reuse these lemmas.

The near-field bounds come from `C³` regularity: a `C³` function whose jets of order at most two
vanish at the origin, which vanishes on the axis and whose third derivative is at most `δ` near
the origin satisfies `|g(x)| ≤ δ x₁ |x|²` and `|∇g(x)| ≤ δ |x|²`. The vanishing is only used at
the foot `(0, x₂)` of `x`, and without it the bounds are `δ |x|³` and `δ |x|²`. Some control of
the third order is needed: uniform `C^{2,1}` bounds with `C²` convergence do not control
`[D |x|^{-5/2}]_{C^{1/2}}`, which is invariant under `D ↦ λ³ D(·/λ)` (convergence in the `C^{2,1}`
norm would suffice; the route here is convergence of the third derivatives).

## Main results

* `IsEnergyRegularOn`: the regularity in time listed above (definition).
* `IsEnergyRegularOn.continuousOn_energy₄`: `t ↦ E₄(W₁(t), W(t))` is continuous on `I` as a map to
  `ℝ≥0∞` (all histories `W₁`, `W` with `IsEnergyRegularOn W₁ W I R`).
* `IsEnergyRegularOn.exists_value_sub_le`: each component changes by at most `C ε` for `s` near
  `t`, uniformly over its points (all components, all such histories with `R > 0`).
* `abs_le_and_norm_fderiv_le_of_vanishing`, `abs_le_and_norm_fderiv_le_of_foot`,
  `abs_le_and_norm_fderiv_le_of_jets`, `abs_le_of_vanishing_on_axis`: the near-field bounds from
  `C³` regularity and from `C¹` regularity (all such functions).
* `exists_holder_sub_le`, `abs_mul_sub_mul_le_of_abs_sub_le`, `abs_strainAtOrigin_mul_sub_le`,
  `abs_strainAtOrigin_sub_le_of_le_mul_norm`, `exists_scalarFunctional_sub_le`: the components of a
  small difference (all differences with the stated bounds).
* `exists_holderWeight_le`, `exists_decayWeight_le`, `exists_growWeight_le`,
  `exists_axisWeight_le`: the weights of the energy are at most a constant times
  `(|x₁|^{-1/2} + 1) |x|^{-5/2}` on a ball minus the origin (all radii).
* `holderGap_mul_rpow_le`: `gᵢ(h) |h|^{1/2} ≤ 1 + gᵢ(0, 1)` (all `i`, all `h`).
* `abs_strainAtOrigin_sub_le_of_bound`: the strain functionals of two functions differ by at most
  `4/π` times an integrable bound of `f_*` times their difference, with no integrability assumed
  of either function (all such pairs).
* `isOpen_quadrant`, `convex_quadrant`, `continuousOn_strainKernel`, `abs_strainKernel_le`,
  `integrableOn_indicator_ball_inv_norm`, `continuous_odeCutoff`, `abs_odeCutoff_le_one`: facts
  about the quadrant, the kernel `f_*` and the cutoff `χ_ode` that many later modules use.

## Relations

The components `EnergyComponent` and the identity `energy₄_eq_iSup` are from
`Analysis/EnergyBootstrap.lean`; the bounds of the gap weights are from
`Analysis/AnisotropicWeight.lean`. The Hölder estimate `HolderSpace.norm_sub_le_of_rpow_bounds`,
the Taylor bounds `PDE.Analysis.norm_le_mul_pow_of_vanishing` and
`PDE.Analysis.norm_fderiv_le_mul_pow_of_vanishing`, and the continuity of a supremum
`PDE.continuousOn_iSup_ofReal_of_tendstoUniformlyOn` are of PDEAtlas.

`FiniteRank/NearField.lean` proves `IsEnergyRegularOn` for a split of a solution, with the
near-field bounds of this module, and concludes with `continuousOn_energy₄`; the result is the
hypothesis `hE` of `energy₄_lt_of_bootstrap_of_pos` (`Stability/Bootstrap.lean`). The modules on
the strain functional (`Stability/StrainComponents.lean`, `Stability/StrainIntegrability.lean`,
`FiniteRank/WellPosedSplit.lean`) use the facts about `f_*`. For 3D Euler,
`EulerBlowup/Boundary/Stability/EnergyContinuity.lean` reuses the pointwise lemmas and the bounds
of the weights for the energy `E_{4,m}`.

## What stays open

`IsEnergyRegularOn` is a hypothesis of this module; it is proved for the split of a solution in
`FiniteRank/NearField.lean`. Lipschitz continuity in time of `E₄`, which the paper states, is not
proved: the bootstrap does not use it.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Lemma 4.7, Remark 4.8, (5.81),
  Lemmas A.1 and A.2.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory PDE.Common
open scoped ENNReal Topology

open PDE (continuousOn_iSup_ofReal_of_tendstoUniformlyOn)

open EuclideanSpace (abs_apply_le_norm norm_le_abs_add_abs_fin_two)
namespace Boussinesq.BoundaryBlowup

/-! ### The quadrant -/

/-- The open quadrant is open. -/
theorem isOpen_quadrant : IsOpen quadrant := by
  change IsOpen (coordinateUpperHalfSpace (0 : Fin 2) ∩ coordinateUpperHalfSpace 1)
  exact (isOpen_coordinateUpperHalfSpace 0).inter (isOpen_coordinateUpperHalfSpace 1)

/-- The open quadrant is convex. -/
theorem convex_quadrant : Convex ℝ quadrant := by
  change Convex ℝ ({x : ℝ^2 | 0 < EuclideanSpace.proj (0 : Fin 2) x} ∩
    {x : ℝ^2 | 0 < EuclideanSpace.proj (1 : Fin 2) x})
  exact (convex_halfSpace_gt (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.isLinear 0).inter
    (convex_halfSpace_gt (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.isLinear 0)

/-- `x₁ |x|² ≤ |x|³`. -/
theorem apply_zero_mul_norm_sq_le (x : ℝ^2) : x 0 * ‖x‖ ^ 2 ≤ ‖x‖ ^ 3 := by
  calc x 0 * ‖x‖ ^ 2 ≤ ‖x‖ * ‖x‖ ^ 2 := by
        gcongr
        exact (le_abs_self _).trans (abs_apply_le_norm x 0)
    _ = ‖x‖ ^ 3 := by ring

/-- `t^n t^a = t^{n + a}` for `t > 0`. -/
private theorem pow_mul_rpow {t : ℝ} (ht : 0 < t) (n : ℕ) (a : ℝ) :
    t ^ n * t ^ a = t ^ ((n : ℝ) + a) := by
  rw [Real.rpow_add ht, Real.rpow_natCast]

/-! ### The weights near the origin -/

private theorem holderWeightExponent_ge (i : Fin 3) (k : Fin 4) :
    -(5 / 2 : ℝ) ≤ (holderWeightExponent i k : ℝ) := by
  fin_cases i <;> fin_cases k <;> norm_num [holderWeightExponent]

private theorem decayExponent_ge (i : Fin 3) (k : Fin 5) :
    -(5 / 2 : ℝ) ≤ (decayExponent i k : ℝ) := by
  fin_cases i <;> fin_cases k <;> norm_num [decayExponent]

private theorem growWeightExponent_ge (i : Fin 3) (k : Fin 2) :
    -(5 / 2 : ℝ) ≤ (growWeightExponent i k : ℝ) := by
  fin_cases i <;> fin_cases k <;> norm_num [growWeightExponent, growExponent]

/-- **The Hölder weights near the origin.** On the ball of radius `R` minus the origin,
`|ψᵢ(x)| ≤ B |x|^{-5/2}` and `|∇ψᵢ(x)| ≤ B |x|^{-7/2}`. -/
theorem exists_holderWeight_le (i : Fin 3) {R : ℝ} (hR : 0 ≤ R) : ∃ B, 0 ≤ B ∧
    ∀ x : ℝ^2, x ≠ 0 → ‖x‖ ≤ R → |holderWeight i x| ≤ B * ‖x‖ ^ (-(5 / 2 : ℝ)) ∧
      ‖fderiv ℝ (holderWeight i) x‖ ≤ B * ‖x‖ ^ (-(5 / 2 : ℝ) - 1) := by
  set c : Fin 4 → ℝ := fun k ↦ (holderWeightCoeff i k : ℝ)
  set e : Fin 4 → ℝ := fun k ↦ (holderWeightExponent i k : ℝ)
  have he : ∀ k ∈ (Finset.univ : Finset (Fin 4)), -(5 / 2 : ℝ) ≤ e k :=
    fun k _ ↦ holderWeightExponent_ge i k
  have hψ : holderWeight i = fun y ↦ ∑ k ∈ Finset.univ, c k * ‖y‖ ^ e k := rfl
  set B₁ := ∑ k, |c k| * R ^ (e k + 5 / 2)
  set B₂ := ∑ k, |c k| * |e k| * R ^ (e k + 5 / 2)
  have hB₁ : 0 ≤ B₁ := Finset.sum_nonneg fun k _ ↦ by positivity
  have hB₂ : 0 ≤ B₂ := Finset.sum_nonneg fun k _ ↦ by positivity
  refine ⟨B₁ + B₂, by positivity, fun x hx hxR ↦ ⟨?_, ?_⟩⟩
  · rw [hψ]
    refine (PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le Finset.univ c e he hx hxR).trans ?_
    gcongr
    linarith
  · rw [hψ]
    refine (PDE.Analysis.Radial.norm_fderiv_sum_mul_norm_rpow_le Finset.univ c e he hx
      hxR).trans ?_
    gcongr
    linarith

/-- The Hölder weights are differentiable off the origin. -/
theorem differentiableAt_holderWeight (i : Fin 3) {x : ℝ^2} (hx : x ≠ 0) :
    DifferentiableAt ℝ (holderWeight i) x :=
  (PDE.Analysis.Radial.hasFDerivAt_sum_mul_norm_rpow Finset.univ
    (fun k ↦ (holderWeightCoeff i k : ℝ)) (fun k ↦ (holderWeightExponent i k : ℝ))
    hx).differentiableAt

/-- A sup weight bounded by `B (|x₁|^{-1/2} + 1) |x|^{-5/2}` near the origin satisfies
`x₁ |x|² |ρ(x)| ≤ B (1 + R^{1/2})` there. -/
theorem mul_abs_le_of_abs_le {ρ : ℝ^2 → ℝ} {B R : ℝ} (hB : 0 ≤ B) {x : ℝ^2}
    (hx : x ∈ quadrant) (hxR : ‖x‖ ≤ R)
    (hρ : |ρ x| ≤ B * (|x 0| ^ (-(1 / 2 : ℝ)) + 1) * ‖x‖ ^ (-(5 / 2 : ℝ))) :
    x 0 * ‖x‖ ^ 2 * |ρ x| ≤ B * (1 + R ^ (1 / 2 : ℝ)) := by
  have ht : 0 < ‖x‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hx)
  have hu : 0 < x 0 := hx.1
  have hut : x 0 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 0)
  have hpow : ‖x‖ ^ 2 * ‖x‖ ^ (-(5 / 2 : ℝ)) = ‖x‖ ^ (-(1 / 2 : ℝ)) := by
    rw [pow_mul_rpow ht]; norm_num
  have h1 : x 0 * |x 0| ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [abs_of_pos hu]
    have : x 0 * x 0 ^ (-(1 / 2 : ℝ)) = x 0 ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hu.le (by norm_num)]; norm_num
    rw [this, Real.rpow_neg ht.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact Real.rpow_le_rpow hu.le hut (by norm_num)
  have h2 : x 0 * ‖x‖ ^ (-(1 / 2 : ℝ)) ≤ R ^ (1 / 2 : ℝ) := by
    calc x 0 * ‖x‖ ^ (-(1 / 2 : ℝ)) ≤ ‖x‖ * ‖x‖ ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = ‖x‖ ^ (1 / 2 : ℝ) := by rw [← Real.rpow_one_add' ht.le (by norm_num)]; norm_num
      _ ≤ R ^ (1 / 2 : ℝ) := by gcongr
  calc x 0 * ‖x‖ ^ 2 * |ρ x|
      ≤ x 0 * ‖x‖ ^ 2 * (B * (|x 0| ^ (-(1 / 2 : ℝ)) + 1) * ‖x‖ ^ (-(5 / 2 : ℝ))) := by
        gcongr
    _ = B * (x 0 * |x 0| ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (-(1 / 2 : ℝ)) +
        x 0 * ‖x‖ ^ (-(1 / 2 : ℝ))) := by rw [← hpow]; ring
    _ ≤ B * (1 + R ^ (1 / 2 : ℝ)) := by gcongr

/-- A radial power sum with exponents at least `-5/2` is at most `B |x|^{-5/2}` near the
origin. -/
private theorem exists_abs_sum_le {n : ℕ} (c e : Fin n → ℝ) (he : ∀ k, -(5 / 2 : ℝ) ≤ e k)
    {R : ℝ} (hR : 0 ≤ R) : ∃ B, 0 ≤ B ∧ ∀ x : ℝ^2, x ≠ 0 → ‖x‖ ≤ R →
      |∑ k, c k * ‖x‖ ^ e k| ≤ B * ‖x‖ ^ (-(5 / 2 : ℝ)) :=
  ⟨∑ k, |c k| * R ^ (e k + 5 / 2), Finset.sum_nonneg fun k _ ↦ by positivity,
    fun _ hx hxR ↦ PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le Finset.univ c e
      (fun k _ ↦ he k) hx hxR⟩

/-- **The decaying weights near the origin**: `|φᵢ(x)| ≤ B (|x₁|^{-1/2} + 1) |x|^{-5/2}`. -/
theorem exists_decayWeight_le (i : Fin 3) {R : ℝ} (hR : 0 ≤ R) : ∃ B, 0 ≤ B ∧
    ∀ x : ℝ^2, x ≠ 0 → ‖x‖ ≤ R →
      |decayWeight i x| ≤ B * (|x 0| ^ (-(1 / 2 : ℝ)) + 1) * ‖x‖ ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨B₁, hB₁, h₁⟩ := exists_abs_sum_le (fun k : Fin 3 ↦ (decayCoeff i (Fin.castLE
    (by norm_num) k) : ℝ)) (fun k ↦ (decayExponent i (Fin.castLE (by norm_num) k) : ℝ))
    (fun k ↦ decayExponent_ge i _) hR
  obtain ⟨B₂, hB₂, h₂⟩ := exists_abs_sum_le (fun k : Fin 2 ↦ (decayCoeff i (Fin.natAdd 3 k) : ℝ))
    (fun k ↦ (decayExponent i (Fin.natAdd 3 k) : ℝ)) (fun k ↦ decayExponent_ge i _) hR
  refine ⟨B₁ + B₂, by positivity, fun x hx hxR ↦ ?_⟩
  have ha : 0 ≤ |x 0| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
  have hr : 0 ≤ ‖x‖ ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  have e₁ := h₁ x hx hxR
  have e₂ := h₂ x hx hxR
  calc |decayWeight i x|
      ≤ |x 0| ^ (-(1 / 2 : ℝ)) * (B₁ * ‖x‖ ^ (-(5 / 2 : ℝ))) + B₂ * ‖x‖ ^ (-(5 / 2 : ℝ)) := by
        unfold decayWeight
        refine (abs_add_le _ _).trans (add_le_add ?_ e₂)
        rw [abs_mul, abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left e₁ ha
    _ ≤ (B₁ + B₂) * (|x 0| ^ (-(1 / 2 : ℝ)) + 1) * ‖x‖ ^ (-(5 / 2 : ℝ)) := by
        nlinarith [mul_nonneg ha hr, mul_nonneg (mul_nonneg ha hr) hB₂,
          mul_nonneg (mul_nonneg ha hr) hB₁, mul_nonneg hB₁ hr]

/-- **The growing weights near the origin**: `|φ_{g,i}(x)| ≤ B (|x₁|^{-1/2} + 1) |x|^{-5/2}`. -/
theorem exists_growWeight_le (i : Fin 3) {R : ℝ} (hR : 0 ≤ R) : ∃ B, 0 ≤ B ∧
    ∀ x : ℝ^2, x ≠ 0 → ‖x‖ ≤ R →
      |growWeight i x| ≤ B * (|x 0| ^ (-(1 / 2 : ℝ)) + 1) * ‖x‖ ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨B₁, hB₁, h₁⟩ := exists_decayWeight_le i hR
  obtain ⟨B₂, hB₂, h₂⟩ := exists_abs_sum_le (fun k : Fin 2 ↦ (growCoeff i k : ℝ))
    (fun k ↦ (growWeightExponent i k : ℝ)) (fun k ↦ growWeightExponent_ge i k) hR
  refine ⟨B₁ + B₂, by positivity, fun x hx hxR ↦ ?_⟩
  have ha : 0 ≤ |x 0| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
  have hr : 0 ≤ ‖x‖ ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  have e₁ := h₁ x hx hxR
  have e₂ := h₂ x hx hxR
  unfold growWeight
  refine (abs_add_le _ _).trans ?_
  nlinarith [mul_nonneg ha hr, mul_nonneg (mul_nonneg ha hr) hB₂, mul_nonneg hB₂ hr]

/-- **The axis weight near the origin**: `|φ₄(x)| ≤ B (|x₁|^{-1/2} + 1) |x|^{-5/2}`. -/
theorem exists_axisWeight_le {R : ℝ} (hR : 0 ≤ R) : ∃ B, 0 ≤ B ∧
    ∀ x : ℝ^2, x ≠ 0 → ‖x‖ ≤ R →
      |axisWeight x| ≤ B * (|x 0| ^ (-(1 / 2 : ℝ)) + 1) * ‖x‖ ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨B, hB, h⟩ := exists_holderWeight_le 0 hR
  refine ⟨B, hB, fun x hx hxR ↦ ?_⟩
  have ha : 0 ≤ |x 0| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
  have hr : 0 ≤ ‖x‖ ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  have e := (h x hx hxR).1
  unfold axisWeight
  rw [abs_mul, abs_of_nonneg ha]
  nlinarith [mul_le_mul_of_nonneg_right e ha, mul_nonneg hB hr]

/-! ### The Hölder components -/

/-- `gᵢ(h) |h|^{1/2} ≤ 1 + gᵢ(0, 1)`: the gap weights are at most a constant times
`|h|^{-1/2}`. -/
theorem holderGap_mul_rpow_le (i : Fin 3) (h : ℝ^2) :
    holderGap i h * ‖h‖ ^ (1 / 2 : ℝ) ≤ 1 + holderGap i (EuclideanSpace.single 1 1) := by
  have hq := holderGapCoeff_pos i
  have hg : 0 ≤ holderGap i h := anisotropicWeight_nonneg hq h
  have h₀ := anisotropicWeight_mul_sqrt_le_one hq h
  have h₁ := anisotropicWeight_mul_sqrt_le hq h
  have hs : ‖h‖ ^ (1 / 2 : ℝ) ≤ √|h 0| + √|h 1| := by
    rw [← Real.sqrt_eq_rpow]
    calc √‖h‖ ≤ √(|h 0| + |h 1|) := Real.sqrt_le_sqrt (norm_le_abs_add_abs_fin_two h)
      _ ≤ √|h 0| + √|h 1| := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [Real.sq_sqrt (abs_nonneg (h 0)), Real.sq_sqrt (abs_nonneg (h 1)),
          Real.sqrt_nonneg |h 0|, Real.sqrt_nonneg |h 1|,
          mul_nonneg (Real.sqrt_nonneg |h 0|) (Real.sqrt_nonneg |h 1|)]
  calc holderGap i h * ‖h‖ ^ (1 / 2 : ℝ) ≤ holderGap i h * (√|h 0| + √|h 1|) :=
        mul_le_mul_of_nonneg_left hs hg
    _ = holderGap i h * √|h 0| + holderGap i h * √|h 1| := by ring
    _ ≤ 1 + holderGap i (EuclideanSpace.single 1 1) := add_le_add h₀ h₁

/-- **The Hölder components of a small difference.** There is `C` such that every `D`
differentiable on the quadrant, vanishing beyond the radius `R`, with `|D(x)| ≤ ε |x|³` and
`|∇D(x)| ≤ ε |x|²`, has `|(D(x) ψᵢ(x) - D(z) ψᵢ(z)) gᵢ(x - z)| ≤ C ε` for `x, z` in the
quadrant. No vanishing on the axis is needed: the weight `ψᵢ ~ |x|^{-5/2}` is radial. This is
the Hölder part of the continuity of `E₄`. Proof: `D ψᵢ` is `O(ε |x|^{1/2})` with gradient
`O(ε |x|^{-1/2})`, so it is `1/2`-Hölder with constant `O(ε)` on the convex quadrant, and
`gᵢ(h) |h|^{1/2}` is bounded. -/
theorem exists_holder_sub_le (i : Fin 3) {R : ℝ} (hR : 0 < R) : ∃ C, 0 ≤ C ∧
    ∀ (D : ℝ^2 → ℝ) (ε : ℝ), 0 ≤ ε → DifferentiableOn ℝ D quadrant →
      (∀ x ∈ quadrant, R ≤ ‖x‖ → D x = 0) →
      (∀ x ∈ quadrant, |D x| ≤ ε * ‖x‖ ^ 3) →
      (∀ x ∈ quadrant, ‖fderiv ℝ D x‖ ≤ ε * ‖x‖ ^ 2) →
      ∀ x ∈ quadrant, ∀ z ∈ quadrant,
        |(D x * holderWeight i x - D z * holderWeight i z) * holderGap i (x - z)| ≤ C * ε := by
  obtain ⟨B, hB, hψ⟩ := exists_holderWeight_le i hR.le
  set G := 1 + holderGap i (EuclideanSpace.single 1 1)
  have hG : 0 ≤ G := by
    have := anisotropicWeight_nonneg (holderGapCoeff_pos i) (EuclideanSpace.single 1 1)
    change 0 ≤ 1 + holderGap i (EuclideanSpace.single 1 1)
    unfold holderGap; linarith
  refine ⟨(2 * 3 ^ (1 / 2 : ℝ) * B + 2 * B) * G, by positivity, ?_⟩
  intro D ε hε hD hfar hv hd x hx z hz
  set H : ℝ^2 → ℝ := fun y ↦ D y * holderWeight i y
  have hbig : ∀ y ∈ quadrant, R ≤ ‖y‖ → H y = 0 := fun y hy hyR ↦ by
    simp only [H, hfar y hy hyR, zero_mul]
  have hHd : ∀ y ∈ quadrant, DifferentiableAt ℝ H y := fun y hy ↦
    (hD.differentiableAt (isOpen_quadrant.mem_nhds hy)).mul
      (differentiableAt_holderWeight i (ne_zero_of_mem_quadrant hy))
  -- `H = D ψᵢ` is `O(ε |y|^{1/2})`: `|D| ≤ ε |y|³` and `|ψᵢ| ≤ B |y|^{-5/2}` inside the ball
  have hval : ∀ y ∈ quadrant, ‖H y‖ ≤ ε * B * ‖y‖ ^ (1 / 2 : ℝ) := by
    intro y hy
    by_cases hyR : R ≤ ‖y‖
    · rw [hbig y hy hyR, norm_zero]; positivity
    push Not at hyR
    have ht : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
    have hψy := (hψ y (ne_zero_of_mem_quadrant hy) hyR.le).1
    have hpow : ‖y‖ ^ 3 * ‖y‖ ^ (-(5 / 2 : ℝ)) = ‖y‖ ^ (1 / 2 : ℝ) := by
      rw [pow_mul_rpow ht]; norm_num
    rw [Real.norm_eq_abs, abs_mul]
    calc |D y| * |holderWeight i y| ≤ (ε * ‖y‖ ^ 3) * (B * ‖y‖ ^ (-(5 / 2 : ℝ))) := by
          gcongr
          exact hv y hy
      _ = ε * B * (‖y‖ ^ 3 * ‖y‖ ^ (-(5 / 2 : ℝ))) := by ring
      _ = ε * B * ‖y‖ ^ (1 / 2 : ℝ) := by rw [hpow]
  -- the gradient of `H` is `O(ε |y|^{-1/2})`, by the product rule; it vanishes outside the ball
  have hgrad : ∀ y ∈ quadrant, y ≠ 0 →
      ‖fderiv ℝ H y‖ ≤ ε * (2 * B) * ‖y‖ ^ ((1 / 2 : ℝ) - 1) := by
    intro y hy _
    by_cases hyR : R < ‖y‖
    · have hev : H =ᶠ[𝓝 y] fun _ ↦ 0 := by
        have hopen : IsOpen {w : ℝ^2 | w ∈ quadrant ∧ R < ‖w‖} :=
          isOpen_quadrant.inter (isOpen_lt continuous_const continuous_norm)
        filter_upwards [hopen.mem_nhds ⟨hy, hyR⟩] with w hw
        exact hbig w hw.1 hw.2.le
      rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) y).fderiv, norm_zero]
      positivity
    push Not at hyR
    have ht : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
    obtain ⟨hψ₀, hψ₁⟩ := hψ y (ne_zero_of_mem_quadrant hy) hyR
    have hDy : |D y| ≤ ε * ‖y‖ ^ 3 := hv y hy
    have hp₁ : ‖y‖ ^ 3 * ‖y‖ ^ (-(5 / 2 : ℝ) - 1) = ‖y‖ ^ ((1 / 2 : ℝ) - 1) := by
      rw [pow_mul_rpow ht]; norm_num
    have hp₂ : ‖y‖ ^ 2 * ‖y‖ ^ (-(5 / 2 : ℝ)) = ‖y‖ ^ ((1 / 2 : ℝ) - 1) := by
      rw [pow_mul_rpow ht]; norm_num
    change ‖fderiv ℝ (fun y ↦ D y * holderWeight i y) y‖ ≤ _
    rw [fderiv_fun_mul (hD.differentiableAt (isOpen_quadrant.mem_nhds hy))
      (differentiableAt_holderWeight i (ne_zero_of_mem_quadrant hy))]
    calc ‖D y • fderiv ℝ (holderWeight i) y + holderWeight i y • fderiv ℝ D y‖
        ≤ |D y| * ‖fderiv ℝ (holderWeight i) y‖ + |holderWeight i y| * ‖fderiv ℝ D y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (ε * ‖y‖ ^ 3) * (B * ‖y‖ ^ (-(5 / 2 : ℝ) - 1)) +
          (B * ‖y‖ ^ (-(5 / 2 : ℝ))) * (ε * ‖y‖ ^ 2) := by
          gcongr
          exact hd y hy
      _ = ε * B * (‖y‖ ^ 3 * ‖y‖ ^ (-(5 / 2 : ℝ) - 1)) +
          ε * B * (‖y‖ ^ 2 * ‖y‖ ^ (-(5 / 2 : ℝ))) := by ring
      _ = ε * (2 * B) * ‖y‖ ^ ((1 / 2 : ℝ) - 1) := by rw [hp₁, hp₂]; ring
  -- a function with these two bounds is `1/2`-Hölder on the convex quadrant
  have hhol := HolderSpace.norm_sub_le_of_rpow_bounds convex_quadrant
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hHd hval hgrad hx hz
  rw [Real.norm_eq_abs] at hhol
  have hg0 : 0 ≤ holderGap i (x - z) := anisotropicWeight_nonneg (holderGapCoeff_pos i) _
  rw [abs_mul, abs_of_nonneg hg0]
  -- the gap weight is at most a constant times `|x - z|^{-1/2}`
  calc |H x - H z| * holderGap i (x - z)
      ≤ (2 * 3 ^ (1 / 2 : ℝ) * (ε * B) + ε * (2 * B)) * ‖x - z‖ ^ (1 / 2 : ℝ) *
          holderGap i (x - z) := mul_le_mul_of_nonneg_right hhol hg0
    _ = ε * (2 * 3 ^ (1 / 2 : ℝ) * B + 2 * B) * (holderGap i (x - z) * ‖x - z‖ ^ (1 / 2 : ℝ)) :=
        by ring
    _ ≤ ε * (2 * 3 ^ (1 / 2 : ℝ) * B + 2 * B) * G := by
        gcongr
        exact holderGap_mul_rpow_le i (x - z)
    _ = (2 * 3 ^ (1 / 2 : ℝ) * B + 2 * B) * G * ε := by ring

/-! ### The strain functionals -/

/-- The strain kernel `f_*(y) = y₁ y₂ / |y|⁴` is continuous on the quadrant. -/
theorem continuousOn_strainKernel : ContinuousOn strainKernel quadrant := by
  have h₀ : Continuous fun y : ℝ^2 ↦ y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h₁ : Continuous fun y : ℝ^2 ↦ y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact ((h₀.mul h₁).continuousOn).div (continuous_norm.pow 4).continuousOn
    fun y hy ↦ pow_ne_zero 4 (norm_ne_zero_iff.2 (ne_zero_of_mem_quadrant hy))

/-- `|f_*(y)| ≤ |y|⁻²` on the quadrant. -/
theorem abs_strainKernel_le {y : ℝ^2} (hy : y ∈ quadrant) : |strainKernel y| ≤ (‖y‖ ^ 2)⁻¹ := by
  have ht : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
  have h01 : |y 0 * y 1| ≤ ‖y‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (abs_apply_le_norm y 0) (abs_apply_le_norm y 1) (abs_nonneg _)
      (norm_nonneg _)
  rw [strainKernel, abs_div, abs_of_pos (by positivity : 0 < ‖y‖ ^ 4),
    div_le_iff₀ (by positivity)]
  calc |y 0 * y 1| ≤ ‖y‖ ^ 2 := h01
    _ = (‖y‖ ^ 2)⁻¹ * ‖y‖ ^ 4 := by field_simp

/-- **Comparison of strain functionals.** If `|f_*(y) (f(y) - g(y))| ≤ b(y)` on the quadrant
with `b` integrable there, then `|c_ω(f) - c_ω(g)| ≤ (4/π) ∫ b`. Neither `f_* f` nor `f_* g` needs
to be integrable: if one is not, neither is, and both Bochner integrals vanish. The continuity
of the strain scalars of `E₄` rests on it. -/
theorem abs_strainAtOrigin_sub_le_of_bound {f g b : ℝ^2 → ℝ}
    (hm : AEStronglyMeasurable (fun y ↦ strainKernel y * (f y - g y)) (volume.restrict quadrant))
    (hb : IntegrableOn b quadrant)
    (h : ∀ y ∈ quadrant, |strainKernel y * (f y - g y)| ≤ b y) :
    |strainAtOrigin f - strainAtOrigin g| ≤ 4 / Real.pi * ∫ y in quadrant, b y := by
  have hQ : MeasurableSet quadrant := isOpen_quadrant.measurableSet
  have hd : IntegrableOn (fun y ↦ strainKernel y * (f y - g y)) quadrant :=
    Integrable.mono' hb hm ((ae_restrict_iff' hQ).2 (Eventually.of_forall fun y hy ↦ by
      rw [Real.norm_eq_abs]; exact h y hy))
  have hb0 : 0 ≤ ∫ y in quadrant, b y :=
    setIntegral_nonneg hQ fun y hy ↦ (abs_nonneg _).trans (h y hy)
  have hπ : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
  by_cases hg : IntegrableOn (fun y ↦ strainKernel y * g y) quadrant
  · have hf : IntegrableOn (fun y ↦ strainKernel y * f y) quadrant := by
      refine (hd.add hg).congr_fun (fun y _ ↦ ?_) hQ
      simp only [Pi.add_apply]; ring
    have hsub : (∫ y in quadrant, strainKernel y * f y) - ∫ y in quadrant, strainKernel y * g y =
        ∫ y in quadrant, strainKernel y * (f y - g y) := by
      rw [← integral_sub hf hg]
      congr 1; funext y; ring
    have hn : |∫ y in quadrant, strainKernel y * (f y - g y)| ≤ ∫ y in quadrant, b y := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le hb ((ae_restrict_iff' hQ).2
        (Eventually.of_forall fun y hy ↦ by rw [Real.norm_eq_abs]; exact h y hy))
    calc |strainAtOrigin f - strainAtOrigin g|
        = 4 / Real.pi * |∫ y in quadrant, strainKernel y * (f y - g y)| := by
          rw [strainAtOrigin, strainAtOrigin, ← mul_sub, hsub, abs_mul, abs_neg,
            abs_of_pos hπ]
      _ ≤ 4 / Real.pi * ∫ y in quadrant, b y := by gcongr
  · have hf : ¬ IntegrableOn (fun y ↦ strainKernel y * f y) quadrant := by
      intro hf
      refine hg ((hf.sub hd).congr_fun (fun y _ ↦ ?_) hQ)
      simp only [Pi.sub_apply]; ring
    rw [strainAtOrigin, strainAtOrigin, integral_undef hf, integral_undef hg, sub_self,
      abs_zero]
    positivity

/-- The indicator of a ball is integrable on the quadrant. -/
theorem integrableOn_indicator_ball_const (R c : ℝ) :
    IntegrableOn ((Metric.ball (0 : ℝ^2) R).indicator fun _ ↦ c) quadrant := by
  refine Integrable.integrableOn ?_
  rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
  exact integrableOn_const measure_ball_lt_top.ne

/-- The indicator of a ball times `|y|⁻¹` is integrable on the quadrant. -/
theorem integrableOn_indicator_ball_inv_norm (R : ℝ) :
    IntegrableOn ((Metric.ball (0 : ℝ^2) R).indicator fun y ↦ ‖y‖⁻¹) quadrant := by
  refine Integrable.integrableOn ?_
  rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
  exact MeasureTheory.integrableOn_ball_norm_inv_two R

/-- **The strain functionals of a small difference, times a cutoff.** If `f` and `g` are
continuous on the quadrant, agree there beyond the radius `R` and `|f - g| ≤ ε |y|³` on it, then
`|c_ω(f χ) - c_ω(g χ)| ≤ (4/π) (∫_Q R 1_{B_R}) ε` for every continuous `χ` with `|χ| ≤ 1`. -/
theorem abs_strainAtOrigin_mul_sub_le {f g χ : ℝ^2 → ℝ} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hf : ContinuousOn f quadrant) (hg : ContinuousOn g quadrant) (hχ : Continuous χ)
    (hχ1 : ∀ y, |χ y| ≤ 1) (hfar : ∀ y ∈ quadrant, R ≤ ‖y‖ → f y = g y)
    (hv : ∀ y ∈ quadrant, |f y - g y| ≤ ε * ‖y‖ ^ 3) :
    |strainAtOrigin (fun y ↦ f y * χ y) - strainAtOrigin (fun y ↦ g y * χ y)| ≤
      4 / Real.pi * (∫ y in quadrant, (Metric.ball (0 : ℝ^2) R).indicator (fun _ ↦ R) y) * ε := by
  set b₁ := (Metric.ball (0 : ℝ^2) R).indicator fun _ ↦ R
  have hb₁ : IntegrableOn b₁ quadrant := integrableOn_indicator_ball_const R R
  have hcont : ContinuousOn (fun y ↦ strainKernel y * (f y * χ y - g y * χ y)) quadrant :=
    continuousOn_strainKernel.mul ((hf.mul hχ.continuousOn).sub (hg.mul hχ.continuousOn))
  have key := abs_strainAtOrigin_sub_le_of_bound (b := fun y ↦ ε * b₁ y)
    (hcont.aestronglyMeasurable isOpen_quadrant.measurableSet) (hb₁.const_mul ε) ?_
  · rw [integral_const_mul] at key
    linarith
  intro y hy
  have ht0 : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
  by_cases hyR : R ≤ ‖y‖
  · rw [hfar y hy hyR, sub_self, mul_zero, abs_zero]
    have hb : 0 ≤ b₁ y := Set.indicator_nonneg (fun _ _ ↦ hR) y
    positivity
  push Not at hyR
  have hmem : y ∈ Metric.ball (0 : ℝ^2) R := by simpa using hyR
  have hb : b₁ y = R := Set.indicator_of_mem hmem _
  rw [hb, ← sub_mul, abs_mul, abs_mul]
  have hk := abs_strainKernel_le hy
  calc |strainKernel y| * (|f y - g y| * |χ y|)
      ≤ (‖y‖ ^ 2)⁻¹ * (ε * ‖y‖ ^ 3 * 1) :=
        mul_le_mul hk (mul_le_mul (hv y hy) (hχ1 y) (abs_nonneg _) (by positivity))
          (by positivity) (by positivity)
    _ = ε * ‖y‖ := by field_simp
    _ ≤ ε * R := by gcongr

/-- **The strain functionals of a difference vanishing to first order.** If `f` and `g` are
continuous on the quadrant, agree there beyond the radius `R` and `|f - g| ≤ ε |y|` on it, then
`|c_ω(f) - c_ω(g)| ≤ (4/π) (∫_Q 1_{B_R} |y|⁻¹) ε`. -/
theorem abs_strainAtOrigin_sub_le_of_le_mul_norm {f g : ℝ^2 → ℝ} {R ε : ℝ} (hε : 0 ≤ ε)
    (hf : ContinuousOn f quadrant) (hg : ContinuousOn g quadrant)
    (hfar : ∀ y ∈ quadrant, R ≤ ‖y‖ → f y = g y) (hv : ∀ y ∈ quadrant, |f y - g y| ≤ ε * ‖y‖) :
    |strainAtOrigin f - strainAtOrigin g| ≤
      4 / Real.pi * (∫ y in quadrant, (Metric.ball (0 : ℝ^2) R).indicator (fun y ↦ ‖y‖⁻¹) y) *
        ε := by
  set b₁ := (Metric.ball (0 : ℝ^2) R).indicator fun y ↦ ‖y‖⁻¹
  have hb₁ : IntegrableOn b₁ quadrant := integrableOn_indicator_ball_inv_norm R
  have hcont : ContinuousOn (fun y ↦ strainKernel y * (f y - g y)) quadrant :=
    continuousOn_strainKernel.mul (hf.sub hg)
  have key := abs_strainAtOrigin_sub_le_of_bound (b := fun y ↦ ε * b₁ y)
    (hcont.aestronglyMeasurable isOpen_quadrant.measurableSet) (hb₁.const_mul ε) ?_
  · rw [integral_const_mul] at key
    linarith
  intro y hy
  have ht0 : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
  by_cases hyR : R ≤ ‖y‖
  · rw [hfar y hy hyR, sub_self, mul_zero, abs_zero]
    have hb : 0 ≤ b₁ y := Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.2 (norm_nonneg _)) y
    positivity
  push Not at hyR
  have hmem : y ∈ Metric.ball (0 : ℝ^2) R := by simpa using hyR
  have hb : b₁ y = ‖y‖⁻¹ := Set.indicator_of_mem hmem _
  rw [hb, abs_mul]
  have hk := abs_strainKernel_le hy
  calc |strainKernel y| * |f y - g y| ≤ (‖y‖ ^ 2)⁻¹ * (ε * ‖y‖) := by
        gcongr
        exact hv y hy
    _ = ε * ‖y‖⁻¹ := by field_simp

/-- The cutoff `χ_ode` is continuous. -/
theorem continuous_odeCutoff : Continuous odeCutoff := by
  have h₀ : Continuous fun y : ℝ^2 ↦ y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h₁ : Continuous fun y : ℝ^2 ↦ y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact continuous_const.sub ((continuous_const.sub (Real.smoothTransition.continuous.comp
    ((h₀.sub continuous_const).div_const _))).mul (continuous_const.sub
      (Real.smoothTransition.continuous.comp ((h₁.sub continuous_const).div_const _))))

/-- The cutoff `χ_ode` takes values in `[0, 1]`. -/
theorem abs_odeCutoff_le_one (y : ℝ^2) : |odeCutoff y| ≤ 1 := by
  unfold odeCutoff
  set a := Real.smoothTransition ((y 0 - odeCutoffScale 0) / odeCutoffScale 0)
  set b := Real.smoothTransition ((y 1 - odeCutoffScale 1) / odeCutoffScale 1)
  have ha0 : 0 ≤ a := Real.smoothTransition.nonneg _
  have ha1 : a ≤ 1 := Real.smoothTransition.le_one _
  have hb0 : 0 ≤ b := Real.smoothTransition.nonneg _
  have hb1 : b ≤ 1 := Real.smoothTransition.le_one _
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1)]

/-! ### Continuity of `E₄` -/

/-- Uniformly small differences give uniform convergence of the scaled absolute values. -/
theorem tendstoUniformlyOn_mul_abs {P : Type*} {v : ℝ → P → ℝ} {D : Set P}
    {I : Set ℝ} {t c C : ℝ} (hc : 0 ≤ c)
    (h : ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, ∀ p ∈ D, |v s p - v t p| ≤ C * ε) :
    TendstoUniformlyOn (fun s p ↦ c * |v s p|) (fun p ↦ c * |v t p|) (𝓝[I] t) D := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set K := c * (|C| + 1) + 1
  have hK : 0 < K := by positivity
  filter_upwards [h (ε / K) (div_pos hε hK)] with s hs p hp
  rw [Real.dist_eq]
  have hεK : 0 ≤ ε / K := (div_pos hε hK).le
  calc |(c * |v t p| - c * |v s p|)|
      = c * |(|v t p| - |v s p|)| := by rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    _ ≤ c * |v s p - v t p| := mul_le_mul_of_nonneg_left
        (by rw [abs_sub_comm (v s p)]; exact abs_abs_sub_abs_le_abs_sub _ _) hc
    _ ≤ c * ((|C| + 1) * (ε / K)) := by
        gcongr
        exact (hs p hp).trans (mul_le_mul_of_nonneg_right
          ((le_abs_self C).trans (by linarith)) hεK)
    _ = ε * (c * (|C| + 1) / K) := by ring
    _ < ε := by
        refine mul_lt_of_lt_one_right hε ((div_lt_one hK).2 (by linarith))

/-- **A weighted sup component of a small difference**, at one point `x` of the quadrant, for a
weight bounded by `B (|x₁|^{-1/2} + 1) |x|^{-5/2}` near the origin: if the values `a`, `b` agree
when `|x| ≥ R` and `|a - b| ≤ ε x₁ |x|²`, then `|a ρ(x) - b ρ(x)| ≤ B (1 + R^{1/2}) ε`. -/
theorem abs_mul_sub_mul_le_of_abs_sub_le {ρ : ℝ^2 → ℝ} {a b B R ε : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hε : 0 ≤ ε)
    (hρ : ∀ x : ℝ^2, x ≠ 0 → ‖x‖ ≤ R →
      |ρ x| ≤ B * (|x 0| ^ (-(1 / 2 : ℝ)) + 1) * ‖x‖ ^ (-(5 / 2 : ℝ)))
    {x : ℝ^2} (hx : x ∈ quadrant) (hfar : R ≤ ‖x‖ → a = b)
    (hv : |a - b| ≤ ε * (x 0 * ‖x‖ ^ 2)) :
    |a * ρ x - b * ρ x| ≤ B * (1 + R ^ (1 / 2 : ℝ)) * ε := by
  by_cases hxR : R ≤ ‖x‖
  · rw [hfar hxR, sub_self, abs_zero]
    positivity
  push Not at hxR
  rw [← sub_mul, abs_mul]
  calc |a - b| * |ρ x| ≤ ε * (x 0 * ‖x‖ ^ 2) * |ρ x| := by gcongr
    _ = ε * (x 0 * ‖x‖ ^ 2 * |ρ x|) := by ring
    _ ≤ ε * (B * (1 + R ^ (1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left
        (mul_abs_le_of_abs_le hB hx hxR.le (hρ x (ne_zero_of_mem_quadrant hx) hxR.le)) hε
    _ = B * (1 + R ^ (1 / 2 : ℝ)) * ε := by ring

/-- A continuous real function of time is uniformly close to its value at `t` near `t`. -/
theorem exists_sub_le_of_continuousOn {I : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f I) {t : ℝ}
    (ht : t ∈ I) : ∃ C, ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, |f s - f t| ≤ C * ε := by
  refine ⟨1, fun ε hε ↦ ?_⟩
  filter_upwards [(hf t ht).tendsto (Metric.ball_mem_nhds _ hε)] with s hs
  rw [one_mul, ← Real.dist_eq]
  exact (Metric.mem_ball.1 hs).le

/-- **The six scalar functionals of a small difference.** If the components of `W₁(s)` are
differentiable and the vorticity of `W(s)` is continuous on the quadrant, the states do not change
beyond the radius `R`, the time differences satisfy `|W₁(s) - W₁(t)| ≤ ε |x|³` and
`|ω(s) - ω(t)| ≤ ε |x|` for `s` near `t`, and the jets `η_xy(0)`, `ω_xy(0)` of `W` are continuous,
then each scalar functional changes by at most `C ε` for `s` near `t`. -/
theorem exists_scalarFunctional_sub_le {W₁ W : ℝ → PerturbationState} {I : Set ℝ} {R t : ℝ}
    (hR : 0 < R) (ht : t ∈ I)
    (hdiff : ∀ s ∈ I, ∀ i, DifferentiableOn ℝ ((W₁ s).component i) quadrant)
    (hω : ∀ s ∈ I, ContinuousOn (W s).omega quadrant)
    (hfar : ∀ s ∈ I, ∀ x ∈ quadrant, R ≤ ‖x‖ →
      (∀ i, (W₁ s).component i x = (W₁ t).component i x) ∧ (W s).omega x = (W t).omega x)
    (hsub : ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, ∀ i, ∀ x ∈ quadrant,
      |(W₁ s).component i x - (W₁ t).component i x| ≤ ε * ‖x‖ ^ 3)
    (hsubω : ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, ∀ x ∈ quadrant,
      |(W s).omega x - (W t).omega x| ≤ ε * ‖x‖)
    (heta : ContinuousOn (fun t ↦ mixedDerivAtOrigin (W t).eta) I)
    (homega : ContinuousOn (fun t ↦ mixedDerivAtOrigin (W t).omega) I) (k : Fin 6) :
    ∃ C, ∀ ε > 0, ∀ᶠ s in 𝓝[I] t,
      |scalarFunctional (W₁ s) (W s) k - scalarFunctional (W₁ t) (W t) k| ≤ C * ε := by
  set C₃ := 4 / Real.pi * ∫ y in quadrant, (Metric.ball (0 : ℝ^2) R).indicator (fun _ ↦ R) y
  have hstrain : ∀ i : Fin 3, ∀ {χ : ℝ^2 → ℝ}, Continuous χ → (∀ y, |χ y| ≤ 1) → ∀ ε > 0,
      ∀ᶠ s in 𝓝[I] t, |strainAtOrigin (fun y ↦ (W₁ s).component i y * χ y) -
        strainAtOrigin (fun y ↦ (W₁ t).component i y * χ y)| ≤ C₃ * ε := by
    intro i χ hχ hχ1 ε hε
    filter_upwards [hsub ε hε, self_mem_nhdsWithin] with s hs hsI
    exact abs_strainAtOrigin_mul_sub_le hR.le hε.le (hdiff s hsI i).continuousOn
      (hdiff t ht i).continuousOn hχ hχ1 (fun y hy hyR ↦ (hfar s hsI y hy hyR).1 i)
      fun y hy ↦ hs i y hy
  fin_cases k
  · exact ⟨C₃, hstrain 0 continuous_odeCutoff abs_odeCutoff_le_one⟩
  · exact ⟨C₃, hstrain 1 continuous_odeCutoff abs_odeCutoff_le_one⟩
  · refine ⟨4 / Real.pi * ∫ y in quadrant, (Metric.ball (0 : ℝ^2) R).indicator (fun y ↦ ‖y‖⁻¹) y,
      fun ε hε ↦ ?_⟩
    filter_upwards [hsubω ε hε, self_mem_nhdsWithin] with s hs hsI
    exact abs_strainAtOrigin_sub_le_of_le_mul_norm hε.le (hω s hsI) (hω t ht)
      (fun y hy hyR ↦ (hfar s hsI y hy hyR).2) hs
  · refine ⟨C₃, fun ε hε ↦ ?_⟩
    filter_upwards [hstrain 1 (χ := fun _ ↦ 1) continuous_const (fun _ ↦ by norm_num) ε hε]
      with s hs
    change |strainAtOrigin (W₁ s).eta - strainAtOrigin (W₁ t).eta| ≤ C₃ * ε
    simpa only [mul_one, PerturbationState.component_one] using hs
  · obtain ⟨C, hC⟩ := exists_sub_le_of_continuousOn heta ht
    exact ⟨C, hC⟩
  · obtain ⟨C, hC⟩ := exists_sub_le_of_continuousOn homega ht
    exact ⟨C, hC⟩

/-- **The regularity in time behind the continuity of `E₄`** (Part I, Lemma 4.7 and
Remark 4.8), for the states `W₁(t)` and the full perturbation `W(t)` on a time set
`I`, with a radius `R`:

* the components of `W₁(t)` are differentiable and the vorticity of `W(t)` is continuous on the
  quadrant;
* beyond the radius `R` the states do not change in time;
* for `s` near `t`, the differences `D = W₁(s) - W₁(t)` satisfy `|D(x)| ≤ ε x₁ |x|²` and
  `|∇D(x)| ≤ ε |x|²`, and the vorticity differences of `W` satisfy `|Δω(x)| ≤ ε x₁`, on the
  quadrant;
* the jets `θ_xxy(0) = η_xy(0)` and `ω_xy(0)` of `W` are continuous in time.

`abs_le_and_norm_fderiv_le_of_vanishing` and `abs_le_of_vanishing_on_axis` give the difference
bounds from `C³` and `C¹` regularity. -/
structure IsEnergyRegularOn (W₁ W : ℝ → PerturbationState) (I : Set ℝ) (R : ℝ) : Prop where
  /-- The components of `W₁(t)` are differentiable on the quadrant. -/
  differentiableOn : ∀ t ∈ I, ∀ i, DifferentiableOn ℝ ((W₁ t).component i) quadrant
  /-- The vorticity of `W(t)` is continuous on the quadrant. -/
  continuousOn_omega : ∀ t ∈ I, ContinuousOn (W t).omega quadrant
  /-- Beyond the radius `R` the states do not change in time. -/
  eq_of_le_norm : ∀ s ∈ I, ∀ t ∈ I, ∀ x ∈ quadrant, R ≤ ‖x‖ →
    (∀ i, (W₁ s).component i x = (W₁ t).component i x) ∧ (W s).omega x = (W t).omega x
  /-- The time differences of `W₁` are small with their gradients, vanishing to third order at
  the origin and to first order on the axis. -/
  sub_le : ∀ t ∈ I, ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, ∀ i, ∀ x ∈ quadrant,
    |(W₁ s).component i x - (W₁ t).component i x| ≤ ε * (x 0 * ‖x‖ ^ 2) ∧
      ‖fderiv ℝ (fun y ↦ (W₁ s).component i y - (W₁ t).component i y) x‖ ≤ ε * ‖x‖ ^ 2
  /-- The time differences of the vorticity of `W` are small, vanishing on the axis. -/
  sub_omega_le : ∀ t ∈ I, ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, ∀ x ∈ quadrant,
    |(W s).omega x - (W t).omega x| ≤ ε * x 0
  /-- The jet `θ_xxy(0) = η_xy(0)` of `W` is continuous in time. -/
  continuousOn_mixedDerivAtOrigin_eta :
    ContinuousOn (fun t ↦ mixedDerivAtOrigin (W t).eta) I
  /-- The jet `ω_xy(0)` of `W` is continuous in time. -/
  continuousOn_mixedDerivAtOrigin_omega :
    ContinuousOn (fun t ↦ mixedDerivAtOrigin (W t).omega) I

namespace IsEnergyRegularOn

variable {W₁ W : ℝ → PerturbationState} {I : Set ℝ} {R : ℝ}

/-- The regularity in time holds with every larger radius `R' ≥ R`: beyond `R'` the states still do
not change in time, and no other condition names the radius. -/
theorem mono_radius (h : IsEnergyRegularOn W₁ W I R) {R' : ℝ} (hR : R ≤ R') :
    IsEnergyRegularOn W₁ W I R' where
  differentiableOn := h.differentiableOn
  continuousOn_omega := h.continuousOn_omega
  eq_of_le_norm s hs t ht x hx hxR := h.eq_of_le_norm s hs t ht x hx (hR.trans hxR)
  sub_le := h.sub_le
  sub_omega_le := h.sub_omega_le
  continuousOn_mixedDerivAtOrigin_eta := h.continuousOn_mixedDerivAtOrigin_eta
  continuousOn_mixedDerivAtOrigin_omega := h.continuousOn_mixedDerivAtOrigin_omega

/-- **Each component of `E₄` changes by at most `C ε`** over the times `s` near `t`, uniformly
over its points. This uniform bound is what the continuity of the supremum needs. Proof: by
cases. The sup components use the bound of their weight near the origin and
`abs_mul_sub_mul_le_of_abs_sub_le`, the Hölder components `exists_holder_sub_le`, and the scalars
`exists_scalarFunctional_sub_le`. -/
theorem exists_value_sub_le (h : IsEnergyRegularOn W₁ W I R) (hR : 0 < R)
    (c : EnergyComponent) {t : ℝ} (ht : t ∈ I) :
    ∃ C, ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, ∀ p ∈ c.domain,
      |c.value (W₁ s) (W s) p - c.value (W₁ t) (W t) p| ≤ C * ε := by
  have hfar : ∀ s ∈ I, ∀ i, ∀ x ∈ quadrant, R ≤ ‖x‖ →
      (W₁ s).component i x = (W₁ t).component i x :=
    fun s hs i x hx hxR ↦ (h.eq_of_le_norm s hs t ht x hx hxR).1 i
  cases c with
  | decay i =>
    obtain ⟨B, hB, hρ⟩ := exists_decayWeight_le i hR.le
    refine ⟨B * (1 + R ^ (1 / 2 : ℝ)), fun ε hε ↦ ?_⟩
    filter_upwards [h.sub_le t ht ε hε, self_mem_nhdsWithin] with s hs hsI x hx
    exact abs_mul_sub_mul_le_of_abs_sub_le hB hR.le hε.le hρ hx (hfar s hsI i x hx) (hs i x hx).1
  | axis =>
    obtain ⟨B, hB, hρ⟩ := exists_axisWeight_le hR.le
    refine ⟨B * (1 + R ^ (1 / 2 : ℝ)), fun ε hε ↦ ?_⟩
    filter_upwards [h.sub_le t ht ε hε, self_mem_nhdsWithin] with s hs hsI x hx
    exact abs_mul_sub_mul_le_of_abs_sub_le hB hR.le hε.le hρ hx (hfar s hsI 0 x hx) (hs 0 x hx).1
  | grow i =>
    obtain ⟨B, hB, hρ⟩ := exists_growWeight_le i hR.le
    refine ⟨B * (1 + R ^ (1 / 2 : ℝ)), fun ε hε ↦ ?_⟩
    filter_upwards [h.sub_le t ht ε hε, self_mem_nhdsWithin] with s hs hsI x hx
    exact abs_mul_sub_mul_le_of_abs_sub_le hB hR.le hε.le hρ hx (hfar s hsI i x hx) (hs i x hx).1
  | holder i =>
    obtain ⟨C, -, hC⟩ := exists_holder_sub_le i hR
    refine ⟨C, fun ε hε ↦ ?_⟩
    filter_upwards [h.sub_le t ht ε hε, self_mem_nhdsWithin] with s hs hsI q hq
    have key := hC (fun y ↦ (W₁ s).component i y - (W₁ t).component i y) ε hε.le
      ((h.differentiableOn s hsI i).sub (h.differentiableOn t ht i))
      (fun y hy hyR ↦ by simp only [hfar s hsI i y hy hyR, sub_self])
      (fun y hy ↦ (hs i y hy).1.trans (mul_le_mul_of_nonneg_left (apply_zero_mul_norm_sq_le y)
        hε.le)) (fun y hy ↦ (hs i y hy).2) q.1 hq.1 q.2 hq.2.1
    refine le_of_eq_of_le ?_ key
    simp only [EnergyComponent.value]
    ring_nf
  | scalar k =>
    obtain ⟨C, hC⟩ := exists_scalarFunctional_sub_le hR ht h.differentiableOn
      h.continuousOn_omega (fun s hs x hx hxR ↦ h.eq_of_le_norm s hs t ht x hx hxR)
      (fun ε hε ↦ (h.sub_le t ht ε hε).mono fun s hs i x hx ↦
        (hs i x hx).1.trans (mul_le_mul_of_nonneg_left (apply_zero_mul_norm_sq_le x) hε.le))
      (fun ε hε ↦ (h.sub_omega_le t ht ε hε).mono fun s hs x hx ↦
        (hs x hx).trans (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_apply_le_norm x 0)) hε.le))
      h.continuousOn_mixedDerivAtOrigin_eta h.continuousOn_mixedDerivAtOrigin_omega k
    refine ⟨C, fun ε hε ↦ ?_⟩
    filter_upwards [hC ε hε] with s hs p _
    exact hs

/-- **Continuity of `E₄` in time** (the hypothesis `hE` of
`energy₄_lt_of_bootstrap_of_pos`): under `IsEnergyRegularOn W₁ W I R`, the energy
`t ↦ E₄(W₁(t), W(t))` is continuous on `I` as a map to `ℝ≥0∞`. Proof: `E₄` is the supremum over
the sixteen components of suprema over their points (`energy₄_eq_iSup`); each inner supremum is
continuous because the scaled values converge uniformly over the points
(`exists_value_sub_le`), and a finite supremum of continuous functions is continuous. -/
theorem continuousOn_energy₄ (h : IsEnergyRegularOn W₁ W I R) :
    ContinuousOn (fun t ↦ energy₄ (W₁ t) (W t)) I := by
  have h' := h.mono_radius (le_max_left R 1)
  have hR : 0 < max R 1 := lt_max_of_lt_right one_pos
  have key : ∀ c : EnergyComponent, ContinuousOn (fun t ↦ ⨆ p ∈ c.domain,
      ENNReal.ofReal (c.scale * |c.value (W₁ t) (W t) p|)) I := by
    intro c
    refine continuousOn_iSup_ofReal_of_tendstoUniformlyOn fun t ht ↦ ?_
    obtain ⟨C, hC⟩ := h'.exists_value_sub_le hR c ht
    exact tendstoUniformlyOn_mul_abs (c.scale_pos).le hC
  have heq : (fun t ↦ energy₄ (W₁ t) (W t)) = fun t ↦ (Finset.univ : Finset EnergyComponent).sup
      fun c ↦ ⨆ p ∈ c.domain, ENNReal.ofReal (c.scale * |c.value (W₁ t) (W t) p|) := by
    funext t
    rw [energy₄_eq_iSup, Finset.sup_univ_eq_iSup]
  rw [heq]
  exact ContinuousOn.finset_sup_apply fun c _ ↦ key c

end IsEnergyRegularOn

/-! ### The near-field bounds from regularity -/

/-- The distance from `x` to its foot `(0, x₂)` on the axis is `|x₁|`. -/
theorem norm_sub_single_one (x : ℝ^2) :
    ‖x - EuclideanSpace.single 1 (x 1)‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.sqrt_sq_eq_abs]

/-- The foot `(0, x₂)` is no farther from the origin than `x`. -/
theorem norm_single_one_le (x : ℝ^2) :
    ‖EuclideanSpace.single (1 : Fin 2) (x 1)‖ ≤ ‖x‖ := by
  rw [PiLp.norm_single, Real.norm_eq_abs]
  exact abs_apply_le_norm x 1

/-- A function differentiable on the horizontal segment from the foot `(0, x₂)` to `x`,
vanishing at the foot, with `‖∇g‖ ≤ K` on that segment, satisfies `|g(x)| ≤ K |x₁|`. -/
theorem abs_le_mul_abs_of_foot {g : ℝ^2 → ℝ} {x : ℝ^2}
    (hg : ∀ w ∈ segment ℝ (EuclideanSpace.single 1 (x 1)) x, DifferentiableAt ℝ g w)
    (hp : g (EuclideanSpace.single 1 (x 1)) = 0) {K : ℝ}
    (hK : ∀ w ∈ segment ℝ (EuclideanSpace.single 1 (x 1)) x, ‖fderiv ℝ g w‖ ≤ K) :
    |g x| ≤ K * |x 0| := by
  have hmv := (convex_segment (EuclideanSpace.single 1 (x 1)) x)
    |>.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw ↦ (hg w hw).hasFDerivAt.hasFDerivWithinAt) hK (left_mem_segment ℝ _ x)
      (right_mem_segment ℝ _ x)
  rw [hp, sub_zero, Real.norm_eq_abs, norm_sub_single_one] at hmv
  exact hmv

/-- The closed quadrant inside the ball of radius `R` is convex. -/
theorem convex_closedQuadrantBall (R : ℝ) :
    Convex ℝ {z : ℝ^2 | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ ‖z‖ ≤ R} := by
  have h₀ := convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.isLinear (0 : ℝ)
  have h₁ := convex_halfSpace_ge (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.isLinear (0 : ℝ)
  have h₂ := convex_closedBall (0 : ℝ^2) R
  convert h₀.inter (h₁.inter h₂) using 1
  ext z
  simp

/-- **Near-field bound from `C¹` regularity.** A differentiable function vanishing on the axis
`x₁ = 0` of the closed upper half-plane with `‖∇g‖ ≤ δ` on the closed quadrant inside the ball of
radius `R` satisfies `|g(x)| ≤ δ x₁` on the quadrant inside that ball. -/
theorem abs_le_of_vanishing_on_axis {g : ℝ^2 → ℝ} (hg : Differentiable ℝ g)
    (haxis : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → g y = 0) {R δ : ℝ}
    (hδ : ∀ z : ℝ^2, 0 ≤ z 0 → 0 ≤ z 1 → ‖z‖ ≤ R → ‖fderiv ℝ g z‖ ≤ δ) {x : ℝ^2}
    (hx : x ∈ quadrant) (hxR : ‖x‖ ≤ R) : |g x| ≤ δ * x 0 := by
  set S := {z : ℝ^2 | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ ‖z‖ ≤ R}
  have hpS : EuclideanSpace.single (1 : Fin 2) (x 1) ∈ S :=
    ⟨by simp, by simpa using hx.2.le, (norm_single_one_le x).trans hxR⟩
  have hxS : x ∈ S := ⟨hx.1.le, hx.2.le, hxR⟩
  have hseg := (convex_closedQuadrantBall R).segment_subset hpS hxS
  have key := abs_le_mul_abs_of_foot (fun w _ ↦ hg w) (haxis _ (by simp) (by simpa using hx.2.le))
    (fun w hw ↦ hδ w (hseg hw).1 (hseg hw).2.1 (hseg hw).2.2)
  rwa [abs_of_pos hx.1] at key

/-- **Cubic near-field bounds from `C³` regularity.** If `g` is `C³`, its derivatives of order at
most two vanish at the origin and `‖D³g‖ ≤ δ` on the closed quadrant inside the ball of radius
`R`, then `|g(x)| ≤ δ |x|³` and `‖∇g(x)‖ ≤ δ |x|²` there. Proof: Taylor's formula with remainder
along the segment from the origin, which stays in this convex set
(`PDE.Analysis.norm_le_mul_pow_of_vanishing` and
`PDE.Analysis.norm_fderiv_le_mul_pow_of_vanishing` of PDEAtlas). -/
theorem abs_le_and_norm_fderiv_le_of_jets {g : ℝ^2 → ℝ} (hg : ContDiff ℝ 3 g)
    (h0 : ∀ j < 3, iteratedFDeriv ℝ j g 0 = 0) {R δ : ℝ}
    (hδ : ∀ z : ℝ^2, 0 ≤ z 0 → 0 ≤ z 1 → ‖z‖ ≤ R → ‖iteratedFDeriv ℝ 3 g z‖ ≤ δ) {x : ℝ^2}
    (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (hxR : ‖x‖ ≤ R) :
    |g x| ≤ δ * ‖x‖ ^ 3 ∧ ‖fderiv ℝ g x‖ ≤ δ * ‖x‖ ^ 2 := by
  set S := {z : ℝ^2 | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ ‖z‖ ≤ R}
  have h0S : (0 : ℝ^2) ∈ S := ⟨by simp, by simp, by simpa using (norm_nonneg x).trans hxR⟩
  have hstar : StarConvex ℝ 0 S := (convex_closedQuadrantBall R).starConvex h0S
  have hδS : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 g z‖ ≤ δ := fun z hz ↦ hδ z hz.1 hz.2.1 hz.2.2
  have hxS : x ∈ S := ⟨hx0, hx1, hxR⟩
  refine ⟨?_, ?_⟩
  · simpa [Real.norm_eq_abs] using PDE.Analysis.norm_le_mul_pow_of_vanishing hg hstar h0 hδS hxS
  · simpa using PDE.Analysis.norm_fderiv_le_mul_pow_of_vanishing hg (by norm_num) hstar h0 hδS hxS

/-- **Near-field bounds from `C³` regularity, vanishing at the foot.** If `g` is `C³`, its
derivatives of order at most two vanish at the origin, `‖D³g‖ ≤ δ` on the closed quadrant inside
the ball of radius `R`, and `g` vanishes at the foot `(0, x₂)` of a point `x` of the quadrant
inside that ball, then `|g(x)| ≤ δ x₁ |x|²` and `‖∇g(x)‖ ≤ δ |x|²`. Proof: the gradient bound
is `abs_le_and_norm_fderiv_le_of_jets`; the mean value inequality on the horizontal segment from
the foot to `x`, where `|∇g| ≤ δ |x|²`, gives the factor `x₁`. -/
theorem abs_le_and_norm_fderiv_le_of_foot {g : ℝ^2 → ℝ} (hg : ContDiff ℝ 3 g)
    (h0 : ∀ j < 3, iteratedFDeriv ℝ j g 0 = 0) {R δ : ℝ}
    (hδ : ∀ z : ℝ^2, 0 ≤ z 0 → 0 ≤ z 1 → ‖z‖ ≤ R → ‖iteratedFDeriv ℝ 3 g z‖ ≤ δ) {x : ℝ^2}
    (hx : x ∈ quadrant) (hxR : ‖x‖ ≤ R) (hfoot : g (EuclideanSpace.single 1 (x 1)) = 0) :
    |g x| ≤ δ * (x 0 * ‖x‖ ^ 2) ∧ ‖fderiv ℝ g x‖ ≤ δ * ‖x‖ ^ 2 := by
  set S := {z : ℝ^2 | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ ‖z‖ ≤ R}
  have hS : Convex ℝ S := convex_closedQuadrantBall R
  have hgrad : ∀ z ∈ S, ‖fderiv ℝ g z‖ ≤ δ * ‖z‖ ^ 2 := fun z hz ↦
    (abs_le_and_norm_fderiv_le_of_jets hg h0 hδ hz.1 hz.2.1 hz.2.2).2
  have hxS : x ∈ S := ⟨hx.1.le, hx.2.le, hxR⟩
  refine ⟨?_, hgrad x hxS⟩
  have hpS : EuclideanSpace.single (1 : Fin 2) (x 1) ∈ S :=
    ⟨by simp, by simpa using hx.2.le, (norm_single_one_le x).trans hxR⟩
  have hseg := hS.segment_subset hpS hxS
  have hball := (convex_closedBall (0 : ℝ^2) ‖x‖).segment_subset
    (mem_closedBall_zero_iff.2 (norm_single_one_le x)) (mem_closedBall_zero_iff.2 le_rfl)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ x hx.1.le hx.2.le hxR)
  have key := abs_le_mul_abs_of_foot (fun w _ ↦ hg.differentiable (by norm_num) w) hfoot
    (K := δ * ‖x‖ ^ 2) fun w hw ↦ (hgrad w (hseg hw)).trans (by
      gcongr
      exact mem_closedBall_zero_iff.1 (hball hw))
  rw [abs_of_pos hx.1] at key
  linarith

/-- **Near-field bounds from `C³` regularity.** If `g` is `C³`, its derivatives of order at most
two vanish at the origin, it vanishes on the axis `x₁ = 0` of the closed upper half-plane, and
`‖D³g‖ ≤ δ` on the closed quadrant inside the ball of radius `R`, then `|g(x)| ≤ δ x₁ |x|²` and
`‖∇g(x)‖ ≤ δ |x|²` on the quadrant inside that ball. These are the bounds of the time
differences in `IsEnergyRegularOn`. Proof: `abs_le_and_norm_fderiv_le_of_foot` at each point. -/
theorem abs_le_and_norm_fderiv_le_of_vanishing {g : ℝ^2 → ℝ} (hg : ContDiff ℝ 3 g)
    (h0 : ∀ j < 3, iteratedFDeriv ℝ j g 0 = 0)
    (haxis : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → g y = 0) {R δ : ℝ}
    (hδ : ∀ z : ℝ^2, 0 ≤ z 0 → 0 ≤ z 1 → ‖z‖ ≤ R → ‖iteratedFDeriv ℝ 3 g z‖ ≤ δ) {x : ℝ^2}
    (hx : x ∈ quadrant) (hxR : ‖x‖ ≤ R) :
    |g x| ≤ δ * (x 0 * ‖x‖ ^ 2) ∧ ‖fderiv ℝ g x‖ ≤ δ * ‖x‖ ^ 2 :=
  abs_le_and_norm_fderiv_le_of_foot hg h0 hδ hx hxR (haxis _ (by simp) (by simpa using hx.2.le))

end Boussinesq.BoundaryBlowup
