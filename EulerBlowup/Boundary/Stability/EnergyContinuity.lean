/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ModifiedEnergy
public import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
public import Mathlib.Topology.Order.Lattice
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# Continuity in time of the modified energy `E_{4,m}`

## Motivation

The bootstrap of the Euler stability proof shows `E_{4,m}(W₁(t), W(t)) < E_*` on the horizon by
a continuity argument in time, so it needs the modified energy of Part I (6.75) to be continuous
in `t`. Which regularity in time of the states `W₁(t)` and `W(t)` gives this continuity? (step 4
of the Euler outline, question `bb-steps`)

## The idea

The energy is a maximum of suprema of weighted quantities: `E_{4,m} = max(inner, outer)`
(`modifiedEnergy₄_eq_max`), the inner part over the sixteen components on their inner domains,
the outer part over the two norms of `ξ₁` on `|x| ≥ ν/2`. A supremum over points is continuous in
time when the weighted values at the times `s` near `t` converge to those at `t` uniformly over
the points. The weights are singular at the origin and on the axis `x₁ = 0` and grow at infinity.
So the time differences `D = W₁(s) - W₁(t)` have to vanish to third order at the origin and to
first order on the axis, and to be zero beyond a fixed radius `R`, as in the regularity of `W₁`
of Part I, Lemma 4.7. The structure `IsModifiedEnergyRegularOn` states what is needed, and each
kind of component of `E_{4,m}` uses a part of it:

* the sup parts of the inner components, whose weights carry the factor `|x₁|^{-1/2}`, are taken
  for `ξ₁` only on `|x| < ν/2` (`innerDomain`), and use the bound `ε x₁ |x|²` pointwise
  (`abs_mul_sub_mul_le_of_abs_sub_le`);
* the Hölder parts only need `|D| ≤ ε |x|³` and `|∇D| ≤ ε |x|²` (`exists_holder_sub_le`), the
  strain functionals of `W₁` only `|D| ≤ ε |x|³`, the strain functional of the vorticity of `W`
  the first-order bound `|Δω| ≤ ε x₁`, and the two jet functionals the continuity of the jets
  (`exists_scalarFunctional_sub_le`);
* the outer components `ξ₁ ρ_j` with the far weights `p₆₅ |x|^{1/7}`, `p₉₂ |x|^{α_{g,n}}` of
  Part I (6.74) live on `|x| ≥ ν/2`; the differences vanish beyond `R` and the far weights are
  bounded on the ball of radius `R`.

This is the 3D Euler counterpart of `Boussinesq.BoundaryBlowup.IsEnergyRegularOn` for the
modified energy. It differs in the component `ξ₁` of `W₁`. The truncated profile `θ̄₀` need not
have `∂_y θ̄₀(0, y) = 0` in the transition of the cutoff, so the vanishing of `ξ₁` on the axis is
guaranteed only inside `|x| = ν/2`, where the outgoing flow carries the axis condition of the
data (Part I, Section 6.5). Accordingly the time differences `D` are asked to satisfy
`|D(x)| ≤ ε x₁ |x|²` only for the components `ω₁`, `η₁` and for `ξ₁` inside `|x| = ν/2`, and
`|D(x)| ≤ ε |x|³`, `|∇D(x)| ≤ ε |x|²` on the whole quadrant.

## Main results

* `IsModifiedEnergyRegularOn ν W₁ W I R` (a definition): the regularity in time of the states
  `W₁(t)` and `W(t)` on a time set `I`, for the truncation radius `ν` and a radius `R`. The
  components of `W₁(t)` are differentiable and the vorticity of `W(t)` is continuous on the
  quadrant, the states do not change in time beyond `R`, the time differences satisfy the bounds
  above, and the jets `η_xy(0)`, `ω_xy(0)` of `W` are continuous in time.
* `IsModifiedEnergyRegularOn.continuousOn_modifiedEnergy₄`: under this regularity the energy
  `t ↦ E_{4,m}(W₁(t), W(t))` is continuous on `I` as a map to `ℝ≥0∞` (all families of states
  `W₁`, `W`, all time sets `I`, all `ν` and `R`).
* `IsModifiedEnergyRegularOn.exists_value_sub_le` and
  `IsModifiedEnergyRegularOn.exists_outer_sub_le`: each inner component, and each outer
  component, changes by at most `C ε` for the times `s` near `t`, uniformly over its domain (all
  components, all `t` in `I`; the constant `C` exists and is not computed).
* `IsModifiedEnergyRegularOn.mono_radius`: the radius `R` may be enlarged (all `R' ≥ R`).

## Relations

The energy, its two parts and their domains are `modifiedEnergy₄`, `innerEnergy`, `outerEnergy`,
`innerDomain`, `outerDomain` and `farWeight` of `ModifiedEnergy.lean`, with
`modifiedEnergy₄_eq_max`. The bounds of one component are those of the Boussinesq energy `E₄`
(`BoussinesqBlowup/Boundary/Analysis/EnergyContinuity.lean`): `abs_mul_sub_mul_le_of_abs_sub_le`
with the bounds `exists_decayWeight_le`, `exists_growWeight_le` and `exists_axisWeight_le` of the
weights near the origin, `exists_holder_sub_le`, `exists_scalarFunctional_sub_le` and
`tendstoUniformlyOn_mul_abs`. The continuity of a supremum under uniform convergence is
`PDE.continuousOn_iSup_ofReal_of_tendstoUniformlyOn` of PDEAtlas.

`EnergyRegularity.lean` proves the regularity along bootstrap histories
(`SplitHistory.IsBootstrapHistory.isModifiedEnergyRegularOn`) and applies
`continuousOn_modifiedEnergy₄` to them (`SplitHistory.IsBootstrapHistory.continuousOn_energy`,
`exists_continuousOn_energy`); the result is the continuity hypothesis of the bootstrap
`modifiedEnergy₄_lt_of_certificates` (`Bootstrap.lean`). `StrainScalars.lean` uses `mono_radius`
and `exists_value_sub_le` for the continuity of the six scalars
(`SplitHistory.IsBootstrapHistory.hasScalarEvolution`). No other module uses
`exists_outer_sub_le`.

## What stays open

The regularity `IsModifiedEnergyRegularOn` is a hypothesis of every theorem of this module;
`EnergyRegularity.lean` proves it for bootstrap histories. The statements are qualitative: no
modulus of continuity of the energy is proved.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.74), (6.75), Lemma 4.7 and
  Section 6.5.
-/

@[expose] public noncomputable section

open PDE (continuousOn_iSup_ofReal_of_tendstoUniformlyOn)

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup
open scoped ENNReal Topology

set_option linter.missingDocs true

/-- **The regularity in time behind the continuity of `E_{4,m}`**, for the states `W₁(t)` and the
full perturbation `W(t)` on a time set `I`, the truncation radius `ν` and a radius `R`:

* the components of `W₁(t)` are differentiable and the vorticity of `W(t)` is continuous on the
  quadrant;
* beyond the radius `R` the states do not change in time;
* for `s` near `t`, the differences `D = W₁(s) - W₁(t)` satisfy `|D(x)| ≤ ε |x|³` and
  `|∇D(x)| ≤ ε |x|²` on the quadrant, and `|D(x)| ≤ ε x₁ |x|²` there for the components `ω₁`,
  `η₁` and, inside `|x| = ν/2`, for `ξ₁`;
* the vorticity differences of `W` satisfy `|Δω(x)| ≤ ε x₁` on the quadrant;
* the jets `θ_xxy(0) = η_xy(0)` and `ω_xy(0)` of `W` are continuous in time.

It is the hypothesis of `continuousOn_modifiedEnergy₄`. The Boussinesq structure
`IsEnergyRegularOn` asks the bound `ε x₁ |x|²` of all three components on the whole quadrant;
here `ξ₁` need not vanish on the axis beyond `|x| = ν/2`, where the energy has the far weights. -/
structure IsModifiedEnergyRegularOn (ν : ℝ) (W₁ W : ℝ → PerturbationState) (I : Set ℝ) (R : ℝ) :
    Prop where
  /-- The components of `W₁(t)` are differentiable on the quadrant. -/
  differentiableOn : ∀ t ∈ I, ∀ i, DifferentiableOn ℝ ((W₁ t).component i) quadrant
  /-- The vorticity of `W(t)` is continuous on the quadrant. -/
  continuousOn_omega : ∀ t ∈ I, ContinuousOn (W t).omega quadrant
  /-- Beyond the radius `R` the states do not change in time. -/
  eq_of_le_norm : ∀ s ∈ I, ∀ t ∈ I, ∀ x ∈ quadrant, R ≤ ‖x‖ →
    (∀ i, (W₁ s).component i x = (W₁ t).component i x) ∧ (W s).omega x = (W t).omega x
  /-- The time differences of `W₁` vanish to third order at the origin, with their gradients. -/
  sub_le : ∀ t ∈ I, ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, ∀ i, ∀ x ∈ quadrant,
    |(W₁ s).component i x - (W₁ t).component i x| ≤ ε * ‖x‖ ^ 3 ∧
      ‖fderiv ℝ (fun y ↦ (W₁ s).component i y - (W₁ t).component i y) x‖ ≤ ε * ‖x‖ ^ 2
  /-- The time differences of `ω₁`, `η₁`, and of `ξ₁` inside `|x| = ν/2`, also vanish on the
  axis. -/
  sub_le_of_axis : ∀ t ∈ I, ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, ∀ i, ∀ x ∈ quadrant,
    (i = 2 → ‖x‖ < ν / 2) →
      |(W₁ s).component i x - (W₁ t).component i x| ≤ ε * (x 0 * ‖x‖ ^ 2)
  /-- The time differences of the vorticity of `W` are small, vanishing on the axis. -/
  sub_omega_le : ∀ t ∈ I, ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, ∀ x ∈ quadrant,
    |(W s).omega x - (W t).omega x| ≤ ε * x 0
  /-- The jet `θ_xxy(0) = η_xy(0)` of `W` is continuous in time. -/
  continuousOn_mixedDerivAtOrigin_eta :
    ContinuousOn (fun t ↦ mixedDerivAtOrigin (W t).eta) I
  /-- The jet `ω_xy(0)` of `W` is continuous in time. -/
  continuousOn_mixedDerivAtOrigin_omega :
    ContinuousOn (fun t ↦ mixedDerivAtOrigin (W t).omega) I

namespace IsModifiedEnergyRegularOn

variable {ν : ℝ} {W₁ W : ℝ → PerturbationState} {I : Set ℝ} {R : ℝ}

/-- The regularity for a radius `R` holds for every larger radius: only the condition that the
states do not change beyond the radius depends on it. -/
theorem mono_radius (h : IsModifiedEnergyRegularOn ν W₁ W I R) {R' : ℝ} (hR : R ≤ R') :
    IsModifiedEnergyRegularOn ν W₁ W I R' where
  differentiableOn := h.differentiableOn
  continuousOn_omega := h.continuousOn_omega
  eq_of_le_norm s hs t ht x hx hxR := h.eq_of_le_norm s hs t ht x hx (hR.trans hxR)
  sub_le := h.sub_le
  sub_le_of_axis := h.sub_le_of_axis
  sub_omega_le := h.sub_omega_le
  continuousOn_mixedDerivAtOrigin_eta := h.continuousOn_mixedDerivAtOrigin_eta
  continuousOn_mixedDerivAtOrigin_omega := h.continuousOn_mixedDerivAtOrigin_omega

/-- **Each inner component of `E_{4,m}` changes by at most `C ε`** over the times `s` near `t`,
uniformly over its inner domain. This is the uniform convergence that makes the supremum of the
component continuous in time. Proof: the weighted sup components use the bound `ε x₁ |x|²` of the
differences (`abs_mul_sub_mul_le_of_abs_sub_le`; for `ξ₁` the inner domain lies inside
`|x| = ν/2`), the Hölder components the bounds `ε |x|³` of the differences and `ε |x|²` of their
gradients (`exists_holder_sub_le`), and the six scalars `exists_scalarFunctional_sub_le`. -/
theorem exists_value_sub_le (h : IsModifiedEnergyRegularOn ν W₁ W I R) (hR : 0 < R)
    (c : EnergyComponent) {t : ℝ} (ht : t ∈ I) :
    ∃ C, ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, ∀ p ∈ innerDomain ν c,
      |c.value (W₁ s) (W s) p - c.value (W₁ t) (W t) p| ≤ C * ε := by
  have hfar : ∀ s ∈ I, ∀ i, ∀ x ∈ quadrant, R ≤ ‖x‖ →
      (W₁ s).component i x = (W₁ t).component i x :=
    fun s hs i x hx hxR ↦ (h.eq_of_le_norm s hs t ht x hx hxR).1 i
  -- by cases on the component: the three kinds of weighted sup norms, the Hölder seminorms
  -- and the six scalars
  cases c with
  | decay i =>
    obtain ⟨B, hB, hρ⟩ := exists_decayWeight_le i hR.le
    refine ⟨B * (1 + R ^ (1 / 2 : ℝ)), fun ε hε ↦ ?_⟩
    filter_upwards [h.sub_le_of_axis t ht ε hε, self_mem_nhdsWithin] with s hs hsI x hx
    obtain ⟨hxQ, hxν⟩ : x ∈ quadrant ∧ (i = 2 → ‖x‖ < ν / 2) := hx
    exact abs_mul_sub_mul_le_of_abs_sub_le hB hR.le hε.le hρ hxQ (hfar s hsI i x hxQ)
      (hs i x hxQ hxν)
  | axis =>
    obtain ⟨B, hB, hρ⟩ := exists_axisWeight_le hR.le
    refine ⟨B * (1 + R ^ (1 / 2 : ℝ)), fun ε hε ↦ ?_⟩
    filter_upwards [h.sub_le_of_axis t ht ε hε, self_mem_nhdsWithin] with s hs hsI x hx
    exact abs_mul_sub_mul_le_of_abs_sub_le hB hR.le hε.le hρ hx (hfar s hsI 0 x hx)
      (hs 0 x hx fun h0 ↦ absurd h0 (by decide))
  | grow i =>
    obtain ⟨B, hB, hρ⟩ := exists_growWeight_le i hR.le
    refine ⟨B * (1 + R ^ (1 / 2 : ℝ)), fun ε hε ↦ ?_⟩
    filter_upwards [h.sub_le_of_axis t ht ε hε, self_mem_nhdsWithin] with s hs hsI x hx
    obtain ⟨hxQ, hxν⟩ : x ∈ quadrant ∧ (i = 2 → ‖x‖ < ν / 2) := hx
    exact abs_mul_sub_mul_le_of_abs_sub_le hB hR.le hε.le hρ hxQ (hfar s hsI i x hxQ)
      (hs i x hxQ hxν)
  | holder i =>
    obtain ⟨C, -, hC⟩ := exists_holder_sub_le i hR
    refine ⟨C, fun ε hε ↦ ?_⟩
    filter_upwards [h.sub_le t ht ε hε, self_mem_nhdsWithin] with s hs hsI q hq
    obtain ⟨hq₁, hq₂, -⟩ : q.1 ∈ quadrant ∧ q.2 ∈ quadrant ∧ q.1 ≠ q.2 := hq
    have key := hC (fun y ↦ (W₁ s).component i y - (W₁ t).component i y) ε hε.le
      ((h.differentiableOn s hsI i).sub (h.differentiableOn t ht i))
      (fun y hy hyR ↦ by simp only [hfar s hsI i y hy hyR, sub_self])
      (fun y hy ↦ (hs i y hy).1) (fun y hy ↦ (hs i y hy).2) q.1 hq₁ q.2 hq₂
    refine le_of_eq_of_le ?_ key
    simp only [EnergyComponent.value]
    ring_nf
  | scalar k =>
    obtain ⟨C, hC⟩ := exists_scalarFunctional_sub_le hR ht h.differentiableOn
      h.continuousOn_omega (fun s hs x hx hxR ↦ h.eq_of_le_norm s hs t ht x hx hxR)
      (fun ε hε ↦ (h.sub_le t ht ε hε).mono fun s hs i x hx ↦ (hs i x hx).1)
      (fun ε hε ↦ (h.sub_omega_le t ht ε hε).mono fun s hs x hx ↦
        (hs x hx).trans (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_apply_le_norm x 0)) hε.le))
      h.continuousOn_mixedDerivAtOrigin_eta h.continuousOn_mixedDerivAtOrigin_omega k
    refine ⟨C, fun ε hε ↦ ?_⟩
    filter_upwards [hC ε hε] with s hs p _
    exact hs

/-- **Each outer component of `E_{4,m}` changes by at most `C ε`** over the times `s` near `t`,
uniformly over the outer domain: the differences of `ξ₁` vanish beyond `R` and are at most
`ε R³` inside, where the far weight is bounded. This gives the continuity of the outer part of
the energy; the Boussinesq energy `E₄` has no such part. -/
theorem exists_outer_sub_le (h : IsModifiedEnergyRegularOn ν W₁ W I R) (j : Fin 2) {t : ℝ}
    (ht : t ∈ I) :
    ∃ C, ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, ∀ x ∈ outerDomain ν,
      |(W₁ s).xi x * farWeight j x - (W₁ t).xi x * farWeight j x| ≤ C * ε := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℝ^2) R).exists_bound_of_continuousOn
    (continuous_farWeight j).continuousOn
  refine ⟨|R| ^ 3 * |K|, fun ε hε ↦ ?_⟩
  filter_upwards [h.sub_le t ht ε hε, self_mem_nhdsWithin] with s hs hsI x hx
  rw [← sub_mul, abs_mul]
  by_cases hxR : R ≤ ‖x‖
  · have he : (W₁ s).xi x = (W₁ t).xi x := (h.eq_of_le_norm s hsI t ht x hx.1 hxR).1 2
    rw [he, sub_self, abs_zero, zero_mul]
    positivity
  push Not at hxR
  have hw : |farWeight j x| ≤ |K| := by
    have := hK x (mem_closedBall_zero_iff.2 hxR.le)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self K)
  have hD : |(W₁ s).xi x - (W₁ t).xi x| ≤ ε * |R| ^ 3 :=
    (hs 2 x hx.1).1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x)
      (hxR.le.trans (le_abs_self R)) 3) hε.le)
  calc |(W₁ s).xi x - (W₁ t).xi x| * |farWeight j x| ≤ (ε * |R| ^ 3) * |K| :=
        mul_le_mul hD hw (abs_nonneg _) (by positivity)
    _ = |R| ^ 3 * |K| * ε := by ring

/-- **Continuity of `E_{4,m}` in time**: under `IsModifiedEnergyRegularOn ν W₁ W I R`, the energy
`t ↦ E_{4,m}(W₁(t), W(t))` is continuous on `I` as a map to `ℝ≥0∞`, the inner part componentwise
over the inner domains and the outer part over the outer domain. This is the continuity that the
bootstrap `modifiedEnergy₄_lt_of_certificates` takes as a hypothesis; `EnergyRegularity.lean`
applies it to bootstrap histories. Proof: each component converges uniformly over its domain
(`exists_value_sub_le`, `exists_outer_sub_le`), so its supremum is continuous, and the energy is
the maximum of these finitely many suprema (`modifiedEnergy₄_eq_max`). -/
theorem continuousOn_modifiedEnergy₄ (h : IsModifiedEnergyRegularOn ν W₁ W I R) :
    ContinuousOn (fun t ↦ modifiedEnergy₄ ν (W₁ t) (W t)) I := by
  have h' := h.mono_radius (le_max_left R 1)
  have hR : 0 < max R 1 := lt_max_of_lt_right one_pos
  -- the inner part: each of the sixteen suprema is continuous by uniform convergence
  have hinner : ContinuousOn (fun t ↦ innerEnergy ν (W₁ t) (W t)) I := by
    have key : ∀ c : EnergyComponent, ContinuousOn (fun t ↦ ⨆ p ∈ innerDomain ν c,
        ENNReal.ofReal (c.scale * |c.value (W₁ t) (W t) p|)) I := by
      intro c
      refine continuousOn_iSup_ofReal_of_tendstoUniformlyOn fun t ht ↦ ?_
      obtain ⟨C, hC⟩ := h'.exists_value_sub_le hR c ht
      exact tendstoUniformlyOn_mul_abs (c.scale_pos).le hC
    have heq : (fun t ↦ innerEnergy ν (W₁ t) (W t)) = fun t ↦
        (Finset.univ : Finset EnergyComponent).sup fun c ↦ ⨆ p ∈ innerDomain ν c,
          ENNReal.ofReal (c.scale * |c.value (W₁ t) (W t) p|) := by
      funext t
      rw [innerEnergy, Finset.sup_univ_eq_iSup]
    rw [heq]
    exact ContinuousOn.finset_sup_apply fun c _ ↦ key c
  -- the outer part: the same for the two norms of `ξ₁` with the far weights
  have houter : ContinuousOn (fun t ↦ outerEnergy ν (W₁ t)) I := by
    have key : ∀ j : Fin 2, ContinuousOn (fun t ↦ ⨆ x ∈ outerDomain ν,
        ENNReal.ofReal (outerScale j * |(W₁ t).xi x * farWeight j x|)) I := by
      intro j
      refine continuousOn_iSup_ofReal_of_tendstoUniformlyOn fun t ht ↦ ?_
      obtain ⟨C, hC⟩ := h.exists_outer_sub_le j ht
      exact tendstoUniformlyOn_mul_abs (outerScale_pos j).le hC
    have heq : (fun t ↦ outerEnergy ν (W₁ t)) = fun t ↦
        (Finset.univ : Finset (Fin 2)).sup fun j ↦ ⨆ x ∈ outerDomain ν,
          ENNReal.ofReal (outerScale j * |(W₁ t).xi x * farWeight j x|) := by
      funext t
      rw [outerEnergy, Finset.sup_univ_eq_iSup]
    rw [heq]
    exact ContinuousOn.finset_sup_apply fun j _ ↦ key j
  -- the energy is the maximum of the two parts
  have heq : (fun t ↦ modifiedEnergy₄ ν (W₁ t) (W t)) =
      fun t ↦ max (innerEnergy ν (W₁ t) (W t)) (outerEnergy ν (W₁ t)) :=
    funext fun t ↦ modifiedEnergy₄_eq_max ν _ _
  rw [heq]
  exact hinner.sup houter

end IsModifiedEnergyRegularOn

end Euler.BoundaryBlowup
