/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.CouplingTerms
public import EulerBlowup.Boundary.Velocity.HessianHolder
public import EulerBlowup.Boundary.Velocity.StrainComparison
public import EulerBlowup.Boundary.Stability.FiniteRankVorticity
public import PDE.FDeriv.PartialDeriv.WithinVanishing

/-!
# The stream of `ω₁` in the tails of the couplings

## Motivation

The truncation tails in the coupling comparison are transported by the planar velocity of `ω₁`
and multiplied by the strain of its 3D velocity, and neither factor is small. Which bounds of a
half-plane stream of `ω₁` do the estimates of the tails need, and do they hold with one constant
at all times of the bootstrap? (step 4 of the Euler outline, a part of the comparison of Part I,
Section 6.4.9; questions `bb-steps` and `bb-euler`)

## The idea

The tails of the coupling comparison (`couplingTail`, defined in `CouplingTerms.lean`) transport
the truncation tails `ω̄₀ - ω̄` and `∇(θ̄₀ - θ̄)` of the profile by the strain-free planar velocity
`ũ` of a half-plane stream `ψ₁` of `ω₁`, and multiply them by the 3D strain `c^E = u_x(φ₁)(0)`.
Neither is small: `ũ = (-∂₁ψ₁ + m x₀, ∂₀ψ₁ - m x₁)` keeps its affine part `m (x₀, -x₁)` and grows
like `|x|` relative to the axes, `|ũ₀| ≲ |x₀|` and `|ũ₁| ≲ x₁`, and `|∇ũ|` and `|c^E|` are
bounded by the energy. The tails are small because the profile decays beyond `|x| = ν`
(`CouplingTail.lean`). This module collects the bounds of `ψ₁` that the estimate of the tails
uses, and proves them with one constant.

`TailStreamBounds ψ₁ Ψ m A` says: `ψ₁` agrees on the closed upper half-plane with a `C²`
potential `Ψ` that is odd in `x₀`; the strain of `ψ₁` at the origin is `-m`, and `|m| ≤ A`; on
the open upper half-plane `|∂₀Ψ| ≤ A x₁`, `|∂₁Ψ| ≤ A |x₀|` and `|∇²Ψ| ≤ A`; the corrected
Hessian `∂ₗ∂ₖΨ - m (1 - δₖₗ)`, whose entries are those of `∇ũ` up to sign, has the weighted
two-point bound (6.62a) for `|x|, |z| ≥ 1`; and `∂₀²Ψ` vanishes on the vertical axis.

For an `X₁` source `Ω` (continuous on the closed upper half-plane, odd in `x₀`, `‖Ω‖_{X₁} ≤ M`)
the bounds hold with the potential `Ψ = quadrantPotential Ω`, the coefficient
`m = mixedCoefficient Ω` and `A = C M`. The bounds of `∇Ψ` and `∇²Ψ` are (6.59) without the
decaying factor `⟨x⟩^{-1/32}`, the two-point bound is (6.62a), and `|m| ≤ 66 M` is the
coefficient bound of Lemma 6.11. `∂₀²Ψ` vanishes on the vertical axis because `-ΔΨ = Ω`, `Ω = 0`
on the axis and `∂₁Ψ` vanishes along it. Every half-plane stream of `Ω` is equal to the
potential on the closed upper half-plane, by the uniqueness of half-plane streams.

At a comparison time of a bootstrap history (`E_{4,m}(t) ≤ E_*`), the even extension of `ω₁`
across the wall is an `X₁` source of norm `O(E_*)` with the rescaled stream `φ₁` of small support
size. So `|c^E|` is bounded, and every half-plane stream of `ω₁` has the bounds, with a constant
that does not depend on `ν`, `δ`, the history or the time.

## Main results

* `TailStreamBounds ψ₁ Ψ m A`: the bounds listed above, with the one constant `A` (a
  definition).
* `exists_tailStreamBounds_of_isSource`: there is `C` such that every half-plane stream `ψ₁` of
  an `X₁` source `Ω` of norm at most `M` has
  `TailStreamBounds ψ₁ (quadrantPotential Ω) (mixedCoefficient Ω) (C M)` (all `X₁` sources and
  all their half-plane streams; `C` exists and is not computed).
* `exists_tailStreamBounds`: there are `K` and `ν₁`, chosen before `ν`, `δ`, the history and the
  time, such that at every comparison time with `ν ≥ ν₁` and `δ ≤ ν₁⁻¹`, `|c^E| ≤ K` and every
  half-plane stream of `ω₁` has `TailStreamBounds` with the constant `K` (all profiles with
  `P.Spec`, all data and budgets with the bundle, all bootstrap histories).
* `IsHalfPlaneStream.partialDeriv_zero_zero_eq_zero_of_axis` (stated in the Boussinesq
  namespace, where `IsHalfPlaneStream` is declared): `∂₀²Ψ = 0` on the vertical axis (all
  half-plane streams `Ψ` of a vorticity that is odd in `x₀`).

## Relations

The `X₁` sources and their norm are `IsSource` and `sourceNorm` (`Velocity/SourceBounds.lean`).
`exists_tailStreamBounds_of_isSource` puts together `exists_decay_of_source`,
`abs_coefficients_le`, `IsSource.mixedDerivAtOrigin_quadrantPotential` and
`IsSource.isHalfPlaneStream` (`Velocity/HessianExpansion.lean`),
`exists_abs_hessian_sub_mixed_sub_le_of_one_le` (`Velocity/HessianHolder.lean`) and the
uniqueness `IsHalfPlaneStream.eqOn` (`BoussinesqBlowup/Boundary/Stream/HalfPlaneStream.lean`).
`exists_tailStreamBounds` is its corollary for the even extension of `ω₁`, with the weighted
class of `ω₁` from `SplitHistory.IsSupportedHistory.remainder_omega_mem_weighted`
(`FiniteRankVorticity.lean`) and the strain bound `exists_abs_rescaledStrain_le`
(`Velocity/StrainComparison.lean`).

`CouplingTail.lean` uses this module: `TailStreamBounds` is the hypothesis of
`exists_isComponentBounded_couplingTail_of_bounds`, and `exists_tailStreamBounds` provides it in
`exists_isComponentBounded_couplingTail`, a part of the field `coupling` of `InnerComparisons`
(`exists_couplingComparison` in `CouplingEstimate.lean`). `FiniteRankTailStream.lean` proves
`TailStreamBounds` for the mode stream `ψ₂` (`SplitHistory.exists_tailStreamBounds_modeStream`),
with the axis lemma of this module, for the field `finiteRank`. No other module uses
`exists_tailStreamBounds_of_isSource`.

## What stays open

`P.Spec` and the bundle `Certificates P D B` are hypotheses of `exists_tailStreamBounds`. The
constants `C` and `K` and the threshold `ν₁` exist and are not computed. This module bounds the
stream only; the tails are estimated in `CouplingTail.lean`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.59)-(6.62), Section 6.4.9.
-/

@[expose] public noncomputable section

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow GreenFunction
open scoped Topology

set_option linter.missingDocs true

namespace Euler.BoundaryBlowup

/-- **The bounds of a half-plane stream in the tails of the couplings**: `ψ₁` agrees with a `C²`
potential `Ψ`, odd in `x₀`, on the closed upper half-plane; the strain of `ψ₁` is `-m`,
`|m| ≤ A`; on the open upper half-plane `|∂₀Ψ| ≤ A x₁`, `|∂₁Ψ| ≤ A |x₀|` and `|∇²Ψ| ≤ A`; the
weighted two-point bound (6.62a) of `∂ₗ∂ₖΨ - m (1 - δₖₗ)` holds away from the origin; and
`∂₀²Ψ` vanishes on the vertical axis. These are the hypotheses on the stream under which the
tails of the couplings are small (`exists_isComponentBounded_couplingTail_of_bounds`). They hold
for the half-plane streams of `ω₁` (`exists_tailStreamBounds`) and for the mode stream
(`SplitHistory.exists_tailStreamBounds_modeStream`). -/
structure TailStreamBounds (ψ₁ Ψ : ℝ^2 → ℝ) (m A : ℝ) : Prop where
  /-- The constant is nonnegative. -/
  nonneg : 0 ≤ A
  /-- `ψ₁ = Ψ` on the closed upper half-plane. -/
  eqOn : EqOn ψ₁ Ψ {y | 0 ≤ y 1}
  /-- `Ψ` is `C²` on the closed upper half-plane. -/
  contDiffOn : ContDiffOn ℝ 2 Ψ {y | 0 ≤ y 1}
  /-- `Ψ` is odd in `x₀`. -/
  odd : IsTangentiallyOdd Ψ
  /-- The strain of `ψ₁` at the origin. -/
  streamStrain_eq : streamStrain ψ₁ = -m
  /-- The bound of the coefficient. -/
  abs_coeff_le : |m| ≤ A
  /-- The horizontal derivative relative to the wall. -/
  abs_partialDeriv_zero_le : ∀ x ∈ upperHalfPlane, |(∂[0] Ψ) x| ≤ A * x 1
  /-- The vertical derivative relative to the axis. -/
  abs_partialDeriv_one_le : ∀ x ∈ upperHalfPlane, |(∂[1] Ψ) x| ≤ A * |x 0|
  /-- The Hessian. -/
  abs_hessian_le : ∀ x ∈ upperHalfPlane, ∀ k l : Fin 2, |(∂[l] (∂[k] Ψ)) x| ≤ A
  /-- The weighted two-point bound of the corrected Hessian away from the origin. -/
  holder : ∀ (k l : Fin 2) (x z : ℝ^2), 0 < x 1 → 0 < z 1 → 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
    |holderWeight 0 x * ((∂[l] (∂[k] Ψ)) x - m * (if k = l then 0 else 1)) -
        holderWeight 0 z * ((∂[l] (∂[k] Ψ)) z - m * (if k = l then 0 else 1))| ≤
      A * ‖x - z‖ ^ (1 / 2 : ℝ)
  /-- `∂₀²Ψ` vanishes on the vertical axis. -/
  axis : ∀ p : ℝ^2, p 0 = 0 → 0 < p 1 → (∂[0] (∂[0] Ψ)) p = 0

end Euler.BoundaryBlowup

namespace Boussinesq.BoundaryBlowup

/-- **`∂₀²Ψ` vanishes on the vertical axis** for a half-plane stream `Ψ` of an odd vorticity: by
`-ΔΨ = ω`, `ω = 0` and `∂₁²Ψ = 0` there (`∂₁Ψ` vanishes along the axis). This is the field `axis`
of `TailStreamBounds`, from which the Hessian term `∂₀²Ψ ∂₁Δθ` in the `η` component of the tails
gets its factor `x₀^{1/2}` at the axis. -/
theorem IsHalfPlaneStream.partialDeriv_zero_zero_eq_zero_of_axis {ω Ψ : ℝ^2 → ℝ}
    (hΨ : IsHalfPlaneStream ω Ψ) (hω : IsTangentiallyOdd ω) {p : ℝ^2} (hp0 : p 0 = 0)
    (hp1 : 0 < p 1) : (∂[0] (∂[0] Ψ)) p = 0 := by
  have hn : ∀ q : ℝ^2, 0 < q 1 → {y : ℝ^2 | 0 ≤ y 1} ∈ 𝓝 q := fun q hq ↦
    Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds (show q ∈ upperHalfPlane from hq))
      fun y (hy : 0 < y 1) ↦ hy.le
  have hc : ∀ q : ℝ^2, 0 < q 1 → ContDiffAt ℝ 2 Ψ q := fun q hq ↦
    hΨ.contDiffOn.contDiffAt (hn q hq)
  -- `∂₁Ψ` vanishes on the vertical ray above `p`, so `∂₁²Ψ(p) = 0`
  have hray : ∀ τ : ℝ, 0 ≤ τ →
      p + τ • EuclideanSpace.single 1 (1 : ℝ) ∈ (univ : Set (ℝ^2)) ∧
        (∂[1] Ψ) (p + τ • EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
    intro τ hτ
    refine ⟨mem_univ _, ?_⟩
    have hq0 : (p + τ • EuclideanSpace.single 1 (1 : ℝ) : ℝ^2) 0 = 0 := by simp [hp0]
    have hq1 : 0 < (p + τ • EuclideanSpace.single 1 (1 : ℝ) : ℝ^2) 1 := by simp; linarith
    exact hΨ.odd.partialDeriv_one_eq_zero hq0 hq1.le
      ((hc _ hq1).differentiableAt (by norm_num))
  have hd1 : DifferentiableAt ℝ (∂[1] Ψ) p :=
    ((hc p hp1).partialDeriv 1 (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have h11 : (∂[1] (∂[1] Ψ)) p = 0 := by
    have h := PDE.fderivWithin_apply_eq_zero_of_ray hray hd1.differentiableWithinAt
    rw [fderivWithin_univ] at h
    exact h
  have hω0 : ω p = 0 := hω.apply_eq_zero hp0 hp1.le
  have hlap := hΨ.poisson p hp1
  simp only [PDE.laplacian, Fin.sum_univ_two] at hlap
  linarith

end Boussinesq.BoundaryBlowup

namespace Euler.BoundaryBlowup

/-- **The tail bounds for the half-plane streams of an `X₁` source**: there is `C` such that for
every `X₁` source `Ω` with `‖Ω‖_{X₁} ≤ M` and every half-plane stream `ψ₁` of `Ω`, the potential
`Ψ = quadrantPotential Ω` and `m = mixedCoefficient Ω` give `TailStreamBounds ψ₁ Ψ m (C M)`
((6.59), (6.62a), Lemma 6.11). The constant depends on the source only through its norm, so the
bounds are uniform in time in `exists_tailStreamBounds`. Proof: `ψ₁` is equal to the potential on
the closed upper half-plane by the uniqueness of half-plane streams; the bounds of `∇Ψ` and
`∇²Ψ` are `exists_decay_of_source` with `⟨x⟩^{-1/32} ≤ 1`, the two-point bound is
`exists_abs_hessian_sub_mixed_sub_le_of_one_le`, and `|m| ≤ 66 M` is `abs_coefficients_le`. -/
theorem exists_tailStreamBounds_of_isSource : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄ ⦃ψ₁ : ℝ^2 → ℝ⦄, IsSource Ω M → IsHalfPlaneStream Ω ψ₁ →
      TailStreamBounds ψ₁ (quadrantPotential Ω) (mixedCoefficient Ω) (C * M) := by
  -- the decay (6.59) and the two-point bound (6.62a) of the potential of an `X₁` source
  obtain ⟨Cd, hCd, hdec⟩ := exists_decay_of_source
  obtain ⟨Ch, hCh, hhol⟩ := exists_abs_hessian_sub_mixed_sub_le_of_one_le
  refine ⟨Cd + Ch + 66, by positivity, fun Ω M ψ₁ h hψ ↦ ?_⟩
  have hM := h.nonneg
  have hΨ := h.isHalfPlaneStream
  have hCM : Cd * M ≤ (Cd + Ch + 66) * M := by nlinarith
  have hCM' : Ch * M ≤ (Cd + Ch + 66) * M := by nlinarith
  have hCM'' : 66 * M ≤ (Cd + Ch + 66) * M := by nlinarith
  -- the stream is equal to the potential on the closed upper half-plane, by uniqueness
  have heq := hψ.eqOn hΨ
  have hρ : ∀ x : ℝ^2, (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ 1 := fun x ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
  have hρ0 : ∀ x : ℝ^2, 0 ≤ (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := fun x ↦
    Real.rpow_nonneg (by positivity) _
  refine
    { nonneg := by positivity
      eqOn := heq
      contDiffOn := hΨ.contDiffOn
      odd := hΨ.odd
      streamStrain_eq := ?_
      abs_coeff_le := ?_
      abs_partialDeriv_zero_le := fun x hx ↦ ?_
      abs_partialDeriv_one_le := fun x hx ↦ ?_
      abs_hessian_le := fun x hx k l ↦ ?_
      holder := fun k l x z hx hz hx1 hz1 ↦ (hhol h k l x z hx hz hx1 hz1).trans
        (mul_le_mul_of_nonneg_right hCM' (by positivity))
      axis := fun p hp0 hp1 ↦ hΨ.partialDeriv_zero_zero_eq_zero_of_axis h.odd hp0 hp1 }
  -- the strain of `ψ₁`: its mixed derivative at the origin is that of the potential, `m`
  · have hc : mixedDerivAtOrigin ψ₁ = mixedDerivAtOrigin (quadrantPotential Ω) :=
      mixedDerivAtOrigin_congr fun y (hy : 0 < y 1) ↦ heq (le_of_lt hy)
    rw [streamStrain, hc, h.mixedDerivAtOrigin_quadrantPotential.1]
  -- `|m| ≤ 66 M` from the sup norm of `Ω` with the growing weight
  · have hg : weightedNorm Ω (growWeight 0) ≤ ENNReal.ofReal M :=
      (weightedNorm_growWeight_le_sourceNorm Ω).trans h.norm_le
    exact (abs_coefficients_le hM h.continuousOn h.odd hg).1.trans hCM''
  -- the first derivatives and the Hessian: the decay bounds with `⟨x⟩^{-1/32} ≤ 1`
  · obtain ⟨-, -, h0, -⟩ := hdec h x hx
    calc |(∂[0] (quadrantPotential Ω)) x| ≤ Cd * M * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := h0
      _ ≤ Cd * M * x 1 * 1 := by
          have : 0 ≤ Cd * M * x 1 := by have := le_of_lt (show 0 < x 1 from hx); positivity
          exact mul_le_mul_of_nonneg_left (hρ x) this
      _ ≤ (Cd + Ch + 66) * M * x 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right hCM (le_of_lt (show 0 < x 1 from hx))
  · obtain ⟨-, h1, -, -⟩ := hdec h x hx
    calc |(∂[1] (quadrantPotential Ω)) x| ≤ Cd * M * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := h1
      _ ≤ Cd * M * |x 0| * 1 := mul_le_mul_of_nonneg_left (hρ x) (by positivity)
      _ ≤ (Cd + Ch + 66) * M * |x 0| := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right hCM (abs_nonneg _)
  · obtain ⟨h2, -, -, -⟩ := hdec h x hx
    calc |(∂[l] (∂[k] (quadrantPotential Ω))) x| ≤ Cd * M * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) :=
          h2 k l
      _ ≤ Cd * M * 1 := mul_le_mul_of_nonneg_left (hρ x) (by positivity)
      _ ≤ (Cd + Ch + 66) * M := by rw [mul_one]; exact hCM

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **The tail bounds at the comparison times**: from `P.Spec` and the certificate bundle there
are `K` and `ν₁` such that at every comparison time of a bootstrap history with `ν ≥ ν₁`,
`δ ≤ ν₁⁻¹`, the 3D strain `c^E = u_x(φ₁)(0)` of `ω₁` is at most `K` in absolute value and every
half-plane stream of `ω₁` has `TailStreamBounds` with the constant `K`: the even extension of
`ω₁` is an `X₁` source of norm `O(E_*)` with the rescaled stream `φ₁`
(`SplitHistory.IsSupportedHistory.remainder_omega_mem_weighted`). The estimate of the tails
`exists_isComponentBounded_couplingTail` takes from it the bounds of its two factors that are
not small. Proof: `exists_abs_rescaledStrain_le` bounds `c^E` by the weighted norm of the
extension, and `exists_tailStreamBounds_of_isSource` applies to the extension, of which every
half-plane stream of `ω₁` is a half-plane stream. -/
theorem exists_tailStreamBounds (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ} {ν₂ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 0 < ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t →
        |rescaledStrain (S.scale t) (S.remainderStream t)| ≤ K ∧
        ∀ ψ₁, IsHalfPlaneStream (S.remainder t).omega ψ₁ →
          ∃ Ψ m, TailStreamBounds ψ₁ Ψ m K := by
  obtain ⟨Ct, hCt, htail⟩ := exists_tailStreamBounds_of_isSource
  obtain ⟨νs, Cs, hνs, -, hCs, hstr⟩ := exists_abs_rescaledStrain_le
  -- the bounds of the even extension of `ω₁`: `M₀` in `X₁`, `Mw` with the weight `|x|²/(1 + |x|²)`
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  set K₁ := 1 + (EnergyComponent.grow 0).scale⁻¹ + (EnergyComponent.holder 0).scale⁻¹ with hK₁
  have hK₁0 : 0 ≤ K₁ := by
    have := inv_pos.2 (EnergyComponent.grow 0).scale_pos
    have := inv_pos.2 (EnergyComponent.holder 0).scale_pos
    rw [hK₁]; linarith
  set M₀ := E * K₁ + 5 / 3 * E with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  set Mw := 28 * (E * K₁) + 5 / 3 * E with hMw
  have hMw0 : 0 ≤ Mw := by positivity
  set L := max B.spaceTime.support 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  refine ⟨Ct * M₀ + Cs * Mw, max 1 (2 * (1 + L) / νs), by positivity,
    lt_max_of_lt_left one_pos, fun ν hν δ hδ S t ht ↦ ?_⟩
  have hν1 : 1 ≤ ν := (le_max_left _ _).trans hν
  have hν0 : 0 < ν := zero_lt_one.trans_le hν1
  have hS := ht.history.toIsSupportedHistory
  have hδv : 2 * (1 + L) * δ ≤ νs := by
    have h := hδ.trans (inv_anti₀ (by positivity) (le_max_right _ _))
    rw [inv_div, le_div_iff₀ (by positivity)] at h
    linarith
  -- the even extension of `ω₁` is in the weighted class, with the rescaled stream `φ₁`
  obtain ⟨-, -, hIS, hcS', hsn₀, hsw₀, hlin₀⟩ :=
    hS.remainder_omega_mem_weighted hP C hν0 ht.mem ht.energy_le
  have hsn : sourceNorm (PDE.Analysis.evenReflection (S.remainder t).omega) ≤
      ENNReal.ofReal M₀ := hsn₀
  have hsw : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) *
      PDE.Analysis.evenReflection (S.remainder t).omega x) ≤ ENNReal.ofReal Mw := hsw₀
  have hlin : ∀ y : ℝ^2, 0 < y 1 →
      |PDE.Analysis.evenReflection (S.remainder t).omega y| ≤ 5 / 3 * E * ‖y‖ := hlin₀
  have hlinM : ∀ y : ℝ^2, 0 < y 1 →
      |PDE.Analysis.evenReflection (S.remainder t).omega y| ≤ Mw * ‖y‖ := fun y hy ↦
    (hlin y hy).trans (mul_le_mul_of_nonneg_right (by rw [hMw]; nlinarith) (norm_nonneg _))
  refine ⟨?_, fun ψ₁ hψ ↦ ?_⟩
  -- the 3D strain is bounded by the weighted norm of the extension
  · refine ((hstr hIS (hcS'.trans_le hδv) hsw hlinM).1).trans ?_
    have : 0 ≤ Ct * M₀ := by positivity
    linarith
  -- the extension is an `X₁` source, and `ψ₁` is one of its half-plane streams
  · have hsrc : IsSource (PDE.Analysis.evenReflection (S.remainder t).omega) M₀ :=
      hIS.isSource hM₀0 hsn
    have hψ' : IsHalfPlaneStream (PDE.Analysis.evenReflection (S.remainder t).omega)
        ψ₁ := hψ.congr_vorticity fun y (hy : 0 < y 1) ↦
      PDE.Analysis.evenReflection_of_nonneg hy.le
    have h := htail hsrc hψ'
    refine ⟨quadrantPotential (PDE.Analysis.evenReflection (S.remainder t).omega),
      mixedCoefficient (PDE.Analysis.evenReflection (S.remainder t).omega), ?_⟩
    exact { h with
      nonneg := by positivity
      abs_coeff_le := h.abs_coeff_le.trans (by nlinarith [mul_nonneg hCs hMw0])
      abs_partialDeriv_zero_le := fun x hx ↦ (h.abs_partialDeriv_zero_le x hx).trans
        (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hCs hMw0])
          (le_of_lt (show 0 < x 1 from hx)))
      abs_partialDeriv_one_le := fun x hx ↦ (h.abs_partialDeriv_one_le x hx).trans
        (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hCs hMw0]) (abs_nonneg _))
      abs_hessian_le := fun x hx k l ↦ (h.abs_hessian_le x hx k l).trans
        (by nlinarith [mul_nonneg hCs hMw0])
      holder := fun k l x z hx hz hx1 hz1 ↦ (h.holder k l x z hx hz hx1 hz1).trans
        (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hCs hMw0]) (by positivity)) }

end Euler.BoundaryBlowup
