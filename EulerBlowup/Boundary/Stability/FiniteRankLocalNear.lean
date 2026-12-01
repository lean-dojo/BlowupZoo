/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.VelocityTermIncrement
public import EulerBlowup.Boundary.Stability.ResidualNear
public import EulerBlowup.Boundary.Stability.FiniteRankComparison
public import EulerBlowup.Boundary.Stability.ProfileVelocityExpansion
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The corrected local part of the finite-rank comparison near the origin

## Motivation

The Euler linearized operator `𝓛` and the Boussinesq operator `𝓛_2D` differ on the finite-rank
part `Ŵ₂`, and the jet-corrected difference is a forcing of `W₁`. Its local part acts on `Ŵ₂`
itself, through the difference of the two profile velocities. The norms `Xᵢ` of the energy have
weights that are singular at the origin. Why is the corrected local part small in these norms
near the origin? (step 4 of the Euler outline, the comparison of Part I, Section 6.4.9; questions
`bb-steps` and `bb-euler`)

## The idea

Chen and Hou, Part I, Section 6.4.9, note that the corrected operator difference on `Ŵ₂` vanishes
to third order at the origin, and bound it as the lower order part of the residual, with `Ŵ₂` in
the place of the truncated profile. This module does it for the local part near the origin.

The local part `localDifference P c Ψ W` of `(𝓛 - 𝓛_2D) W` collects the terms that act on the
state `W = (W_ω, W_η, W_ξ)`: the transport by the difference `δū = u(Ψ) - ū` of the 3D velocity
of the stream `Ψ` of the truncated profile at the scale `c` and the Boussinesq profile velocity,
the stretching by the gradient of `δū`, the difference `d = u_x(Ψ)(0) - c_ω(ω̄)` of the profile
rates, and the wall term `(r⁻⁴ - 1) W_η` of the vorticity, `r = 1 - c x₁`. The corrected local
part `correctedLocalDifference P c Ψ W` subtracts `Σₖ d D²ₖW(0) F̄_{χ,k}`, the share of the local
part in the jet correction (`F̄_{χ,k}` are the ranges of the nonlinear modes, with the components
`f_{χ,k}`).

Centre the velocity difference at its strain, `δũ = δū - d (x₀, -x₁)`
(`correctedVelocityDifference`). On the open upper half-plane the components `Lⱼ` of the
corrected local part are

* `L_ω = -δũ·∇W_ω + d N_ω + (r⁻⁴ - 1) W_η`,
* `L_η = -δũ·∇W_η - ∂ₓδũ₀ W_η - ∂ₓδũ₁ W_ξ + d N_η`,
* `L_ξ = -δũ·∇W_ξ - ∂ᵧδũ₁ W_ξ - ∂ᵧδũ₀ W_η + d N_ξ`,

where `Nⱼ` is the strain-range remainder of `W`: the strain part `d (x₀, -x₁)` of the velocity
difference and the rate `d` acting on `Wⱼ`, minus the jet correction. With the jet remainder
`hⱼ = Wⱼ - D²ⱼW(0) qⱼ`, `q = (x₀ x₁, x₀ x₁, x₀²/2)`, and `λ = (1, 1, 3)`,
`Nⱼ = λⱼ hⱼ - x₀ ∂₀hⱼ + x₁ ∂₁hⱼ - D²ⱼW(0) (f_{χ,j} - qⱼ)`.

The orders. The weights of `Xᵢ` are of the size `|x|^{-5/2}` near the origin, with a further
factor `|x₀|^{-1/2}` at the vertical axis `x₀ = 0` in the sup norms. A function has near bounds of
order `p` with the constant `A` (`IsNearBound p A f`) if `|f(x)| ≤ A |x|^{p + 1/2}` and
`|f(x) - f(z)| ≤ A |x|^p |x - z|^{1/2}` at close pairs, on the closed quadrant without the wall;
a product of orders `p` and `q` has order `p + q + 1/2`. The second-order expansion of the
profile velocity (`IsProfileVelocityExpansion`) gives `δũ₀` and `δũ₁` the orders `5/2` and `3/2`,
and their gradients the orders `3/2` and `1/2`. The state is asked to vanish to second order at
the origin (`PerturbationState.HasNearBounds`): its components have order `3/2`, their gradients
order `1/2`, and `Nⱼ` order `5/2`. The finite-rank part has these bounds at the times of the
bootstrap premise, with one constant: its jet remainders `hⱼ` and the differences `f_{χ,j} - qⱼ`
vanish to third order. The wall factor is split as `r⁻⁴ - 1 = (r⁻⁴ - 1 - 4 c x₁) + 4 c x₁`, with
the orders `3/2` and `1/2`. So every product in `Lⱼ` has order at least `5/2`.

The norms. A function of order `5/2` that vanishes for `|x| ≥ 1` and on the vertical axis is
bounded in every `Xᵢ` by a multiple of its constant (`IsNearBound.isComponentBounded`). The near
part `ζ Lᵢ`, `ζ = radialCutoff (1/2)`, is such a function: on the axis `δũ₀ = 0` for a stream odd
in `x₀`, and `Wⱼ`, `∂₁Wⱼ` and `Nⱼ` vanish there. The bound is `M K A`, where `K` is the constant
of the near bounds of `W` and `A` bounds the constant of the expansion, `|d|` and the scale `c`.
At a time of the bootstrap premise `A` is a multiple of `δ + ν^{-γ}`, for `γ ≤ 1/32`: the
expansion has the constant `K (δ + ν^{-1/4})`, the rates differ by at most `K (δ + ν^{-γ})`, and
`c < δ` by Assumption 1'.

## Main results

* `PerturbationState.HasNearBounds K W` (a definition): the near bounds of a state `W` that
  vanishes to second order at the origin. The components are differentiable and of order `3/2`,
  their gradients of order `1/2`, the strain-range remainders `Nⱼ` of order `5/2`, all with the
  constant `K`, and `Wⱼ`, `∂₁Wⱼ` and `Nⱼ` vanish on the vertical axis.
* `SplitHistory.exists_hasNearBounds_finiteRankPart`: there are `K ≥ 0` and `ν₁ ≥ 1` such that
  for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and every time of the bootstrap premise the jets `D²ⱼŴ₂(0)` are at
  most `K` and `Ŵ₂` has the near bounds with the constant `K` (all profiles with `P.Spec`, all
  data and budgets with the bundle, all bootstrap histories; the constants exist and are chosen
  before `ν`, `δ`, the history and the time).
* `correctedLocalDifference_component`: the component `j` of the corrected local part is the
  component of the local part minus `d D²ⱼW(0) f_{χ,j}` (all states, streams and points).
* `correctedLocalDifference_omega_near`, `correctedLocalDifference_eta_near`,
  `correctedLocalDifference_xi_near`: the three components centred at the strain, as above (all
  profiles with `P.Spec`, all states differentiable at the point; for `η` and `ξ` all `C²`
  streams and the points with `r ≠ 0`).
* `exists_isComponentBounded_correctedLocalNear`: the near part from near bounds. There is
  `M ≥ 0` such that for `0 < c ≤ 1/3`, a `C²` stream `Ψ` odd in `x₀` whose expansion has a
  constant `A ≥ |d|, c`, a state `W` with near bounds of constant `K`, and `ν ≥ 2`, the near part
  `ζ Lᵢ` is `M K A`-bounded in `Xᵢ` (all profiles with `P.Spec`, all such scales, streams and
  states; `M` does not depend on them).
* `SplitHistory.exists_isComponentBounded_finiteRankLocalNear`: for `γ ≤ 1/32` there are `K ≥ 0`
  and `ν₁ ≥ 1` such that for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and every time of the bootstrap premise the
  near part `ζ Lᵢ` of the corrected local part on `Ŵ₂`, with the stream of the truncated profile,
  is `K (δ + ν^{-γ})`-bounded in every `Xᵢ` (all profiles with `P.Spec`, all data and budgets
  with the bundle, all bootstrap histories; the constants exist and are chosen before `ν`, `δ`,
  the history and the time).
* `SplitHistory.IsBootstrapTime.isComparisonTime`: a time of the bootstrap premise is a
  comparison time (all histories and times).

## Relations

The local part is `localDifference` (`OperatorDifference.lean`) and its correction
`correctedLocalDifference` (`FiniteRankComparison.lean`). The times `SplitHistory.IsBootstrapTime`
and `SplitHistory.IsComparisonTime` and the norms `IsComponentBounded` are in
`InnerComparisons.lean`. The near bounds `IsNearBound` with their algebra,
`IsNearBound.isComponentBounded`, `correctedVelocityDifference` and `IsProfileVelocityExpansion`
are in `NearBounds.lean`, the products `IsNearBound.mul_of_order_le` in `ResidualNearTools.lean`,
the wall factor `isNearBound_wallFactor` and the ranges `exists_isNearBound_nonlinearRange_sub`
in `ResidualNearRanges.lean`. The strain-range remainder is
`PerturbationState.strainRangeRemainder` (`VelocityTermIncrement.lean`) and the jet remainder
`PerturbationState.jetRemainder` (`FiniteRankNearOrigin.lean`). The near bounds of `Ŵ₂` follow
from the bounds of `SplitHistory.exists_finiteRankPart_jet_le` (`FiniteRankNearOrigin.lean`) by
`IsNearBound.of_fderiv`. At the times of the bootstrap premise the inputs are
`exists_isProfileVelocityExpansion` (`ProfileVelocityExpansion.lean`) and the rate part of
`exists_profileVelocityComparison` (`InnerComparisons.lean`).

`exists_isComponentBounded_correctedLocalNear` is the general form, and
`SplitHistory.exists_isComponentBounded_finiteRankLocalNear` its corollary for `W = Ŵ₂`. It has
the shape of `exists_isComponentBounded_residualNear_of_expansion` (`ResidualNear.lean`), where
the truncated profile is in the place of `W`, and of
`exists_isComponentBounded_correctedNonlocalNear` (`FiniteRankNonlocalNear.lean`) for the nonlocal
part.

`FiniteRankLocalFar.lean` adds the far part `(1 - ζ) Lᵢ` and obtains the field `localPart` of
`FiniteRankDifferenceBounds` (`SplitHistory.exists_isComponentBounded_correctedLocalDifference`).
It also uses `SplitHistory.exists_hasNearBounds_finiteRankPart` (for the jets and the axis
values), `correctedLocalDifference_component` and `SplitHistory.IsBootstrapTime.isComparisonTime`.
`FiniteRankEstimate.lean` then proves the field `finiteRank` of `InnerComparisons`
(`exists_finiteRankComparison`), which `exists_innerComparisons` (`InnerInputs.lean`) uses. No
other module uses `exists_isComponentBounded_correctedLocalNear`, the three identities centred at
the strain or `partialDeriv_correctedVelocityDifference`.

## What stays open

`P.Spec` and the bundle `Certificates P D B` are hypotheses. The bundle enters through the
regularity of `Ŵ₂` (`Certificates.contDiff_duhamelSum_component`) and its bounds near the origin
(`SplitHistory.exists_finiteRankPart_jet_le`). The constants `M`, `K` and `ν₁` exist and are not
computed. The exponent is restricted to `γ ≤ 1/32`. Only the near part `ζ Lᵢ` is bounded here:
the far part is in `FiniteRankLocalFar.lean`, and the corrected nonlocal part of the operator
difference in `FiniteRankEstimate.lean`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.4.9.
-/

@[expose] public noncomputable section

open PDE (fderiv_apply_eq_sum_partialDeriv_mul norm_partialDeriv_le_norm_fderiv partialDeriv_add
  partialDeriv_const_smul partialDeriv_neg partialDeriv_sub)

open PDE (partialDeriv_coord partialDeriv_partialDeriv_comm_at)

open EuclideanSpace (abs_apply_le_norm)
open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ} {ν₂ : ℝ}

/-- A time of the bootstrap premise is a comparison time: the energy at `t` is at most its
running maximum, which is below the threshold. The comparisons that involve only `W₁` and the
profile are stated at comparison times; this lemma applies them at the times of the bootstrap
premise. -/
theorem SplitHistory.IsBootstrapTime.isComparisonTime {S : SplitHistory} {ν δ t : ℝ}
    (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) : S.IsComparisonTime P D χ ν ν₂ δ t :=
  ⟨ht.history, ht.mem, (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t
    ⟨ht.mem.1, le_rfl⟩).trans ht.energy_lt.le⟩

/-! ### The near bounds of the finite-rank part -/

/-- `‖x‖ ^ (p + 1/2)` and `‖x‖ ^ (p - 1/2)` for the half-integer orders used here. -/
private theorem rpow_half_eq (x : ℝ^2) :
    ‖x‖ ^ ((3 / 2 : ℝ) + 1 / 2) = ‖x‖ ^ 2 ∧ ‖x‖ ^ ((3 / 2 : ℝ) - 1 / 2) = ‖x‖ ∧
      ‖x‖ ^ ((1 / 2 : ℝ) + 1 / 2) = ‖x‖ ∧ ‖x‖ ^ ((1 / 2 : ℝ) - 1 / 2) = 1 ∧
      ‖x‖ ^ ((5 / 2 : ℝ) + 1 / 2) = ‖x‖ ^ 3 ∧ ‖x‖ ^ ((5 / 2 : ℝ) - 1 / 2) = ‖x‖ ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (3 / 2 : ℝ) + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  · rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.rpow_one]
  · rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  · rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, Real.rpow_zero]
  · rw [show (5 / 2 : ℝ) + 1 / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  · rw [show (5 / 2 : ℝ) - 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **The near bounds of a state vanishing to second order at the origin**: the components are
differentiable, of order `3/2` with gradients of order `1/2`, the strain-range remainders `Nⱼ`
are of order `5/2`, and on the vertical axis the components, their vertical derivatives and the
`Nⱼ` vanish. The orders are those of `IsNearBound`, with the constant `K`. These are the
hypotheses on the state of `exists_isComponentBounded_correctedLocalNear`; the finite-rank part
satisfies them (`SplitHistory.exists_hasNearBounds_finiteRankPart`). -/
structure _root_.Boussinesq.BoundaryBlowup.PerturbationState.HasNearBounds (K : ℝ)
    (W : PerturbationState) : Prop where
  /-- The components are differentiable. -/
  differentiable : ∀ j, Differentiable ℝ (W.component j)
  /-- The components are of order `3/2`. -/
  component : ∀ j, IsNearBound (3 / 2) K (W.component j)
  /-- The gradients are of order `1/2`. -/
  partialDeriv : ∀ j (k : Fin 2), IsNearBound (1 / 2) K (∂[k] (W.component j))
  /-- The strain-range remainders are of order `5/2`. -/
  strainRangeRemainder : ∀ j, IsNearBound (5 / 2) K (W.strainRangeRemainder j)
  /-- The values on the vertical axis. -/
  axis : ∀ j, ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → W.component j x = 0 ∧
    (∂[1] (W.component j)) x = 0 ∧ W.strainRangeRemainder j x = 0

/-- **The near bounds of the finite-rank part**: under the bootstrap premise, uniformly, every
component of `Ŵ₂` has near bounds of order `3/2` (it vanishes to second order), its gradient of
order `1/2`, and its strain-range remainder `Nⱼ` of order `5/2` (`Nⱼ` vanishes to third order:
the jet remainder `hⱼ` does, and so does `f_{χ,j} - qⱼ`, `exists_isNearBound_nonlinearRange_sub`);
the jets are bounded; on the axis the components, their vertical derivatives and the `Nⱼ`
vanish. -/
private theorem exists_isNearBound_finiteRankPart (hP : P.Spec) (C : Certificates P D B) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ j,
        |(S.finiteRankPart P D χ ν t).originJet j| ≤ K ∧
        Differentiable ℝ ((S.finiteRankPart P D χ ν t).component j) ∧
        IsNearBound (3 / 2) K ((S.finiteRankPart P D χ ν t).component j) ∧
        (∀ k : Fin 2, IsNearBound (1 / 2) K (∂[k] ((S.finiteRankPart P D χ ν t).component j))) ∧
        IsNearBound (5 / 2) K ((S.finiteRankPart P D χ ν t).strainRangeRemainder j) ∧
        ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → (S.finiteRankPart P D χ ν t).component j x = 0 ∧
          (∂[1] ((S.finiteRankPart P D χ ν t).component j)) x = 0 ∧
          (S.finiteRankPart P D χ ν t).strainRangeRemainder j x = 0 := by
  -- the bounds of `Ŵ₂` and of its jet remainders on the closed quadrant inside the radius `2`
  obtain ⟨KG, νG, hKG, hνG, hG⟩ :=
    SplitHistory.exists_finiteRankPart_jet_le (χ := χ) (ν₂ := ν₂) hP C 2
  obtain ⟨Cr, hCr, bF0, bF1, bF2⟩ := exists_isNearBound_nonlinearRange_sub
  obtain ⟨Cn, -, hn⟩ := exists_hasPointBounds_nonlinearRange
  -- a differentiable function that vanishes on the vertical axis has `∂₁g = 0` there
  have hd1 : ∀ g : ℝ^2 → ℝ, Differentiable ℝ g → (∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → g y = 0) →
      ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → (∂[1] g) x = 0 := fun g hg h0 x hx0 hx1 ↦
    PDE.Common.partialDeriv_eq_zero_of_eqOn_hyperplane (i := 0) (j := 1) (by decide)
      isOpen_upperHalfPlane (fun y hy hy0 ↦ h0 y hy0 (le_of_lt (show 0 < y 1 from hy)))
      (show 0 < x 1 from hx1) hx0 (hg x)
  -- the ranges minus their monomials, `f_{χ,j} - qⱼ`, have order `5/2`
  have hH : ∀ j : Fin 3, IsNearBound (5 / 2) Cr
      (fun x ↦ (nonlinearRange j).component j x - jetMonomial j x) := by
    intro j
    fin_cases j
    · exact bF0.congr fun x _ _ ↦ by simp [jetMonomial]
    · exact bF1.congr fun x _ _ ↦ by simp [jetMonomial]
    · exact bF2.congr fun x _ _ ↦ by simp [jetMonomial]; ring
  set K := 50 * KG + KG * Cr with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, νG, hK0, hνG, fun ν hν δ hδ S t ht j ↦ ?_⟩
  obtain ⟨ha, -, hcl, hax⟩ := hG ν hν δ hδ S t ht j
  have hS := ht.history.toIsSupportedHistory
  have hcoef := hS.split.continuousOn_coefficient_Icc ht.mem
  set G := S.finiteRankPart P D χ ν t with hGdef
  have hGc : ContDiff ℝ 3 (G.component j) :=
    C.contDiff_duhamelSum_component ht.mem.1 hcoef j
  have hRc : ContDiff ℝ 3 (G.jetRemainder j) :=
    hGc.sub (contDiff_const.mul (contDiff_jetMonomial j))
  have hB := fun (y : ℝ^2) (hy0 : 0 ≤ y 0) (hy1 : 0 < y 1) (hy : ‖y‖ ≤ 3 / 2) ↦
    hcl y hy0 hy1.le (by linarith)
  have hKGK : KG ≤ K := by
    have := mul_nonneg hKG hCr; rw [hKdef]; linarith
  have hpd : ∀ (f : ℝ^2 → ℝ) (k : Fin 2) (y : ℝ^2), |(∂[k] f) y| ≤ ‖fderiv ℝ f y‖ :=
    fun f k y ↦ by rw [← Real.norm_eq_abs]; exact norm_partialDeriv_le_norm_fderiv k f y
  -- the component, its gradient, the jet remainder and its gradient
  have nG : IsNearBound (3 / 2) (2 ^ |(3 / 2 : ℝ) - 1 / 2| * KG) (G.component j) :=
    IsNearBound.of_fderiv hKG (fun y _ _ _ ↦ hGc.differentiable (by norm_num) y)
      (fun y hy0 hy1 hy ↦ by rw [(rpow_half_eq y).1]; exact (hB y hy0 hy1 hy).1)
      (fun y hy0 hy1 hy ↦ by rw [(rpow_half_eq y).2.1]; exact (hB y hy0 hy1 hy).2.1)
  have dG : ∀ k : Fin 2, IsNearBound (1 / 2) (2 ^ |(1 / 2 : ℝ) - 1 / 2| * KG)
      (∂[k] (G.component j)) := fun k ↦
    IsNearBound.of_fderiv hKG
      (fun y _ _ _ ↦ (contDiff_partialDeriv (n := 2) hGc k).differentiable (by norm_num) y)
      (fun y hy0 hy1 hy ↦ by
        rw [(rpow_half_eq y).2.2.1]; exact (hpd _ k y).trans (hB y hy0 hy1 hy).2.1)
      (fun y hy0 hy1 hy ↦ by
        rw [(rpow_half_eq y).2.2.2.1, mul_one]; exact (hB y hy0 hy1 hy).2.2.1 k)
  have nR : IsNearBound (5 / 2) (2 ^ |(5 / 2 : ℝ) - 1 / 2| * KG) (G.jetRemainder j) :=
    IsNearBound.of_fderiv hKG (fun y _ _ _ ↦ hRc.differentiable (by norm_num) y)
      (fun y hy0 hy1 hy ↦ by rw [(rpow_half_eq y).2.2.2.2.1]; exact (hB y hy0 hy1 hy).2.2.2.1)
      (fun y hy0 hy1 hy ↦ by
        rw [(rpow_half_eq y).2.2.2.2.2]; exact (hB y hy0 hy1 hy).2.2.2.2.1)
  have dR : ∀ k : Fin 2, IsNearBound (3 / 2) (2 ^ |(3 / 2 : ℝ) - 1 / 2| * KG)
      (∂[k] (G.jetRemainder j)) := fun k ↦
    IsNearBound.of_fderiv hKG
      (fun y _ _ _ ↦ (contDiff_partialDeriv (n := 2) hRc k).differentiable (by norm_num) y)
      (fun y hy0 hy1 hy ↦ by
        rw [(rpow_half_eq y).1]; exact (hpd _ k y).trans (hB y hy0 hy1 hy).2.2.2.2.1)
      (fun y hy0 hy1 hy ↦ by
        rw [(rpow_half_eq y).2.1]; exact (hB y hy0 hy1 hy).2.2.2.2.2 k)
  have e1 : (2 : ℝ) ^ |(3 / 2 : ℝ) - 1 / 2| = 2 := by
    rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, abs_one, Real.rpow_one]
  have e0 : (2 : ℝ) ^ |(1 / 2 : ℝ) - 1 / 2| = 1 := by
    rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, abs_zero, Real.rpow_zero]
  have e2 : (2 : ℝ) ^ |(5 / 2 : ℝ) - 1 / 2| = 4 := by
    rw [show (5 / 2 : ℝ) - 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, abs_of_nonneg (by norm_num),
      Real.rpow_natCast]; norm_num
  rw [e1] at nG dR
  rw [e0] at dG
  rw [e2] at nR
  -- the strain-range remainder
  set lam : ℝ := (![1, 1, 3] : Fin 3 → ℝ) j with hlam
  have hlam3 : |lam| ≤ 3 := by
    rw [hlam]; fin_cases j <;> norm_num
  have T2 := (isNearBound_coord 0).mul_of_order_le (r := 5 / 2) (dR 0) (by norm_num)
    (by norm_num) (by norm_num)
  have T3 := (isNearBound_coord 1).mul_of_order_le (r := 5 / 2) (dR 1) (by norm_num)
    (by norm_num) (by norm_num)
  have hN := (((nR.const_mul lam).sub T2).add T3).sub ((hH j).const_mul (G.originJet j))
  have hKC := mul_nonneg hKG hCr
  -- the jet remainder vanishes on the vertical axis
  have hR0 : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → G.jetRemainder j y = 0 := fun y hy0 hy1 ↦ by
    rw [PerturbationState.jetRemainder, hax y hy0 hy1, jetMonomial_eq_zero_of_axis j hy0,
      mul_zero, sub_zero]
  refine ⟨ha.trans hKGK, hGc.differentiable (by norm_num), nG.mono (by linarith),
    fun k ↦ (dG k).mono (by linarith),
    (hN.congr fun y _ _ ↦ by simp only [PerturbationState.strainRangeRemainder]; ring).mono ?_,
    fun x hx0 hx1 ↦ ⟨hax x hx0 hx1.le, hd1 _ (hGc.differentiable (by norm_num)) hax x hx0 hx1,
      ?_⟩⟩
  swap
  -- `Nⱼ` vanishes on the vertical axis: `hⱼ`, `∂₁hⱼ`, `f_{χ,j}` and `qⱼ` do, and `x₀ = 0`
  · rw [PerturbationState.strainRangeRemainder, hR0 x hx0 hx1.le,
      hd1 _ (hRc.differentiable (by norm_num)) hR0 x hx0 hx1, hx0, (hn j).2.2 x hx0,
      jetMonomial_eq_zero_of_axis j hx0]
    ring
  -- the constant of `Nⱼ`
  have h1 : |lam| * (4 * KG) ≤ 12 * KG := by nlinarith [abs_nonneg lam]
  have h2 : |G.originJet j| * Cr ≤ KG * Cr := mul_le_mul_of_nonneg_right ha hCr
  rw [hKdef]
  linarith

/-- **The near bounds of the finite-rank part**: under the bootstrap premise, uniformly, the
jets of `Ŵ₂` are bounded and `Ŵ₂` has near bounds (`PerturbationState.HasNearBounds`). From
`P.Spec` and the certificate bundle there are `K ≥ 0` and `ν₁ ≥ 1` such that for `ν ≥ ν₁`,
`δ ≤ ν₁⁻¹` and every time of the bootstrap premise, `|D²ⱼŴ₂(0)| ≤ K` and `Ŵ₂` has the near bounds
with the constant `K`. The near part of the corrected local part uses the near bounds, the far
part the jets and the axis values. Proof: on the closed quadrant inside the radius `2` the
components of `Ŵ₂`, their jet remainders and the first derivatives of both are bounded with their
gradients by powers of `|x|` (`SplitHistory.exists_finiteRankPart_jet_le`), which gives the
orders by `IsNearBound.of_fderiv`; `Nⱼ` is a combination of the jet remainder, of coordinates
times its derivatives and of `f_{χ,j} - qⱼ`, each of order `5/2`. -/
theorem SplitHistory.exists_hasNearBounds_finiteRankPart (hP : P.Spec) (C : Certificates P D B) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t →
        (∀ j, |(S.finiteRankPart P D χ ν t).originJet j| ≤ K) ∧
        (S.finiteRankPart P D χ ν t).HasNearBounds K := by
  obtain ⟨K, ν₁, hK, hν₁, h⟩ := exists_isNearBound_finiteRankPart (χ := χ) (ν₂ := ν₂) hP C
  refine ⟨K, ν₁, hK, hν₁, fun ν hν δ hδ S t ht ↦ ⟨fun j ↦ (h ν hν δ hδ S t ht j).1, ?_⟩⟩
  have h' := h ν hν δ hδ S t ht
  exact ⟨fun j ↦ (h' j).2.1, fun j ↦ (h' j).2.2.1, fun j ↦ (h' j).2.2.2.1,
    fun j ↦ (h' j).2.2.2.2.1, fun j ↦ (h' j).2.2.2.2.2⟩

/-! ### The corrected local part centred at the strain -/

section Identities

variable {c : ℝ} {Ψ : ℝ^2 → ℝ} (W : PerturbationState) {y : ℝ^2}

/-- The partial derivatives of `δũ = u(Ψ) - ∇^⊥ψ̄ - d (x₀, -x₁)` on the open upper half-plane where
`r ≠ 0`: `∂ₖδũⱼ = ∂ₖuⱼ - ∂ₖ(∇^⊥ψ̄)ⱼ - d δₖⱼ (1, -1)ⱼ`. -/
theorem partialDeriv_correctedVelocityDifference (hP : P.Spec) (hΨ : ContDiff ℝ 2 Ψ)
    (hy : y ∈ upperHalfPlane) (hr : radius c y ≠ 0) (k : Fin 2) :
    (∂[k] (correctedVelocityDifference P c Ψ 0)) y =
        (∂[k] fun z ↦ rescaledVelocity c Ψ z 0) y -
          (∂[k] fun z ↦ planarStreamVelocity P.streamFunction z 0) y -
          (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * (if k = 0 then 1 else 0) ∧
      (∂[k] (correctedVelocityDifference P c Ψ 1)) y =
        (∂[k] fun z ↦ rescaledVelocity c Ψ z 1) y -
          (∂[k] fun z ↦ planarStreamVelocity P.streamFunction z 1) y +
          (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * (if k = 1 then 1 else 0) := by
  have hu := fun j ↦ differentiableAt_rescaledVelocity_apply hΨ hr j
  have hw := fun j ↦ (hP.contDiffAt_velocity_apply hy j).differentiableAt (by norm_num)
  have c0 := differentiableAt_apply_coord 0 y
  have c1 := differentiableAt_apply_coord 1 y
  have hd : ∀ i : Fin 2,
      (∂[k] fun z : ℝ^2 ↦ (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * z i) y =
      (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * (∂[k] fun z : ℝ^2 ↦ z i) y :=
    fun i ↦ partialDeriv_const_smul (i := k) (f := fun z : ℝ^2 ↦ z i) (x := y) _
  have a : ∀ j : Fin 2, DifferentiableAt ℝ
      (fun z ↦ rescaledVelocity c Ψ z j - planarStreamVelocity P.streamFunction z j) y :=
    fun j ↦ (hu j).sub (hw j)
  constructor
  · rw [correctedVelocityDifference_zero, partialDeriv_sub (a 0)
      (c0.const_mul (rescaledStrain c Ψ - strainAtOrigin P.vorticity)),
      partialDeriv_sub (hu 0) (hw 0), hd 0, partialDeriv_coord]
  · rw [correctedVelocityDifference_one, partialDeriv_add (a 1)
      (c1.const_mul (rescaledStrain c Ψ - strainAtOrigin P.vorticity)),
      partialDeriv_sub (hu 1) (hw 1), hd 1, partialDeriv_coord]

/-- **The jet correction of the corrected local part in a component**: the component `j` of the
corrected local part is the component `j` of the local part minus `d D²ⱼW(0) f_{χ,j}`, where
`f_{χ,j}` is the component `j` of the range `F̄_{χ,j}`. The identities near the origin and the
bounds of the far part (`FiniteRankLocalFar.lean`) start from this form. Proof: a combination
`Σₖ aₖ F̄_{χ,k}` of the ranges has the components `aⱼ f_{χ,j}`
(`sum_smul_nonlinearRange_component`). -/
theorem correctedLocalDifference_component (j : Fin 3) :
    (correctedLocalDifference P c Ψ W).component j y = (localDifference P c Ψ W).component j y -
      (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * W.originJet j *
        (nonlinearRange j).component j y := by
  rw [correctedLocalDifference, PerturbationState.sub_component, Pi.sub_apply,
    sum_smul_nonlinearRange_component]

/-- **The vorticity component of the corrected local part centred at the strain** on the open
upper half-plane: `L_ω = -δũ·∇W_ω + d N_ω + (r⁻⁴ - 1) W_η`, at every point where `W_ω` is
differentiable. In this form every term is a product of factors with near bounds, which
`exists_isComponentBounded_correctedLocalNear` adds up. Proof: write `δū = δũ + d (x₀, -x₁)` in
the transport term; the strain part and the rate `d` acting on `W_ω`, minus the jet correction,
are `d N_ω`, because the monomial `x₀ x₁` drops out of `N_ω`. -/
theorem correctedLocalDifference_omega_near (hP : P.Spec) (hy : y ∈ upperHalfPlane)
    (hW : DifferentiableAt ℝ W.omega y) :
    (correctedLocalDifference P c Ψ W).omega y =
      -(correctedVelocityDifference P c Ψ 0 y * (∂[0] W.omega) y +
          correctedVelocityDifference P c Ψ 1 y * (∂[1] W.omega) y) +
        (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * W.strainRangeRemainder 0 y +
        (1 / radius c y ^ 4 - 1) * W.eta y := by
  have e := correctedLocalDifference_component (P := P) (c := c) (Ψ := Ψ) (y := y) W 0
  simp only [PerturbationState.component_zero] at e
  rw [e]
  have h0 := W.partialDeriv_jetRemainder 0 0 hW
  have h1 := W.partialDeriv_jetRemainder 0 1 hW
  simp only [PerturbationState.strainRangeRemainder]
  rw [h0, h1]
  simp only [localDifference, PDE.advectiveDerivative, fderiv_apply_eq_sum_partialDeriv_mul,
    Fin.sum_univ_two, PiLp.sub_apply, P.velocity_eqOn hy, profileVorticityRate_sub_eq hP,
    correctedVelocityDifference_zero, correctedVelocityDifference_one,
    PerturbationState.jetRemainder, PerturbationState.component_zero, jetMonomial,
    jetMonomialDeriv, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **The `η` component of the corrected local part centred at the strain** on the open upper
half-plane where `r ≠ 0`: `L_η = -δũ·∇W_η - ∂ₓδũ₀ W_η - ∂ₓδũ₁ W_ξ + d N_η`, for a `C²` stream and
at every point where `W_η` is differentiable. It is the form that
`exists_isComponentBounded_correctedLocalNear` bounds term by term. Proof: as for the vorticity,
with `∂ₓδū₀ = ∂ₓδũ₀ + d` and `∂ₓδū₁ = ∂ₓδũ₁` in the stretching terms
(`partialDeriv_correctedVelocityDifference`). -/
theorem correctedLocalDifference_eta_near (hP : P.Spec) (hΨ : ContDiff ℝ 2 Ψ)
    (hy : y ∈ upperHalfPlane) (hr : radius c y ≠ 0) (hW : DifferentiableAt ℝ W.eta y) :
    (correctedLocalDifference P c Ψ W).eta y =
      -(correctedVelocityDifference P c Ψ 0 y * (∂[0] W.eta) y +
          correctedVelocityDifference P c Ψ 1 y * (∂[1] W.eta) y) -
        (∂[0] (correctedVelocityDifference P c Ψ 0)) y * W.eta y -
        (∂[0] (correctedVelocityDifference P c Ψ 1)) y * W.xi y +
        (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * W.strainRangeRemainder 1 y := by
  have e := correctedLocalDifference_component (P := P) (c := c) (Ψ := Ψ) (y := y) W 1
  simp only [PerturbationState.component_one] at e
  rw [e]
  have h0 := W.partialDeriv_jetRemainder 1 0 hW
  have h1 := W.partialDeriv_jetRemainder 1 1 hW
  obtain ⟨d00, -⟩ := partialDeriv_correctedVelocityDifference hP hΨ hy hr 0
  obtain ⟨-, d01⟩ := partialDeriv_correctedVelocityDifference hP hΨ hy hr 0
  simp only [PerturbationState.strainRangeRemainder]
  rw [h0, h1, d00, d01]
  simp only [localDifference, PDE.advectiveDerivative, fderiv_apply_eq_sum_partialDeriv_mul,
    Fin.sum_univ_two, PiLp.sub_apply, P.velocity_eqOn hy, profileVorticityRate_sub_eq hP,
    P.velocityDeriv_eqOn 0 0 hy, P.velocityDeriv_eqOn 0 1 hy,
    correctedVelocityDifference_zero, correctedVelocityDifference_one,
    PerturbationState.jetRemainder, PerturbationState.component_one, jetMonomial,
    jetMonomialDeriv, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true]
  simp
  ring

/-- **The `ξ` component of the corrected local part centred at the strain** on the open upper
half-plane where `r ≠ 0`: `L_ξ = -δũ·∇W_ξ - ∂ᵧδũ₁ W_ξ - ∂ᵧδũ₀ W_η + d N_ξ`; the planar velocity is
divergence free, `∂ᵧū₁ = -ū_x`. The statement is for a `C²` stream and at every point where `W_ξ`
is differentiable; it is the form that `exists_isComponentBounded_correctedLocalNear` bounds term
by term. Proof: as for the vorticity, with `∂ᵧδū₁ = ∂ᵧδũ₁ - d` and `∂ᵧδū₀ = ∂ᵧδũ₀` in the
stretching terms, so that the rate `d` enters `N_ξ` with the factor `3`. -/
theorem correctedLocalDifference_xi_near (hP : P.Spec) (hΨ : ContDiff ℝ 2 Ψ)
    (hy : y ∈ upperHalfPlane) (hr : radius c y ≠ 0) (hW : DifferentiableAt ℝ W.xi y) :
    (correctedLocalDifference P c Ψ W).xi y =
      -(correctedVelocityDifference P c Ψ 0 y * (∂[0] W.xi) y +
          correctedVelocityDifference P c Ψ 1 y * (∂[1] W.xi) y) -
        (∂[1] (correctedVelocityDifference P c Ψ 1)) y * W.xi y -
        (∂[1] (correctedVelocityDifference P c Ψ 0)) y * W.eta y +
        (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * W.strainRangeRemainder 2 y := by
  have e := correctedLocalDifference_component (P := P) (c := c) (Ψ := Ψ) (y := y) W 2
  simp only [PerturbationState.component_two] at e
  rw [e]
  have h0 := W.partialDeriv_jetRemainder 2 0 hW
  have h1 := W.partialDeriv_jetRemainder 2 1 hW
  obtain ⟨d10, -⟩ := partialDeriv_correctedVelocityDifference hP hΨ hy hr 1
  obtain ⟨-, d11⟩ := partialDeriv_correctedVelocityDifference hP hΨ hy hr 1
  have hdiv : (∂[1] fun z ↦ planarStreamVelocity P.streamFunction z 1) y =
      -P.velocityDeriv 0 0 y := by
    rw [P.velocityDeriv_eqOn 0 0 hy]
    simp only [planarStreamVelocity_apply_zero, planarStreamVelocity_apply_one]
    rw [show (∂[0] fun z ↦ -(∂[1] P.streamFunction) z) y =
      -(∂[0] (∂[1] P.streamFunction)) y from partialDeriv_neg, neg_neg]
    exact partialDeriv_partialDeriv_comm_at 1 0
      ((hP.contDiffAt_streamFunction hy).of_le (by norm_num))
  simp only [PerturbationState.strainRangeRemainder]
  rw [h0, h1, d10, d11]
  simp only [localDifference, PDE.advectiveDerivative, fderiv_apply_eq_sum_partialDeriv_mul,
    Fin.sum_univ_two, PiLp.sub_apply, P.velocity_eqOn hy, profileVorticityRate_sub_eq hP,
    P.velocityDeriv_eqOn 1 0 hy, correctedVelocityDifference_zero,
    correctedVelocityDifference_one, PerturbationState.jetRemainder,
    PerturbationState.component_two, jetMonomial, jetMonomialDeriv]
  rw [hdiv]
  simp
  ring

end Identities

/-! ### The near part of the corrected local part -/

section NearPart

/-- **The near part of the corrected local part, from near bounds**: for a scale `0 < c ≤ 1/3`,
a `C²` tangentially odd stream `Ψ` whose profile velocity expansion has a constant `A ≥ |d|, c`,
and a state `W` with near bounds of constant `K`, the near part `ζ Lᵢ`, `ζ = radialCutoff (1/2)`,
of every component of the corrected local part is `M K A`-bounded in `Xᵢ` for `ν ≥ 2`, with `M`
absolute. Every product has order at least `5/2`; the wall factor is
`r⁻⁴ - 1 = (r⁻⁴ - 1 - 4 c x₁) + 4 c x₁`. This is the general form of the near estimate:
`SplitHistory.exists_isComponentBounded_finiteRankLocalNear` applies it to `Ŵ₂` and the stream of
the truncated profile. Proof: by the three identities centred at the strain every component is a
sum of products of near bounds, of order at least `5/2`, and it vanishes on the vertical axis;
`ζ Lᵢ` has order `5/2` and vanishes for `|x| ≥ 1`, so `IsNearBound.isComponentBounded` applies. -/
theorem exists_isComponentBounded_correctedLocalNear (hP : P.Spec) :
    ∃ M, 0 ≤ M ∧ ∀ ⦃c A K ν : ℝ⦄ ⦃Ψ : ℝ^2 → ℝ⦄ ⦃W : PerturbationState⦄, 0 < c → c ≤ 1 / 3 →
      ContDiff ℝ 2 Ψ → IsTangentiallyOdd Ψ →
      |rescaledStrain c Ψ - strainAtOrigin P.vorticity| ≤ A → c ≤ A →
      IsProfileVelocityExpansion P c Ψ A → W.HasNearBounds K → 2 ≤ ν → ∀ i,
        IsComponentBounded ν i (fun x ↦ SobolevSpace.Approximation.radialCutoff (1 / 2) x *
          (correctedLocalDifference P c Ψ W).component i x) (M * K * A) := by
  -- the cutoff `ζ` has near bounds of order `-1/2`
  obtain ⟨Cζ, hζ⟩ := exists_isNearBound_radialCutoff
  set G := holderGapBound 0 + holderGapBound 1 + holderGapBound 2 with hG
  have hζ0 := hζ.nonneg
  have hG0 : 0 ≤ G := by
    have := holderGapBound_nonneg 0; have := holderGapBound_nonneg 1
    have := holderGapBound_nonneg 2; linarith
  refine ⟨(12 + 7000 * G) * (9 * Cζ) * 12000, by positivity,
    fun c A K ν Ψ W hc hc1 hΨ hodd hd hcA hE hW hν i ↦ ?_⟩
  have hK : 0 ≤ K := (hW.component 0).nonneg
  have hA : 0 ≤ A := (abs_nonneg _).trans hd
  have hc2 : c ^ 2 ≤ A / 3 := by nlinarith
  have q1 : |rescaledStrain c Ψ - strainAtOrigin P.vorticity| * K ≤ A * K :=
    mul_le_mul_of_nonneg_right hd hK
  have q2 : c ^ 2 * K ≤ A / 3 * K := mul_le_mul_of_nonneg_right hc2 hK
  have q3 : c * K ≤ A * K := mul_le_mul_of_nonneg_right hcA hK
  have q4 : 0 ≤ A * K := mul_nonneg hA hK
  -- `r = 1 - c x₁` does not vanish on `|y| ≤ 3/2`, because `c ≤ 1/3`
  have hr : ∀ y : ℝ^2, ‖y‖ ≤ 3 / 2 → radius c y ≠ 0 := fun y hy ↦ by
    have h1 := (le_abs_self (y 1)).trans ((abs_apply_le_norm y 1).trans hy)
    unfold radius
    nlinarith
  have e3 : (3 : ℝ) ^ ((7 / 2 : ℝ) - 5 / 2) = 3 := by norm_num
  have dW : ∀ j (y : ℝ^2), DifferentiableAt ℝ (W.component j) y := fun j y ↦
    hW.differentiable j y
  -- the three components near the origin
  have hL : ∀ j : Fin 3, IsNearBound (5 / 2) (12000 * K * A)
      ((correctedLocalDifference P c Ψ W).component j) := by
    intro j
    fin_cases j
    · -- the vorticity component
      -- `δũ₀ ∂₀W_ω`, `δũ₁ ∂₁W_ω`, `d N_ω`, `(r⁻⁴ - 1 - 4 c x₁) W_η` and `4 c x₁ W_η`
      have t1 := (hE.horizontal.mul_of_order_le (hW.partialDeriv 0 0) (by norm_num)
        (by norm_num) (by norm_num : (5 / 2 : ℝ) + 1 / 2 + 1 / 2 = 7 / 2)).of_le_order
        (p := 5 / 2) (by norm_num)
      have t2 := hE.vertical.mul_of_order_le (r := 5 / 2) (hW.partialDeriv 0 1) (by norm_num)
        (by norm_num) (by norm_num)
      have t3 := (hW.strainRangeRemainder 0).const_mul
        (rescaledStrain c Ψ - strainAtOrigin P.vorticity)
      have t4 := ((isNearBound_wallFactor hc hc1).mul_of_order_le (hW.component 1)
        (by norm_num) (by norm_num) (by norm_num : (3 / 2 : ℝ) + 3 / 2 + 1 / 2 = 7 / 2)).of_le_order
        (p := 5 / 2) (by norm_num)
      have t5 := ((isNearBound_coord 1).mul_of_order_le (r := 5 / 2) (hW.component 1)
        (by norm_num) (by norm_num) (by norm_num)).const_mul (4 * c)
      have hall := ((((t1.add t2).neg).add t3).add (t4.add t5)).congr_near
        (g := (correctedLocalDifference P c Ψ W).component 0) fun y _ hy1 hy ↦ by
          beta_reduce
          change _ = (correctedLocalDifference P c Ψ W).omega y
          rw [correctedLocalDifference_omega_near W hP hy1 (dW 0 y)]
          simp only [PerturbationState.component_zero, PerturbationState.component_one]
          ring
      refine hall.mono ?_
      rw [e3, abs_of_pos (by positivity : (0 : ℝ) < 4 * c)]
      linarith
    · -- the `η` component
      -- `δũ₀ ∂₀W_η`, `δũ₁ ∂₁W_η`, `∂ₓδũ₀ W_η`, `∂ₓδũ₁ W_ξ` and `d N_η`
      have t1 := (hE.horizontal.mul_of_order_le (hW.partialDeriv 1 0) (by norm_num)
        (by norm_num) (by norm_num : (5 / 2 : ℝ) + 1 / 2 + 1 / 2 = 7 / 2)).of_le_order
        (p := 5 / 2) (by norm_num)
      have t2 := hE.vertical.mul_of_order_le (r := 5 / 2) (hW.partialDeriv 1 1) (by norm_num)
        (by norm_num) (by norm_num)
      have t3 := ((hE.horizontal_deriv 0).mul_of_order_le (hW.component 1) (by norm_num)
        (by norm_num) (by norm_num : (3 / 2 : ℝ) + 3 / 2 + 1 / 2 = 7 / 2)).of_le_order
        (p := 5 / 2) (by norm_num)
      have t4 := (hE.vertical_deriv 0).mul_of_order_le (r := 5 / 2) (hW.component 2)
        (by norm_num) (by norm_num) (by norm_num)
      have t5 := (hW.strainRangeRemainder 1).const_mul
        (rescaledStrain c Ψ - strainAtOrigin P.vorticity)
      have hall := ((((t1.add t2).neg.sub t3).sub t4).add t5).congr_near
        (g := (correctedLocalDifference P c Ψ W).component 1) fun y _ hy1 hy ↦ by
          change _ = (correctedLocalDifference P c Ψ W).eta y
          rw [correctedLocalDifference_eta_near W hP hΨ hy1 (hr y hy) (dW 1 y)]
          simp only [PerturbationState.component_one, PerturbationState.component_two]
      refine hall.mono ?_
      rw [e3]
      linarith
    · -- the `ξ` component
      -- `δũ₀ ∂₀W_ξ`, `δũ₁ ∂₁W_ξ`, `∂ᵧδũ₁ W_ξ`, `∂ᵧδũ₀ W_η` and `d N_ξ`
      have t1 := (hE.horizontal.mul_of_order_le (hW.partialDeriv 2 0) (by norm_num)
        (by norm_num) (by norm_num : (5 / 2 : ℝ) + 1 / 2 + 1 / 2 = 7 / 2)).of_le_order
        (p := 5 / 2) (by norm_num)
      have t2 := hE.vertical.mul_of_order_le (r := 5 / 2) (hW.partialDeriv 2 1) (by norm_num)
        (by norm_num) (by norm_num)
      have t3 := (hE.vertical_deriv 1).mul_of_order_le (r := 5 / 2) (hW.component 2)
        (by norm_num) (by norm_num) (by norm_num)
      have t4 := ((hE.horizontal_deriv 1).mul_of_order_le (hW.component 1) (by norm_num)
        (by norm_num) (by norm_num : (3 / 2 : ℝ) + 3 / 2 + 1 / 2 = 7 / 2)).of_le_order
        (p := 5 / 2) (by norm_num)
      have t5 := (hW.strainRangeRemainder 2).const_mul
        (rescaledStrain c Ψ - strainAtOrigin P.vorticity)
      have hall := ((((t1.add t2).neg.sub t3).sub t4).add t5).congr_near
        (g := (correctedLocalDifference P c Ψ W).component 2) fun y _ hy1 hy ↦ by
          change _ = (correctedLocalDifference P c Ψ W).xi y
          rw [correctedLocalDifference_xi_near W hP hΨ hy1 (hr y hy) (dW 2 y)]
          simp only [PerturbationState.component_one, PerturbationState.component_two]
      refine hall.mono ?_
      rw [e3]
      linarith
  -- the axis
  have hax : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → ‖x‖ < 1 →
      (correctedLocalDifference P c Ψ W).component i x = 0 := by
    intro x hx0 hx1 hx
    have hrx := hr x (by linarith)
    have zu0 := correctedVelocityDifference_zero_axis (P := P) hP hΨ hodd (c := c) hx0 hx1
    obtain ⟨zω, zω1, zN0⟩ := hW.axis 0 x hx0 hx1
    obtain ⟨zη, zη1, zN1⟩ := hW.axis 1 x hx0 hx1
    obtain ⟨zξ, zξ1, zN2⟩ := hW.axis 2 x hx0 hx1
    simp only [PerturbationState.component_zero, PerturbationState.component_one,
      PerturbationState.component_two] at zω zω1 zη zη1 zξ zξ1
    fin_cases i
    · change (correctedLocalDifference P c Ψ W).omega x = 0
      rw [correctedLocalDifference_omega_near W hP hx1 (dW 0 x), zu0, zω1, zN0, zη]
      ring
    · change (correctedLocalDifference P c Ψ W).eta x = 0
      rw [correctedLocalDifference_eta_near W hP hΨ hx1 hrx (dW 1 x), zu0, zη1, zN1, zη, zξ]
      ring
    · change (correctedLocalDifference P c Ψ W).xi x = 0
      rw [correctedLocalDifference_xi_near W hP hΨ hx1 hrx (dW 2 x), zu0, zξ1, zN2, zη, zξ]
      ring
  -- `ζ Lᵢ` has order `-1/2 + 5/2 + 1/2 = 5/2`; it vanishes for `|x| ≥ 1` and on the axis
  have hZ := hζ.mul_of_order_le (r := 5 / 2) (hL i) (by norm_num) le_rfl (by norm_num)
  have h0 : ∀ x : ℝ^2, 1 ≤ ‖x‖ → SobolevSpace.Approximation.radialCutoff (1 / 2) x *
      (correctedLocalDifference P c Ψ W).component i x = 0 := fun x hx ↦ by
    rw [SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm (by norm_num) (by linarith),
      zero_mul]
  have hb := hZ.isComponentBounded h0 (fun x hx0 hx1 ↦ by
    rcases le_or_gt 1 ‖x‖ with h1 | h1
    · exact h0 x h1
    · rw [hax x hx0 hx1 h1, mul_zero]) hν i
  -- the constant
  refine hb.mono ?_
  have hGi : holderGapBound i ≤ G := by
    have h := Finset.single_le_sum (f := fun j : Fin 3 ↦ holderGapBound j)
      (fun j _ ↦ holderGapBound_nonneg j) (Finset.mem_univ i)
    rwa [Fin.sum_univ_three] at h
  have hGi0 := holderGapBound_nonneg i
  have k1 : 12 + 7000 * holderGapBound i ≤ 12 + 7000 * G := by linarith
  have h9 : 0 ≤ 9 * Cζ := by linarith
  have hKA : 0 ≤ 12000 * K * A := by positivity
  calc (12 + 7000 * holderGapBound i) * (9 * Cζ * (12000 * K * A))
      ≤ (12 + 7000 * G) * (9 * Cζ * (12000 * K * A)) :=
        mul_le_mul_of_nonneg_right k1 (mul_nonneg h9 hKA)
    _ = (12 + 7000 * G) * (9 * Cζ) * 12000 * K * A := by ring

end NearPart

/-- **The near part of the corrected local part on `Ŵ₂`** at bootstrap times (Part I,
Section 6.4.9): for `γ ≤ 1/32`, uniformly, the near part `ζ Lᵢ`, `ζ = radialCutoff (1/2)`, of
every component of the corrected local part on the finite-rank part is `K (δ + ν^{-γ})`-bounded in
`Xᵢ`. From `P.Spec` and the certificate bundle there are `K ≥ 0` and `ν₁ ≥ 1` such that this
holds for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and every time of the bootstrap premise, with the stream of the
truncated profile. `FiniteRankLocalFar.lean` adds the far part and obtains the bound of the
corrected local part. Proof: `exists_isComponentBounded_correctedLocalNear` with the near bounds
of `Ŵ₂` and `A` a multiple of `δ + ν^{-γ}`, which bounds the constant `K (δ + ν^{-1/4})` of the
expansion of the profile velocity (`exists_isProfileVelocityExpansion`), the difference of the
rates (`exists_profileVelocityComparison`) and the scale, `c < δ` by Assumption 1'. -/
theorem SplitHistory.exists_isComponentBounded_finiteRankLocalNear (hP : P.Spec)
    (C : Certificates P D B) {γ : ℝ} (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ i,
        IsComponentBounded ν i (fun x ↦ SobolevSpace.Approximation.radialCutoff (1 / 2) x *
          (correctedLocalDifference P (S.scale t) (S.profileStream t)
            (S.finiteRankPart P D χ ν t)).component i x) (K * (δ + ν ^ (-γ))) := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  -- if `χ` is not a truncation cutoff there is no admissible history, so nothing to prove
  · refine ⟨0, 1, le_rfl, le_rfl, fun ν _ δ _ S t ht ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := ht.history.toIsSupportedHistory.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨M, hM, hnear⟩ := exists_isComponentBounded_correctedLocalNear hP
  obtain ⟨KW, νW, hKW, hνW, hW⟩ :=
    SplitHistory.exists_hasNearBounds_finiteRankPart (χ := χ) (ν₂ := ν₂) hP C
  obtain ⟨Ke, νe, hKe, hνe, hexp⟩ := exists_isProfileVelocityExpansion (D := D) hP (χ := χ)
    (ν₂ := ν₂)
  obtain ⟨Kv, νv, hKv, hνv, hvel⟩ := exists_profileVelocityComparison (D := D) hP (χ := χ)
    (ν₂ := ν₂) hγ
  set ν₁ := max (max νW νe) (max νv 1024) with hν₁
  have hν₁W : νW ≤ ν₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hν₁e : νe ≤ ν₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hν₁v : νv ≤ ν₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hν₁k : (1024 : ℝ) ≤ ν₁ := (le_max_right _ _).trans (le_max_right _ _)
  set A₀ := Kv + Ke + 1 with hA₀
  refine ⟨M * KW * A₀, ν₁, by positivity, by linarith, fun ν hν δ hδ S t ht i ↦ ?_⟩
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hS := ht.history.toIsSupportedHistory
  have hδν : ∀ ν', 0 < ν' → ν' ≤ ν₁ → δ ≤ ν'⁻¹ := fun ν' h0 h ↦ hδ.trans (inv_anti₀ h0 h)
  have hct := ht.isComparisonTime
  -- the stream of the truncated profile at the time
  obtain ⟨_, _, _, _, _, T, hAd, hT₀⟩ := hS.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht.mem
  have hΨ := hAd.profileStream t ht'
  set c := S.scale t with hcdef
  have hc : 0 < c := hAd.solution.scale_pos t ht'
  have hcS : c * (1 + S.support t) < δ := (hS.support t ht.mem).trans_le (min_le_left _ _)
  have hνS : ν ≤ S.support t := hS.support_ge.trans (SplitHistory.support_zero_le S t)
  have hδ1 : δ ≤ 1 / 1024 := by
    calc δ ≤ ν₁⁻¹ := hδν ν₁ (by linarith) le_rfl
      _ ≤ (1024 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hν₁k
      _ = 1 / 1024 := by norm_num
  have hc1 : c ≤ 1 / 3 := by nlinarith
  -- the constant of the comparisons
  have hσ : 0 ≤ δ + ν ^ (-γ) := by
    have := hS.delta_pos; have := Real.rpow_nonneg hν0.le (-γ); linarith
  have hγ4 : ν ^ (-(1 / 4) : ℝ) ≤ ν ^ (-γ) := Real.rpow_le_rpow_of_exponent_le hν1 (by linarith)
  set A := A₀ * (δ + ν ^ (-γ)) with hAdef
  -- the expansion of the profile velocity, with `ν^{-1/4} ≤ ν^{-γ}`
  have hexp' : IsProfileVelocityExpansion P c (S.profileStream t) A := by
    refine (hexp ν (hν₁e.trans hν) δ (hδν νe (by linarith) hν₁e) S t hct).mono ?_
    have : Ke * (δ + ν ^ (-(1 / 4) : ℝ)) ≤ Ke * (δ + ν ^ (-γ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hKe
    have : Ke * (δ + ν ^ (-γ)) ≤ A := by
      rw [hAdef, hA₀]; nlinarith [mul_nonneg hKv hσ]
    linarith
  -- the difference of the rates is the difference `d` of the strains
  have hd : |rescaledStrain c (S.profileStream t) - strainAtOrigin P.vorticity| ≤ A := by
    have h := (hvel ν (hν₁v.trans hν) δ (hδν νv (by linarith) hν₁v) S t hct).2
    have hvr : P.vorticityRate = P.spatialRate / 2 + strainAtOrigin P.vorticity := by
      rw [FrozenProfile.vorticityRate, hP.strain_eq]
    have e : profileVorticityRate P c (S.profileStream t) - P.vorticityRate =
        rescaledStrain c (S.profileStream t) - strainAtOrigin P.vorticity := by
      rw [profileVorticityRate, hvr]; ring
    rw [e] at h
    refine h.trans ?_
    rw [hAdef, hA₀]; nlinarith [mul_nonneg hKe hσ]
  -- the scale: `c ≤ c (1 + S) < δ ≤ A`
  have hcA : c ≤ A := by
    have : c ≤ δ := by nlinarith [hcS, S.support t, hνS]
    have : δ + ν ^ (-γ) ≤ A := by
      rw [hAdef, hA₀]; nlinarith [mul_nonneg hKv hσ, mul_nonneg hKe hσ]
    have : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
    linarith
  have h := hnear hc hc1 hΨ.contDiff hΨ.odd hd hcA hexp'
    (hW ν (hν₁W.trans hν) δ (hδν νW (by linarith) hν₁W) S t ht).2
    (show (2 : ℝ) ≤ ν by linarith) i
  exact h.mono (le_of_eq (by rw [hAdef]; ring))

end Euler.BoundaryBlowup
