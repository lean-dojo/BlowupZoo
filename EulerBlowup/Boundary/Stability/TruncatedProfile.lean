/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ModifiedEnergy
public import BoussinesqBlowup.Boundary.FiniteRank.ProfileJets
public import BoussinesqBlowup.Boundary.FiniteRank.KernelJets
import Mathlib.Analysis.InnerProductSpace.Calculus
import PDE.FDeriv.Calculus

/-!
# The truncated profile and the initial jets

## Motivation

The Boussinesq profile does not have compact support, and a solution in the cylinder must
stay away from the axis of the cylinder. Which profile replaces it for 3D Euler, and why does
a solution with finite initial energy have the spatial rate `c̄_l` of the profile? (step 3 of
the Euler outline, the truncated profile of Part I (6.64)-(6.66) and (6.70); questions
`bb-steps` and `bb-euler`)

## The idea

The truncated profile `ω̄₀ = χ_ν ω̄`, `θ̄₀ = χ_ν (m_ν + θ̄)` of Chen and Hou, Part I
(6.64)-(6.66), with `χ_ν(x) = χ̃(|x|/ν)²`, agrees with `(ω̄, m_ν + θ̄)` on the disk `|x| ≤ ν`
and vanishes for `|x| ≥ 2ν`; it keeps the symmetry of the profile and its regularity up to
the boundary.

Finite initial energy `E_in,m` forces the initial jets to match those of the profile, since
the weights `φ₁`, `φ₂` are singular at the origin: `∂ₓω₀(0) = ω̄_x(0)` and
`∂ₓ²θ₀(0) = θ̄_xx(0)`. The normalization `c_l = 2 θ_xx(0)/ω_x(0)` with constant traces then
gives `c_l = c̄_l` along the solution (Part I (6.70)), which this formalization derives and
does not assume.

## Main results

* `truncationLevel` (definition): the constant `m_ν = 2 max_{|x| ≤ 2ν, y ≥ 0} |θ̄|`.
* `IsTruncationCutoff.contDiff_radialCutoff`, `IsTruncationCutoff.contDiff_truncation`:
  `x ↦ χ̃(|x|/ν)` and `χ_ν` are smooth; `IsTruncationCutoff.radialCutoff_eq_one`,
  `IsTruncationCutoff.radialCutoff_eq_zero`: the cutoff is `1` on `|x| ≤ ν` and `0` for
  `|x| ≥ 2ν` (all cutoffs with `IsTruncationCutoff`, all `ν > 0`).
* `truncatedProfile_fst_eq`, `truncatedProfile_snd_eq`: the profile on `|x| ≤ ν`.
* `truncatedProfile_eq_zero`: the truncated profile vanishes for `|x| ≥ 2ν`.
* `isTangentiallyOdd_truncatedProfile_fst`, `isTangentiallyEven_truncatedProfile_snd`: the
  truncated vorticity is odd and the truncated temperature even in `x` (all profiles with
  `P.Spec`).
* `isSmoothToBoundary_truncatedProfile_fst`, `isSmoothToBoundary_truncatedProfile_snd`: both
  are `C⁴` up to the boundary; `tendsto_xDeriv_truncatedProfile_fst`,
  `tendsto_xxDeriv_truncatedProfile_snd`: their jets at the origin are `ω̄_x(0)` and
  `θ̄_xx(0)`.
* `jets_eq_of_modifiedEnergy_lt_top`: the initial jet matching, for all data `ω₀ ∈ C²`,
  `θ₀ ∈ C³` whose perturbation of the truncated profile has finite `E_in,m`;
  `weightedNorm_le_modifiedEnergy`: the two decaying-weight norms are components of `E_in,m`.
* `spatialRate_eq_of_modifiedEnergy_lt_top`: `2 θ₀ₓₓ(0)/ω₀ₓ(0) = c̄_l` for such data.

## Relations

`truncatedProfile`, `IsTruncationCutoff` and the initial energy `modifiedEnergy` are defined
in `Interfaces/Statements.lean`. The symmetry, the regularity and the jets of the profile come
from `P.Spec`
(`BoussinesqBlowup/Boundary/FiniteRank/ProfileJets.lean`), and the vanishing of a function
with finite weighted norm from `isLittleO_sq_of_weightedNorm_lt_top`
(`BoussinesqBlowup/Boundary/FiniteRank/KernelJets.lean`).

More than thirty modules of the Euler folder use the formulas of the truncated profile, among
them `OperatorJets.lean`, `ResidualNear.lean`, `ResidualFarTerms.lean`, `ProfileStream.lean`
and `Blowup/InitialData.lean`. `Closing.lean` and `OriginJetEvolution.lean` use
`jets_eq_of_modifiedEnergy_lt_top`, and `Closing.lean` uses
`spatialRate_eq_of_modifiedEnergy_lt_top` for `c_l = c̄_l`.

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.64)-(6.66), (6.70).
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Filter Set Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common
open Boussinesq (IsSmoothToBoundary)
open scoped ENNReal Topology ContDiff

set_option linter.missingDocs true

variable {χ : ℝ → ℝ} {ν : ℝ}

/-! ### The radial cutoff -/

/-- **The radial cutoff is smooth**: `x ↦ χ̃(|x|/ν)` is smooth away from the origin since the norm
is, and constant near the origin since `χ̃ = 1` on `[-1, 1]`. -/
theorem IsTruncationCutoff.contDiff_radialCutoff (hχ : IsTruncationCutoff χ) (hν : 0 < ν) :
    ContDiff ℝ ∞ (fun x : ℝ^2 ↦ χ (‖x‖ / ν)) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have hev : (fun x : ℝ^2 ↦ χ (‖x‖ / ν)) =ᶠ[𝓝 0] fun _ ↦ 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ^2) hν] with y hy
      refine hχ.eq_one _ ?_
      rw [abs_div, abs_norm, abs_of_pos hν, div_le_one hν]
      exact (mem_ball_zero_iff.1 hy).le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact (hχ.contDiff.contDiffAt).comp x ((contDiffAt_norm ℝ hx).div_const ν)

/-- The cutoff `χ_ν = χ̃(|x|/ν)²` is smooth. -/
theorem IsTruncationCutoff.contDiff_truncation (hχ : IsTruncationCutoff χ) (hν : 0 < ν) :
    ContDiff ℝ ∞ (fun x : ℝ^2 ↦ χ (‖x‖ / ν) ^ 2) :=
  (hχ.contDiff_radialCutoff hν).pow 2

/-- `χ̃(|x|/ν) = 1` on the disk `|x| ≤ ν`. -/
theorem IsTruncationCutoff.radialCutoff_eq_one (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    {x : ℝ^2} (hx : ‖x‖ ≤ ν) : χ (‖x‖ / ν) = 1 := by
  refine hχ.eq_one _ ?_
  rw [abs_div, abs_norm, abs_of_pos hν, div_le_one hν]
  exact hx

/-- `χ̃(|x|/ν) = 0` for `|x| ≥ 2ν`. -/
theorem IsTruncationCutoff.radialCutoff_eq_zero (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    {x : ℝ^2} (hx : 2 * ν ≤ ‖x‖) : χ (‖x‖ / ν) = 0 := by
  refine hχ.eq_zero _ ?_
  rw [abs_div, abs_norm, abs_of_pos hν, le_div_iff₀ hν]
  exact hx

/-! ### The truncated profile -/

variable {P : FrozenProfile}

/-- The constant `m_ν = 2 max_{|x| ≤ 2ν, y ≥ 0} |θ̄|` of the truncated temperature. -/
def truncationLevel (P : FrozenProfile) (ν : ℝ) : ℝ :=
  2 * ⨆ x ∈ Metric.closedBall (0 : ℝ^2) (2 * ν) ∩ {x | 0 ≤ x 1}, |P.temperature x|

/-- The vorticity of the truncated profile is `χ_ν ω̄` with `χ_ν(x) = χ(|x|/ν)²`. True by
definition. -/
theorem truncatedProfile_fst_apply (x : ℝ^2) :
    (truncatedProfile P χ ν).1 x = χ (‖x‖ / ν) ^ 2 * P.vorticity x :=
  rfl

/-- The temperature of the truncated profile is `χ_ν (m_ν + θ̄)` with the constant `m_ν =
truncationLevel P ν`. True by definition. -/
theorem truncatedProfile_snd_apply (x : ℝ^2) :
    (truncatedProfile P χ ν).2 x = χ (‖x‖ / ν) ^ 2 * (truncationLevel P ν + P.temperature x) :=
  rfl

/-- On the disk `|x| ≤ ν` the truncated vorticity is the profile vorticity. -/
theorem truncatedProfile_fst_eq (hχ : IsTruncationCutoff χ) (hν : 0 < ν) {x : ℝ^2}
    (hx : ‖x‖ ≤ ν) : (truncatedProfile P χ ν).1 x = P.vorticity x := by
  rw [truncatedProfile_fst_apply, hχ.radialCutoff_eq_one hν hx, one_pow, one_mul]

/-- On the disk `|x| ≤ ν` the truncated temperature is `m_ν + θ̄`. -/
theorem truncatedProfile_snd_eq (hχ : IsTruncationCutoff χ) (hν : 0 < ν) {x : ℝ^2}
    (hx : ‖x‖ ≤ ν) : (truncatedProfile P χ ν).2 x = truncationLevel P ν + P.temperature x := by
  rw [truncatedProfile_snd_apply, hχ.radialCutoff_eq_one hν hx, one_pow, one_mul]

/-- The truncated profile vanishes for `|x| ≥ 2ν`. -/
theorem truncatedProfile_eq_zero (hχ : IsTruncationCutoff χ) (hν : 0 < ν) {x : ℝ^2}
    (hx : 2 * ν ≤ ‖x‖) :
    (truncatedProfile P χ ν).1 x = 0 ∧ (truncatedProfile P χ ν).2 x = 0 := by
  rw [truncatedProfile_fst_apply, truncatedProfile_snd_apply, hχ.radialCutoff_eq_zero hν hx]
  simp

/-- The truncated vorticity is odd in `x`. -/
theorem isTangentiallyOdd_truncatedProfile_fst (hP : P.Spec) :
    IsTangentiallyOdd (truncatedProfile P χ ν).1 := fun x hx ↦ by
  rw [truncatedProfile_fst_apply, truncatedProfile_fst_apply, norm_coordinateReflection,
    hP.symmetric.vorticity_odd x hx, mul_neg]

/-- The truncated temperature is even in `x`. -/
theorem isTangentiallyEven_truncatedProfile_snd (hP : P.Spec) :
    IsTangentiallyEven (truncatedProfile P χ ν).2 := fun x hx ↦ by
  rw [truncatedProfile_snd_apply, truncatedProfile_snd_apply, norm_coordinateReflection,
    hP.symmetric.temperature_even x hx]

/-- The truncated vorticity is `C⁴` up to the boundary. -/
theorem isSmoothToBoundary_truncatedProfile_fst (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) : IsSmoothToBoundary 4 (truncatedProfile P χ ν).1 :=
  (IsSmoothToBoundary.of_contDiff ((hχ.contDiff_truncation hν).of_le (by norm_cast))).mul
    hP.oddVorticity.smooth

/-- The truncated temperature is `C⁴` up to the boundary. -/
theorem isSmoothToBoundary_truncatedProfile_snd (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) : IsSmoothToBoundary 4 (truncatedProfile P χ ν).2 :=
  (IsSmoothToBoundary.of_contDiff ((hχ.contDiff_truncation hν).of_le (by norm_cast))).mul
    ((IsSmoothToBoundary.const _).add hP.evenTemperature.smooth)

/-- The truncated vorticity has the jet `ω̄_x(0)` of the profile at the origin. -/
theorem tendsto_xDeriv_truncatedProfile_fst (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) :
    Tendsto (∂[0] (truncatedProfile P χ ν).1) (𝓝[upperHalfPlane] 0)
      (𝓝 (xDerivAtOrigin P.vorticity)) := by
  have hev : ∂[0] (truncatedProfile P χ ν).1 =ᶠ[𝓝 0] ∂[0] P.vorticity := by
    have h : (truncatedProfile P χ ν).1 =ᶠ[𝓝 0] P.vorticity := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ^2) hν] with y hy
      exact truncatedProfile_fst_eq hχ hν (mem_ball_zero_iff.1 hy).le
    exact h.partialDeriv 0
  exact hP.tendsto_xDeriv_vorticity.congr' (nhdsWithin_le_nhds hev.symm)

/-- The truncated temperature has the jet `θ̄_xx(0)` of the profile at the origin. -/
theorem tendsto_xxDeriv_truncatedProfile_snd (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) :
    Tendsto (∂[0] (∂[0] (truncatedProfile P χ ν).2)) (𝓝[upperHalfPlane] 0)
      (𝓝 (xxDerivAtOrigin P.temperature)) := by
  have hev : ∂[0] (∂[0] (truncatedProfile P χ ν).2) =ᶠ[𝓝 0] ∂[0] (∂[0] P.temperature) := by
    have h : (truncatedProfile P χ ν).2 =ᶠ[𝓝 0]
        fun y ↦ truncationLevel P ν + P.temperature y := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ^2) hν] with y hy
      exact truncatedProfile_snd_eq hχ hν (mem_ball_zero_iff.1 hy).le
    have h1 := h.partialDeriv 0
    have h2 : ∂[0] (fun y ↦ truncationLevel P ν + P.temperature y) = ∂[0] P.temperature := by
      funext y
      simp only [PDE.partialDeriv, fderiv_const_add]
    rw [h2] at h1
    exact h1.partialDeriv 0
  have hlim := tendsto_originLimit
    (hP.evenTemperature.smooth.exists_tendsto [0, 0] (by norm_num))
  exact hlim.congr' (nhdsWithin_le_nhds hev.symm)

/-! ### The initial jets -/

variable {ω₀ θ₀ : ℝ^2 → ℝ}

/-- The two decaying-weight norms of `ω` and `θ_x` are among the components of `E_in,m`. -/
theorem weightedNorm_le_modifiedEnergy (f : PerturbationState) (i : Fin 2) :
    weightedNorm (f.component (Fin.castLE (by norm_num) i))
      (decayWeight (Fin.castLE (by norm_num) i)) ≤ modifiedEnergy ν f :=
  (le_iSup (fun j : Fin 2 ↦ weightedNorm (f.component (Fin.castLE (by norm_num) j))
    (decayWeight (Fin.castLE (by norm_num) j))) i).trans
    ((le_max_left _ _).trans (le_max_left _ _))

/-- **The initial jets match the profile** (Part I (6.70)): if the initial perturbation of the
truncated profile has finite energy `E_in,m`, then `∂ₓω₀(0) = ω̄_x(0)` and `∂ₓ²θ₀(0) = θ̄_xx(0)`.
The weights `φ₁ ≳ |x₁|^(-1/2) |x|^(-2.4)` and `φ₂ ≳ |x₁|^(-1/2) |x|^(-5/2)` force `ω₀ - ω̄₀` and
`∂ₓ(θ₀ - θ̄₀)` to be `o(|x|²)` on the quadrant, so their jets of orders at most two vanish, and the
truncated profile equals `(ω̄, m_ν + θ̄)` near the origin. It matters because the normalization
of the rescaled solution uses these two jets, so the rate `c_l` is the rate of the profile. -/
theorem jets_eq_of_modifiedEnergy_lt_top (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    (hω₀ : ContDiff ℝ 2 ω₀) (hθ₀ : ContDiff ℝ 3 θ₀)
    (hE : modifiedEnergy ν (PerturbationState.ofScalars
      (fun x ↦ ω₀ x - (truncatedProfile P χ ν).1 x)
      (fun x ↦ θ₀ x - (truncatedProfile P χ ν).2 x)) < ⊤) :
    (∂[(0 : Fin 2)] ω₀) 0 = xDerivAtOrigin P.vorticity ∧
      xxDerivAtOrigin θ₀ = xxDerivAtOrigin P.temperature := by
  set f := PerturbationState.ofScalars (fun x ↦ ω₀ x - (truncatedProfile P χ ν).1 x)
    (fun x ↦ θ₀ x - (truncatedProfile P χ ν).2 x) with hf
  have := Boussinesq.neBot_upperHalfPlane
  have hωt := isSmoothToBoundary_truncatedProfile_fst hP hχ hν
  have hθt := isSmoothToBoundary_truncatedProfile_snd hP hχ hν
  have hw0 : weightedNorm f.omega (decayWeight 0) < ⊤ :=
    (weightedNorm_le_modifiedEnergy (ν := ν) f 0).trans_lt hE
  have hw1 : weightedNorm f.eta (decayWeight 1) < ⊤ :=
    (weightedNorm_le_modifiedEnergy (ν := ν) f 1).trans_lt hE
  constructor
  · -- the vorticity jet
    have hs : IsSmoothToBoundary 2 f.omega :=
      (IsSmoothToBoundary.of_contDiff hω₀).sub (hωt.mono (by norm_num))
    obtain ⟨-, hd, -⟩ := hs.tendsto_jets_of_isLittleO_quadrant
      (isLittleO_sq_of_weightedNorm_lt_top 0 hw0)
    have hc : Tendsto (∂[(0 : Fin 2)] ω₀) (𝓝[upperHalfPlane] 0) (𝓝 ((∂[(0 : Fin 2)] ω₀) 0)) :=
      tendsto_iteratedPartialDeriv_of_contDiff hω₀ [0] (by norm_num)
    have hsub := hc.sub (tendsto_xDeriv_truncatedProfile_fst hP hχ hν)
    have heq : ∂[(0 : Fin 2)] f.omega =ᶠ[𝓝[upperHalfPlane] 0]
        fun y ↦ (∂[(0 : Fin 2)] ω₀) y - (∂[(0 : Fin 2)] (truncatedProfile P χ ν).1) y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact eqOn_partialDeriv_sub isOpen_upperHalfPlane
        (hω₀.differentiable (by norm_num)).differentiableOn
        (hωt.contDiffOn.differentiableOn (by norm_num)) 0 hy
    have h0 := tendsto_nhds_unique (hd 0) (hsub.congr' heq.symm)
    linarith
  · -- the temperature jet
    have hΘ : IsSmoothToBoundary 3 (fun x ↦ θ₀ x - (truncatedProfile P χ ν).2 x) :=
      (IsSmoothToBoundary.of_contDiff hθ₀).sub (hθt.mono (by norm_num))
    have hs : IsSmoothToBoundary 2 f.eta :=
      (hΘ.partialDeriv 0).congr (PerturbationState.ofScalars_eta_eqOn _ _).symm
    obtain ⟨-, hd, -⟩ := hs.tendsto_jets_of_isLittleO_quadrant
      (isLittleO_sq_of_weightedNorm_lt_top 1 hw1)
    have hc : Tendsto (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] θ₀)) (𝓝[upperHalfPlane] 0)
        (𝓝 (iteratedPartialDeriv [0, 0] θ₀ 0)) :=
      tendsto_iteratedPartialDeriv_of_contDiff hθ₀ [0, 0] (by norm_num)
    have hsub := hc.sub (tendsto_xxDeriv_truncatedProfile_snd hP hχ hν)
    have hd1 : DifferentiableOn ℝ (∂[(0 : Fin 2)] θ₀) upperHalfPlane :=
      ((contDiff_partialDeriv_of_succ (m := 2) (i := 0) hθ₀).differentiable
        (by norm_num)).differentiableOn
    have hd2 : DifferentiableOn ℝ (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) upperHalfPlane :=
      ((hθt.partialDeriv (k := 3) 0).contDiffOn).differentiableOn (by norm_num)
    have heq : ∂[(0 : Fin 2)] f.eta =ᶠ[𝓝[upperHalfPlane] 0]
        fun y ↦ (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] θ₀)) y -
          (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2)) y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have h1 := PDE.eqOn_partialDeriv isOpen_upperHalfPlane
        (PerturbationState.ofScalars_eta_eqOn (fun x ↦ ω₀ x - (truncatedProfile P χ ν).1 x)
          (fun x ↦ θ₀ x - (truncatedProfile P χ ν).2 x)) 0 hy
      have h2 := PDE.eqOn_partialDeriv isOpen_upperHalfPlane
        (eqOn_partialDeriv_sub isOpen_upperHalfPlane
          (hθ₀.differentiable (by norm_num)).differentiableOn
          (hθt.contDiffOn.differentiableOn (by norm_num)) 0) 0 hy
      rw [h1, h2]
      exact eqOn_partialDeriv_sub isOpen_upperHalfPlane hd1 hd2 0 hy
    have h0 := tendsto_nhds_unique (hd 0) (hsub.congr' heq.symm)
    have hxx : xxDerivAtOrigin θ₀ = iteratedPartialDeriv [0, 0] θ₀ 0 :=
      originLimit_eq_of_tendsto hc
    rw [hxx]
    linarith

/-- **The normalization gives the profile rate**: under the jet matching,
`2 θ₀ₓₓ(0) / ω₀ₓ(0) = 2 θ̄_xx(0) / ω̄_x(0) = c̄_l`. -/
theorem spatialRate_eq_of_modifiedEnergy_lt_top (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hω₀ : ContDiff ℝ 2 ω₀) (hθ₀ : ContDiff ℝ 3 θ₀)
    (hE : modifiedEnergy ν (PerturbationState.ofScalars
      (fun x ↦ ω₀ x - (truncatedProfile P χ ν).1 x)
      (fun x ↦ θ₀ x - (truncatedProfile P χ ν).2 x)) < ⊤) :
    2 * xxDerivAtOrigin θ₀ / (∂[(0 : Fin 2)] ω₀) 0 = P.spatialRate := by
  obtain ⟨h1, h2⟩ := jets_eq_of_modifiedEnergy_lt_top hP hχ hν hω₀ hθ₀ hE
  rw [h1, h2, FrozenProfile.spatialRate]

end Euler.BoundaryBlowup
