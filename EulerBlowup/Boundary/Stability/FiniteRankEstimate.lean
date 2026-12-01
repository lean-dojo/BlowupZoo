/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankTailStream
public import EulerBlowup.Boundary.Stability.FiniteRankLocalFar
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The finite-rank comparison

## Motivation

How far apart are the Euler and the Boussinesq linearized operators on the finite-rank part `Ŵ₂`,
in the norms of the energy and after the correction of the jets at the origin? This module puts
the bounds of the parts together (step 4 of the Euler outline, the operators of `Ŵ₂` in Part I,
Section 6.4.9; questions `bb-steps` and `bb-euler`).

## The idea

The field `finiteRank` of the inner comparisons, Part I, Section 6.4.9: the jet-corrected
difference of the Euler and the Boussinesq linearizations on the finite-rank part `Ŵ₂` is
`K (δ + ν^{-γ})`-bounded in every `Xᵢ` at the times of the bootstrap premise. By
`FiniteRankDifferenceBounds.finiteRank` it is enough to bound the corrected local and nonlocal
parts. The local part is `SplitHistory.exists_isComponentBounded_correctedLocalDifference`. The
nonlocal part splits as `ζ N + (1 - ζ) T + Tail`, `ζ = radialCutoff (1/2)`:

* the near part, of size `K δ`
  (`SplitHistory.exists_isComponentBounded_finiteRankNonlocalNear`);
* the far part of the transport of the truncated profile by `u(φ₂) - ∇^⊥ψ₂`, of size `K δ`
  (`exists_isComponentBounded_profileTransportFar` with the comparisons of the two velocities);
* the coupling tails of the mode stream with its planar strain, of size `K ν^{-1/32}`
  (`exists_isComponentBounded_couplingTail_of_bounds` with
  `SplitHistory.exists_tailStreamBounds_modeStream`); the tails vanish where `ζ ≠ 0`.

## Main results

* `exists_finiteRankComparison`: the field `finiteRank` of `InnerComparisons`. For `γ ≤ 1/32`
  there are `K ≥ 0` and `ν₁ > 0`, chosen before `ν`, `δ`, the history and the time, such that at
  every time of the bootstrap premise the jet-corrected operator difference on `Ŵ₂` is
  `K (δ + ν^{-γ})`-bounded in every `Xᵢ` (all profiles with `P.Spec`, all data and budgets with
  the bundle and the vorticity budgets of the modes, all cutoffs and histories).
* `SplitHistory.exists_isComponentBounded_correctedNonlocalDifference`: the field `nonlocalPart`
  of `FiniteRankDifferenceBounds`, the bound of the corrected nonlocal part (the same scope).
* `couplingTail_component_eq_zero`: the coupling tails vanish at the points of the open upper
  half-plane with `|x| < ν` (all profiles, all truncation cutoffs, all streams).

## Relations

The corrected parts and `FiniteRankDifferenceBounds` are in `FiniteRankComparison.lean`. The
bound of the local part is in `FiniteRankLocalFar.lean`. For the nonlocal part: the split of
its components is `correctedNonlocalDifference_omega_eq_add` and its two companions
(`FiniteRankNonlocal.lean`); the near part is in `FiniteRankNonlocalNear.lean`; the far part and
`SplitHistory.exists_isVelocityPairComparison_finiteRankPart` are in
`FiniteRankNonlocalFar.lean`; `SplitHistory.exists_isVelocityExpansion_finiteRankPart` is in
`FiniteRankNonlocalVelocity.lean`; the tails are `couplingTail` (`CouplingTerms.lean`) with
`exists_isComponentBounded_couplingTail_of_bounds` (`CouplingTail.lean`) and
`SplitHistory.exists_tailStreamBounds_modeStream` (`FiniteRankTailStream.lean`).

`exists_innerComparisons` (`InnerInputs.lean`) uses `exists_finiteRankComparison` for the field
`finiteRank`. No other module uses the results of this module.

## What stays open

The vorticity budgets of the modes (`ModeVorticityCertificates`) are a hypothesis, with `P.Spec`
and the bundle. The constants `K` and `ν₁` are not computed. If `χ` is not a truncation cutoff
there is no bootstrap history and the bounds hold with `K = 0`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.4.9.
-/

@[expose] public noncomputable section

open PDE (partialDeriv_const)

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open SobolevSpace.Approximation (radialCutoff)
open scoped Topology

set_option linter.missingDocs true

/-! ### The coupling tails inside the truncation radius -/

section Tail

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν c : ℝ} {φ ψ : ℝ^2 → ℝ}

/-- **The coupling tails vanish inside the truncation radius**: at the points of the open upper
half-plane with `|x| < ν` the tails `ω̄₀ - ω̄` and `θ̄₀ - m_ν - θ̄` vanish near the point, and so
does every component of `couplingTail`. -/
theorem couplingTail_component_eq_zero (hχ : IsTruncationCutoff χ) (hν : 0 < ν) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) (hxν : ‖x‖ < ν) (i : Fin 3) :
    (couplingTail P χ ν c φ ψ).component i x = 0 := by
  obtain ⟨hv, hT⟩ := vorticityTail_eventuallyEq_zero (P := P) hχ hν hxν
  have hz : ∀ f : ℝ^2 → ℝ, f =ᶠ[𝓝 x] (fun _ ↦ 0) → ∀ k : Fin 2,
      ∂[k] f =ᶠ[𝓝 x] fun _ ↦ 0 := fun f hf k ↦
    (hf.partialDeriv k).trans (Filter.Eventually.of_forall fun y ↦ partialDeriv_const 0)
  have hv0 := hz _ hv
  have hT0 := hz _ hT
  have htv := transportTerm_eventuallyEq_zero (strainFreeVelocity ψ .u)
    (strainFreeVelocity ψ .v) hx (hv0 0) (hv0 1)
  have htT := transportTerm_eventuallyEq_zero (strainFreeVelocity ψ .u)
    (strainFreeVelocity ψ .v) hx (hT0 0) (hT0 1)
  have hTT : ∀ k l : Fin 2, (∂[l] (∂[k] (temperatureTail P χ ν))) x = 0 := fun k l ↦
    (hz _ (hT0 k) l).self_of_nhds
  fin_cases i
  · change (couplingTail P χ ν c φ ψ).omega x = 0
    simp only [couplingTail]
    rw [htv.self_of_nhds, hv.self_of_nhds, (hv0 0).self_of_nhds, (hv0 1).self_of_nhds]
    ring
  · change (couplingTail P χ ν c φ ψ).eta x = 0
    simp only [couplingTail]
    rw [(hz _ htT 0).self_of_nhds, (hT0 0).self_of_nhds, hTT 0 0, hTT 0 1]
    ring
  · change (couplingTail P χ ν c φ ψ).xi x = 0
    simp only [couplingTail]
    rw [(hz _ htT 1).self_of_nhds, (hT0 1).self_of_nhds, hTT 1 0, hTT 1 1]
    ring

end Tail


/-! ### The corrected nonlocal part on the finite-rank part -/

section Nonlocal

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ} {ν₂ : ℝ}

/-- The split of every component of the corrected nonlocal part at a point of the open upper
half-plane where the components of `u(φ)` are differentiable or beyond `2ν`. -/
private theorem correctedNonlocalDifference_component_eq_add (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) {ν c : ℝ} (hν : 0 < ν) {φ ψ : ℝ^2 → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1}) {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (hu : (∀ j, DifferentiableAt ℝ (fun z ↦ rescaledVelocity c φ z j) x) ∨ 2 * ν < ‖x‖)
    (i : Fin 3) :
    (correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component i x =
      profileTransportDifference P χ ν (rescaledVelocity c φ) (planarStreamVelocity ψ)
          (rescaledStrain c φ - streamStrain ψ)
          (fun k ↦ (rescaledStrain c φ - streamStrain ψ) * P.state.originJet k) i x +
        (couplingTail P χ ν c (strainStream (streamStrain ψ)) ψ).component i x := by
  fin_cases i
  · exact correctedNonlocalDifference_omega_eq_add hP hχ hν hx
  · exact correctedNonlocalDifference_eta_eq_add hP hχ hν hψ hx hu
  · exact correctedNonlocalDifference_xi_eq_add hP hχ hν hψ hx hu

/-- **The corrected nonlocal part on `Ŵ₂`** (Part I, Section 6.4.9; the field `nonlocalPart` of
`FiniteRankDifferenceBounds`): from `P.Spec`, the certificate bundle and the vorticity budgets of
the modes, for `γ ≤ 1/32`, uniformly at the times of the bootstrap premise, every component of
the corrected nonlocal part with the streams `φ₂ = φ - φ₁` and `ψ₂` is `K (δ + ν^{-γ})`-bounded in
`Xᵢ`: the near part `K δ`, the far part of the transport `K δ`, the planar tails `K ν^{-1/32}`.
With the bound of the corrected local part this gives `FiniteRankDifferenceBounds`. Proof: on
the quadrant the corrected nonlocal part is `ζ N + (1 - ζ) T + Tail` with `ζ = radialCutoff
(1/2)`, because the tails vanish for `|x| < ν`; each part has its own bound. -/
theorem SplitHistory.exists_isComponentBounded_correctedNonlocalDifference (hP : P.Spec)
    (C : Certificates P D B) {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b) {γ : ℝ}
    (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ i,
        IsComponentBounded ν i
          ((correctedNonlocalDifference P (truncatedProfile P χ ν) (S.scale t)
            (fun y ↦ S.stream t y - S.remainderStream t y) (S.modeStream t)).component i)
          (K * (δ + ν ^ (-γ))) := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, 1, le_rfl, le_rfl, fun ν _ δ _ S t ht ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := ht.history.toIsSupportedHistory.admissible
    exact absurd hA.cutoff hχ
  -- the constants of the three parts: the near part, the far transport and the tails
  obtain ⟨Kn, νn, hKn, hνn, hnear⟩ :=
    SplitHistory.exists_isComponentBounded_finiteRankNonlocalNear (χ := χ) (ν₂ := ν₂) hP C hV
  obtain ⟨Kf, hKf, hfar⟩ := exists_isComponentBounded_profileTransportFar (P := P) hP hχ
  obtain ⟨Kp, νp, hKp, hνp, hpair⟩ :=
    SplitHistory.exists_isVelocityPairComparison_finiteRankPart (χ := χ) (ν₂ := ν₂) hP C hV
  obtain ⟨Ke, νe, hKe, hνe, hexp⟩ :=
    SplitHistory.exists_isVelocityExpansion_finiteRankPart (χ := χ) (ν₂ := ν₂) hP C hV
  obtain ⟨Kt, hKt, htail⟩ := exists_isComponentBounded_couplingTail_of_bounds hP hχ
  obtain ⟨A, νa, hA, hνa, hts⟩ :=
    SplitHistory.exists_tailStreamBounds_modeStream (χ := χ) (ν₂ := ν₂) hP C
  set J := |P.state.originJet 0| + |P.state.originJet 1| + |P.state.originJet 2| with hJ
  have hJ0 : 0 ≤ J := by positivity
  set E := Kp + Ke * (1 + J) with hE
  have hE0 : 0 ≤ E := by positivity
  set ν₁ := max (max νn νp) (max (max νe νa) 1024) with hν₁
  have h1n : νn ≤ ν₁ := (le_max_left _ _).trans (le_max_left _ _)
  have h1p : νp ≤ ν₁ := (le_max_right _ _).trans (le_max_left _ _)
  have h1e : νe ≤ ν₁ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h1a : νa ≤ ν₁ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h1k : (1024 : ℝ) ≤ ν₁ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Kn + Kf * E + Kt * A, ν₁, by positivity, by linarith, fun ν hν δ hδ S t ht i ↦ ?_⟩
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hδν : ∀ ν', 0 < ν' → ν' ≤ ν₁ → δ ≤ ν'⁻¹ := fun ν' h0 h ↦ hδ.trans (inv_anti₀ h0 h)
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  have hδ1 : δ ≤ 1 / 1024 := by
    calc δ ≤ ν₁⁻¹ := hδν ν₁ (by linarith) le_rfl
      _ ≤ (1024 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1k
      _ = 1 / 1024 := by norm_num
  obtain ⟨hφ, hψ, -⟩ := hS.finiteRankStreams C ht.mem
  set c := S.scale t with hcdef
  set φ₂ : ℝ^2 → ℝ := fun y ↦ S.stream t y - S.remainderStream t y with hφ₂
  set ψ := S.modeStream t with hψdef
  set s := rescaledStrain c φ₂ - streamStrain ψ with hsdef
  have hc0 : 0 < c := (ht.scale_lt hP hν0).1
  have hcS : c * (1 + S.support t) < δ := (hS.support t ht.mem).trans_le (min_le_left _ _)
  have hνS : ν ≤ S.support t := hS.support_ge.trans (SplitHistory.support_zero_le S t)
  -- the three parts at this time
  have hn := hnear ν (h1n.trans hν) δ (hδν νn (by linarith) h1n) S t ht i
  obtain ⟨hs, -⟩ := hexp ν (h1e.trans hν) δ (hδν νe (by linarith) h1e) S t ht
  have hpE := (hpair ν (h1p.trans hν) δ (hδν νp (by linarith) h1p) S t ht).mono
    (show Kp * δ ≤ E * δ by
      have : Kp ≤ E := by rw [hE]; nlinarith
      exact mul_le_mul_of_nonneg_right this hδ0.le)
  have hsE : |s| ≤ E * δ := hs.trans (mul_le_mul_of_nonneg_right
    (by rw [hE]; nlinarith) hδ0.le)
  have hjE : ∀ k, |s * P.state.originJet k| ≤ E * δ := fun k ↦ by
    have hk : |P.state.originJet k| ≤ J := by
      rw [hJ]; fin_cases k <;> simp <;> linarith [abs_nonneg (P.state.originJet 0),
        abs_nonneg (P.state.originJet 1), abs_nonneg (P.state.originJet 2)]
    rw [abs_mul]
    calc |s| * |P.state.originJet k| ≤ (Ke * δ) * J :=
          mul_le_mul hs hk (abs_nonneg _) (by positivity)
      _ ≤ E * δ := by rw [hE]; nlinarith [mul_nonneg hKe hδ0.le]
  have hf := hfar (by linarith) hpE hsE hjE i
  have hT := hts ν (h1a.trans hν) δ (hδν νa (by linarith) h1a) S t ht
  have hsA : |rescaledStrain c (strainStream (streamStrain ψ))| ≤ A := by
    rw [rescaledStrain_strainStream]
    have := hT.abs_coeff_le
    rwa [abs_neg] at this
  have htl := htail (ν := ν) (c := c) (φ := strainStream (streamStrain ψ))
    (show (2 : ℝ) ≤ ν by linarith) hT hsA i
  -- the split on the quadrant: the corrected nonlocal part is the sum of the three parts
  have hsum := (hn.add hf).add htl
  refine (hsum.congr fun x hx ↦ ?_).mono ?_
  · have hxH : x ∈ upperHalfPlane := hx.2
    have hu : (∀ j, DifferentiableAt ℝ (fun z ↦ rescaledVelocity c φ₂ z j) x) ∨
        2 * ν < ‖x‖ := by
      rcases le_or_gt ‖x‖ (2 * ν) with h2 | h2
      · left
        refine differentiableAt_rescaledVelocity_apply hφ.contDiff ?_
        have h1 := (le_abs_self (x 1)).trans ((abs_apply_le_norm x 1).trans h2)
        have : c * x 1 ≤ c * (1 + S.support t) * 2 := by nlinarith
        unfold radius; nlinarith
      · exact Or.inr h2
    have e := correctedNonlocalDifference_component_eq_add hP hχ hν0 hψ.contDiffOn hxH hu i
    have hz : (1 - radialCutoff (1 / 2) x) *
        (couplingTail P χ ν c (strainStream (streamStrain ψ)) ψ).component i x =
        (couplingTail P χ ν c (strainStream (streamStrain ψ)) ψ).component i x := by
      rcases lt_or_ge ‖x‖ 1 with h1 | h1
      · rw [couplingTail_component_eq_zero hχ hν0 hxH (by linarith) i, mul_zero]
      · rw [SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm (by norm_num)
          (by linarith), sub_zero, one_mul]
    rw [← hz, e]
    ring
  · have hνγ : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
    have hr : ν ^ (-(1 / 32) : ℝ) ≤ ν ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_le hν1 (by linarith)
    have h1 : Kn * δ ≤ Kn * (δ + ν ^ (-γ)) := mul_le_mul_of_nonneg_left (by linarith) hKn
    have h2 : Kf * (E * δ) ≤ Kf * E * (δ + ν ^ (-γ)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : Kt * A * ν ^ (-(1 / 32) : ℝ) ≤ Kt * A * (δ + ν ^ (-γ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc Kn * δ + Kf * (E * δ) + Kt * A * ν ^ (-(1 / 32) : ℝ)
        ≤ Kn * (δ + ν ^ (-γ)) + Kf * E * (δ + ν ^ (-γ)) + Kt * A * (δ + ν ^ (-γ)) :=
          add_le_add (add_le_add h1 h2) h3
      _ = (Kn + Kf * E + Kt * A) * (δ + ν ^ (-γ)) := by ring

end Nonlocal


/-! ### The field `finiteRank` -/

section FiniteRank

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ} {ν₂ : ℝ}

/-- **The finite-rank comparison** (the field `finiteRank` of the inner comparisons, Part I,
Section 6.4.9): from `P.Spec`, the certificate bundle and the vorticity budgets of the modes, for
`γ ≤ 1/32` there are `K` and `ν₁` such that at every time of the bootstrap premise with `ν ≥ ν₁`
and `δ ≤ ν₁⁻¹` the jet-corrected difference of the Euler and the Boussinesq linearizations on the
finite-rank part `Ŵ₂` is `K (δ + ν^{-γ})`-bounded in every `Xᵢ`. With it the operators on `Ŵ₂` in
the Euler equation of `W₁` are the Boussinesq ones up to an error that the margins of the
bootstrap absorb. Proof: the bounds of the corrected local and nonlocal parts give
`FiniteRankDifferenceBounds`, and `FiniteRankDifferenceBounds.finiteRank` applies. -/
theorem exists_finiteRankComparison (hP : P.Spec) (C : Certificates P D B) {b : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D b) {γ : ℝ} (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 0 < ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ i,
        IsComponentBounded ν i
          ((jetCorrected (rescaledLinearization P (truncatedProfile P χ ν) (S.scale t)
              (S.profileStream t) (fun y ↦ S.stream t y - S.remainderStream t y)
              (S.finiteRankPart P D χ ν t) -
            P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t))).component i)
          (K * (δ + ν ^ (-γ))) := by
  obtain ⟨KL, νL, hKL, hνL, hloc⟩ :=
    SplitHistory.exists_isComponentBounded_correctedLocalDifference (χ := χ) (ν₂ := ν₂) hP C hγ
  obtain ⟨KN, νN, hKN, hνN, hnl⟩ :=
    SplitHistory.exists_isComponentBounded_correctedNonlocalDifference (χ := χ) (ν₂ := ν₂) hP C
      hV hγ
  have hσ : ∀ {ν δ : ℝ} {S : SplitHistory} {t : ℝ}, 1 ≤ ν →
      S.IsBootstrapTime P D χ ν B ν₂ δ t → 0 ≤ δ + ν ^ (-γ) := fun hν ht ↦
    add_nonneg ht.history.toIsSupportedHistory.delta_pos.le
      (Real.rpow_nonneg (by linarith) _)
  have H : FiniteRankDifferenceBounds P D B χ ν₂ (KL + KN) (max νL νN) γ :=
    { localPart := fun ν hν δ hδ S t ht i ↦
        (hloc ν ((le_max_left _ _).trans hν) δ
          (hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))) S t ht i).mono
          (mul_le_mul_of_nonneg_right (by linarith)
            (hσ (hνL.trans ((le_max_left _ _).trans hν)) ht))
      nonlocalPart := fun ν hν δ hδ S t ht i ↦
        (hnl ν ((le_max_right _ _).trans hν) δ
          (hδ.trans (inv_anti₀ (by linarith) (le_max_right _ _))) S t ht i).mono
          (mul_le_mul_of_nonneg_right (by linarith)
            (hσ (hνN.trans ((le_max_right _ _).trans hν)) ht)) }
  obtain ⟨K', ν₁', hK', hν₁', h⟩ := H.finiteRank hP C (by positivity) (le_max_of_le_left hνL)
  exact ⟨K', ν₁', hK', by linarith, h⟩

end FiniteRank

end Euler.BoundaryBlowup
