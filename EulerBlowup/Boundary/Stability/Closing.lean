/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.InteriorObservation
public import EulerBlowup.Boundary.Stability.GlobalExistence
public import EulerBlowup.Boundary.Stability.GlobalSolution
public import EulerBlowup.Boundary.Stability.HolderBound
public import EulerBlowup.Boundary.Stability.WallHistory
public import EulerBlowup.Boundary.Stability.Continuity
public import EulerBlowup.Boundary.LocalTheory.WellPosedness
public import EulerBlowup.Boundary.Stability.InnerInputs
public import EulerBlowup.Boundary.Stability.SplitConstruction

/-!
# The closing of the Euler bootstrap

## Motivation

The energy estimate of the Euler bootstrap holds for solutions that satisfy two assumptions on
their support and on the flow through a circle up to a horizon. Why does the solution from data
near the truncated profile satisfy them at all times, exist for all rescaled times and stay near
the profile? This module closes the bootstrap and proves the stability of Part I, Theorem 5 from
the bundle (steps 4 and 5 of the Euler outline, questions `bb-steps` and `bb-euler`).

## The idea

Chen and Hou, Part I, Section 6.5. Take admissible data near the truncated profile whose support
reaches the radius `ν`, and a small initial scale `C₀`. The energy estimate is known for
bootstrap histories: solutions with Assumption 1' (the scale times the support size is small)
and Assumption 2 (the transport field points outward on the circle `|x| = ν/2`) up to a horizon.
The closing shows that the solution from the data is a bootstrap history on every horizon of its
life span, and that the life span is infinite. The ingredients:

* the local theory after the normalization (`exists_isRescaledSolutionOn` with
  `wallWellPosedness`), with `∂ₓω₀(0) = ω̄_x(0) ≠ 0` and `c_l = c̄_l` by the initial jet matching;
* the history `wallHistory` of the rescaling, which is admissible (`isAdmissible_wallHistory`);
* the persistence of Assumptions 1' and 2 (`forall_isSupportSmall_and_isOutgoing`), a continuity
  argument in time with the margins of the support control at the scale `C₀`, the outward flow
  `c̄_l ν²/8` on the circle `|x| = ν/2` and the continuity lemmas of `Continuity.lean`;
* at every time the bootstrap history with that horizon, the energy estimate
  (`BootstrapEstimates` through `exists_modifiedEnergy₄_lt_of_certificates`), the rate (6.112) and
  the closeness to the profile (`Conclusions.lean`);
* global existence by the continuation alternative (`eq_top_of_forall_near`): a finite life span
  would contradict the bounds that hold at every time.

`exists_closing_parameters` is the part of the choice (6.113) of `ν` and `δ` that the closing
adds to the bootstrap: `ν ≥ 2`, `A ν^(1 - δ_u) ≤ c̄_l ν / 4` and `C₂ (δ + ν^{-γ}) < 29 E_*`. The
first inequality makes the sublinear velocity smaller than the stretching `c̄_l x` on the
circle, the second turns the rate estimate into `|c_ω - c̄_ω,2D| < 100 E_*` with room `10 E_*`
for the centring error `|ū_x(0) - c_ω(ω̄)| ≤ K (C₀ ν + ν^{-1/3})` of the rate
`c̄_ω = c̄_l/2 + ū_x(0)` at the initial scale; a larger `ν` and a smaller bound of `C₀` keep it
below `10 E_*`, so that `|c_ω - c̄_ω| < 100 E_*` too.

## Main results

* `exists_isGlobalWallSolution`: the closing for one datum. With the estimates of the bootstrap
  as hypotheses, the normalized rescaling of the solution of the physical system near the wall
  is global and stays near the truncated profile (all admissible data near the profile whose
  support reaches `ν`, all initial scales with the stated smallness).
* `exists_closing_of_certificates`: from the bundle, the cylinder bound, `BootstrapEstimates`
  and `ClosingEstimates` there is `ν₀ ≥ 2` such that for every `ν ≥ ν₀` and every `S₀ ≥ ν`
  there is `ε > 0` such that the conclusion holds at every initial scale below `ε` (all
  profiles, data and budgets with the hypotheses, all truncation cutoffs).
* `exists_stabilityAt_of_certificates`: the stability of Part I, Theorem 5, `StabilityAt P χ ν`
  at every truncation radius `ν` above a threshold (all profiles, data and budgets with the
  hypotheses, all truncation cutoffs and all `ν₂ > 0`).
* `exists_closing_parameters`: the choice of `ν₀` and `δ` (all constants).
* `le_supportRadius_zero` and `supNormOn_rescaledDomain_lt`: the support size at time zero is
  between `ν` and `S₀`, and a bound `67 e + 133 E_*` with `e < E_*` on the open upper half-plane
  gives a sup norm below `200 E_*` on the rescaled domain.

## Relations

The estimates that enter are theorems of other modules of this folder:
`exists_bootstrapEstimates` (`InnerInputs.lean`), `exists_closingEstimates`
(`SplitConstruction.lean`), `exists_modifiedEnergy₄_lt_of_certificates`
(`NonlinearStability.lean`), `exists_velocityGrowth` (`SublinearVelocity.lean`),
`exists_finiteRankBound` and `exists_finiteRankLipschitz` (`FiniteRankBounds.lean`),
`exists_continuousOn_energy` (`EnergyRegularity.lean`), the persistence
`forall_isSupportSmall_and_isOutgoing` (`Persistence.lean`), the conclusions
`SplitHistory.IsBootstrapHistory.abs_vorticityRate_sub_lt` and
`SplitHistory.IsBootstrapHistory.exists_abs_perturbation_le` (`Conclusions.lean`), and
`eq_top_of_forall_near` (`GlobalExistence.lean`). The local theory is `wallWellPosedness`
(`LocalTheory/WellPosedness.lean`) with `exists_isRescaledSolutionOn`
(`Normalization/Existence.lean`).

`exists_stabilityAt_of_certificates` is `exists_closing_of_certificates` with the two estimates
proved, restated in the variables of `StabilityAt`; its control and uniqueness clauses are
`IsGlobalWallSolution.hasWallControlOn` and `IsGlobalWallSolution.isUniqueWallRescaledSolution`
(`GlobalSolution.lean`). `Blowup/FiniteTime.lean` uses it for
`stability_of_certificates` (Theorem 5 with its last sentence), and
`exists_closing_of_certificates` for the blowup (`stableCylinderBlowup_of_certificates`), because
it needs the solution of the physical system near the wall and not only the rescaled one. No
other module uses the remaining results.

## What stays open

The bundle `Certificates P D B`, `P.Spec` and `CylinderCertificates P` are hypotheses. The
threshold `ν₀` and the bound `ε` of the initial scale are not computed: they come from limits
`ν → ∞`.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common PDE.Analysis
open PDE.Hyperbolic.Transport
open HalfPlane (lifeSpan)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-- **The support size at time zero** of data whose support reaches the radius `ν` and lies in the
disk of radius `S₀`, at an initial scale `c` with `c S₀ ≤ 1/2`: `ν ≤ S̊(0) ≤ S₀`. -/
theorem le_supportRadius_zero {sol : VorticityStreamFields} {c ν S₀ : ℝ} (hc : 0 < c)
    (hS₀ : 0 ≤ S₀) (hcS : c * S₀ ≤ 1 / 2)
    (hzero : ∀ x : ℝ^2, 0 ≤ x 1 → S₀ ≤ ‖x‖ → sol.temperature x 0 = 0 ∧ sol.vorticity x 0 = 0)
    (hreach : ∀ r, 0 ≤ r → r < ν → ∃ x : ℝ^2, 0 ≤ x 1 ∧ r < ‖x‖ ∧
      (sol.vorticity x 0 ≠ 0 ∨ sol.temperature x 0 ≠ 0)) :
    ν ≤ supportRadius sol 2 c 0 ∧ supportRadius sol 2 c 0 ≤ S₀ := by
  have hadm : IsSupportedWithin sol 2 c S₀ 0 := fun x hx hxS ↦ hzero x hx.2.1 hxS
  have hbdd : BddBelow {ρ | 0 ≤ ρ ∧ IsSupportedWithin sol 2 c ρ 0} := ⟨0, fun ρ hρ ↦ hρ.1⟩
  refine ⟨le_csInf ⟨S₀, hS₀, hadm⟩ fun ρ hρ ↦ ?_, csInf_le hbdd ⟨hS₀, hadm⟩⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, hρx, hne⟩ := hreach ρ hρ.1 hlt
  have hxS : ‖x‖ < S₀ := by
    by_contra hge
    push Not at hge
    obtain ⟨h1, h2⟩ := hzero x hx hge
    rcases hne with h | h <;> contradiction
  have h0' : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le (p := 2) x 0
  have h1' : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le (p := 2) x 1
  have hS1 : S₀ ≤ 1 / (2 * c) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hcell : x ∈ cell 2 c := by
    refine ⟨?_, hx, ?_⟩
    · have : 2 / (2 * c) = 1 / c := by field_simp
      rw [this]
      have : 1 / (2 * c) ≤ 1 / c := by
        rw [div_le_div_iff₀ (by positivity) hc]; linarith
      linarith
    · have : 1 / (2 * c) ≤ 1 / c := by
        rw [div_le_div_iff₀ (by positivity) hc]; linarith
      linarith [(le_abs_self (x 1)).trans h1']
  obtain ⟨h1, h2⟩ := hρ.2 hcell hρx.le
  rcases hne with h | h <;> contradiction

/-- **The parameters of the closing**: for every `b > 0` there are `ν₀ ≥ N`, `ν₀ ≥ 2`, and
`δ ∈ (0, δ₀]` such that `A ν^(1 - δ_u) ≤ c ν / 4` and `C₂ (δ + ν^{-γ}) < b` for all `ν ≥ ν₀`. This
is the part of the choice (6.113) that the closing adds: the first inequality gives the outward
flow on the circle `|x| = ν/2`, the second (with `b = 29 E_*`) leaves room in the rate bound
`100 E_*` about `c̄_ω` for the centring error `|ū_x(0) - c_ω(ω̄)|`. Proof: `ν^{δ_u} → ∞` and
`ν^{-γ} → 0` as `ν → ∞`, and `δ` is taken below `(b/2) / (|C₂| + 1)`. -/
theorem exists_closing_parameters {c A δu C₂ γ N δ₀ b : ℝ} (hc : 0 < c) (hδu : 0 < δu)
    (hγ : 0 < γ) (hδ₀ : 0 < δ₀) (hb : 0 < b) :
    ∃ ν₀ δ : ℝ, N ≤ ν₀ ∧ 2 ≤ ν₀ ∧ 0 < δ ∧ δ ≤ δ₀ ∧ ∀ ν, ν₀ ≤ ν →
      A * ν ^ (1 - δu) ≤ c * ν / 4 ∧ C₂ * (δ + ν ^ (-γ)) < b := by
  -- the growth condition: ν^δu ≥ 4 A / c
  have h₁ : ∀ᶠ ν : ℝ in atTop, 4 * A / c ≤ ν ^ δu :=
    (tendsto_rpow_atTop hδu).eventually_ge_atTop _
  have h₂ : ∀ᶠ ν : ℝ in atTop, |C₂| * ν ^ (-γ) < b / 2 := by
    have h := (tendsto_rpow_neg_atTop hγ).const_mul |C₂|
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (half_pos hb))
  obtain ⟨N', hN'⟩ := eventually_atTop.mp (h₁.and h₂)
  set δ := min δ₀ (b / 2 / (|C₂| + 1)) with hδ
  have hδpos : 0 < δ := lt_min hδ₀ (div_pos (half_pos hb) (by positivity))
  refine ⟨max (max N 2) N', δ, (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), hδpos, min_le_left _ _, fun ν hν ↦ ?_⟩
  have hν2 : 2 ≤ ν := ((le_max_right _ _).trans (le_max_left _ _)).trans hν
  obtain ⟨hA', hC'⟩ := hN' ν ((le_max_right _ _).trans hν)
  have hνpos : 0 < ν := by linarith
  refine ⟨?_, ?_⟩
  · -- A ν^(1-δu) = A ν / ν^δu ≤ c ν / 4
    have hsplit : ν ^ (1 - δu) = ν / ν ^ δu := by
      rw [Real.rpow_sub hνpos, Real.rpow_one]
    have hpow : 0 < ν ^ δu := Real.rpow_pos_of_pos hνpos _
    rw [hsplit, mul_div_assoc', div_le_div_iff₀ hpow (by norm_num)]
    rw [div_le_iff₀ hc] at hA'
    nlinarith
  · have hδC : |C₂| * δ ≤ b / 2 * (|C₂| / (|C₂| + 1)) := by
      have : δ ≤ b / 2 / (|C₂| + 1) := min_le_right _ _
      calc |C₂| * δ ≤ |C₂| * (b / 2 / (|C₂| + 1)) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = b / 2 * (|C₂| / (|C₂| + 1)) := by ring
    have hfrac : |C₂| / (|C₂| + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hpos : 0 ≤ δ + ν ^ (-γ) := add_nonneg hδpos.le (Real.rpow_nonneg hνpos.le _)
    calc C₂ * (δ + ν ^ (-γ)) ≤ |C₂| * (δ + ν ^ (-γ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hpos
      _ = |C₂| * δ + |C₂| * ν ^ (-γ) := by ring
      _ < b / 2 + b / 2 := by nlinarith
      _ = b := by ring

/-- The sup norm on the rescaled domain is below `200 E_*` when the function is bounded by
`67 e + 133 E_*` on the open upper half-plane with `e < E_*`. -/
theorem supNormOn_rescaledDomain_lt {f : ℝ^2 → ℝ} {c e : ℝ} (he : e < energyThreshold)
    (hf : ∀ x ∈ upperHalfPlane, |f x| ≤ 67 * e + 133 * energyThreshold) :
    supNormOn (rescaledDomain c) f < ENNReal.ofReal (200 * energyThreshold) := by
  refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ ?_) ((ENNReal.ofReal_lt_ofReal_iff (by
    norm_num [energyThreshold])).2 (show 67 * e + 133 * (energyThreshold : ℝ) <
      200 * energyThreshold by linarith))
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hf x hx.2.1)

/-- The constant of the support control: for `0 ≤ s ≤ S₀`, the bound
`((1 + S₀)^δu + a)^(1/δu) C₀ ≤ m/2` gives the same bound with `s` in place of `S₀`, and
`C₀ (1 + s) ≤ m/2`. -/
private theorem support_control_constant_le {s S₀ δu a C₀ m : ℝ} (hs : 0 ≤ s) (hsS : s ≤ S₀)
    (hδu : 0 < δu) (ha : 0 ≤ a) (hC₀ : 0 < C₀)
    (hK : ((1 + S₀) ^ δu + a) ^ (1 / δu) * C₀ ≤ m / 2) :
    ((1 + s) ^ δu + a) ^ (1 / δu) * C₀ ≤ m / 2 ∧ C₀ * (1 + s) ≤ m / 2 := by
  have hKmono : ((1 + s) ^ δu + a) ^ (1 / δu) ≤ ((1 + S₀) ^ δu + a) ^ (1 / δu) := by
    have h1 : (1 + s) ^ δu ≤ (1 + S₀) ^ δu :=
      Real.rpow_le_rpow (by linarith) (by linarith) hδu.le
    exact Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (by linarith) _) ha) (by linarith)
      (one_div_nonneg.2 hδu.le)
  have hKge : 1 + S₀ ≤ ((1 + S₀) ^ δu + a) ^ (1 / δu) := by
    have hb : 0 ≤ 1 + S₀ := by linarith
    calc 1 + S₀ = ((1 + S₀) ^ δu) ^ (1 / δu) := by
          rw [← Real.rpow_mul hb, mul_one_div_cancel hδu.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hb _) (by linarith)
          (one_div_nonneg.2 hδu.le)
  refine ⟨(mul_le_mul_of_nonneg_right hKmono hC₀.le).trans hK, ?_⟩
  calc C₀ * (1 + s) ≤ C₀ * (1 + S₀) := mul_le_mul_of_nonneg_left (by linarith) hC₀.le
    _ ≤ ((1 + S₀) ^ δu + a) ^ (1 / δu) * C₀ :=
      (mul_comm C₀ (1 + S₀)).trans_le (mul_le_mul_of_nonneg_right hKge hC₀.le)
    _ ≤ m / 2 := hK

/-- The support of the history of the normalized rescaling at time zero lies between `ν` and
`S₀`: the data vanish outside the radius `S₀` and reach the radius `ν`. -/
private theorem wallHistory_support_zero {P : FrozenProfile} {χ : ℝ → ℝ} {ν C₀ S₀ : ℝ}
    {Q : VorticityStreamFields} {J : Set ℝ} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ}
    (hC₀ : 0 < C₀) (hS₀1 : 1 ≤ S₀) (hS : C₀ * S₀ < 1 / 16)
    (hd : IsAdmissibleData ν S₀ k α ω₀ θ₀)
    (hreach : ∀ r, 0 ≤ r → r < ν → ∃ x : ℝ^2, 0 ≤ x 1 ∧ r < ‖x‖ ∧ (ω₀ x ≠ 0 ∨ θ₀ x ≠ 0))
    (hinit : HasInitialData (wallRescaledSolution Q J C₀) ω₀ θ₀)
    (hC0 : (wallRescaling Q J C₀).spatialScale 0 = C₀) :
    ν ≤ (wallHistory P χ ν Q J C₀).support 0 ∧ (wallHistory P χ ν Q J C₀).support 0 ≤ S₀ := by
  set sol := wallRescaledSolution Q J C₀ with hsol
  set Dr := wallRescaling Q J C₀ with hDr
  have hzero0 : ∀ x : ℝ^2, 0 ≤ x 1 → S₀ ≤ ‖x‖ →
      sol.temperature x 0 = 0 ∧ sol.vorticity x 0 = 0 := fun x hx hxS ↦ by
    rw [(hinit x hx).1, (hinit x hx).2]
    exact ⟨(hd.support.2 x hx hxS).2, (hd.support.2 x hx hxS).1⟩
  have hreach' : ∀ r, 0 ≤ r → r < ν → ∃ x : ℝ^2, 0 ≤ x 1 ∧ r < ‖x‖ ∧
      (sol.vorticity x 0 ≠ 0 ∨ sol.temperature x 0 ≠ 0) := fun r hr hrν ↦ by
    obtain ⟨x, hx, hrx, hne⟩ := hreach r hr hrν
    refine ⟨x, hx, hrx, ?_⟩
    rw [(hinit x hx).1, (hinit x hx).2]
    exact hne
  obtain ⟨hνR, hRS⟩ := le_supportRadius_zero (sol := sol) hC₀ (by linarith)
    (hS.le.trans (by norm_num)) hzero0 hreach'
  have hSup0 : (wallHistory P χ ν Q J C₀).support 0 = max (supportRadius sol 2 C₀ 0) 1 := by
    change max (max (supportRadius sol 2 (Dr.spatialScale 0) 0)
      (supportRadius sol 2 (Dr.spatialScale 0) 0)) 1 = _
    rw [max_self, hC0]
  rw [hSup0]
  exact ⟨hνR.trans (le_max_left _ _), max_le hRS hS₀1⟩

/-- Assumption 2 for the history of the normalized rescaling is open and closed in time: it
persists for a short time after a time where it holds, and a margin `μ` of the flow on the circle
`|x| = ν/2` before a positive time `t₀` gives it at `t₀`. On the circle the flow of the history is
the flow written with the particle field. -/
private theorem wallHistory_isOutgoing_open_closed {P : FrozenProfile} {χ : ℝ → ℝ} {ν C₀ μ : ℝ}
    {Q : VorticityStreamFields} {v : ℝ → ℝ^2 → ℝ^2} {Tp T : ℝ≥0∞} {J : Set ℝ}
    (hset : IsWallNormalizationSetting Q v Tp J) (hC₀ : 0 < C₀) (hν0 : 0 < ν) (hμ : 0 < μ)
    (h8 : 8 * C₀ * ν ≤ 1) (hlife : lifeSpan T = wallRescaledTimes Q J ∩ Ici 0)
    (hscale : ∀ σ ∈ lifeSpan T, (wallRescaling Q J C₀).spatialScale σ ≤ C₀)
    (hclσ : ∀ σ ∈ lifeSpan T, (wallRescaling Q J C₀).spatialRate σ = P.spatialRate) :
    (∀ t₀ ∈ lifeSpan T, (wallHistory P χ ν Q J C₀).IsOutgoing ν t₀ →
      ∃ h > 0, ∀ t ∈ Ico t₀ (t₀ + h), t ∈ lifeSpan T →
        (wallHistory P χ ν Q J C₀).IsOutgoing ν t) ∧
    (∀ t₀ ∈ lifeSpan T, 0 < t₀ →
      (∀ t ∈ Ico 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ = ν / 2 →
        μ ≤ (wallHistory P χ ν Q J C₀).outflow t x) →
      (wallHistory P χ ν Q J C₀).IsOutgoing ν t₀) := by
  set S := wallHistory P χ ν Q J C₀ with hSdef
  set Dr := wallRescaling Q J C₀ with hDr
  set sol := wallRescaledSolution Q J C₀ with hsol
  have hmem {σ : ℝ} (hσ : σ ∈ lifeSpan T) : σ ∈ wallRescaledTimes Q J ∩ Ici 0 := hlife ▸ hσ
  have heqo : ∀ t ∈ lifeSpan T, ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ = ν / 2 →
      S.outflow t x = wallOutflow Q v J C₀ P.spatialRate t x := fun t ht x hx hxν ↦ by
    have h2 : 2 * Dr.spatialScale t * ν < 1 := by
      have := mul_le_mul_of_nonneg_right (hscale t ht) hν0.le
      linarith
    have hS : S.outflow t x = (P.spatialRate * x 0 + rescaledVelocity (Dr.spatialScale t)
          (fun q ↦ sol.streamFunction q t) x 0) * x 0 +
        (P.spatialRate * x 1 + rescaledVelocity (Dr.spatialScale t)
          (fun q ↦ sol.streamFunction q t) x 1) * x 1 := by
      unfold SplitHistory.outflow
      rw [show S.cl t = P.spatialRate from hclσ t ht]
      rfl
    rw [hS]
    exact hset.outflow_eq_outflowField hC₀ (c := P.spatialRate) (hmem ht) h2 hx hxν
  refine ⟨fun t₀ ht₀ hout₀ ↦ ?_, fun t₀ ht₀ hpos hμt ↦ ?_⟩
  · obtain ⟨h₀, hh₀, hpos⟩ := hset.exists_forall_outflowField_pos hC₀ (hmem ht₀)
      fun x hx hxν ↦ (heqo t₀ ht₀ x hx hxν) ▸ (S.isOutgoing_iff ν t₀).1 hout₀ x hx hxν
    exact ⟨h₀, hh₀, fun t ht htl ↦ (S.isOutgoing_iff ν t).2 fun x hx hxν ↦
      (heqo t htl x hx hxν) ▸ hpos t ht x hx hxν⟩
  · refine (S.isOutgoing_iff ν t₀).2 fun x hx hxν ↦ ?_
    have hsubl : ∀ t ∈ Ico 0 t₀, t ∈ lifeSpan T := fun t ht ↦
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt ht₀.2⟩
    have := hset.le_outflowField_of_forall_lt hC₀ (hmem ht₀) hpos
      (fun t ht y hy hyν ↦ (heqo t (hsubl t ht) y hy hyν) ▸ hμt t ht y hy hyν) hx hxν
    rw [heqo t₀ ht₀ x hx hxν]
    linarith

/-- On a ball of radius `R` in the quadrant, the vorticity perturbation of every bootstrap history
with horizon in `[0, τ]` is `1/2`-Hölder at its horizon, with a constant independent of the
history: the remainder `ω₁` by the energy and the finite-rank part by its Lipschitz bound. -/
private theorem exists_holder_perturbation_omega {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} {χ : ℝ → ℝ} {ν₂ νG ν δ : ℝ} (hLip : FiniteRankLipschitz P D B χ ν₂ νG)
    (hGν : νG ≤ ν)
    (hGδ : δ ≤ νG⁻¹)
    (hEc : ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ →
      ContinuousOn (S.energy P χ ν) (Icc 0 S.horizon))
    (hboot : ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ → ∀ t ∈ Icc 0 S.horizon,
      S.energy P χ ν t < ENNReal.ofReal energyThreshold ∧
        ∀ k, |S.nonlinearCoefficient P χ ν k t| < B.scalar.nonlinearModeBound k)
    {R : ℝ} (hR : 0 < R) (τ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ →
      0 ≤ S.horizon → S.horizon ≤ τ → ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ R → ‖z‖ ≤ R →
        |(S.perturbation P χ ν S.horizon).omega x - (S.perturbation P χ ν S.horizon).omega z| ≤
          M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨CH, hCH, hHold⟩ := exists_abs_omega_sub_le_of_modifiedEnergy₄ hR
  obtain ⟨L, hL0, hL⟩ := hLip R τ
  have hE0 : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  refine ⟨CH * energyThreshold + L * √(2 * R), by positivity, ?_⟩
  intro S hS hσ0 hστ x hx z hz hxR hzR
  set σ := S.horizon with hσdef
  have hσI : σ ∈ Icc 0 S.horizon := ⟨hσ0, le_rfl⟩
  have hEcS := hEc S hS
  have hrun : runningMax (S.energy P χ ν) σ < ENNReal.ofReal energyThreshold :=
    runningMax_lt hσ0 (hEcS.mono (Icc_subset_Icc_right le_rfl))
      fun s hs ↦ (hboot S hS s ⟨hs.1, hs.2⟩).1
  have hlip := hL ν hGν δ hGδ S hS.toIsSupportedHistory σ hσI hστ hrun
    fun s hs ↦ (hboot S hS s ⟨hs.1, hs.2.le⟩).2
  have hEt := (hboot S hS σ hσI).1
  have htop : S.energy P χ ν σ ≠ ⊤ := (hEt.trans ENNReal.ofReal_lt_top).ne
  have he0 : 0 ≤ (S.energy P χ ν σ).toReal := ENNReal.toReal_nonneg
  have heE : (S.energy P χ ν σ).toReal < energyThreshold :=
    ENNReal.toReal_lt_of_lt_ofReal hEt
  have hle : modifiedEnergy₄ ν (S.remainder σ) (S.perturbation P χ ν σ) ≤
      ENNReal.ofReal (S.energy P χ ν σ).toReal := (ENNReal.ofReal_toReal htop).ge
  have h1 := hHold ν _ (S.remainder σ) (S.perturbation P χ ν σ) he0 hle x hx z hz hxR hzR
  have hxz : ‖x - z‖ ≤ 2 * R := by
    have := norm_sub_le x z
    linarith
  have h2 : |(S.finiteRankPart P D χ ν σ).omega x - (S.finiteRankPart P D χ ν σ).omega z| ≤
      L * √(2 * R) * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    (hlip x z hxR hzR).trans (mul_norm_le_mul_sqrt_mul_rpow hL0 hxz)
  have hdx := hS.split.perturbation_component_eq hσI 0 x
  have hdz := hS.split.perturbation_component_eq hσI 0 z
  simp only [PerturbationState.component_zero] at hdx hdz
  rw [hdx, hdz]
  have heq : (S.remainder σ).omega x + (S.finiteRankPart P D χ ν σ).omega x -
      ((S.remainder σ).omega z + (S.finiteRankPart P D χ ν σ).omega z) =
      ((S.remainder σ).omega x - (S.remainder σ).omega z) +
        ((S.finiteRankPart P D χ ν σ).omega x - (S.finiteRankPart P D χ ν σ).omega z) := by
    ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  have h1' : CH * (S.energy P χ ν σ).toReal * ‖x - z‖ ^ (1 / 2 : ℝ) ≤
      CH * energyThreshold * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heE.le hCH)
      (Real.rpow_nonneg (norm_nonneg _) _)
  rw [add_mul]
  exact add_le_add (h1.trans h1') h2

/-- On every horizon of an admissible history, persistence of the two support assumptions
turns the split supplied by the closing estimate into a bootstrap history. -/
private theorem exists_bootstrapHistory_withSplit {P : FrozenProfile} {D : FiniteRankData}
    {χ : ℝ → ℝ} {ν ν₁ ν₂ δ S₀ : ℝ} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ}
    {S : SplitHistory} {T : ℝ≥0∞} (E : ClosingEstimates P D χ ν₂ ν₁) (hν : ν₁ ≤ ν)
    (hδν : δ ≤ ν₁⁻¹) (hadm : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T) (hsupp0 : ν ≤ S.support 0)
    (hpers : ∀ t ∈ lifeSpan T, S.IsSupportSmall ν₂ δ t ∧ S.IsOutgoing ν t)
    (t : ℝ) (ht : t ∈ lifeSpan T) : ∃ W₁ : ℝ → PerturbationState, ∃ φ₁ ψ₂ : ℝ → ℝ^2 → ℝ,
      (S.withSplit t W₁ φ₁ ψ₂).IsBootstrapHistory P D χ ν ν₂ δ := by
  have hA1 : ∀ s ∈ Icc 0 t, S.IsSupportSmall ν₂ δ s := fun s hs ↦
    (hpers s (HalfPlane.Icc_subset_lifeSpan ht hs)).1
  have hA2 : ∀ s ∈ Icc 0 t, S.IsOutgoing ν s := fun s hs ↦
    (hpers s (HalfPlane.Icc_subset_lifeSpan ht hs)).2
  obtain ⟨W₁, φ₁, ψ₂, hsplit⟩ := E.split ν hν δ hδν (S.withSplit t S.remainder
    S.remainderStream S.modeStream) S₀ k α ω₀ θ₀ T (hadm.withSplit _ _ _ _) ht hsupp0 hA1
  exact ⟨W₁, φ₁, ψ₂,
    { admissible := ⟨S₀, k, α, ω₀, θ₀, T, hadm.withSplit _ _ _ _, ht⟩
      split := hsplit
      support_ge := hsupp0
      support := hA1
      outgoing := hA2 }⟩

/-- When the scaled support is small, the observation circle lies inside the region of the
velocity growth estimate. -/
private theorem circle_lt_velocity_radius {scale support ν : ℝ} (positive : 0 < scale)
    (reaches : ν ≤ support) (small : scale * (1 + support) < 1 / 4 ^ 6) :
    ν / 2 < 2 / 4 ^ 5 / scale := by
  have bound : scale * ν ≤ scale * (1 + support) :=
    mul_le_mul_of_nonneg_left (by linarith) positive.le
  rw [lt_div_iff₀ positive]
  linarith [mul_comm scale ν]

/-- The budget reserved for centring absorbs the difference between the profile strain and
the strain of the truncated stream at the initial scale. -/
private theorem profile_rate_lt_of_room {rate centre spatial strain stream room cap : ℝ}
    (eqn : centre = spatial / 2 + strain) (hroom : |rate - centre| + room < cap)
    (hstream : |stream - strain| ≤ room) : |rate - (spatial / 2 + stream)| < cap := by
  obtain ⟨hsl, hsr⟩ := abs_le.mp hstream
  obtain ⟨hrl, hrr⟩ := abs_lt.mp (show |rate - centre| < cap - room by linarith)
  rw [abs_lt]
  constructor <;> linarith

/-- **The closing for one datum** (Part I, Section 6.5): for `ν`, `δ` as in the parameter choice,
with `E_{4,m}` continuous on the horizon of every bootstrap history, admissible data near the
truncated profile whose support reaches the radius `ν`, and an initial scale `C₀` with
`32 C₀ S₀ ≤ 1` and the support control constant times `C₀` at most `min(δ, ν₂, 4⁻⁶)/2`, the
normalized rescaling of the solution of the physical system is a global solution near the
truncated profile. The room `b` is a bound of the centring error `|ū_x(0) - c_ω(ω̄)|` of the
rescaled streams `Ψ̄` of `ω̄₀` at `C₀`, with `C₂ (δ + ν^{-γ}) + b ≤ 39 E_*`. The estimates of the
bootstrap are hypotheses here (the split, the rate estimate, the sublinear growth of the
velocity, the bounds of `Ŵ₂`, the continuity of the energy and the energy estimate on bootstrap
histories), so the statement isolates the continuity argument in time. Proof: the local solution
after the normalization gives an admissible history; Assumptions 1' and 2 persist on its life
span; at every time the history with that horizon is a bootstrap history, which gives the rate
bound `|c_ω - c̄_ω,2D| < C₂ (δ + ν^{-γ}) + 61 E_*` (hence both rates within `100 E_*`, since
`c̄_ω,2D = c̄_l/2 + c_ω(ω̄)`) and the closeness; a finite life span would then contradict the
continuation alternative. -/
theorem exists_isGlobalWallSolution {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (hP : P.Spec) (hcl : 0 < P.spatialRate) {χ : ℝ → ℝ} (hχ : IsTruncationCutoff χ)
    {ν₂ C₂ ν₁ νR νG γ A δu : ℝ} (E : ClosingEstimates P D χ ν₂ ν₁)
    (hR : RateEstimate P D B χ ν₂ C₂ νR γ) (hG : VelocityGrowth P D B χ ν₂ νG A δu) (hA : 0 ≤ A)
    (hδu : δu ∈ Ioo 0 1) (hF : FiniteRankBound P D B χ ν₂ νG)
    (hLip : FiniteRankLipschitz P D B χ ν₂ νG)
    {ν δ : ℝ} (hν : ν₁ ≤ ν) (hν2 : 2 ≤ ν) (hδν : δ ≤ ν₁⁻¹) (hRν : νR ≤ ν) (hRδ : δ ≤ νR⁻¹)
    (hGν : νG ≤ ν) (hGδ : δ ≤ νG⁻¹)
    (hEc : ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ →
      ContinuousOn (S.energy P χ ν) (Icc 0 S.horizon))
    (hboot : ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ → ∀ t ∈ Icc 0 S.horizon,
      S.energy P χ ν t < ENNReal.ofReal energyThreshold ∧
        ∀ k, |S.nonlinearCoefficient P χ ν k t| < B.scalar.nonlinearModeBound k)
    (hout : A * ν ^ (1 - δu) ≤ P.spatialRate * ν / 4)
    {b : ℝ} (hC₂ : C₂ * (δ + ν ^ (-γ)) + b ≤ 39 * (energyThreshold : ℝ)) (hb : 0 ≤ b)
    (hm : 0 < min δ (min ν₂ (1 / 4 ^ 6)))
    {S₀ : ℝ} (hS₀ : ν ≤ S₀) {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} (hk : 5 ≤ k) (hα : 0 < α)
    (hα1 : α < 1) (hd : IsAdmissibleData ν S₀ k α ω₀ θ₀)
    (hreach : ∀ r, 0 ≤ r → r < ν → ∃ x : ℝ^2, 0 ≤ x 1 ∧ r < ‖x‖ ∧ (ω₀ x ≠ 0 ∨ θ₀ x ≠ 0))
    (hE : modifiedEnergy ν (PerturbationState.ofScalars
      (fun x ↦ ω₀ x - (truncatedProfile P χ ν).1 x)
      (fun x ↦ θ₀ x - (truncatedProfile P χ ν).2 x)) < ENNReal.ofReal energyThreshold)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hC₀S : 32 * C₀ * S₀ ≤ 1)
    (hK : ((1 + S₀) ^ δu + A / P.spatialRate) ^ (1 / δu) * C₀ ≤
      min δ (min ν₂ (1 / 4 ^ 6)) / 2)
    (hcentre : ∀ Ψ : ℝ^2 → ℝ, IsRescaledStream C₀ (truncatedProfile P χ ν).1 Ψ →
      |rescaledStrain C₀ Ψ - strainAtOrigin P.vorticity| ≤ b) :
    ∃ (Q : VorticityStreamFields) (v : ℝ → ℝ^2 → ℝ^2) (Tp : ℝ≥0∞) (J : Set ℝ),
      IsGlobalWallSolution P χ ν C₀ ω₀ θ₀ Q v Tp J ∧
      HasInitialData Q (wallPhysicalData C₀ ω₀ θ₀).1 (wallPhysicalData C₀ ω₀ θ₀).2 ∧
      HasWallSlicesOn k α Q Tp ∧
      (Certificates P D B → ∃ x ∈ upperHalfPlane, ‖x‖ < ν ∧
        ∃ lower > 0, ∀ t ≥ 0, lower ≤ |(wallRescaledSolution Q J C₀).vorticity x t|) := by
  have hE0 : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  have hν0 : 0 < ν := by linarith
  have hS₀0 : 0 ≤ S₀ := by linarith
  -- the initial jets
  have hω₀C : ContDiff ℝ 2 ω₀ :=
    hd.vorticity_holder.1.of_le (by exact_mod_cast (by omega : 2 ≤ k))
  have hθ₀C : ContDiff ℝ 3 θ₀ :=
    hd.temperature_holder.1.of_le (by exact_mod_cast (by omega : 3 ≤ k + 1))
  have hEtop := hE.trans ENNReal.ofReal_lt_top
  have hjets := jets_eq_of_modifiedEnergy_lt_top hP hχ hν0 hω₀C hθ₀C hEtop
  have hω₀ne : (∂[(0 : Fin 2)] ω₀) 0 ≠ 0 := hjets.1 ▸ hP.vorticity_x_ne_zero
  have hS : C₀ * S₀ < 1 / 16 := by linarith
  -- the local solution after the normalization
  obtain ⟨Q, v, Tp, Dr, T, -, -, hinitQ, hslices, hjω, hjθ, hsym, -,
    ⟨δJ, tEnd, hset, hDr, hlife, -, -⟩, hT, -, -, -, -, -, -, -, hinit, htraces, hcontT⟩ :=
    exists_isRescaledSolutionOn wallWellPosedness (by omega) hα hα1 hC₀ hS hd.isWallData hω₀ne
  subst hDr
  set J := timeInterval (-δJ) tEnd with hJ
  set Dr := wallRescaling Q J C₀ with hDr
  set sol := wallRescaledSolution Q J C₀ with hsol
  have hinit' : HasInitialData sol ω₀ θ₀ := hinit
  have hsolr := hset.isRescaledSolutionOn hC₀
  have hmem {σ : ℝ} (hσ : σ ∈ lifeSpan T) : σ ∈ wallRescaledTimes Q J ∩ Ici 0 := hlife ▸ hσ
  have hlife' {σ : ℝ} (hσ : σ ∈ wallRescaledTimes Q J ∩ Ici 0) : σ ∈ lifeSpan T := hlife ▸ hσ
  -- the dilation rate is `c̄_l`
  have hclσ : ∀ σ ∈ lifeSpan T, Dr.spatialRate σ = P.spatialRate := fun σ hσ ↦ by
    rw [(hsolr.normalization σ (hmem hσ)).2.1]
    unfold wallRescaledSolution
    rw [(htraces σ hσ).1, (htraces σ hσ).2.1]
    exact spatialRate_eq_of_modifiedEnergy_lt_top hP hχ hν0 hω₀C hθ₀C hEtop
  have hcl' : ∀ σ ∈ wallRescaledTimes Q J ∩ Ici 0, Dr.spatialRate σ = P.spatialRate :=
    fun σ hσ ↦ hclσ σ (hlife' hσ)
  have hC0 : Dr.spatialScale 0 = C₀ := hset.spatialScale_zero C₀
  have hscale : ∀ σ ∈ lifeSpan T, Dr.spatialScale σ ≤ C₀ := fun σ hσ ↦ by
    have := hset.antitoneOn_spatialScale hC₀ hcl hcl' (hmem hσ) le_rfl hσ.1
    rwa [hC0] at this
  have h8 : 8 * C₀ * ν ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hS₀ hC₀.le
    linarith
  -- the history of the rescaling
  set S := wallHistory P χ ν Q J C₀ with hSdef
  have hadm := hset.isAdmissible_wallHistory hC₀ hP hχ hν0 hk hα hα1 hd hT hlife hinit' hclσ hE
    h8 hscale hslices hjω hjθ hsym
  -- the support at time zero
  obtain ⟨hsupp0, hS0le⟩ := wallHistory_support_zero (P := P) (χ := χ) hC₀ (by linarith) hS hd
    hreach hinit' hC0
  -- the margins
  set m := min δ (min ν₂ (1 / 4 ^ 6)) with hmdef
  have hm4 : m ≤ 1 / 4 ^ 6 := (min_le_right _ _).trans (min_le_right _ _)
  have hAc : 0 ≤ A / P.spatialRate := div_nonneg hA hcl.le
  obtain ⟨hKS, hzero'⟩ := support_control_constant_le (s := S.support 0) (by linarith) hS0le
    hδu.1 hAc hC₀ hK
  have hzero : S.scale 0 * (1 + S.support 0) ≤ m / 2 := by
    change Dr.spatialScale 0 * (1 + S.support 0) ≤ m / 2
    rw [hC0]
    exact hzero'
  -- the support control: while Assumption 1' and the velocity growth hold, `C_l (1 + S) ≤ m/2`
  have hcontrol : ∀ t₀ ∈ lifeSpan T, (∀ t ∈ Ico 0 t₀, S.IsSupportSmall ν₂ δ t) →
      (∀ t ∈ Ico 0 t₀, S.HasVelocityGrowth A δu t) →
      ∀ t ∈ Ico 0 t₀, S.scale t * (1 + S.support t) ≤ m / 2 := fun t₀ ht₀ hsmall hgr ↦
    hset.scale_mul_one_add_supportSize_le_half hC₀ hcl hcl' hA hδu.1 hm4
      hKS (hmem ht₀) hsmall hgr
  -- the outward margin `μ = c̄_l ν²/8` of the flow on the circle `|x| = ν/2`
  set μ := P.spatialRate * ν ^ 2 / 8 with hμdef
  have hμ : 0 < μ := by positivity
  have hcircle {t : ℝ} (hs : S.IsSupportSmall ν₂ δ t) (htl : t ∈ lifeSpan T) {y : ℝ^2}
      (hyν : ‖y‖ = ν / 2) : ‖y‖ < 2 / 4 ^ 5 / S.scale t := by
    rw [hyν]
    exact circle_lt_velocity_radius (hsolr.scale_pos t (hmem htl))
      (hsupp0.trans (supportSize_zero_le sol Dr.spatialScale t)) (hs.trans_le hm4)
  have hmargin : ∀ t ∈ lifeSpan T, S.HasVelocityGrowth A δu t → S.IsSupportSmall ν₂ δ t →
      ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ = ν / 2 → μ ≤ S.outflow t x := fun t ht hg hs x hx hxν ↦
    SplitHistory.le_outflow (hclσ t ht) hA hν2 hδu.2.le hout
      (fun y hy hyν ↦ hg y hy (hcircle hs ht hyν)) hx hxν
  -- Assumption 1' holds for a short time after a time with `C_l (1 + S) ≤ m/2`
  have hprop : ∀ t₀ ∈ lifeSpan T, ∃ h > 0, ∀ t₁ ∈ Icc 0 t₀, t₀ - h < t₁ →
      S.scale t₁ * (1 + S.support t₁) ≤ m / 2 →
      ∀ t ∈ Icc t₁ (t₀ + h), t ∈ lifeSpan T → S.IsSupportSmall ν₂ δ t := fun t₀ ht₀ ↦ by
    obtain ⟨h₀, hh₀, hp⟩ := hset.exists_scale_mul_lt_of_le_half hC₀ hslices hcl hcl'
      (hmem ht₀) hm
    exact ⟨h₀, hh₀, fun t₁ ht₁ h1 h2 t ht htl ↦ hp t₁ ht₁ h1 h2 t ht (hmem htl)⟩
  -- Assumption 2 is open and closed in time
  obtain ⟨hopen, hclosed⟩ := wallHistory_isOutgoing_open_closed (P := P) (χ := χ) (μ := μ) hset
    hC₀ hν0 hμ h8 hlife hscale hclσ
  -- the persistence of Assumptions 1' and 2
  have hpers := forall_isSupportSmall_and_isOutgoing hadm E hν hδν hG hGν hGδ hboot
    hEc hsupp0 hm hzero hcontrol hμ hmargin hprop
    hopen hclosed
  -- the bootstrap history with a given horizon
  have hhist := exists_bootstrapHistory_withSplit E hν hδν hadm hsupp0 hpers
  -- the conclusions at every time: the rate leaves the room `b` for the centring at `C₀`
  have hrateB : ∀ σ ∈ lifeSpan T,
      |Dr.vorticityRate σ - P.vorticityRate| + b < 100 * (energyThreshold : ℝ) := fun σ hσ ↦ by
    obtain ⟨W₁, φ₁, ψ₂, hS'⟩ := hhist σ hσ
    have h : |Dr.vorticityRate σ - P.vorticityRate| <
        C₂ * (δ + ν ^ (-γ)) + 61 * (energyThreshold : ℝ) :=
      hS'.abs_vorticityRate_sub_lt hR hRν hRδ (hEc _ hS') (hboot _ hS') ⟨hσ.1, le_rfl⟩
    linarith
  have hrateAll : ∀ σ ∈ lifeSpan T,
      |Dr.vorticityRate σ - P.vorticityRate| < 100 * (energyThreshold : ℝ) := fun σ hσ ↦ by
    linarith [hrateB σ hσ]
  -- `c̄_ω,2D = c̄_l/2 + c_ω(ω̄)`, so the centring at `c̄_l/2 + ū_x(0)` costs `|ū_x(0) - c_ω(ω̄)|`
  have hvR : P.vorticityRate = P.spatialRate / 2 + strainAtOrigin P.vorticity := by
    rw [FrozenProfile.vorticityRate, hP.strain_eq]
  have hprofileAll : ∀ σ ∈ lifeSpan T, ∀ Ψ : ℝ^2 → ℝ,
      IsRescaledStream C₀ (truncatedProfile P χ ν).1 Ψ →
      |Dr.vorticityRate σ - (P.spatialRate / 2 + rescaledStrain C₀ Ψ)| <
        100 * (energyThreshold : ℝ) := fun σ hσ Ψ hΨ ↦
    profile_rate_lt_of_room hvR (hrateB σ hσ) (hcentre Ψ hΨ)
  have hnearAll : ∀ σ ∈ lifeSpan T, ∃ e : ℝ, e < energyThreshold ∧ ∀ x ∈ upperHalfPlane,
      |sol.vorticity x σ - (truncatedProfile P χ ν).1 x| ≤ 67 * e + 133 * energyThreshold ∧
      |(∂[(0 : Fin 2)] (fun y ↦ sol.temperature y σ)) x -
        (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) x| ≤ 67 * e + 133 * energyThreshold ∧
      |(∂[(1 : Fin 2)] (fun y ↦ sol.temperature y σ)) x -
        (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x| ≤ 67 * e + 133 * energyThreshold := by
    intro σ hσ
    obtain ⟨W₁, φ₁, ψ₂, hS'⟩ := hhist σ hσ
    obtain ⟨e, -, he, hW⟩ := hS'.exists_abs_perturbation_le hF hν2 hGν hGδ (hEc _ hS')
      (hboot _ hS') ⟨hσ.1, le_rfl⟩
    obtain ⟨hωH, hθH⟩ := hadm.slices σ hσ
    obtain ⟨hodd, heven⟩ := hadm.symmetric σ hσ
    exact ⟨e, he, abs_perturbation_le_of_quadrant hP hχ hν0 hωH.1.continuous
      (hθH.1.of_le (by exact_mod_cast (by omega : 2 ≤ k + 1))) hodd heven hW⟩
  -- global existence
  have hsmallAll : ∀ σ ∈ lifeSpan T, Dr.spatialScale σ *
      (1 + supportSize sol 2 Dr.spatialScale σ) < 1 / 4 ^ 6 := fun σ hσ ↦
    ((hpers σ hσ).1).trans_le hm4
  have hTtop : T = ⊤ := by
    by_contra hT
    -- a Hölder bound of `ω - ω̄₀` on bounded sets, uniform in time on a finite life span:
    -- `ω₁` by the energy, `ω̂₂` by its Lipschitz bound
    have hholderAll : ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 ≤ M ∧ ∀ σ ∈ lifeSpan T, ∀ x ∈ quadrant,
        ∀ z ∈ quadrant, ‖x‖ ≤ R → ‖z‖ ≤ R →
          |(sol.vorticity x σ - (truncatedProfile P χ ν).1 x) -
            (sol.vorticity z σ - (truncatedProfile P χ ν).1 z)| ≤
              M * ‖x - z‖ ^ (1 / 2 : ℝ) := by
      intro R hR
      obtain ⟨M, hM, hH⟩ := exists_holder_perturbation_omega hLip hGν hGδ hEc hboot hR T.toReal
      refine ⟨M, hM, fun σ hσ x hx z hz hxR hzR ↦ ?_⟩
      have hσT := ((ENNReal.ofReal_lt_iff_lt_toReal hσ.1 hT).mp hσ.2).le
      obtain ⟨W₁, φ₁, ψ₂, hS'⟩ := hhist σ hσ
      exact hH _ hS' hσ.1 hσT x hx z hz hxR hzR
    exact hT (hset.eq_top_of_forall_near hC₀ hP hχ hν0 hlife hcontT hclσ hrateAll
      hsmallAll (fun σ hσ ↦ ⟨(hadm.symmetric σ hσ).1,
        (hadm.slices σ hσ).1.1.of_le (by exact_mod_cast (by omega : 2 ≤ k))⟩)
      (fun σ hσ x hx ↦ by
        obtain ⟨e, he, hb⟩ := hnearAll σ hσ
        obtain ⟨h1, h2, h3⟩ := hb x hx
        refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩ <;> linarith)
      hholderAll)
  subst hTtop
  have hall {σ : ℝ} (hσ : 0 ≤ σ) : σ ∈ lifeSpan ⊤ := by
    rw [HalfPlane.lifeSpan_top]
    exact hσ
  have observation (cert : Certificates P D B) : ∃ x ∈ upperHalfPlane, ‖x‖ < ν ∧
      ∃ lower > 0, ∀ t ≥ 0, lower ≤ |sol.vorticity x t| := by
    apply exists_interior_observation_of_endpoint_splits cert hP hχ hν0
      (bound := 200 * energyThreshold)
    · intro t
      obtain ⟨part, stream, modes, bootstrap⟩ := hhist t (hall t.property)
      exact ⟨S.withSplit t part stream modes, rfl, rfl, bootstrap.split,
        (hboot _ bootstrap t ⟨t.property, le_rfl⟩).1⟩
    · intro t x hx
      obtain ⟨e, he, hb⟩ := hnearAll t (hall t.property)
      exact ((hb x hx.2).1).trans (by linarith)
  refine ⟨Q, v, Tp, J,
    { setting := hset
      scale_pos := hC₀
      initial := hinit'
      global := fun σ hσ ↦ (hmem (hall hσ)).1
      spatialRate := fun σ hσ ↦ hclσ σ (hall hσ)
      vorticityRate := fun σ hσ ↦ hrateAll σ (hall hσ)
      profileRate := fun σ hσ ↦ hprofileAll σ (hall hσ)
      vorticity := fun σ hσ ↦ ?_
      temperature_x := fun σ hσ ↦ ?_
      temperature_y := fun σ hσ ↦ ?_
      support := fun σ hσ ↦ hsmallAll σ (hall hσ) }, hinitQ, hslices, observation⟩
  · obtain ⟨e, he, hb⟩ := hnearAll σ (hall hσ)
    exact supNormOn_rescaledDomain_lt he fun x hx ↦ (hb x hx).1
  · obtain ⟨e, he, hb⟩ := hnearAll σ (hall hσ)
    exact supNormOn_rescaledDomain_lt he fun x hx ↦ (hb x hx).2.1
  · obtain ⟨e, he, hb⟩ := hnearAll σ (hall hσ)
    exact supNormOn_rescaledDomain_lt he fun x hx ↦ (hb x hx).2.2

/-- **The closing of the Euler bootstrap**, conditional on the certificate bundle of 2D Boussinesq,
`P.Spec`, the cylinder bound `CylinderCertificates` (`c̄_l > 0`), the inner energy estimates
`BootstrapEstimates` and the split `ClosingEstimates`, for an exponent `γ ∈ (0, 1/3]`: there is
`ν₀ ≥ 2` such that for every `ν ≥ ν₀` and every support size `S₀ ≥ ν` there is `ε > 0` with
`32 ε S₀ ≤ 1` such that admissible data near the truncated profile whose support reaches the radius
`ν`, at every initial scale `C₀ ∈ (0, ε)`, have a global normalized rescaled solution near the
truncated profile. The blowup theorem uses this form, because it returns the solution of the
physical system near the wall. Proof: the improvement
`exists_modifiedEnergy₄_lt_of_certificates`, the sublinear growth of the velocity, the bounds of
`Ŵ₂` and the continuity of the energy hold above a common threshold; the centring error of the
printed rate is `|ū_x(0) - c_ω(ω̄)| ≤ K_P (C₀ ν + ν^{-1/3})` for `C₀ (1 + 2ν) < ν_P`
(`exists_abs_rescaledStrain_truncatedProfile_sub_le`); `exists_closing_parameters` chooses `ν₀`
above that threshold and the one where `K_P ν^{-1/3} < 5 E_*`, and `δ` with
`C₂ (δ + ν^{-γ}) < 29 E_*`; then `exists_isGlobalWallSolution` applies with
`ε = min(1/(64 S₀), m/(2K), ν_P/(2(1 + 2ν)), 5 E_*/(K_P ν + 1))`, where `m = min(δ, ν₂, 4⁻⁶)`
and `K` is the constant of the support control, so that the centring error is below `10 E_*`. -/
theorem exists_closing_of_certificates {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (C : Certificates P D B) (hP : P.Spec) (CC : CylinderCertificates P) {χ : ℝ → ℝ}
    (hχ : IsTruncationCutoff χ) {ν₂ C₁ ν₁ γ : ℝ} (hν₂ : 0 < ν₂) (hν₁ : 1 ≤ ν₁)
    (hγ : 0 < γ) (hγ3 : γ ≤ 1 / 3) (H : BootstrapEstimates P D B χ ν₂ C₁ ν₁ γ)
    (E : ClosingEstimates P D χ ν₂ ν₁) :
    ∃ ν₀ : ℝ, 2 ≤ ν₀ ∧ ∀ ν, ν₀ ≤ ν → ∀ S₀ : ℝ, ν ≤ S₀ → ∃ ε : ℝ, 0 < ε ∧ 32 * ε * S₀ ≤ 1 ∧
      ∀ (k : ℕ) (α : ℝ≥0) (ω₀ θ₀ : ℝ^2 → ℝ), 5 ≤ k → 0 < α → α < 1 →
        IsAdmissibleData ν S₀ k α ω₀ θ₀ →
        (∀ r, 0 ≤ r → r < ν → ∃ x : ℝ^2, 0 ≤ x 1 ∧ r < ‖x‖ ∧ (ω₀ x ≠ 0 ∨ θ₀ x ≠ 0)) →
        modifiedEnergy ν (PerturbationState.ofScalars
            (fun x ↦ ω₀ x - (truncatedProfile P χ ν).1 x)
            (fun x ↦ θ₀ x - (truncatedProfile P χ ν).2 x)) <
          ENNReal.ofReal energyThreshold →
        ∀ C₀ : ℝ, 0 < C₀ → C₀ < ε →
          ∃ (Q : VorticityStreamFields) (v : ℝ → ℝ^2 → ℝ^2) (Tp : ℝ≥0∞) (J : Set ℝ),
            IsGlobalWallSolution P χ ν C₀ ω₀ θ₀ Q v Tp J ∧
            HasInitialData Q (wallPhysicalData C₀ ω₀ θ₀).1 (wallPhysicalData C₀ ω₀ θ₀).2 ∧
            HasWallSlicesOn k α Q Tp ∧
            (Certificates P D B → ∃ x ∈ upperHalfPlane, ‖x‖ < ν ∧
              ∃ lower > 0, ∀ t ≥ 0, lower ≤ |(wallRescaledSolution Q J C₀).vorticity x t|) := by
  have hcl : 0 < P.spatialRate := CC.spatialRate_pos
  -- the improvement: the energy estimate and the rate estimate for `ν ≥ ν₅`, `δ ≤ δ₀`
  obtain ⟨C₂, CM, CG, ν₅, δ₀, hν₅, hδ₀, hδ₀le, -, -, hR, -, hmain⟩ :=
    exists_modifiedEnergy₄_lt_of_certificates C hP hν₁ hγ hγ3 H
  have hboot5 := fun ν hν δ hδ hδδ₀ ↦ (hmain ν hν δ hδ hδδ₀).2
  have hν₅pos : 0 < ν₅ := lt_of_lt_of_le one_pos (hν₁.trans hν₅)
  -- the sublinear growth (6.116) of the velocity
  obtain ⟨A, νV, hA, hνV, hGV⟩ := exists_velocityGrowth hP C (χ := χ) (ν₂ := ν₂)
    (hν₁.trans hν₅)
  -- the bound `|Ŵ₂| < 133 E_*` and the Lipschitz bound of `ω̂₂`
  obtain ⟨C₃, νJ, hνJ, hRJ⟩ :=
    residualJetEstimate_of_identity hP C hν₁ hγ3
      (residualJetIdentity_of_certificates (χ := χ) (ν₂ := ν₂) hP C (lt_of_lt_of_le one_pos hν₁))
  obtain ⟨νB, hνJB, hFB⟩ := exists_finiteRankBound hP C (hν₁.trans hνJ) hγ hRJ
  have hνB : ν₁ ≤ νB := hνJ.trans hνJB
  obtain ⟨νL, hνL, hFL⟩ := exists_finiteRankLipschitz hP C (χ := χ) (ν₂ := ν₂) (hν₁.trans hν₅)
  -- the continuity of the energy on the horizon
  obtain ⟨νE, hνE1, hEcont⟩ := exists_continuousOn_energy hP C χ ν₂
  -- one threshold for these estimates
  set νG := max (max (max νV νB) νL) νE with hνGdef
  have hνVG : νV ≤ νG :=
    (le_max_left νV νB).trans ((le_max_left (max νV νB) νL).trans (le_max_left _ νE))
  have hνBG : νB ≤ νG :=
    (le_max_right νV νB).trans ((le_max_left (max νV νB) νL).trans (le_max_left _ νE))
  have hνLG : νL ≤ νG := (le_max_right (max νV νB) νL).trans (le_max_left _ νE)
  have hνEG : νE ≤ νG := le_max_right _ νE
  have hνG : ν₅ ≤ νG := hνV.trans hνVG
  have hνGpos : 0 < νG := hν₅pos.trans_le hνG
  have hG := hGV.mono (hν₅pos.trans_le hνV) hνVG
  have hF := hFB.mono (lt_of_lt_of_le one_pos (hν₁.trans hνB)) hνBG
  have hLip := hFL.mono (hν₅pos.trans_le hνL) hνLG
  set δu : ℝ := 1 / 32 with hδudef
  have hδu : δu ∈ Ioo 0 1 := ⟨by norm_num [hδudef], by norm_num [hδudef]⟩
  -- the centring error `K (C₀ ν + ν^{-1/3})` of the rate `c̄_ω`, and `K ν^{-1/3} < 5 E_*`
  have hE₀ : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  obtain ⟨KP, νP, hKP, hνP, hcen⟩ := exists_abs_rescaledStrain_truncatedProfile_sub_le hP hχ
  obtain ⟨νK, hνK⟩ : ∃ νK : ℝ, ∀ ν, νK ≤ ν →
      KP * ν ^ (-(1 / 3 : ℝ)) < 5 * (energyThreshold : ℝ) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul KP
    rw [mul_zero] at h
    exact eventually_atTop.mp (h.eventually (gt_mem_nhds (by linarith)))
  -- the choice of `ν₀` and `δ`
  obtain ⟨ν₀, δ, hν₀N, hν₀2, hδ, hδδ₀', hpar⟩ :=
    exists_closing_parameters (A := A) (C₂ := C₂) (N := max νG νK)
      (b := 29 * (energyThreshold : ℝ)) hcl hδu.1 hγ (lt_min hδ₀ (inv_pos.2 hνGpos))
      (by linarith)
  have hδδ₀ : δ ≤ δ₀ := hδδ₀'.trans (min_le_left _ _)
  have hGδ : δ ≤ νG⁻¹ := hδδ₀'.trans (min_le_right _ _)
  refine ⟨ν₀, hν₀2, fun ν hν S₀ hS₀ ↦ ?_⟩
  have hGν : νG ≤ ν := (le_max_left _ _).trans (hν₀N.trans hν)
  have hKν : νK ≤ ν := (le_max_right _ _).trans (hν₀N.trans hν)
  have hν5 : ν₅ ≤ ν := hνG.trans hGν
  have hν2 : 2 ≤ ν := hν₀2.trans hν
  have hν0 : 0 < ν := by linarith
  have hS₀pos : 0 < S₀ := by linarith
  obtain ⟨hout, hC₂⟩ := hpar ν hν
  set m := min δ (min ν₂ (1 / 4 ^ 6)) with hmdef
  have hm : 0 < m := lt_min hδ (lt_min hν₂ (by norm_num))
  set K := ((1 + S₀) ^ δu + A / P.spatialRate) ^ (1 / δu) with hK
  have hKge : 1 + S₀ ≤ K := by
    have hb : 0 ≤ 1 + S₀ := by linarith
    calc 1 + S₀ = ((1 + S₀) ^ δu) ^ (1 / δu) := by
          rw [← Real.rpow_mul hb, mul_one_div_cancel hδu.1.ne', Real.rpow_one]
      _ ≤ K := Real.rpow_le_rpow (Real.rpow_nonneg hb _)
          (by linarith [div_nonneg hA hcl.le]) (one_div_nonneg.2 hδu.1.le)
  have hKpos : 0 < K := by linarith
  -- the bound of the initial scale
  have hν12 : 0 < 2 * (1 + 2 * ν) := by linarith
  have hKν1 : 0 < KP * ν + 1 := by linarith [mul_nonneg hKP hν0.le]
  set ε := min (min (1 / (64 * S₀)) (m / (2 * K)))
    (min (νP / (2 * (1 + 2 * ν))) (5 * (energyThreshold : ℝ) / (KP * ν + 1))) with hε
  have hεpos : 0 < ε := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (div_pos hνP hν12) (div_pos (by linarith) hKν1))
  have hε1 : ε ≤ 1 / (64 * S₀) := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ m / (2 * K) := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ νP / (2 * (1 + 2 * ν)) := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ 5 * (energyThreshold : ℝ) / (KP * ν + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hεpos, ?_, fun k α ω₀ θ₀ hk hα hα1 hd hreach hE C₀ hC₀ hC₀ε ↦ ?_⟩
  · have : 32 * ε * S₀ ≤ 32 * (1 / (64 * S₀)) * S₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε1 (by norm_num)) hS₀pos.le
    have h2 : 32 * (1 / (64 * S₀)) * S₀ = 1 / 2 := by field_simp; ring
    linarith
  have hC₀S : 32 * C₀ * S₀ ≤ 1 := by
    have : 32 * C₀ * S₀ ≤ 32 * (1 / (64 * S₀)) * S₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC₀ε.le.trans hε1)
        (by norm_num)) hS₀pos.le
    have h2 : 32 * (1 / (64 * S₀)) * S₀ = 1 / 2 := by field_simp; ring
    linarith
  have hKC : K * C₀ ≤ m / 2 := by
    have : K * C₀ ≤ K * (m / (2 * K)) :=
      mul_le_mul_of_nonneg_left (hC₀ε.le.trans hε2) hKpos.le
    have h2 : K * (m / (2 * K)) = m / 2 := by field_simp
    linarith
  -- the centring error is at most `10 E_*`
  have hcν : C₀ * (1 + 2 * ν) < νP :=
    (mul_le_mul_of_nonneg_left (by linarith) hC₀.le).trans_lt
      ((lt_div_iff₀ hν12).1 (hC₀ε.trans_le hε3))
  have hKC₀ : KP * (C₀ * ν) ≤ 5 * (energyThreshold : ℝ) :=
    calc KP * (C₀ * ν) = C₀ * (KP * ν) := by ring
      _ ≤ C₀ * (KP * ν + 1) := mul_le_mul_of_nonneg_left (by linarith) hC₀.le
      _ ≤ 5 * (energyThreshold : ℝ) := ((lt_div_iff₀ hKν1).1 (hC₀ε.trans_le hε4)).le
  have hb : 0 ≤ KP * (C₀ * ν + ν ^ (-(1 / 3 : ℝ))) :=
    mul_nonneg hKP (add_nonneg (mul_nonneg hC₀.le hν0.le) (Real.rpow_nonneg hν0.le _))
  have hC₂b : C₂ * (δ + ν ^ (-γ)) + KP * (C₀ * ν + ν ^ (-(1 / 3 : ℝ))) ≤
      39 * (energyThreshold : ℝ) := by
    have h := hνK ν hKν
    have hsplit : KP * (C₀ * ν + ν ^ (-(1 / 3 : ℝ))) =
        KP * (C₀ * ν) + KP * ν ^ (-(1 / 3 : ℝ)) := mul_add _ _ _
    linarith
  have hδν₅ : δ ≤ ν₅⁻¹ := hδδ₀.trans hδ₀le
  have hδE : δ ≤ νE⁻¹ := hGδ.trans (inv_anti₀ (lt_of_lt_of_le one_pos hνE1) hνEG)
  exact exists_isGlobalWallSolution hP hcl hχ E hR hG hA hδu hF hLip (hν₅.trans hν5) hν2
    (hδν₅.trans (inv_anti₀ (lt_of_lt_of_le one_pos hν₁) hν₅)) hν5 hδν₅ hGν hGδ
    (hEcont ν (hνEG.trans hGν) δ hδE)
    (fun S hS t ht ↦ ⟨(hboot5 ν hν5 δ hδ hδδ₀ S hS t ht).1,
      (hboot5 ν hν5 δ hδ hδδ₀ S hS t ht).2.1⟩) hout hC₂b hb hm hS₀ hk hα hα1 hd hreach hE
    hC₀ hC₀S hKC fun Ψ hΨ ↦ hcen (by linarith) hC₀ hcν hΨ

/-- **The stability of Part I, Theorem 5** (`StabilityAt`), conditional on the certificate bundle
of 2D Boussinesq and the cylinder bound `CylinderCertificates` (`c̄_l > 0`), for a
profile with `P.Spec`, a truncation cutoff `χ` and `ν₂ > 0`: there is `ν₀ ≥ 2` such that the
truncated profile is nonlinearly stable for the rescaled Euler system near the wall at every
truncation radius `ν ≥ ν₀`. `stability_of_certificates` (`Blowup/FiniteTime.lean`) adds the last
sentence of Theorem 5. Proof: for the given cutoff, the energy estimates `BootstrapEstimates` at
the exponent `γ₀ = farPairExponent` come from `exists_bootstrapEstimates`, the split
`ClosingEstimates` from `exists_closingEstimates`, both above a common threshold;
`exists_closing_of_certificates` gives the global solution of the physical system near the wall,
and its rescaling is the solution of `StabilityAt`. Its control is
`IsGlobalWallSolution.hasWallControlOn` and its uniqueness
`IsGlobalWallSolution.isUniqueWallRescaledSolution`. A
rescaled stream of `ω̄₀` at `C₀` exists because `8 C₀ ν ≤ 1`, and the bounds at every time are
`IsGlobalWallSolution.staysNearTruncatedProfile`. -/
theorem exists_stabilityAt_of_certificates {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (C : Certificates P D B) (hP : P.Spec) (CC : CylinderCertificates P)
    {χ : ℝ → ℝ} (hχ : IsTruncationCutoff χ) {ν₂ : ℝ}
    (hν₂ : 0 < ν₂) : ∃ ν₀ : ℝ, 2 ≤ ν₀ ∧ ∀ ν, ν₀ ≤ ν → StabilityAt P χ ν := by
  have hγ : farPairExponent ≤ 1 / 32 := by norm_num [farPairExponent, growExponent]
  obtain ⟨C₁, ν₁, hν₁, HB⟩ :=
    exists_bootstrapEstimates (χ := χ) (ν₂ := ν₂) hP C farPairExponent_pos le_rfl
  obtain ⟨νs, hνs, E⟩ := exists_closingEstimates (χ := χ) (ν₂ := ν₂) hP C
  obtain ⟨ν₀, hν₀, hclose⟩ := exists_closing_of_certificates C hP CC hχ hν₂
    (hν₁.trans (le_max_left ν₁ νs)) farPairExponent_pos (hγ.trans (by norm_num))
    (HB.mono (one_pos.trans_le hν₁) (le_max_left ν₁ νs))
    (E.mono (one_pos.trans_le hνs) (le_max_right ν₁ νs))
  refine ⟨ν₀, hν₀, fun ν hν S₀ hS₀ ↦ ?_⟩
  obtain ⟨ε, hε, hε32, hε'⟩ := hclose ν hν S₀ hS₀
  refine ⟨ε, hε, fun k α ω₀ θ₀ hk hα hα1 hd hreach hE C₀ hC₀ hC₀ε ↦ ?_⟩
  obtain ⟨Q, v, Tp, J, hg, -, -⟩ := hε' k α ω₀ θ₀ hk hα hα1 hd hreach hE C₀ hC₀ hC₀ε
  have hsol := (hg.setting.isRescaledSolutionOn hC₀).mono
    fun σ (hσ : σ ∈ Ici (0 : ℝ)) ↦ ⟨hg.global σ hσ, hσ⟩
  -- a rescaled stream of `ω̄₀` at `C₀` exists, since `8 C₀ ν ≤ 8 ε S₀ ≤ 1`
  have h8 : 8 * C₀ * ν ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hS₀ hC₀.le,
      mul_le_mul_of_nonneg_right hC₀ε.le (show 0 ≤ S₀ by linarith)]
  refine ⟨wallRescaledSolution Q J C₀, (wallRescaling Q J C₀).spatialScale,
    (wallRescaling Q J C₀).spatialRate, (wallRescaling Q J C₀).vorticityRate,
    (wallRescaling Q J C₀).temperatureRate, hsol, hg.hasWallControlOn,
    hg.isUniqueWallRescaledSolution, hg.setting.spatialScale_zero C₀,
    hg.initial, exists_isRescaledStream_truncatedProfile hP hχ (by linarith) hC₀ h8,
    fun t ht ↦ hg.staysNearTruncatedProfile ht⟩

end Euler.BoundaryBlowup
