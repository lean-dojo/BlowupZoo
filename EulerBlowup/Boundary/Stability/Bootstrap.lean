/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ModifiedEnergy
public import BoussinesqBlowup.Boundary.Stability.Margins
public import PDE.Hyperbolic.Transport.Inflow
public import Upstream.PDEAtlas.Analysis.Evolution.SignedDamping

/-!
# The bootstrap of `E_{4,m}` as a perturbation of the Boussinesq bootstrap

## Motivation

The components of the Euler energy `E_{4,m}` solve equations whose dampings and forcings differ
from the Boussinesq ones by small errors, and beyond the circle `|x| = ν/2` the energy has two
components that the Boussinesq energy does not have. Do the margins of the Boussinesq
inequalities still keep `E_{4,m} < E_*`? (step 4 of the Euler outline, the continuity argument;
questions `bb-steps` and `bb-euler`)

## The idea

Chen and Hou close the nonlinear stability of 3D Euler (Part I, Section 6.5) by comparing the
energy estimates with those of 2D Boussinesq: the differences are bounded by
`|J| ≤ C₁*(C_l S + ν^{-γ})(1 + E_* + E_*²)`, and since the Boussinesq estimates satisfy (A.11)
with the margin `ε₀ > 0` and (5.84) with the gap `ε₁ > 0`, the smallness (6.113) of `J` keeps
the bootstrap closed. The two norms of `ξ₁` beyond `|x| = ν/2`, whose weights are modified, are
estimated separately by Proposition 6.15 from their values on the circle `|x| = ν/2`.

This module is the continuity argument alone (Part I, Lemma A.2), with the estimates as
hypotheses. The sixteen components of `E_{4,m}` on their inner domains solve their equations
along paths with dampings at least the Boussinesq dampings minus `η` and forcings within the
Boussinesq budgets plus `J`. The two outer components solve theirs along inflow paths through
the circle with damping at least `κ > 0` and forcing at most `K < κ E_*` (Proposition 6.15); on
the circle they are below the inner part of the energy. The coefficients of the nonlinear modes
are within `J_m` of the Boussinesq coefficients `a_nl,k(W)`. All of these are assumed only under
the bootstrap assumption on `E_{4,m}` and (6.91). With `J + η E_* < ε₀` and `J_m < ε₁`,
`E_{4,m} < E_*` and (6.91) hold on `[0, T]`. The condition (6.91) is bootstrapped together with
the energy as the side quantity `E_* · modeRatio`, where `modeRatio` is the largest ratio of a
coefficient of a nonlinear mode to its bound.

The Euler dampings enter one-sidedly, `a ≥ a_B - η`: their favorable parts are kept, and only a
small loss `η` is charged to the margin. Differences that are small in absolute value can also be
moved into the forcing, since only `-a f + F` along the path enters the equation.

## Main results

* `modifiedEnergy₄_lt_of_signed_rows` (all): a common cap on the corrected inner forcings and a
  positive gap to the corrected dampings give `E_{4,m} < E_*` and (6.91), with the usual inflow
  and coefficient hypotheses. No separate absolute cost for the change of damping is needed.
* `modifiedEnergy₄_lt_of_certificates`: the improvements (6.115) and (6.91): `E_{4,m} < E_*` and
  `|aₖ| < γ_k E_*` on `[0, T]` (all profiles with `P.Spec`, data and budgets with the bundle,
  whatever their coefficients `γ_k`; all families `W₁`, `W`, dampings, forcings and coefficients
  with the hypotheses).
* `abs_scalarFunctional_le_of_modifiedEnergy₄`: the scalar part of `E_{4,m} ≤ E`,
  `|scalarFunctional W₁ W k| ≤ μ_k E` (all states).
* `modeRatio`, `modeRatio_lt_one_iff`, `ofReal_modeRatio_lt_iff`: the ratio
  `max_k |a_k| / (γ_k E_*)`, and (6.91) as the inequality `E_* · modeRatio b a < E_*` (a
  definition and two equivalences, all coefficients and all budgets with positive bounds).

## Relations

The continuity argument is `PDE.Hyperbolic.Transport.bootstrap_lt_of_inflow` of PDEAtlas: Lemma
A.2 for components along paths, components along inflow paths and a side quantity. The margins
come from the bundle through `BoussinesqBlowup/Boundary/Stability/Margins.lean`:
`Certificates.componentBudget_le` (every budget is at most the damping times `E_*` minus
`ε₀ = B.stabilityMargin`) and `FrozenProfile.abs_nonlinearFunctional_le_sub_gap` (the Boussinesq
coefficients are below the bounds of (6.91) by the gap `ε₁ = P.nonlinearModeGap B.scalar`); the
bounds `γ_k E_*` are `ScalarBudget.nonlinearModeBound`, positive by
`ScalarCertificates.nonlinearModeBound_pos`. The inner and
outer parts of the energy and `ofReal_outer_le_inner` are in `ModifiedEnergy.lean`.

`exists_modifiedEnergy₄_lt_of_certificates` (`NonlinearStability.lean`) applies
`modifiedEnergy₄_lt_of_certificates` to every bootstrap history, with the estimates proved.
`abs_scalarFunctional_le_of_modifiedEnergy₄` is used where a scalar of the energy is bounded:
`Conclusions.lean`, `FarField.lean`, `FiniteRankBounds.lean`, `JetScalars.lean`,
`NonlinearModes.lean`, `NonlinearStability.lean`, `ScalarBounds.lean` and
`StrainForcingEstimate.lean`. No other module uses `modeRatio`.

## What stays open

Every estimate is a hypothesis of `modifiedEnergy₄_lt_of_certificates`: the equations along
paths, the bounds of the dampings and forcings, the comparison of the coefficients of the
nonlinear modes, the continuity of the energy and of the coefficients, and the smallness of `J`,
`η`, `J_m` and `K`. `NonlinearStability.lean` supplies them. The margins `ε₀` and `ε₁` are
positive by the bundle; they are not computed here. The signed comparison does not construct its
joint inner rows from the printed (D.16) checks or bound their cylinder errors.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Section 6.4.9, (6.91),
  Proposition 6.15, Section 6.5, (6.111)-(6.115) and Lemma A.2.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport
open scoped ENNReal

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-! ### The improvement of (6.91) -/

/-- The scalar part of `E_{4,m}(W₁, W) ≤ E`: `|scalarFunctional W₁ W k| ≤ μ_k E`. -/
theorem abs_scalarFunctional_le_of_modifiedEnergy₄ {ν E : ℝ} {W₁ W : PerturbationState}
    (hE0 : 0 ≤ E) (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E) (k : Fin 6) :
    |scalarFunctional W₁ W k| ≤ scalarScale k * E := by
  have h := (le_innerEnergy (ν := ν) (W₁ := W₁) (W := W) (.scalar k) (p := ()) (mem_univ _)).trans
    ((modifiedEnergy₄_eq_max ν W₁ W ▸ le_max_left _ _).trans hE)
  have hk : (0 : ℝ) < scalarScale k := by fin_cases k <;> norm_num [scalarScale]
  simp only [EnergyComponent.scale, EnergyComponent.value] at h
  rw [ENNReal.ofReal_le_ofReal_iff hE0, one_div, ← div_eq_inv_mul, div_le_iff₀ hk] at h
  linarith

/-! ### The bootstrap condition (6.91) as a side quantity -/

/-- The ratio `max_k |a_k| / (γ_k E_*)` of the coefficients of the two nonlinear modes to their
bounds in (6.91), for the coefficients `γ_k` of the budget `b`: for positive bounds the bootstrap
condition (6.91) is `modeRatio b a < 1` (`modeRatio_lt_one_iff`). -/
def modeRatio (b : ScalarBudget) (am : Fin 2 → ℝ) : ℝ :=
  max (|am 0| / b.nonlinearModeBound 0) (|am 1| / b.nonlinearModeBound 1)

/-- For positive bounds the ratio is below one exactly when every coefficient is below its bound,
which is the bootstrap condition (6.91). -/
theorem modeRatio_lt_one_iff {b : ScalarBudget} (hb : ∀ k, 0 < b.nonlinearModeBound k)
    (am : Fin 2 → ℝ) : modeRatio b am < 1 ↔ ∀ k, |am k| < b.nonlinearModeBound k := by
  have h (k : Fin 2) : |am k| / b.nonlinearModeBound k < 1 ↔ |am k| < b.nonlinearModeBound k :=
    div_lt_one (hb k)
  simp only [modeRatio, max_lt_iff, h]
  constructor
  · rintro ⟨h0, h1⟩ k
    fin_cases k <;> assumption
  · intro hk
    exact ⟨hk 0, hk 1⟩

/-- For positive bounds `E_* · modeRatio b a < E_*` exactly when the bootstrap condition (6.91)
holds. -/
theorem ofReal_modeRatio_lt_iff {b : ScalarBudget} (hb : ∀ k, 0 < b.nonlinearModeBound k)
    (am : Fin 2 → ℝ) :
    ENNReal.ofReal (energyThreshold * modeRatio b am) < ENNReal.ofReal energyThreshold ↔
      ∀ k, |am k| < b.nonlinearModeBound k := by
  have hE : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  rw [ENNReal.ofReal_lt_ofReal_iff hE, ← modeRatio_lt_one_iff hb]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Joint signed forcing and damping rows for the inner cylinder imply (6.115) and (6.91).
Transfer each active rate correction along the unchanged paths and use its remaining forcing as the
inner budget. The outer inflow equations and the strict scalar mode gap are unchanged. -/
theorem modifiedEnergy₄_lt_of_signed_rows {scalar : ScalarBudget}
    (hb : ∀ k, 0 < scalar.nonlinearModeBound k)
    {ν T M ε₀ Jm κ K : ℝ}
    {W₁ W : ℝ → PerturbationState} {a F correction : (c : EnergyComponent) → c.Point → ℝ → ℝ}
    {b G : Fin 2 → ℝ^2 → ℝ → ℝ} {am : Fin 2 → ℝ → ℝ}
    (hinner : ∀ ε, 0 < ε → ε ≤ T → ∀ c, SolvesAlongPaths (innerDomain ν c) (a c) (F c)
      (fun p t ↦ c.value (W₁ t) (W t) p) ε T)
    (houter : ∀ ε, 0 < ε → ε ≤ T → ∀ j, SolvesAlongInflowPaths (outerDomain ν) (inflowSet ν)
      (b j) (G j) (fun x t ↦ (W₁ t).xi x * farWeight j x) ε T)
    (hE : ContinuousOn (fun t ↦ modifiedEnergy₄ ν (W₁ t) (W t)) (Icc 0 T))
    (ham : ∀ k, ContinuousOn (am k) (Icc 0 T))
    (h0 : modifiedEnergy₄ ν (W₁ 0) (W 0) < ENNReal.ofReal energyThreshold)
    (hξ : ∀ t ∈ Icc 0 T, ∀ x ∈ inflowSet ν, ContinuousAt (W₁ t).xi x)
    (hrow : ∀ t ∈ Icc 0 T, runningMax (fun s ↦ modifiedEnergy₄ ν (W₁ s) (W s)) t <
        ENNReal.ofReal energyThreshold →
      (∀ s ∈ Icc 0 t, ∀ k, |am k s| < scalar.nonlinearModeBound k) → ∀ c, ∀ p ∈ innerDomain ν c,
        (c.value (W₁ t) (W t) p ≠ 0 ∨ F c p t ≠ 0) →
        let cost := c.scale * |F c p t - correction c p t * c.value (W₁ t) (W t) p|
        cost ≤ M ∧ cost ≤ (a c p t - correction c p t) * energyThreshold - ε₀)
    (hfar : ∀ t ∈ Icc 0 T, runningMax (fun s ↦ modifiedEnergy₄ ν (W₁ s) (W s)) t <
        ENNReal.ofReal energyThreshold →
      (∀ s ∈ Icc 0 t, ∀ k, |am k s| < scalar.nonlinearModeBound k) → ∀ j, ∀ x ∈ outerDomain ν,
        κ ≤ b j x t ∧ outerScale j * |G j x t| ≤ K)
    (hmode : ∀ t ∈ Icc 0 T, runningMax (fun s ↦ modifiedEnergy₄ ν (W₁ s) (W s)) t <
        ENNReal.ofReal energyThreshold →
      (∀ s ∈ Ico 0 t, ∀ k, |am k s| < scalar.nonlinearModeBound k) →
        ∀ k, |am k t - P.nonlinearFunctional (W t) k.castSucc| ≤ Jm)
    (hε₀ : 0 < ε₀) (hM : 0 ≤ M)
    (hJm : Jm < P.nonlinearModeGap scalar) (hκ : 0 < κ) (hK : K < κ * energyThreshold) :
    ∀ t ∈ Icc 0 T, modifiedEnergy₄ ν (W₁ t) (W t) < ENNReal.ofReal energyThreshold ∧
      ∀ k, |am k t| < scalar.nonlinearModeBound k := by
  have hEs : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  set g := P.nonlinearModeGap scalar - Jm with hg
  have hg0 : 0 < g := by linarith
  -- the larger of the two bounds
  set Mb := max (scalar.nonlinearModeBound 0) (scalar.nonlinearModeBound 1) with hMb
  have hMb0 : 0 < Mb := (hb 0).trans_le (le_max_left _ _)
  have hle (k : Fin 2) : scalar.nonlinearModeBound k ≤ Mb := by
    fin_cases k
    · exact le_max_left _ _
    · exact le_max_right _ _
  -- the side quantity: under the bootstrap assumption the coefficients of the modes stay below
  -- their bounds (6.91) by the gap `ε₁ - J_m`
  have hside : ∀ t ∈ Icc 0 T, runningMax (fun s ↦ modifiedEnergy₄ ν (W₁ s) (W s)) t <
      ENNReal.ofReal energyThreshold →
      (∀ s ∈ Ico 0 t, ENNReal.ofReal (energyThreshold * modeRatio scalar fun k ↦ am k s) <
        ENNReal.ofReal energyThreshold) →
      ENNReal.ofReal (energyThreshold * modeRatio scalar fun k ↦ am k t) ≤
        ENNReal.ofReal (energyThreshold * (1 - g / Mb)) := by
    intro t ht hrun hprev
    have hEt : modifiedEnergy₄ ν (W₁ t) (W t) ≤ ENNReal.ofReal energyThreshold :=
      (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ modifiedEnergy₄ ν (W₁ s) (W s)) t
        ⟨ht.1, le_rfl⟩).trans hrun.le
    have hmode' := hmode t ht hrun fun s hs ↦ (ofReal_modeRatio_lt_iff hb _).mp (hprev s hs)
    have hk (k : Fin 2) : |am k t| / scalar.nonlinearModeBound k ≤ 1 - g / Mb := by
      have hbk := hb k
      have h₀ := abs_scalarFunctional_le_of_modifiedEnergy₄ hEs.le hEt
      have h₁ := P.abs_nonlinearFunctional_le_sub_gap scalar hEs.le le_rfl
        (by simpa [scalarFunctional] using h₀ 2) (by simpa [scalarFunctional] using h₀ 4)
        (by simpa [scalarFunctional] using h₀ 5) k
      have h₂ : |am k t| ≤ scalar.nonlinearModeBound k - g := by
        have := abs_sub_abs_le_abs_sub (am k t) (P.nonlinearFunctional (W t) k.castSucc)
        linarith [hmode' k]
      rw [div_le_iff₀ hbk]
      have h₃ : g / Mb * scalar.nonlinearModeBound k ≤ g := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hMb0]
        exact mul_le_mul_of_nonneg_left (hle k) hg0.le
      nlinarith
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hEs.le)
    exact max_le (hk 0) (hk 1)
  -- the side quantity is continuous in time
  have hA : ContinuousOn
      (fun t ↦ ENNReal.ofReal (energyThreshold * modeRatio scalar fun k ↦ am k t))
      (Icc 0 T) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ?_)
    unfold modeRatio
    exact ((ham 0).abs.div_const _).sup ((ham 1).abs.div_const _)
  -- Lemma A.2 for the inner components, the outer components along inflow paths and the side
  -- quantity
  let rate (c : EnergyComponent) (p : c.Point) (t : ℝ) := correctionOnActiveRow
    (a c p t) (correction c p t) (c.value (W₁ t) (W t) p) (F c p t) energyThreshold ε₀
  have hmain := bootstrap_lt_of_inflow (D := innerDomain ν) (D' := fun _ ↦ outerDomain ν)
    (Γ := fun _ ↦ inflowSet ν) (f := fun c p t ↦ c.value (W₁ t) (W t) p)
    (a := fun c p t ↦ a c p t - rate c p t)
    (F := fun c p t ↦ F c p t - rate c p t * c.value (W₁ t) (W t) p)
    (H := fun c p t ↦ c.scale * |F c p t - rate c p t * c.value (W₁ t) (W t) p|)
    (g := fun j x t ↦ (W₁ t).xi x * farWeight j x) (b := b) (G := G)
    (μ := EnergyComponent.scale) (μ' := outerScale)
    (E := fun t ↦ modifiedEnergy₄ ν (W₁ t) (W t))
    (A := fun t ↦ ENNReal.ofReal (energyThreshold * modeRatio scalar fun k ↦ am k t))
    (ε₀ := ε₀)
    (M := M) (K := K / κ)
    (KA := energyThreshold * (1 - g / Mb))
    EnergyComponent.scale_pos outerScale_pos
    (fun ε hε hT c ↦ (hinner ε hε hT c).transferRate _) houter
    (fun t _ ↦ modifiedEnergy₄_eq_max ν (W₁ t) (W t)) hE hA ?_ ?_ hside ?_ hε₀
    hM ((div_lt_iff₀ hκ).mpr (by linarith))
    (by nlinarith [div_pos hg0 hMb0]) h0
  · intro t ht
    obtain ⟨h₁, h₂⟩ := hmain t ht
    exact ⟨h₁, (ofReal_modeRatio_lt_iff hb _).mp h₂⟩
  · intro t ht hmax hA' c p hp
    exact ⟨le_rfl, corrected_row_of_active hEs hM (hrow t ht hmax
      (fun s hs ↦ (ofReal_modeRatio_lt_iff hb _).mp (hA' s hs)) c p hp)⟩
  -- the outer components: damping at least `κ` and forcing at most `K`
  · intro t ht hmax hA' j x hx
    obtain ⟨hκa, hG⟩ := hfar t ht hmax
      (fun s hs ↦ (ofReal_modeRatio_lt_iff hb _).mp (hA' s hs)) j x hx
    have hK0 : 0 ≤ K := (mul_nonneg (outerScale_pos j).le (abs_nonneg _)).trans hG
    refine ⟨hκ.le.trans hκa, hG.trans ?_⟩
    rw [mul_div_assoc', le_div_iff₀ hκ, mul_comm (b j x t)]
    exact mul_le_mul_of_nonneg_left hκa hK0
  -- on the circle `|x| = ν/2` the outer components are below the inner part of the energy
  · intro t ht j x hx
    exact ofReal_outer_le_inner (W₁ t) (W t) hx (hξ t ht x hx) j

/-- **The bootstrap (6.115) of `E_{4,m}` and (6.91) as a perturbation of the Boussinesq
bootstrap.** Let the sixteen components of `E_{4,m}(W₁, W)` on their inner domains solve, on
`[ε, T]` for every `ε ∈ (0, T]`, their transport equations with dampings `a` and forcings `F`,
and let the two outer components `ξ₁ ρ` (far weights `ρ`, `|x| ≥ ν/2`) solve theirs along inflow
paths through the circle `|x| = ν/2` with dampings `b` and forcings `G`. Let `aₖ(t)` be continuous
coefficients of the two nonlinear modes. Assume that `E_{4,m}` is continuous on `[0, T]` with
`E_{4,m}(0) < E_*`, that `ξ₁(t)` is continuous on the circle, and:

* whenever the running maximum of `E_{4,m}` is below `E_*` and (6.91) holds on `[0, t]`: the inner
  dampings are at least the Boussinesq dampings minus `η`, the inner forcings are within the
  Boussinesq budgets plus `J`, and the outer dampings are at least `κ > 0` with
  `μ_j |G_j| ≤ K < κ E_*` (Proposition 6.15);
* whenever the running maximum of `E_{4,m}` is below `E_*` and (6.91) holds on `[0, t)`:
  `|aₖ(t) - a_nl,k(W(t))| ≤ J_m`;
* `J + η E_* < ε₀` and `J_m < ε₁`, the margins of the Boussinesq bundle.

Then `E_{4,m} < E_*` and (6.91), `|aₖ| < γ_k E_*`, hold on `[0, T]`, for the coefficients `γ_k`
of the budget, whatever they are (Part I (6.91) prints `5 μ₆` and `10 μ₆`).

This is the continuity argument of the Euler bootstrap with every estimate as a hypothesis;
`exists_modifiedEnergy₄_lt_of_certificates` supplies the estimates. Apply the signed comparison
with zero correction and (6.91) as the side quantity `E_* · modeRatio`. The margin `ε₀` of
the budgets absorbs `J + η E_*`, and the gap `ε₁` of (5.84) absorbs `J_m`; the side quantity stays
at most `E_* (1 - (ε₁ - J_m) / M)`, `M` the larger of the two bounds. -/
theorem modifiedEnergy₄_lt_of_certificates (C : Certificates P D B) (hP : P.Spec)
    {ν T J η Jm κ K : ℝ}
    {W₁ W : ℝ → PerturbationState} {a F : (c : EnergyComponent) → c.Point → ℝ → ℝ}
    {b G : Fin 2 → ℝ^2 → ℝ → ℝ} {am : Fin 2 → ℝ → ℝ}
    (hinner : ∀ ε, 0 < ε → ε ≤ T → ∀ c, SolvesAlongPaths (innerDomain ν c) (a c) (F c)
      (fun p t ↦ c.value (W₁ t) (W t) p) ε T)
    (houter : ∀ ε, 0 < ε → ε ≤ T → ∀ j, SolvesAlongInflowPaths (outerDomain ν) (inflowSet ν)
      (b j) (G j) (fun x t ↦ (W₁ t).xi x * farWeight j x) ε T)
    (hE : ContinuousOn (fun t ↦ modifiedEnergy₄ ν (W₁ t) (W t)) (Icc 0 T))
    (ham : ∀ k, ContinuousOn (am k) (Icc 0 T))
    (h0 : modifiedEnergy₄ ν (W₁ 0) (W 0) < ENNReal.ofReal energyThreshold)
    (hξ : ∀ t ∈ Icc 0 T, ∀ x ∈ inflowSet ν, ContinuousAt (W₁ t).xi x)
    (hforce : ∀ t ∈ Icc 0 T, runningMax (fun s ↦ modifiedEnergy₄ ν (W₁ s) (W s)) t <
        ENNReal.ofReal energyThreshold →
      (∀ s ∈ Icc 0 t, ∀ k, |am k s| < B.scalar.nonlinearModeBound k) → ∀ c, ∀ p ∈ innerDomain ν c,
        P.componentDamping D B c p t - η ≤ a c p t ∧
          c.scale * |F c p t| ≤ P.componentBudget D B c p t + J)
    (hfar : ∀ t ∈ Icc 0 T, runningMax (fun s ↦ modifiedEnergy₄ ν (W₁ s) (W s)) t <
        ENNReal.ofReal energyThreshold →
      (∀ s ∈ Icc 0 t, ∀ k, |am k s| < B.scalar.nonlinearModeBound k) → ∀ j, ∀ x ∈ outerDomain ν,
        κ ≤ b j x t ∧ outerScale j * |G j x t| ≤ K)
    (hmode : ∀ t ∈ Icc 0 T, runningMax (fun s ↦ modifiedEnergy₄ ν (W₁ s) (W s)) t <
        ENNReal.ofReal energyThreshold →
      (∀ s ∈ Ico 0 t, ∀ k, |am k s| < B.scalar.nonlinearModeBound k) →
        ∀ k, |am k t - P.nonlinearFunctional (W t) k.castSucc| ≤ Jm)
    (hJ : J + η * energyThreshold < B.stabilityMargin)
    (hJm : Jm < P.nonlinearModeGap B.scalar) (hκ : 0 < κ) (hK : K < κ * energyThreshold) :
    ∀ t ∈ Icc 0 T, modifiedEnergy₄ ν (W₁ t) (W t) < ENNReal.ofReal energyThreshold ∧
      ∀ k, |am k t| < B.scalar.nonlinearModeBound k := by
  apply modifiedEnergy₄_lt_of_signed_rows (correction := fun _ _ _ ↦ 0)
    (M := max (P.budgetBound D B + J) 0) (ε₀ := B.stabilityMargin - J - η * energyThreshold)
    C.scalar.nonlinearModeBound_pos hinner houter hE ham h0 hξ _ hfar hmode (by linarith)
    (le_max_right _ _) hJm hκ hK
  intro t ht hr hs c p hp _
  obtain ⟨ha, hF⟩ := hforce t ht hr hs c p hp
  obtain ⟨hB, hm⟩ := C.componentBudget_le hP c (innerDomain_subset ν c hp) t
  simp only [zero_mul, sub_zero]
  refine ⟨hF.trans ((add_le_add hB (le_refl J)).trans (le_max_left _ _)), ?_⟩
  have hEs : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  linarith [mul_le_mul_of_nonneg_right ha hEs]

end Euler.BoundaryBlowup
