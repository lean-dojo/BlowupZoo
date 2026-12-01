/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Calculus.Bogovskii.Shell

/-!
# The Bogovskii operator on the annulus `R < |ξ| < 2R`

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes equation*, arXiv:2509.25116v3, Section 2.2, "Construction of
cutoff" (p. 16), and the outline on p. 5.

## Motivation

The paper localizes the scale-invariant datum, `u_in = u_loc + w`, "via the Bogovskii operator"
(p. 16). Which operator is that, and what does it give on the annulus `R < |ξ| < 2R`?

## The idea

Cutting `u_in` with a radial cutoff `χ_R` leaves the divergence `g = ∇χ_R · u_in`, a smooth
function of mean zero that lives in the annulus. The operator `B R` returns a smooth field with
`div (B R g) = g`, supported in the same annulus, so `u_loc = χ_R u_in - B R g` is divergence free
with compact support. The bound `‖B R g‖_q ≤ C R ‖g‖_q` with `C` independent of `R` is what
turns the decay `|u_in| ≲ |ξ|⁻¹` into `‖w‖_p ≲ R^{-(p-3)/p}` for `p > 3`.

## Main results

* `exists_bogovskii_annulus` (all `R > 0`, all `1 ≤ q ≤ ∞`, all smooth `g` that live in the
  annulus): `B R g` is smooth with compact support in the annulus, `∇· (B R g) = g` when
  `∫ g = 0`, and `‖B R g‖_q ≤ C R ‖g‖_q` with `C` independent of `R` and `g`.

## Relations

This is `BoussinesqBlowup.Lit.CalderonZygmund.exists_bogovskii_shell` for `n = 3`, `r₁ = 1`,
`r₂ = 2`, which needs `√3 < 2`. The existing proof of level 8 does not use it: its localization
`NavierStokes.Nonuniqueness.exists_localization` writes the correction explicitly.

## What stays open

The decomposition `u_in = u_loc + w` itself, with `w = 0` for `|x| < R` and
`‖w‖_p ≲ R^{-(p-3)/p}`, is the next step of Section 2.2 and is not in this module.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace NavierStokes.Nonuniqueness.Exact

/-- The annulus `A_R = {ξ ∈ ℝ³ : R < |ξ| < 2R}` of arXiv:2509.25116v3, p. 16. -/
def annulus (R : ℝ) : Set (ℝ^3) := {ξ | R < ‖ξ‖ ∧ ‖ξ‖ < 2 * R}

/-- **The Bogovskii operator on the annulus** (arXiv:2509.25116v3, p. 16, "via the Bogovskii
operator"). There is a family `B R` such that, for every `R > 0` and every smooth `g` whose
support lies in `A_R = {R < |ξ| < 2R}`, the field `B R g` is smooth with compact support in `A_R`
and, if `g` has mean zero, `∇· (B R g) = g`. For every `1 ≤ q ≤ ∞` there is `C`, independent of
`R` and `g`, with `‖B R g‖_q ≤ C R ‖g‖_q`.

The annulus is the union of six caps in the directions `±eᵢ`, each star-shaped about a small
ball, and `B R` adds Bogovskii's formula over the caps. -/
theorem exists_bogovskii_annulus :
    ∃ B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3,
      (∀ R : ℝ, 0 < R → ∀ g : ℝ^3 → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ annulus R →
        ContDiff ℝ ∞ (B R g) ∧ HasCompactSupport (B R g) ∧ tsupport (B R g) ⊆ annulus R ∧
          ((∫ x, g x = 0) → ∀ x, ∇· (B R g) x = g x)) ∧
      ∀ q : ℝ≥0∞, 1 ≤ q → ∃ C : ℝ≥0, ∀ R : ℝ, 0 < R → ∀ g : ℝ^3 → ℝ, ContDiff ℝ ∞ g →
        tsupport g ⊆ annulus R →
          eLpNorm (B R g) q volume ≤ C * ENNReal.ofReal R * eLpNorm g q volume := by
  have h3 : √((3 : ℕ) : ℝ) * 1 < 2 := by
    rw [mul_one, Real.sqrt_lt' two_pos]
    norm_num
  have hshell (R : ℝ) :
      BoussinesqBlowup.Lit.CalderonZygmund.shell (R * 1) (R * 2) = annulus R := by
    ext ξ
    simp [BoussinesqBlowup.Lit.CalderonZygmund.shell, annulus, mul_comm]
  obtain ⟨B, hB, hBq⟩ := BoussinesqBlowup.Lit.CalderonZygmund.exists_bogovskii_shell
    (n := 3) (by norm_num) one_pos h3
  simp only [hshell] at hB hBq
  exact ⟨B, hB, hBq⟩

end NavierStokes.Nonuniqueness.Exact
