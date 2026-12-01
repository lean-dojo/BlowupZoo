/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.InnerComparisons
public import EulerBlowup.Boundary.Stability.FiniteRankSpan

/-!
# The main source of the finite-rank vorticity (the field `modeSource`)

## Motivation

In the cylinder the main part of the velocity of the finite-rank vorticity `ω̂₂` is the planar
velocity of a modified source `Ω(ω̂₂)`, not of `ω̂₂` itself. How far is `Ω(ω̂₂)` from `ω̂₂` in the
norm `X₁`, although `ω̂₂` need not lie in `X₁`? (step 4 of the Euler outline, the comparison of
Part I, Section 6.4.9; question `bb-euler`)

## The idea

Chen and Hou, Part I, Section 6.4.9, compare the velocity `u_M(ω̂₂) = ∇^⊥ (-Δ)^{-1} Ω(ω̂₂)` of the
finite-rank vorticity with the planar velocity `u_2D(ω̂₂)`; the difference is the velocity of the
error source `Ω(ω̂₂) - ω̂₂`, which they bound in `X₁` by `C_l S ‖|x|/⟨x⟩ ω̂₂‖_{X₁}`, using the extra
vanishing of `ω̂₂` at the origin: `ω̂₂` may have a nonzero quadratic jet `x y` and need not lie in
`X₁`.
This file proves the field `modeSource` of `InnerComparisons`, the unweighted bound
`‖Ω(ω̂₂) - ω̂₂‖_{X₁} ≤ K (δ + ν^{-γ})` under the bootstrap premise, from `P.Spec`, the bundle and
the vorticity budgets of the modes:

* the one-order gain at the wall (`exists_sourceNorm_mainSource_sub_le_of_height`):
  `‖Ω(f) - f‖_{X₁} ≲ C_l (S ‖w₂ f‖ + ‖x₁ f‖_{X₁})` in the weighted class;
* the uniform class bound `‖x₁ ω̂₂(t)‖_{X₁} ≤ C₁ C_V` from the pointwise bound `|ω̂₂| ≤ C_V |y|` of
  (6.92) and the finite-dimensional span of the modes
  (`SplitHistory.exists_finiteRankPart_omega_le`);
* `C_l S' < 2 (1 + L) δ` for the support radius `S' = 2 S(t) + 2 L + 1` of `ω̂₂`.

The bound is `O(δ)`; `ν^{-γ}` is not needed.

## Main results

* `exists_modeSourceComparison`: the field `modeSource` of `InnerComparisons`. There are `K ≥ 0`
  and `ν₁ ≥ 1` such that for every `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, split history and time `t` with the
  bootstrap premise on `[0, t]`, `‖Ω(ω̂₂) - ω̂₂‖_{X₁} ≤ K (δ + ν^{-γ})` (all profiles with
  `P.Spec`, all data and budgets with the bundle, all budgets `b` with
  `ModeVorticityCertificates D b`, all `χ`, `ν₂` and `γ`).

## Relations

The gain at the wall is `exists_sourceNorm_mainSource_sub_le_of_height`
(`Velocity/MainTermsWeighted.lean`). The weighted class of `ω̂₂` is
`finiteRankVorticityBound_of_certificates` (`FiniteRankVorticity.lean`) with
`SplitHistory.IsBootstrapTime.finiteRankPart_omega_le` (`InnerComparisons.lean`); the bound of
`x₁ ω̂₂` and the supported rescaled stream of `ω̂₂` are
`SplitHistory.exists_finiteRankPart_omega_le` and
`SplitHistory.IsSupportedHistory.isSupportedRescaledStream_finiteRankPart`
(`FiniteRankSpan.lean`). `exists_innerComparisons` (`InnerInputs.lean`) uses the result for the
field `modeSource`. No other module uses it.

## What stays open

`ModeVorticityCertificates D b`, the time-integrated bounds of the vorticities of the modes in
the weighted class, is a hypothesis (the field `modeVorticity` of `CylinderCertificates`); so
are `P.Spec` and the bundle. The constants `K` and `ν₁` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.40)-(6.42), (6.92),
  Section 6.4.9.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **The field `modeSource` of `InnerComparisons`**, Part I, Section 6.4.9: from `P.Spec`, the
bundle and the vorticity budgets of the modes, under the bootstrap premise on `[0, t]` the main
source `Ω` of `ω̂₂` with the stream `φ - φ₁` satisfies `‖Ω(ω̂₂) - ω̂₂‖_{X₁} ≤ K (δ + ν^{-γ})`. It
matters because the main part of the 3D velocity of `ω̂₂` minus its planar velocity is the planar
velocity of this difference. Proof: on the closed upper half-plane `ω̂₂` is the difference of the
even extensions of `ω` and `ω₁`, a supported source with radius `S' = 2 S(t) + 2 L + 1`, in the
weighted class with `‖w₂ ω̂₂‖_{X₁}, |ω̂₂(y)|/|y| ≤ C_V` (`IsBootstrapTime.finiteRankPart_omega_le`)
and with `‖x₁ ω̂₂‖_{X₁} ≤ C₁ C_V` (`exists_finiteRankPart_omega_le`); the one-order gain at the wall
(`exists_sourceNorm_mainSource_sub_le_of_height`) gives `O(C_l (S' + C₁) C_V) ⊂ O(δ)`. -/
theorem exists_modeSourceComparison (hP : P.Spec) (C : Certificates P D B) {b : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D b) {χ : ℝ → ℝ} {ν₂ γ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t →
        sourceNorm (fun x ↦ mainSource (S.scale t) (S.finiteRankPart P D χ ν t).omega
            (fun y ↦ S.stream t y - S.remainderStream t y) x -
          (S.finiteRankPart P D χ ν t).omega x) ≤ ENNReal.ofReal (K * (δ + ν ^ (-γ))) := by
  obtain ⟨νw, Cw, hνw, -, hCw, hJ⟩ := exists_sourceNorm_mainSource_sub_le_of_height
  obtain ⟨C₁, Lh, hC₁, -, hU⟩ := SplitHistory.exists_finiteRankPart_omega_le C
  set L := max B.spaceTime.support 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  obtain ⟨CV, ν₁, hν₁, hFV⟩ := finiteRankVorticityBound_of_certificates hP C hV (χ := χ)
    (ν₂ := ν₂) (ν₁ := max 1 (2 * (1 + L) / νw)) (le_max_left _ _)
  have hν₁1 : 1 ≤ ν₁ := (le_max_left _ _).trans hν₁
  set M := max CV 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  set K := Cw * (2 * (1 + L)) * (M + C₁ * M) with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, ν₁, hK0, hν₁1, fun ν hν δ hδ S t ht ↦ ?_⟩
  have hν1 : 1 ≤ ν := hν₁1.trans hν
  have hν0 : 0 < ν := zero_lt_one.trans_le hν1
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  have hδw : 2 * (1 + L) * δ ≤ νw := by
    have h := hδ.trans (inv_anti₀ (by positivity) ((le_max_right _ _).trans hν₁))
    rw [inv_div, le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨hEt, hV₁, hV₂⟩ := ht.finiteRankPart_omega_le C hFV hν hδ
  obtain ⟨-, -, -, hcS', -, -, -⟩ := hS.remainder_omega_mem_weighted hP C hν0 ht.mem hEt
  obtain ⟨hIS₂, h₂⟩ := hS.isSupportedRescaledStream_finiteRankPart hP C hν0 ht.mem hEt
  set c := S.scale t with hcdef
  set S' := 2 * S.support t + 2 * L + 1 with hS'def
  set ω₂ := (S.finiteRankPart P D χ ν t).omega with hω₂def
  set f := fun y ↦ PDE.Analysis.evenReflection (S.perturbation P χ ν t).omega y -
    PDE.Analysis.evenReflection (S.remainder t).omega y with hfdef
  -- the classes of `f`
  have hw : EqOn (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω₂ x)
      (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) quadrant := fun y hy ↦ by
    simp only [hfdef, h₂ y hy.2.le]
  have hn : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal M := by
    rw [← sourceNorm_congr hw]
    exact hV₁.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hlin : ∀ y : ℝ^2, 0 < y 1 → |f y| ≤ M * ‖y‖ := fun y hy ↦ by
    simp only [hfdef]
    rw [h₂ y hy.le]
    exact (hV₂ y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hlinM : ∀ y : ℝ^2, 0 < y 1 → |ω₂ y| ≤ M * ‖y‖ := fun y hy ↦
    (hV₂ y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hheight : sourceNorm (fun x ↦ x 1 * f x) ≤ ENNReal.ofReal (C₁ * M) := by
    have hq : EqOn (fun x ↦ x 1 * ω₂ x) (fun x ↦ x 1 * f x) quadrant := fun y hy ↦ by
      simp only [hfdef, h₂ y hy.2.le]
    rw [← sourceNorm_congr hq]
    exact (hU χ ν ν₂ δ S hS t ht.mem M hlinM).1
  have hcS : c * (1 + S') < νw := hcS'.trans_le hδw
  have hdiff := hJ hIS₂ hcS hn hlin (by positivity) hheight
  have hm : EqOn (fun x ↦ mainSource c ω₂ (fun y ↦ S.stream t y - S.remainderStream t y) x - ω₂ x)
      (fun x ↦ mainSource c f (fun y ↦ S.stream t y - S.remainderStream t y) x - f x)
      quadrant := fun y hy ↦ by
    simp only [mainSource, weightedVorticity, hfdef, h₂ y hy.2.le]
  rw [sourceNorm_congr hm]
  refine hdiff.trans (ENNReal.ofReal_le_ofReal ?_)
  have hc : 0 < c := hIS₂.scale_pos
  have hS1 : 1 ≤ S' := hIS₂.one_le
  have hcS'' : c * S' ≤ 2 * (1 + L) * δ := by
    have : c * S' ≤ c * (1 + S') := mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith
  have hc1 : c ≤ 2 * (1 + L) * δ := by
    have : c ≤ c * S' := le_mul_of_one_le_right hc.le hS1
    linarith
  have hνγ : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  have hC₁M : 0 ≤ C₁ * M := by positivity
  calc Cw * c * (S' * M + C₁ * M) = Cw * ((c * S') * M + c * (C₁ * M)) := by ring
    _ ≤ Cw * ((2 * (1 + L) * δ) * M + (2 * (1 + L) * δ) * (C₁ * M)) := by
        gcongr
    _ = K * δ := by rw [hKdef]; ring
    _ ≤ K * (δ + ν ^ (-γ)) := mul_le_mul_of_nonneg_left (by linarith) hK0

end Euler.BoundaryBlowup
