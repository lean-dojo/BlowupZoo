/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.CellStream
public import EulerBlowup.Boundary.LocalTheory.CellStreamLowerWeights
public import PDE.Fluid.Euler.Axisymmetric.StreamLocalizationPeriodic
import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.HarmonicRegion
import PDE.Fluid.Incompressible.HalfPlane.VelocityHigherOrder
import PDE.Spaces.Sobolev.Extension.HalfSpace.Reflection.HigherOrder.ClassicalExtension
import PDE.FDeriv.Laplacian.Product
import PDE.FDeriv.Laplacian.Regularity
import PDE.FDeriv.PartialDeriv.Regularity
import PDE.FDeriv.Reflection.Coordinate

/-!
# The stream function of the cell for vorticities of class `C²`

## Motivation

The stream function of the cell is built first for vorticities of class `C⁶`. Does a vorticity
of class `C²` near the wall have one as well? The local theory needs it, because its vorticities
are of class `C^{k,α}` with `k ≥ 2` (step 1 of the Euler outline, the local theory near the wall;
question `bb-euler`).

## The idea

Let `ω` be of class `C^m`, `m ≥ 2`, within the closed upper half-plane, odd in `x` there and
vanishing there outside a disc of radius `R < 1/2`. Let `χ` be an even cutoff equal to `1` on
that disc, and `G` the half-plane Green potential of a compactly supported `C^m` extension of
`χ r^{3/2} ω` across the wall. Then `G` is `C^{m+1}` within the closed half-plane, smooth outside
the disc, odd in `x` and zero on the wall, and `h = χ r^{-1/2} G` satisfies

```text
-Δh + h_y / r + h / r² = r (ω + ω'),   ω' = (3/4) χ r^{-7/2} G - r^{-3/2} (2 ∇χ·∇G + G Δχ)
```

in the cell. The factor `r^{1/2}` is an integrating factor: it removes the first-order term of
the elliptic operator of the cell and leaves the Laplacian with the potential `(3/4) r⁻²`. After
extension across the wall, odd symmetrization and periodization in `x`, `h` is a rescaled stream
function of `ω + ω'`. The correction `ω'` is of class `C^{m+1}` within the closed half-plane, odd
in `x`, and vanishes outside a disc of radius less than `1/2`, because the commutator
`2 ∇χ·∇G + G Δχ` lives where `G` is smooth. Subtracting a stream function of `ω'` gives one of
`ω`: each step gains one derivative, and four steps down from the `C⁶` theorem
`exists_isRescaledStream_of_contDiffOn` reach `C²`.

## Main results

* `exists_isRescaledStream_of_contDiffOn_two`: a rescaled stream function at the scale one exists
  for **all** vorticities of class `C²` within the closed upper half-plane, odd in `x` there and
  vanishing there outside a disc of radius `R < 1/2`.
* `exists_isRescaledStream_of_succ`: one step of the descent, from class `C^{m+1}` to class `C^m`,
  for **all** `m ≥ 2`.
* `exists_isRescaledStream_of_potential`: the localization with the potential `G` as a
  hypothesis, for **all** `k ≥ 2`, even cutoffs and potentials with the stated properties.
* `isRescaledStream_add_vorticityCorrection`: the localized stream is a rescaled stream function
  of `ω + ω'` (**all** even cutoffs and potentials with the stated properties).
* `cutoffCommutator`, `vorticityCorrection`: the commutator `2 ∇χ·∇G + G Δχ` and the correction
  `ω'` (definitions). `neg_laplacian_cutoff_mul`, `cutoffCommutator_eq_zero`,
  `contDiff_cutoffCommutator`, `cutoffCommutator_reflect`: the commutator is the error of the
  product rule, vanishes where the cutoff is constant, is smooth, and is odd in `x`.

## Relations

The descent starts from `exists_isRescaledStream_of_contDiffOn` and subtracts with
`IsRescaledStream.sub` (`CellStream.lean`). It uses the even cutoffs and the weights
`cutoffInvFactor`, `cutoffInvRadiusFactor`, `cutoffPotentialFactor` of
`CellStreamLowerWeights.lean`, the weight `wallVorticityWeight` of `NearWallVelocityWeights.lean`,
the identity `laplacian_mul_integratingFactor` of `IntegratingFactor.lean`, and the half-plane
Green potential of the library with its regularity up to the wall.

`CellStreamLowerHolder.lean` applies `exists_isRescaledStream_of_potential` once more, with
`exists_isRescaledStream_of_contDiffOn_two` as its hypothesis, to reach Hölder vorticities.
`Stability/ProfileStream.lean` uses `exists_isRescaledStream_of_contDiffOn_two`.

## What stays open

The statements are at the scale one and for supports in a disc of radius below `1/2`. The
descent stops at `C²`: the step is proved for vorticities of class `C^m` with `m ≥ 2`. Hölder
vorticities are treated in `CellStreamLowerHolder.lean`.
-/

@[expose] public noncomputable section

open Set Filter PDE.Common Euler.Cylinder GreenFunction Boussinesq.BoundaryBlowup
open PDE (laplacian partialDeriv)
open scoped Topology

open PDE (laplacian_mul partialDeriv_congr_nhds partialDeriv_neg)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-- The commutator `2 ∇χ·∇G + G Δχ` of a cutoff `χ` with the Laplacian. -/
def cutoffCommutator (χ G : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  2 * ∑ j : Fin 2, (∂[j] χ) x * (∂[j] G) x + G x * laplacian χ x

/-- The vorticity `(3/4) χ r^{-7/2} G - χ' r^{-3/2} (2 ∇χ·∇G + G Δχ)` left over by the localized
stream `χ r^{-1/2} G`, with a second cutoff `χ'` equal to `1` on the support of the
commutator. -/
def vorticityCorrection (χ' χ G : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  cutoffPotentialFactor χ x * G x - cutoffInvRadiusFactor χ' x * cutoffCommutator χ G x

variable {χ χ' G : ℝ^2 → ℝ} {a b ρ : ℝ}

/-- `-Δ(χ G) = χ (-ΔG) - (2 ∇χ·∇G + G Δχ)`. -/
theorem neg_laplacian_cutoff_mul {x : ℝ^2} (hχ : ContDiffAt ℝ 2 χ x)
    (hG : ContDiffAt ℝ 2 G x) :
    -laplacian (fun y ↦ χ y * G y) x = χ x * -laplacian G x - cutoffCommutator χ G x := by
  rw [laplacian_mul hχ hG]
  unfold cutoffCommutator
  ring

/-- The commutator vanishes where the cutoff is locally constant. -/
theorem cutoffCommutator_eq_zero (hχ : IsWallCutoff χ a b) (G : ℝ^2 → ℝ) {x : ℝ^2}
    (hx : ‖x‖ < a ∨ b < ‖x‖) : cutoffCommutator χ G x = 0 := by
  simp [cutoffCommutator, hχ.partialDeriv_eq_zero _ hx, hχ.laplacian_eq_zero hx]

/-- For `G` smooth outside the closed disc of radius `ρ < a`, the commutator is smooth. -/
theorem contDiff_cutoffCommutator (hχ : IsWallCutoff χ a b)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G {y | ρ < ‖y‖}) (hρ : ρ < a) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffCommutator χ G) := by
  have hU : IsOpen {y : ℝ^2 | ρ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  refine contDiff_of_contDiffOn_of_eqOn_zero hU (Metric.isOpen_ball (x := 0) (ε := a)) ?_ ?_ ?_
  · refine eq_univ_of_forall fun y ↦ ?_
    by_cases h : ρ < ‖y‖
    · exact Or.inl h
    · exact Or.inr (by rw [Metric.mem_ball, dist_zero_right]; linarith [not_lt.1 h])
  · unfold cutoffCommutator
    exact (contDiffOn_const.mul (ContDiffOn.sum fun j _ ↦
      (hχ.contDiff.partialDeriv j).contDiffOn.mul (hG.partialDeriv j hU (by simp)))).add
      (hG.mul (hχ.contDiff.coordinate_laplacian (by simp)).contDiffOn)
  · intro y hy
    exact cutoffCommutator_eq_zero hχ G (Or.inl (by simpa using hy))

/-- For an even cutoff and `G` odd in `x` and smooth outside the closed disc of radius `ρ < a`,
the commutator is odd in `x`. -/
theorem cutoffCommutator_reflect (hχ : IsEvenWallCutoff χ a b)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G {y | ρ < ‖y‖}) (hρ : ρ < a)
    (hGodd : ∀ x, G (coordinateReflection (0 : Fin 2) x) = -G x) (x : ℝ^2) :
    cutoffCommutator χ G (coordinateReflection (0 : Fin 2) x) = -cutoffCommutator χ G x := by
  have hn := norm_coordinateReflection (0 : Fin 2) x
  rcases lt_or_ge ‖x‖ a with hx | hx
  · rw [cutoffCommutator_eq_zero hχ.toIsWallCutoff G (Or.inl hx),
      cutoffCommutator_eq_zero hχ.toIsWallCutoff G (Or.inl (hn ▸ hx)), neg_zero]
  have hU : IsOpen {y : ℝ^2 | ρ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hGy : DifferentiableAt ℝ G (coordinateReflection (0 : Fin 2) x) :=
    (hG.contDiffAt (hU.mem_nhds (show ρ < ‖coordinateReflection (0 : Fin 2) x‖ by
      rw [hn]; linarith))).differentiableAt (by simp)
  have hχy : DifferentiableAt ℝ χ (coordinateReflection (0 : Fin 2) x) :=
    hχ.contDiff.differentiable (by simp) _
  have hχe : (fun z ↦ χ (coordinateReflection (0 : Fin 2) z)) = χ := funext hχ.even
  have hGe : (fun z ↦ G (coordinateReflection (0 : Fin 2) z)) = -G := funext hGodd
  have h0χ := partialDeriv_comp_coordinateReflection_same (0 : Fin 2) χ x hχy
  have h1χ := partialDeriv_comp_coordinateReflection_of_ne (0 : Fin 2) 1 (by decide) χ x hχy
  have hΔχ := laplacian_comp_coordinateReflection (0 : Fin 2) χ x (hχ.contDiff.of_le (by simp))
  have h0G := partialDeriv_comp_coordinateReflection_same (0 : Fin 2) G x hGy
  have h1G := partialDeriv_comp_coordinateReflection_of_ne (0 : Fin 2) 1 (by decide) G x hGy
  rw [hχe] at h0χ h1χ hΔχ
  rw [hGe, partialDeriv_neg] at h0G h1G
  simp only [cutoffCommutator, Fin.sum_univ_two]
  rw [hGodd x, ← h1χ, ← hΔχ, show (∂[(0 : Fin 2)] χ) (coordinateReflection (0 : Fin 2) x) =
      -(∂[(0 : Fin 2)] χ) x by linarith,
    show (∂[(0 : Fin 2)] G) (coordinateReflection (0 : Fin 2) x) = (∂[(0 : Fin 2)] G) x by
      linarith, ← h1G]
  ring

/-- **The localized stream.** Let `χ` be an even cutoff vanishing outside the disc of radius
`b < 3/4` and `χ'` an even cutoff equal to `1` on the disc of radius `3/4`. Let `G` be odd in
`x`, zero on the wall, and `-ΔG = χ r^{3/2} ω` in the open upper half-plane, where `χ = 1` on the
support of `ω`. For a `C²` function `E` equal to `χ r^{-1/2} G` on the closed upper half-plane,
the periodization in `x` of the odd part of `χ' E` is a rescaled stream function of
`ω + vorticityCorrection χ' χ G` at the scale one. -/
theorem isRescaledStream_add_vorticityCorrection {ω E : ℝ^2 → ℝ} (hχ : IsEvenWallCutoff χ a b)
    (hb : b < 3 / 4) (hχ' : IsEvenWallCutoff χ' (3 / 4) (7 / 8))
    (hGodd : ∀ x, G (coordinateReflection (0 : Fin 2) x) = -G x)
    (hGwall : ∀ x : ℝ^2, x 1 = 0 → G x = 0)
    (hGeq : ∀ x : ℝ^2, 0 < x 1 →
      ContDiffAt ℝ 2 G x ∧ -laplacian G x = wallVorticityWeight χ x * ω x)
    (hone : ∀ x : ℝ^2, 0 < x 1 → ω x ≠ 0 → χ x = 1)
    (hE : ContDiff ℝ 2 E)
    (hEeq : EqOn E (fun x ↦ cutoffInvFactor χ x * G x) {y : ℝ^2 | 0 ≤ y 1}) :
    IsRescaledStream 1 (fun x ↦ ω x + vorticityCorrection χ' χ G x)
      (periodizeTangential two_pos fun x ↦
        (χ' x * E x - χ' (coordinateReflection (0 : Fin 2) x) *
          E (coordinateReflection (0 : Fin 2) x)) / 2) := by
  set Eo : ℝ^2 → ℝ := fun x ↦ (χ' x * E x - χ' (coordinateReflection (0 : Fin 2) x) *
    E (coordinateReflection (0 : Fin 2) x)) / 2 with hEo
  have hnorm (x : ℝ^2) (i : Fin 2) : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
  have hn (x : ℝ^2) : ‖coordinateReflection (0 : Fin 2) x‖ = ‖x‖ :=
    norm_coordinateReflection _ x
  have hσ1 (x : ℝ^2) : (coordinateReflection (0 : Fin 2) x) 1 = x 1 :=
    coordinateReflection_apply_of_ne 0 1 (by decide) x
  -- `χ' E` and the odd part of `χ' E` are `χ r^{-1/2} G` on the closed half-plane.
  have hD : ∀ x : ℝ^2, 0 ≤ x 1 → χ' x * E x = cutoffInvFactor χ x * G x := by
    intro x hx
    rw [hEeq hx]
    by_cases hx' : ‖x‖ ≤ 3 / 4
    · rw [hχ'.eq_one x hx', one_mul]
    · simp [cutoffInvFactor, hχ.eq_zero x (by linarith [not_le.1 hx'])]
  have hEoH : ∀ x : ℝ^2, 0 ≤ x 1 → Eo x = cutoffInvFactor χ x * G x := by
    intro x hx
    simp only [hEo]
    rw [hD x hx, hD _ (by rw [hσ1]; exact hx), cutoffInvFactor_reflect hχ, hGodd]
    ring
  have hEoN : ∀ x : ℝ^2, 7 / 8 ≤ ‖x‖ → Eo x = 0 := by
    intro x hx
    simp [hEo, hχ'.eq_zero x hx, hχ'.eq_zero _ (by rw [hn]; exact hx)]
  have hEo0 : ∀ x : ℝ^2, 7 / 8 < |x 0| → Eo x = 0 := fun x hx ↦
    hEoN x (hx.le.trans (hnorm x 0))
  have hEoodd : ∀ x, Eo (coordinateReflection (0 : Fin 2) x) = -Eo x := by
    intro x
    simp only [hEo]
    rw [coordinateReflection_involutive]
    ring
  have hEo2 : ContDiff ℝ 2 Eo := by
    have hD2 : ContDiff ℝ 2 (fun x ↦ χ' x * E x) := (hχ'.contDiff.of_le (by simp)).mul hE
    have hσ : ContDiff ℝ 2 (coordinateReflection (0 : Fin 2) : ℝ^2 → ℝ^2) :=
      (contDiff_coordinateReflection (0 : Fin 2) ⊤).of_le (by simp)
    exact (hD2.sub (hD2.comp hσ)).div_const 2
  refine ⟨contDiff_periodizeTangential two_pos hEo0 (by norm_num) (by norm_num) hEo2,
    fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x _ ↦ periodizeTangential_reflect two_pos hEo0 (by norm_num) hEoodd x, fun x ↦ ?_⟩
  · -- The equation.
    obtain ⟨hx0, hx1, hx2⟩ := hx
    rw [div_one] at hx0 hx2
    set h : ℝ^2 → ℝ := fun y ↦ cutoffInvFactor χ y * G y with hh
    have hloc : periodizeTangential two_pos Eo =ᶠ[𝓝 x] h := by
      have hup : {y : ℝ^2 | 0 < y 1} ∈ 𝓝 x := (isOpen_lt continuous_const
        (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous).mem_nhds hx1
      filter_upwards [periodizeTangential_eventuallyEq two_pos (F := Eo)
        (show |x 0| < 2 / 2 by rw [div_self two_ne_zero]; exact hx0), hup] with y hy hy1
      rw [hy]
      exact hEoH y (le_of_lt hy1)
    have hG2 := (hGeq x hx1).1
    have hh2 : ContDiffAt ℝ 2 h x :=
      ((contDiff_cutoffInvFactor hχ.toIsWallCutoff).contDiffAt.of_le (by simp)).mul hG2
    have hr : 0 < radius 1 x := by simp only [radius]; linarith
    have hq : 0 < integratingFactor 1 x := Real.sqrt_pos.2 hr
    have hhq : (fun y ↦ h y * integratingFactor 1 y) = fun y ↦ χ y * G y := by
      funext y
      by_cases hy : χ y = 0
      · simp [hh, cutoffInvFactor, hy]
      · have hy' : ‖y‖ < 1 / 1 := by
          rw [div_one]
          by_contra hc
          exact hy (hχ.eq_zero y (by linarith [not_lt.1 hc, hχ.lt_one]))
        have hqy : 0 < integratingFactor 1 y :=
          Real.sqrt_pos.2 (radius_pos_of_norm_lt one_pos hy')
        simp only [hh, cutoffInvFactor]
        field_simp
    have key1 := laplacian_mul_integratingFactor (Cl := 1) hh2 hr
    have hhqx : h x * integratingFactor 1 x = χ x * G x := congrFun hhq x
    rw [hhq, hhqx] at key1
    have key2 := neg_laplacian_cutoff_mul (hχ.contDiff.contDiffAt.of_le (by simp)) hG2
    rw [(hGeq x hx1).2] at key2
    have key4 : χ x * (wallVorticityWeight χ x * ω x) =
        radius 1 x * integratingFactor 1 x * ω x := by
      by_cases hω : ω x = 0
      · simp [hω]
      · simp [wallVorticityWeight, hone x hx1 hω]
    have key5 : χ' x * cutoffCommutator χ G x = cutoffCommutator χ G x := by
      by_cases hx' : ‖x‖ ≤ 3 / 4
      · rw [hχ'.eq_one x hx', one_mul]
      · rw [cutoffCommutator_eq_zero hχ.toIsWallCutoff G (Or.inr (by linarith [not_le.1 hx'])),
          mul_zero]
    rw [key4] at key2
    change -laplacian (periodizeTangential two_pos Eo) x +
        1 / radius 1 x * (∂[(1 : Fin 2)] (periodizeTangential two_pos Eo)) x +
        1 ^ 2 / radius 1 x ^ 2 * periodizeTangential two_pos Eo x =
      radius 1 x * (ω x + vorticityCorrection χ' χ G x)
    rw [EuclideanLaplacian.laplacian_congr_nhds hloc, partialDeriv_congr_nhds 1 hloc,
      hloc.eq_of_nhds]
    simp only [vorticityCorrection, cutoffPotentialFactor, cutoffInvRadiusFactor]
    rw [mul_right_comm (χ' x), key5]
    set L := -laplacian h x + 1 / radius 1 x * (∂[(1 : Fin 2)] h) x +
      1 ^ 2 / radius 1 x ^ 2 * h x with hL
    set r := radius 1 x
    set q := integratingFactor 1 x
    have hL' : L = q⁻¹ * (-laplacian (fun y ↦ χ y * G y) x +
        3 / 4 * (1 ^ 2 / r ^ 2) * (χ x * G x)) := by
      rw [key1]
      field_simp
      ring
    rw [hL', key2]
    field_simp
    ring
  · -- The wall and the axis.
    obtain ⟨x', hx'1, hφ⟩ := exists_periodizeTangential_eq two_pos (F := Eo) x
    rw [hφ]
    rcases hx with hx | hx
    · rw [hEoH x' (by rw [hx'1, hx]), hGwall x' (hx'1.trans hx), mul_zero]
    · refine hEoN x' ?_
      have := hnorm x' 1
      rw [hx'1, hx, div_one, abs_one] at this
      linarith
  · -- Periodicity.
    rw [div_one]
    exact periodizeTangential_add two_pos x

/-- **Localization.** Let every vorticity of class `C^k`, `k ≥ 2`, within the closed upper
half-plane, odd in `x` there and vanishing there outside a disc of radius less than `1/2`, have a
rescaled stream function at the scale one. Let `χ` be an even cutoff vanishing outside the disc
of radius `b < 1/2` and equal to `1` on the support of `ω`, and let `G` be `C^k` within the
closed half-plane, smooth outside the closed disc of radius `ρ < a`, odd in `x`, zero on the
wall, with `-ΔG = χ r^{3/2} ω` in the open upper half-plane. Then `ω` has a rescaled stream
function at the scale one.

This is the step that the `C²` case and the Hölder case share; they differ in the potential.
Proof: the localized stream `χ r^{-1/2} G` is a stream function of `ω` plus a correction of class
`C^k`, whose stream function exists by the hypothesis and is subtracted. -/
theorem exists_isRescaledStream_of_potential {k : ℕ} (hk : 2 ≤ k)
    (ih : ∀ ω : ℝ^2 → ℝ, ContDiffOn ℝ k ω {y : ℝ^2 | 0 ≤ y 1} → IsTangentiallyOdd ω →
      ∀ R < 1 / 2, (∀ x : ℝ^2, 0 ≤ x 1 → R ≤ ‖x‖ → ω x = 0) → ∃ φ, IsRescaledStream 1 ω φ)
    {ω : ℝ^2 → ℝ} (hχ : IsEvenWallCutoff χ a b) (hρ : ρ < a) (hb : b < 1 / 2)
    (hGH : ContDiffOn ℝ k G {y : ℝ^2 | 0 ≤ y 1})
    (hGU : ContDiffOn ℝ (⊤ : ℕ∞) G {y | ρ < ‖y‖})
    (hGodd : ∀ x, G (coordinateReflection (0 : Fin 2) x) = -G x)
    (hGwall : ∀ x : ℝ^2, x 1 = 0 → G x = 0)
    (hGeq : ∀ x : ℝ^2, 0 < x 1 → -laplacian G x = wallVorticityWeight χ x * ω x)
    (hone : ∀ x : ℝ^2, 0 < x 1 → ω x ≠ 0 → χ x = 1) :
    ∃ φ, IsRescaledStream 1 ω φ := by
  have htop (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  have hk2 : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  -- A second even cutoff, equal to one on the disc of radius `3/4`.
  obtain ⟨χ', hχ'⟩ := exists_isEvenWallCutoff (a := 3 / 4) (b := 7 / 8) (by norm_num)
    (by norm_num) (by norm_num)
  have hGeq' : ∀ x : ℝ^2, 0 < x 1 →
      ContDiffAt ℝ 2 G x ∧ -laplacian G x = wallVorticityWeight χ x * ω x := by
    intro x hx
    refine ⟨(hGH.contDiffAt ?_).of_le hk2, hGeq x hx⟩
    exact mem_of_superset ((isOpen_lt continuous_const
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous).mem_nhds hx)
      fun y hy ↦ le_of_lt hy
  -- The localized stream `χ r^{-1/2} G` is `C²` up to the wall; extend it to the plane.
  have hh : ContDiffOn ℝ (2 : ℕ) (fun x ↦ cutoffInvFactor χ x * G x) {y : ℝ^2 | 0 ≤ y 1} :=
    ((contDiff_cutoffInvFactor hχ.toIsWallCutoff).of_le (htop 2)).contDiffOn.mul
      (hGH.of_le hk2)
  have hhc : HasCompactSupport (fun x ↦ cutoffInvFactor χ x * G x) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) b) fun x hx ↦ by
      simp [cutoffInvFactor, hχ.eq_zero x (le_of_lt (by simpa using hx))]
  obtain ⟨E, hE, -, hEeq⟩ :=
    PDE.Analysis.exists_contDiff_compact_extension_halfSpace (1 : Fin 2) 2 hh hhc
  -- It is a rescaled stream function of `ω` plus the correction.
  have hφ₁ := isRescaledStream_add_vorticityCorrection hχ (by linarith) hχ' hGodd hGwall hGeq'
    hone hE hEeq
  -- The correction is `C^k` up to the wall, odd in `x`, and vanishes outside a disc of radius
  -- below `1/2`.
  have hcomm := contDiff_cutoffCommutator hχ.toIsWallCutoff hGU hρ
  have hω' : ContDiffOn ℝ k (vorticityCorrection χ' χ G) {y : ℝ^2 | 0 ≤ y 1} :=
    (((contDiff_cutoffPotentialFactor hχ.toIsWallCutoff).of_le (htop k)).contDiffOn.mul
      hGH).sub
      (((contDiff_cutoffInvRadiusFactor hχ'.toIsWallCutoff).mul hcomm).of_le
        (htop k)).contDiffOn
  have hω'odd : IsTangentiallyOdd (vorticityCorrection χ' χ G) := fun x _ ↦ by
    simp only [vorticityCorrection]
    rw [cutoffPotentialFactor_reflect hχ, cutoffInvRadiusFactor_reflect hχ', hGodd,
      cutoffCommutator_reflect hχ hGU hρ hGodd]
    ring
  have hω'supp : ∀ x : ℝ^2, 0 ≤ x 1 → (b + 1 / 2) / 2 ≤ ‖x‖ →
      vorticityCorrection χ' χ G x = 0 := by
    intro x _ hx
    have hbx : b < ‖x‖ := by linarith
    simp [vorticityCorrection, cutoffPotentialFactor, hχ.eq_zero x hbx.le,
      cutoffCommutator_eq_zero hχ.toIsWallCutoff G (Or.inr hbx)]
  -- By the hypothesis the correction has a stream function; subtract it.
  obtain ⟨φ', hφ'⟩ := ih _ hω' hω'odd _ (by linarith) hω'supp
  have hsub : (fun x ↦ ω x + vorticityCorrection χ' χ G x) - vorticityCorrection χ' χ G = ω := by
    funext x
    simp
  have h := hφ₁.sub hφ'
  rw [hsub] at h
  exact ⟨_, h⟩

/-- **One localization step.** If every vorticity of class `C^{m+1}` within the closed upper
half-plane, odd in `x` there and vanishing there outside a disc of radius less than `1/2`, has a
rescaled stream function at the scale one, then so does every such vorticity of class `C^m`,
`m ≥ 2`. -/
theorem exists_isRescaledStream_of_succ {m : ℕ} (hm : 2 ≤ m)
    (ih : ∀ ω : ℝ^2 → ℝ, ContDiffOn ℝ (m + 1 : ℕ) ω {y : ℝ^2 | 0 ≤ y 1} →
      IsTangentiallyOdd ω → ∀ R < 1 / 2, (∀ x : ℝ^2, 0 ≤ x 1 → R ≤ ‖x‖ → ω x = 0) →
        ∃ φ, IsRescaledStream 1 ω φ)
    {ω : ℝ^2 → ℝ} (hω : ContDiffOn ℝ m ω {y : ℝ^2 | 0 ≤ y 1}) (hodd : IsTangentiallyOdd ω)
    {R : ℝ} (hR : R < 1 / 2) (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → R ≤ ‖x‖ → ω x = 0) :
    ∃ φ, IsRescaledStream 1 ω φ := by
  have htop (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  set R₀ := max R (1 / 4)
  have hR₀ : R₀ < 1 / 2 := max_lt hR (by norm_num)
  have hR₀' : 1 / 4 ≤ R₀ := le_max_right _ _
  have hsupp₀ : ∀ x : ℝ^2, 0 ≤ x 1 → R₀ < ‖x‖ → ω x = 0 := fun x hx hn ↦
    hsupp x hx ((le_max_left _ _).trans hn.le)
  obtain ⟨χ, hχ⟩ := exists_isEvenWallCutoff (a := R₀ + (1 / 2 - R₀) / 4)
    (b := R₀ + (1 / 2 - R₀) / 2) (by linarith) (by linarith) (by linarith)
  -- The localized source and its extension across the wall.
  have hf : ContDiffOn ℝ m (fun x ↦ wallVorticityWeight χ x * ω x) {y : ℝ^2 | 0 ≤ y 1} :=
    ((contDiff_wallVorticityWeight hχ.toIsWallCutoff).of_le (htop m)).contDiffOn.mul hω
  have hfc : HasCompactSupport (fun x ↦ wallVorticityWeight χ x * ω x) :=
    (hasCompactSupport_wallVorticityWeight hχ.toIsWallCutoff).mul_right
  obtain ⟨F, hF, hFc, hFeq⟩ :=
    PDE.Analysis.exists_contDiff_compact_extension_halfSpace (1 : Fin 2) m hf hfc
  have hFsupp : ∀ y : ℝ^2, 0 ≤ y 1 → R₀ < ‖y‖ → F y = 0 := fun y hy hn ↦ by
    rw [hFeq hy]
    simp [hsupp₀ y hy hn]
  have hFodd : ∀ y ∈ SobolevSpace.HalfSpace.upper 2,
      F (coordinateReflection (0 : Fin 2) y) = -F y := by
    intro y hy
    have hy1 : 0 ≤ y 1 := le_of_lt hy
    have hσ1 : 0 ≤ (coordinateReflection (0 : Fin 2) y) 1 := by
      rw [coordinateReflection_apply_of_ne 0 1 (by decide)]
      exact hy1
    simp only [hFeq hσ1, hFeq hy1]
    rw [wallVorticityWeight_reflect hχ, hodd y hy1, mul_neg]
  -- Its half-plane Green potential.
  have hGH : ContDiffOn ℝ (m + 1 : ℕ) (halfSpaceGreenPotential F) {y : ℝ^2 | 0 ≤ y 1} := by
    exact_mod_cast IncompressibleFlow.contDiffOn_halfSpaceGreenPotential hF.contDiffOn hFsupp
  refine exists_isRescaledStream_of_potential (by omega) ih hχ (ρ := R₀) (by linarith)
    (by linarith) hGH (contDiffOn_halfSpaceGreenPotential_of_eq_zero_outside hF.continuous hFc
      fun y hy hn ↦ hFsupp y (le_of_lt hy) hn)
    (fun x ↦ (halfSpaceGreenPotential_coordinateReflection_of_odd (by decide) F x hFodd
      (hasIntegrableHalfSpaceGreenPotential_of_continuous hF.continuous hFc x)).2)
    (fun x hx ↦ halfSpaceGreenPotential_boundary F hx) (fun x hx ↦ ?_) (fun x hx hω0 ↦ ?_)
  · rw [(halfSpaceGreenPotential_local_poisson hF.continuous hFc hx
      (hF.contDiffAt.of_le (by exact_mod_cast hm))).2]
    exact hFeq hx.le
  · refine hχ.eq_one x ?_
    by_contra h
    exact hω0 (hsupp₀ x hx.le (by linarith [not_le.1 h]))

/-- Downward induction from the `C⁶` theorem to vorticities of class `C^m`, `m ≥ 2`. -/
private theorem exists_isRescaledStream_of_add_eq_six : ∀ j m : ℕ, m + j = 6 → 2 ≤ m →
    ∀ ω : ℝ^2 → ℝ, ContDiffOn ℝ m ω {y : ℝ^2 | 0 ≤ y 1} → IsTangentiallyOdd ω →
      ∀ R < 1 / 2, (∀ x : ℝ^2, 0 ≤ x 1 → R ≤ ‖x‖ → ω x = 0) → ∃ φ, IsRescaledStream 1 ω φ
  | 0, m, hj, _, ω, hω, hodd, R, hR, hsupp => by
    obtain rfl : m = 6 := by omega
    exact exists_isRescaledStream_of_contDiffOn one_pos hω hodd fun x hx hn ↦
      hsupp x hx (by linarith [show 1 / (2 * (1 : ℝ)) = 1 / 2 by norm_num])
  | j + 1, m, hj, hm, _, hω, hodd, _, hR, hsupp =>
    exists_isRescaledStream_of_succ hm
      (exists_isRescaledStream_of_add_eq_six j (m + 1) (by omega) (by omega)) hω hodd hR hsupp

/-- **Existence for vorticities of class `C²`.** A rescaled vorticity `ω` of class `C²` within
the closed upper half-plane, odd in `x` there and vanishing there outside a disc of radius
`R < 1/2`, has a rescaled stream function at the scale one. It matters because the vorticities
of the local theory are of class `C^{k,α}` with `k ≥ 2`. Proof: four localization steps
(`exists_isRescaledStream_of_succ`) down from the `C⁶` theorem. -/
theorem exists_isRescaledStream_of_contDiffOn_two {ω : ℝ^2 → ℝ}
    (hω : ContDiffOn ℝ 2 ω {y : ℝ^2 | 0 ≤ y 1}) (hodd : IsTangentiallyOdd ω) {R : ℝ}
    (hR : R < 1 / 2) (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → R ≤ ‖x‖ → ω x = 0) :
    ∃ φ, IsRescaledStream 1 ω φ :=
  exists_isRescaledStream_of_add_eq_six 4 2 rfl le_rfl ω hω hodd R hR hsupp

end Euler.BoundaryBlowup
