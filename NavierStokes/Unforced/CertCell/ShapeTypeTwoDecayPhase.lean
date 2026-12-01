/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayChart
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.GivenShape
public import PDE.Analysis.Calculus.Deriv
public import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# Decay orders of the radial phase: the phase slope and the phase of a type two key

The radial phase factor `e^{i j Φ(‖y‖²)}` and the phase slope `2 r² Φ'(r²)` have decay order zero at
infinity. For valid shape parameters, `Breakdown.CertCell.GivenShape.Internal.farBound_keyPhase`
proves this (`FarBound` of order zero) for `keyPhase P κ σ` with `κ.label.1 = 0`, and
`Breakdown.CertCell.GivenShape.Internal.farBound_phaseSlope` for the phase slope at the chart time.
Both follow from the scaled bounds `|u Φ'(u)|, |u² Φ''(u)|, |u³ Φ'''(u)| ≤ B` of a radial phase
(`Breakdown.CertCell.GivenShape.Internal.radialPhase_derivs`).
`NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayKey` and
`NavierStokes.Unforced.CellReduction.InstFieldDecayOrder` use them.

## Motivation

A key field carries the radial phase `exp(i j Φ(‖y‖²))`, and its components contain the phase
slope `s = 2 r² Φ'(r²)`. For the decay of the field one needs that both stay bounded with the
right decay of their derivatives. This module proves it from the scaled bounds of a radial
phase. It serves the shape step of the cell layer (question `unforced`), namely the decay of
the key fields of type two.

## The idea

A radial phase satisfies `|u Φ'(u)|, |u² Φ''(u)|, |u³ Φ'''(u)| ≤ B` for `u > 0`. Put
`u = r²`. Then `Φ(r²)` has the derivatives `2 r Φ'(r²)` and `2 Φ'(r²) + 4 r² Φ''(r²)` in
`r`, of size `B / r` and `B / r²`. So the phase `e^{i j Φ(r²)}` is bounded by one, with
derivatives of size `1 / r` and `1 / r²`: order zero. The same computation with one more
derivative gives order zero for the phase slope `2 r² Φ'(r²)`. In the chart,
`chartRadius P (chartCoord P y) = ‖y‖`, so the phase slope evaluated at the chart time is
this radial function. For a key of type two the phase has no angular part.

## Main results

* **general lemma** `Breakdown.CertCell.GivenShape.Internal.radialPhase_derivs`: for a radial phase
  `F` there is `B ≥ 0` such that for every `u > 0` the first three derivatives of `F` exist at
  `u` and `|u F'(u)|`, `|u² F''(u)|`, `|u³ F'''(u)|` are at most `B`.
* **all** `Breakdown.CertCell.GivenShape.Internal.farBound_phaseSlope`: for valid shape
  parameters and an integer `j`, the function `y ↦ j · phaseSlope P (chartCoord P y)` has
  order zero.
* **all** `Breakdown.CertCell.GivenShape.Internal.keyPhase_typeTwo`: for a key with
  `κ.label.1 = 0`, `keyPhase P κ σ y = exp(i (2π T σ + j Φ(‖y‖²)))`.
* **all** `Breakdown.CertCell.GivenShape.Internal.farBound_keyPhase`: for valid shape
  parameters and a key with `κ.label.1 = 0`, `keyPhase P κ σ` has order zero.

Two further lemmas: the derivative of `x ↦ f(x²)`, and a bound for `|c a|`.

## Relations

The module uses `Breakdown.CertCell.GivenShape.Internal.farBound_radial` of
`NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayRadial` and the rules of
`NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayChart`. Its results are used by
`NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayKey`,
`NavierStokes.Unforced.CellReduction.InstFieldDecayOrder`,
`NavierStokes.Unforced.CellReduction.InstBallAgreement` and
`NavierStokes.Unforced.CellReduction.PotPressureDecay`.

The module uses the shared lemma `Breakdown.CertCell.GivenShape.chartRadius_chartCoord` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.GivenShape`.

## What stays open

Nothing: the statements hold for every radial phase. That the phase of given shape
parameters is a radial phase is the clause `phase` of `IsShapeParams`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

/-- For a radial phase `F` (`IsRadialPhase F`) the first three derivatives exist at every `u > 0`
and satisfy scaled bounds. There is `B ≥ 0` such that `|u * deriv F u|`,
`|u ^ 2 * deriv (deriv F) u|` and `|u ^ 3 * deriv (deriv (deriv F)) u|` are at most `B` for every
`u > 0`. -/
theorem radialPhase_derivs {F : ℝ → ℝ} (hF : IsRadialPhase F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, 0 < u →
      HasDerivAt F (deriv F u) u ∧ HasDerivAt (deriv F) (deriv (deriv F) u) u ∧
      HasDerivAt (deriv (deriv F)) (deriv (deriv (deriv F)) u) u ∧
      |u * deriv F u| ≤ B ∧ |u ^ 2 * deriv (deriv F) u| ≤ B ∧ |u ^ 3 * deriv (deriv (deriv F)) u| ≤ B := by
  obtain ⟨δ, hδ, hC⟩ := hF.smooth
  obtain ⟨B, hB⟩ := hF.scaled_bounded
  have hs : IsOpen (Set.Ioi (-δ)) := isOpen_Ioi
  have e3 : ((2 : WithTop ℕ∞) + 1) = 3 := by norm_num
  have e2 : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
  have e1 : ((0 : WithTop ℕ∞) + 1) = 1 := by norm_num
  have h3 : ContDiffOn ℝ (2 + 1) F (Set.Ioi (-δ)) := by rw [e3]; exact hC
  obtain ⟨d0, -, h2⟩ := (contDiffOn_succ_iff_deriv_of_isOpen hs).1 h3
  have h2' : ContDiffOn ℝ (1 + 1) (deriv F) (Set.Ioi (-δ)) := by rw [e2]; exact h2
  obtain ⟨d1, -, h1⟩ := (contDiffOn_succ_iff_deriv_of_isOpen hs).1 h2'
  have h1' : ContDiffOn ℝ (0 + 1) (deriv (deriv F)) (Set.Ioi (-δ)) := by rw [e1]; exact h1
  obtain ⟨d2, -, -⟩ := (contDiffOn_succ_iff_deriv_of_isOpen hs).1 h1'
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl).1
  have i2 : iteratedDeriv 2 F = deriv (deriv F) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have i3 : iteratedDeriv 3 F = deriv (deriv (deriv F)) := by rw [iteratedDeriv_succ, i2]
  refine ⟨B, hB0, fun u hu => ?_⟩
  have hu' : u ∈ Set.Ioi (-δ) := by
    show -δ < u
    linarith
  obtain ⟨b1, b2, b3⟩ := hB u hu.le
  rw [i2] at b2
  rw [i3] at b3
  refine ⟨((d0 u hu').differentiableAt (hs.mem_nhds hu')).hasDerivAt,
    ((d1 u hu').differentiableAt (hs.mem_nhds hu')).hasDerivAt,
    ((d2 u hu').differentiableAt (hs.mem_nhds hu')).hasDerivAt, b1, b2, b3⟩

/-- For `P` with `IsShapeParams P` and an integer `j`, the function
`y ↦ j * phaseSlope P (chartCoord P y)` has order zero in the sense of `FarBound`. -/
theorem farBound_phaseSlope (P : ShapeParams) (hP : IsShapeParams P) (j : ℤ) :
    FarBound (fun y => (((j : ℝ) * phaseSlope P (chartCoord P y) : ℝ) : ℂ)) 0 := by
  obtain ⟨B, hB0, hF⟩ := radialPhase_derivs hP.phase
  set F := P.radialPhase
  set F1 := deriv F
  set F2 := deriv F1
  set F3 := deriv F2
  have hsq : ∀ s : ℝ, 1 ≤ s → 0 < s ^ 2 := fun s hs => by positivity
  have hG1 : ∀ s : ℝ, 1 ≤ s → HasDerivAt (fun x : ℝ => F1 (x ^ 2)) (F2 (s ^ 2) * (2 * s)) s :=
    fun s hs => hasDerivAt_comp_sq_apply (hF _ (hsq s hs)).2.1
  have hG2 : ∀ s : ℝ, 1 ≤ s → HasDerivAt (fun x : ℝ => F2 (x ^ 2)) (F3 (s ^ 2) * (2 * s)) s :=
    fun s hs => hasDerivAt_comp_sq_apply (hF _ (hsq s hs)).2.2.1
  have hp : ∀ (n : ℕ) (s : ℝ), HasDerivAt (fun x : ℝ => x ^ n) (n * s ^ (n - 1)) s := fun n s => hasDerivAt_pow n s
  have h := farBound_radial (ρ := fun s : ℝ => (((j : ℝ) * (2 * s ^ 2 * F1 (s ^ 2)) : ℝ) : ℂ))
    (ρ1 := fun s => (((j : ℝ) * (4 * s * F1 (s ^ 2) + 4 * s ^ 3 * F2 (s ^ 2)) : ℝ) : ℂ))
    (ρ2 := fun s => (((j : ℝ) * (4 * F1 (s ^ 2) + 20 * s ^ 2 * F2 (s ^ 2) + 8 * s ^ 4 * F3 (s ^ 2)) : ℝ) : ℂ))
    (a := 0) (R0 := 1) (C := 32 * |(j : ℝ)| * B) le_rfl (by positivity) (fun s hs => ?_) (fun s hs => ?_)
    (fun s hs => ?_)
  · refine h.congr (R0 := 0) fun y _ => ?_
    rw [phaseSlope, chartRadius_chartCoord P hP.chartLength_pos y]
  · refine HasDerivAt.ofReal_comp ?_
    have := (((hp 2 s).const_mul 2).mul (hG1 s hs)).const_mul (j : ℝ)
    refine this.congr_deriv ?_
    push_cast
    ring
  · refine HasDerivAt.ofReal_comp ?_
    have := ((((hasDerivAt_id' s).const_mul 4).mul (hG1 s hs)).add (((hp 3 s).const_mul 4).mul (hG2 s hs))).const_mul (j : ℝ)
    refine this.congr_deriv ?_
    push_cast
    ring
  · have hs0 : 0 < s := by linarith
    obtain ⟨-, -, -, b1, b2, b3⟩ := hF (s ^ 2) (hsq s hs)
    set X := s ^ 2 * F1 (s ^ 2)
    set Y := (s ^ 2) ^ 2 * F2 (s ^ 2)
    set Z := (s ^ 2) ^ 3 * F3 (s ^ 2)
    have hj := abs_nonneg (j : ℝ)
    have hjB : 0 ≤ |(j : ℝ)| * B := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, pow_zero, div_one,
        show (j : ℝ) * (2 * s ^ 2 * F1 (s ^ 2)) = 2 * ((j : ℝ) * X) by ring, abs_mul, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left b1 hj
      nlinarith
    · have e : (j : ℝ) * (4 * s * F1 (s ^ 2) + 4 * s ^ 3 * F2 (s ^ 2)) = (j : ℝ) * (4 * X + 4 * Y) / s := by
        simp only [X, Y]
        field_simp
      rw [Complex.norm_real, Real.norm_eq_abs, e, abs_div, abs_of_pos hs0, zero_add, pow_one]
      refine div_le_div_of_nonneg_right ?_ hs0.le
      rw [abs_mul]
      have h4 : |4 * X + 4 * Y| ≤ 8 * B := by
        have := abs_add_le (4 * X) (4 * Y)
        have := abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 4) b1
        have := abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 4) b2
        linarith
      have := mul_le_mul_of_nonneg_left h4 hj
      nlinarith
    · have e : (j : ℝ) * (4 * F1 (s ^ 2) + 20 * s ^ 2 * F2 (s ^ 2) + 8 * s ^ 4 * F3 (s ^ 2)) =
          (j : ℝ) * (4 * X + 20 * Y + 8 * Z) / s ^ 2 := by
        simp only [X, Y, Z]
        field_simp
      rw [Complex.norm_real, Real.norm_eq_abs, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2),
        zero_add]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [abs_mul]
      have h4 : |4 * X + 20 * Y + 8 * Z| ≤ 32 * B := by
        have h1 := abs_add_le (4 * X + 20 * Y) (8 * Z)
        have h2 := abs_add_le (4 * X) (20 * Y)
        have := abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 4) b1
        have := abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 20) b2
        have := abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 8) b3
        linarith
      have := mul_le_mul_of_nonneg_left h4 hj
      nlinarith

/-- For a key `κ` with `κ.label.1 = 0` the phase has no angular part. `keyPhase P κ σ y` is
`exp(i θ)` with `θ = 2π * labelTime κ.label * σ + κ.phaseIndex * P.radialPhase (‖y‖ ^ 2)`. -/
theorem keyPhase_typeTwo (P : ShapeParams) (κ : FieldKey) (h0 : κ.label.1 = 0) (σ : ℝ) (y : Space) :
    keyPhase P κ σ y = Complex.exp ((((2 * Real.pi * (labelTime κ.label : ℝ) * σ +
      (κ.phaseIndex : ℝ) * P.radialPhase (‖y‖ ^ 2)) : ℝ) : ℂ) * Complex.I) := by
  simp [keyPhase, labelAzimuth, h0]

/-- For `P` with `IsShapeParams P`, a key `κ` with `κ.label.1 = 0` and every `σ`, the function
`y ↦ keyPhase P κ σ y` has order zero in the sense of `FarBound`. -/
theorem farBound_keyPhase (P : ShapeParams) (hP : IsShapeParams P) (κ : FieldKey) (h0 : κ.label.1 = 0)
    (σ : ℝ) : FarBound (fun y => keyPhase P κ σ y) 0 := by
  obtain ⟨B, hB0, hF⟩ := radialPhase_derivs hP.phase
  set F := P.radialPhase
  set F1 := deriv F
  set F2 := deriv F1
  set c : ℝ := 2 * Real.pi * (labelTime κ.label : ℝ) * σ
  set j : ℝ := (κ.phaseIndex : ℝ)
  have hsq : ∀ s : ℝ, 1 ≤ s → 0 < s ^ 2 := fun s hs => by positivity
  have hG0 : ∀ s : ℝ, 1 ≤ s → HasDerivAt (fun x : ℝ => F (x ^ 2)) (F1 (s ^ 2) * (2 * s)) s :=
    fun s hs => hasDerivAt_comp_sq_apply (hF _ (hsq s hs)).1
  have hG1 : ∀ s : ℝ, 1 ≤ s → HasDerivAt (fun x : ℝ => F1 (x ^ 2)) (F2 (s ^ 2) * (2 * s)) s :=
    fun s hs => hasDerivAt_comp_sq_apply (hF _ (hsq s hs)).2.1
  set ρ : ℝ → ℂ := fun s => Complex.exp ((((c + j * F (s ^ 2)) : ℝ) : ℂ) * Complex.I) with hρ
  set k : ℝ → ℝ := fun s => j * (2 * s * F1 (s ^ 2)) with hk
  set k1 : ℝ → ℝ := fun s => j * (2 * F1 (s ^ 2) + 4 * s ^ 2 * F2 (s ^ 2)) with hk1
  have hρd : ∀ s : ℝ, 1 ≤ s → HasDerivAt ρ (ρ s * ((k s : ℂ) * Complex.I)) s := by
    intro s hs
    have h1 : HasDerivAt (fun x : ℝ => c + j * F (x ^ 2)) (k s) s := by
      have := ((hG0 s hs).const_mul j).const_add c
      refine this.congr_deriv ?_
      simp only [hk]
      ring
    have h2 := (h1.ofReal_comp.mul_const Complex.I).cexp
    exact h2
  have hkd : ∀ s : ℝ, 1 ≤ s → HasDerivAt k (k1 s) s := by
    intro s hs
    have := ((((hasDerivAt_id s).const_mul 2).mul (hG1 s hs))).const_mul j
    refine this.congr_deriv ?_
    simp only [hk1, id]
    ring
  have h := farBound_radial (ρ := ρ) (ρ1 := fun s => ρ s * ((k s : ℂ) * Complex.I))
    (ρ2 := fun s => ρ s * ((k s : ℂ) * Complex.I) * ((k s : ℂ) * Complex.I) + ρ s * ((k1 s : ℂ) * Complex.I))
    (a := 0) (R0 := 1) (C := 1 + 2 * |j| * B + 4 * (|j| * B) ^ 2 + 6 * |j| * B) le_rfl (by positivity)
    hρd (fun s hs => ?_) (fun s hs => ?_)
  · refine h.congr (R0 := 0) fun y _ => ?_
    rw [keyPhase_typeTwo P κ h0 σ y]
  · exact (hρd s hs).mul ((hkd s hs).ofReal_comp.mul_const Complex.I)
  · have hs0 : 0 < s := by linarith
    obtain ⟨-, -, -, b1, b2, -⟩ := hF (s ^ 2) (hsq s hs)
    have hρn : ‖ρ s‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hj := abs_nonneg j
    have hjB : 0 ≤ |j| * B := by positivity
    have hkb : |k s| ≤ 2 * |j| * B / s := by
      have e : k s = 2 * j * (s ^ 2 * F1 (s ^ 2)) / s := by
        simp only [hk]
        field_simp
      rw [e, abs_div, abs_of_pos hs0, abs_mul, abs_mul, abs_two]
      refine div_le_div_of_nonneg_right ?_ hs0.le
      have := mul_le_mul_of_nonneg_left b1 hj
      nlinarith
    have hk1b : |k1 s| ≤ 6 * |j| * B / s ^ 2 := by
      have e : k1 s = j * (2 * (s ^ 2 * F1 (s ^ 2)) + 4 * ((s ^ 2) ^ 2 * F2 (s ^ 2))) / s ^ 2 := by
        simp only [hk1]
        field_simp
      rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2), abs_mul]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h4 : |2 * (s ^ 2 * F1 (s ^ 2)) + 4 * ((s ^ 2) ^ 2 * F2 (s ^ 2))| ≤ 6 * B := by
        have := abs_add_le (2 * (s ^ 2 * F1 (s ^ 2))) (4 * ((s ^ 2) ^ 2 * F2 (s ^ 2)))
        have := abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 2) b1
        have := abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 4) b2
        linarith
      have := mul_le_mul_of_nonneg_left h4 hj
      nlinarith
    have hkI : ‖(k s : ℂ) * Complex.I‖ = |k s| := by
      simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hk1I : ‖(k1 s : ℂ) * Complex.I‖ = |k1 s| := by
      simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have e1 : ‖ρ s * ((k s : ℂ) * Complex.I) * ((k s : ℂ) * Complex.I)‖ = |k s| * |k s| := by
      rw [norm_mul, norm_mul (ρ s), hρn, one_mul, hkI]
    have e2 : ‖ρ s * ((k1 s : ℂ) * Complex.I)‖ = |k1 s| := by
      rw [norm_mul (ρ s), hρn, one_mul, hk1I]
    have hCp : 0 ≤ 4 * (|j| * B) ^ 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [hρn, pow_zero, div_one]
      nlinarith
    · rw [norm_mul, hρn, one_mul, hkI, zero_add, pow_one]
      refine hkb.trans (div_le_div_of_nonneg_right ?_ hs0.le)
      nlinarith
    · refine (norm_add_le _ _).trans ?_
      rw [e1, e2, zero_add]
      have hsq1 : |k s| * |k s| ≤ 4 * (|j| * B) ^ 2 / s ^ 2 := by
        have h0' : 0 ≤ |k s| := abs_nonneg _
        have := mul_le_mul hkb hkb h0' (by positivity)
        refine this.trans (le_of_eq ?_)
        field_simp
        ring
      have : |k s| * |k s| + |k1 s| ≤ (4 * (|j| * B) ^ 2 + 6 * |j| * B) / s ^ 2 := by
        rw [add_div]
        linarith
      refine this.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      nlinarith

end Internal

end GivenShape

end CertCell

end Breakdown
