/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Odd.ColumnSplit
public import NavierStokes.Nonuniqueness.Exact.Numerics.TrigRepresentation
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.ResidualSplit
public import NavierStokes.Nonuniqueness.Profile.CompactifiedVelocity
import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Parity

/-!
# The weighted residual of a stored odd eigenpair as a table in `(β, θ)`

## Motivation

(4.66) of arXiv:2509.25116v3 bounds the `L²` norm of the residual
`L_Ū v - λ v - ∇q` of the stored eigenpair. An exact rule needs the residual, with the weight
`sin β / cos² β`, as a trigonometric polynomial in `(β, θ)`. Which table is it for a field in the
authors' basis, and which parities does it have?

## The idea

The field is its first column plus a field of sines (`Exact/Odd/ColumnSplit.lean`), and the
residual is additive. The first column with the stored pressure is a field of level 8, whose
weighted residual is the table `residualTrig` at the pressure multiplier `-1`. The rest has
sines only in `β`, so its weighted residual is the table `eigenResidualTable` of the profile
layout, with no pressure and the number `-λ` in front of the field. The sum of the two tables is
the weighted residual, of degree `(2N + 2M + 7, 2K + 2L + 1)` for a profile with `N` by `K` and
a field with `M` by `L` modes.

About `β = 0` and `β = π/2` the table has no parity, but it is a sum of three tables that have
one: the velocity part of the first column is odd and even, its pressure part odd and odd, the
part of the later columns even and even. In `θ` all parts have the parities of the frame
components of an odd axisymmetric velocity.

## Main results

All for every profile `A` with `N` by `K` modes, every stored odd field `B` with `M` by `L`
modes and the same positive scale, every real `λ`, and all degrees `Nβ ≥ 2N + 2M + 7`,
`Nθ ≥ 2K + 2L + 1` (scope: all).

* `CandidateCoefficients.laterResidualTrig`, `inner_frame_laterResidual`: the table of the later
  columns and its meaning.
* `CandidateCoefficients.rawResidualTrig`, `inner_frame_rawResidual`: the table of the residual
  `L_A v - λ v - ∇q` and its meaning.
* `rawResidualTrig_parityAtθ_zero`, `rawResidualTrig_parityAtθ_pi_div_two`: the parities in `θ`.
* `laterResidualTrig_parityAtβ_zero`, `laterResidualTrig_parityAtβ_pi_div_two`: the part of the
  later columns is even about `β = 0` and `β = π/2`.
* `FiniteRank.OddCoefficients.eval_residualTrig_eq`,
  `residualTrig_zero_parityAtβ_pi_div_two` (all odd fields of level 8): the residual table is
  its velocity part plus the multiple of the pressure gradient, for every eigenvalue, and the
  velocity part is even about `β = π/2`.

## Relations

`inner_frame_rawResidual` adds level 8's `inner_frame_linearizedPressureResidual` for
`firstColumn` and `Exact.Numerics.weighted_eigen_residual_frequency_of_coeff` for
`laterVelocityTrig`, through `linearizedVelocityResidual_eq_add`. The parity proofs of the later
part follow those of `FiniteRank.DecayingCoefficients.fieldOperatorTrig`
(`Profile/FiniteRank/OperatorEnergy.lean`), which has the same operators on tables of the same
classes. `eval_residualTrig_eq` is `eval_residualTrig_split` of level 8 without the restriction
to the eigenvalue `0`.

## What stays open

The table is not evaluated here: `Exact/Odd/ResidualRule.lean` integrates its square. That the
pressure of `firstColumn` for the November field is `Data.Field.oddPressure` is the instance,
not stated here.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems.Spherical

variable {Mβ Mθ : ℕ}

/-- The pressure function of the zero table is the zero function. -/
theorem pressureField_zero (s : ℝ) :
    pressureField s (0 : TrigPoly2 Mβ Mθ ℝ) = fun _ ↦ 0 := by
  funext x
  simp [pressureField, pressureProfile, axisymmetricFunction, compactifiedProfile]

/-- The pressure function of the zero table has gradient zero at every point. -/
theorem gradient_pressureField_zero (s : ℝ) (x : ℝ^3) :
    _root_.gradient (pressureField s (0 : TrigPoly2 Mβ Mθ ℝ)) x = 0 := by
  rw [pressureField_zero]
  exact gradient_fun_const x 0

end NavierStokes.SpectralProfile.CompactifiedTrig

namespace NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients

open PDE.Analysis PDE.Analysis.TrigPoly2

variable {M L N K Nβ Nθ : ℕ} (B : OddCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-- **The residual table splits for every eigenvalue**: its value is the value of the table at
the pressure multiplier `0` plus `μ` times the value of the pressure gradient table. Level 8 has
the case of the eigenvalue `0` (`eval_residualTrig_split`). The proof unfolds the two tables. -/
theorem eval_residualTrig_eq (lam μ β θ : ℝ) (k : Fin 3) :
    (B.residualTrig A lam μ k : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      (B.residualTrig A lam 0 k : TrigPoly2 Nβ Nθ ℝ).eval β θ +
        μ * (B.pressureGradientTrig k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  simp only [pressureGradientTrig, residualTrig, eval_add, eval_sub, eval_smul,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- **The velocity part of the residual table, with the eigenvalue term, is even about
`β = π/2`.** It is the velocity part of level 8, which is even there, minus `λ` times
`sin β · (U_k / cos β)`, which is even there because `U_k` is odd and `sin β` is even. -/
theorem residualTrig_zero_parityAtβ_pi_div_two (lam : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    ParityAtβ (Real.pi / 2) true (B.residualTrig A lam 0 k : TrigPoly2 Nβ Nθ ℝ) := by
  have hv := B.velocityResidualTrig_parityAtβ_pi_div_two A h₁ h₂ k
  have hD := ParityAtβ.divCosβ_pi_div_two (B.velocityTrig_coeff_of_even k)
    (B.velocityTrig_parityAtβ_pi_div_two k)
  have hw : ParityAtβ (Real.pi / 2) true
      ((sinβ.mul (divCosβ (B.velocityTrig k))).resize : TrigPoly2 Nβ Nθ ℝ) := by
    trig_parity
  have e : ∀ β θ, (B.residualTrig A lam 0 k : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      (B.velocityResidualTrig A k : TrigPoly2 Nβ Nθ ℝ).eval β θ -
        lam * ((sinβ.mul (divCosβ (B.velocityTrig k))).resize : TrigPoly2 Nβ Nθ ℝ).eval β θ :=
    fun β θ ↦ by
      simp only [velocityResidualTrig, residualTrig, eval_add, eval_sub, eval_smul,
        Algebra.algebraMap_self, RingHom.id_apply]
      ring
  intro θ x
  rw [e, e, hv θ x, hw θ x]
  simp only [Bool.cond_true]
  ring

end NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical Set
open SineTrig
open NavierStokes.SpectralProfile.CompactifiedTrig (drift convection radialLaplacian
  angularLaplacian pressureGradient swirlDivSinθ radialDθDivSinβθ polarDivSinβθ swirlDivSinβθ
  field pressureField gradient_pressureField_zero)
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients velocityParityθ₀ velocityParityθπ)
open NavierStokes.Nonuniqueness.Exact.Numerics (weight eigenResidualTable linearizedResidualTable
  weighted_eigen_residual_frequency_of_coeff)
open scoped RealInnerProductSpace Topology

variable {M L N K Nβ Nθ : ℕ} (B : CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-! ### The table of the later columns -/

/-- The table of the weighted residual `L_A v₁ - λ v₁` of the later columns `v₁`: the table of
the eigenvalue equation of the profile layout, with no pressure and the number `-λ`. -/
def laterResidualTrig (lam : ℝ) (k : Fin 3) : TrigPoly2 Nβ Nθ ℝ :=
  eigenResidualTable B.scale A.velocityTrig B.laterVelocityTrig 0 (-lam)
    (fun k ↦ divCosβ (B.laterVelocityTrig k)) k

variable {β θ : ℝ}

/-- **The weighted residual of the later columns is the value of their table.** At the point
of radius `s tan β` and polar angle `θ`, the frame component `k` of `L_A v₁ - λ v₁`, times
`sin β / cos² β`, is the value of `laterResidualTrig`. Near the point `v₁` is the field of its
tables and the profile the field of its own, so this is
`weighted_eigen_residual_frequency_of_coeff` with the zero pressure table. -/
theorem inner_frame_laterResidual (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (lam : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k,
      linearizedVelocityResidual A.cartesianVelocity B.laterVelocity lam
        (point (B.scale * Real.tan β) θ φ)⟫ =
      (B.laterResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hx := point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ
  have hv := B.laterVelocity_eventuallyEq hx
  have ha := A.cartesianVelocity_eventuallyEq hx
  rw [hA] at ha
  have key := weighted_eigen_residual_frequency_of_coeff (Nβ := Nβ) (Nθ := Nθ) hs hβ hθ φ
    A.velocityTrig_supported B.laterVelocityTrig_supported
    (0 : TrigPoly2 (2 * M + 3) (2 * L) ℝ) B.laterVelocityTrig_coeff_of_even (-lam)
    (by omega) (by omega) (by omega) k
  rw [linearizedVelocityResidual, stationaryVelocityLinearization_congr_nhds ha hv,
    hv.eq_of_nhds, laterResidualTrig, ← key]
  simp only [weight, gradient_pressureField_zero, neg_zero, add_zero, neg_smul,
    sub_eq_add_neg]

/-! ### The table of the whole residual -/

/-- The table of the weighted residual `L_A v - λ v - ∇q` of a stored odd field `v` with its
stored pressure `q`: level 8's table of the first column, at the pressure multiplier `-1`, plus
the table of the later columns. -/
def rawResidualTrig (lam : ℝ) (k : Fin 3) : TrigPoly2 Nβ Nθ ℝ :=
  B.firstColumn.residualTrig A lam (-1) k + B.laterResidualTrig A lam k

/-- **The weighted residual of a stored odd eigenpair is the value of its table.** For a
profile `A` and a stored odd field `B` of the same positive scale `s`, at the point of radius
`s tan β`, `β ∈ (0, π/2)`, and polar angle `θ ∈ (0, π)`, the frame component `k` of
`L_A v - λ v - ∇q`, times `sin β / cos² β`, is the value of `rawResidualTrig`. Here `q` is the
stored pressure, the pressure of `firstColumn`. The residual splits by columns
(`linearizedVelocityResidual_eq_add`); the first column with the pressure is level 8's
`inner_frame_linearizedPressureResidual`, the rest is `inner_frame_laterResidual`. -/
theorem inner_frame_rawResidual (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (lam : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ k,
      linearizedVelocityResidual A.cartesianVelocity B.cartesianVelocity lam
          (point (B.scale * Real.tan β) θ φ) -
        _root_.gradient B.firstColumn.cartesianPressure (point (B.scale * Real.tan β) θ φ)⟫ =
      (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have hx := point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ
  have hx0 := ne_zero_of_notMem_symmetryAxis hx
  have h0 := B.firstColumn.inner_frame_linearizedPressureResidual A (Nβ := Nβ) (Nθ := Nθ)
    hs hA hβ hθ φ lam (-1) h₁ h₂ k
  simp only [firstColumn_scale] at h0
  have h1 := B.inner_frame_laterResidual A (Nβ := Nβ) (Nθ := Nθ) hs hA hβ hθ φ lam h₁ h₂ k
  rw [rawResidualTrig, eval_add, ← h0, ← h1, ← mul_add, ← inner_add_right,
    B.linearizedVelocityResidual_eq_add _ lam hx0]
  congr 2
  simp only [OddCoefficients.linearizedPressureResidual,
    OddCoefficients.linearizedVelocityResidual, neg_smul, one_smul]
  abel

/-! ### Parities of the table of the later columns -/

/-- The supports that the quotients of the operator tables need, for the tables of the later
columns and the swirl of the profile. -/
private theorem later_supports :
    (∀ j k l, (radialTable B.laterRadial).coeff 0 j k l = 0) ∧
    (∀ j k l, (polarTable B.laterPolar).coeff 0 j k l = 0) ∧
    (∀ j k l, (swirlTable B.swirl).coeff 0 j k l = 0) ∧
    (∀ i k l, (swirlTable B.swirl).coeff i 0 k l = 0) ∧
    (∀ i k l, (divSinβ (radialTable B.laterRadial)).dθ.coeff i 0 k l = 0) ∧
    (∀ i k l, (divSinβ (polarTable B.laterPolar)).coeff i 0 k l = 0) ∧
    (∀ i k l, (divSinβ (swirlTable B.swirl)).coeff i 0 k l = 0) ∧
    (∀ i k l, A.swirlTrig.coeff i 0 k l = 0) :=
  ⟨radialTable_coeff_cos_β _, polarTable_coeff_cos_β _, swirlTable_coeff_cos_β _,
    swirlTable_coeff_cos_θ _,
    coeff_dθ_zero_of_coeff_one
      (coeff_divSinβ_of_coeff_one fun k l ↦ radialTable_coeff_sin_θ B.laterRadial 1 k l),
    coeff_divSinβ_of_coeff_one fun k l ↦ polarTable_coeff_cos_θ B.laterPolar 1 k l,
    coeff_divSinβ_of_coeff_one fun k l ↦ swirlTable_coeff_cos_θ B.swirl 1 k l,
    A.swirlTrig_coeff_cos_θ⟩

variable (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ)
include h₁ h₂

/-- The table of an eigenvalue equation of the later columns, with any pressure table `Q` that
is even about `β = 0`, is even about `β = 0`. Every factor has a sign there: the tables of the
field and of the profile are odd, and `trig_parity` multiplies the signs. -/
theorem eigenResidualTable_parityAtβ_zero {Q : TrigPoly2 (2 * M + 3) (2 * L) ℝ}
    (hQ : ParityAtβ 0 true Q) (c : ℝ) (k : Fin 3) :
    ParityAtβ 0 true (eigenResidualTable B.scale A.velocityTrig B.laterVelocityTrig Q c
      (fun k ↦ divCosβ (B.laterVelocityTrig k)) k : TrigPoly2 Nβ Nθ ℝ) := by
  obtain ⟨s0, s1, s2, t2, u0, u1, u2, v2⟩ := B.later_supports A
  have h0 := parityAtβ_false_iff.mpr (radialTable_isOddAtβ_zero B.laterRadial)
  have h1 := parityAtβ_false_iff.mpr (polarTable_isOddAtβ_zero B.laterPolar)
  have h2 := parityAtβ_false_iff.mpr (swirlTable_isOddAtβ_zero B.swirl)
  have g0 := parityAtβ_false_iff.mpr A.radialTrig_isOddAtβ_zero
  have g1 := parityAtβ_false_iff.mpr A.polarTrig_isOddAtβ_zero
  have g2 := parityAtβ_false_iff.mpr A.swirlTrig_isOddAtβ_zero
  have d0 := ParityAtβ.divCosβ_zero (radialTable_coeff_of_even B.laterRadial) h0
  have d1 := ParityAtβ.divCosβ_zero (polarTable_coeff_of_even B.laterPolar) h1
  have d2 := ParityAtβ.divCosβ_zero (swirlTable_coeff_of_even B.swirl) h2
  fin_cases k <;>
    simp only [eigenResidualTable, linearizedResidualTable, drift, convection, radialLaplacian,
      angularLaplacian, pressureGradient, swirlDivSinθ, radialDθDivSinβθ, polarDivSinβθ,
      swirlDivSinβθ, laterVelocityTrig, SpectralProfile.CandidateCoefficients.velocityTrig,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

/-- The table of an eigenvalue equation of the later columns, with any pressure table `Q` that
is even about `β = π/2`, is even about `β = π/2`: the tables of the field are odd there and
those of the profile even. -/
theorem eigenResidualTable_parityAtβ_pi_div_two {Q : TrigPoly2 (2 * M + 3) (2 * L) ℝ}
    (hQ : ParityAtβ (Real.pi / 2) true Q) (c : ℝ) (k : Fin 3) :
    ParityAtβ (Real.pi / 2) true (eigenResidualTable B.scale A.velocityTrig B.laterVelocityTrig
      Q c (fun k ↦ divCosβ (B.laterVelocityTrig k)) k : TrigPoly2 Nβ Nθ ℝ) := by
  obtain ⟨s0, s1, s2, t2, u0, u1, u2, v2⟩ := B.later_supports A
  have h0 := parityAtβ_false_iff.mpr (radialTable_isOddAtβ_pi_div_two B.laterRadial)
  have h1 := parityAtβ_false_iff.mpr (polarTable_isOddAtβ_pi_div_two B.laterPolar)
  have h2 := parityAtβ_false_iff.mpr (swirlTable_isOddAtβ_pi_div_two B.swirl)
  have g0 := parityAtβ_true_iff.mpr A.radialTrig_isEvenAtβ_pi_div_two
  have g1 := parityAtβ_true_iff.mpr A.polarTrig_isEvenAtβ_pi_div_two
  have g2 := parityAtβ_true_iff.mpr A.swirlTrig_isEvenAtβ_pi_div_two
  have d0 := ParityAtβ.divCosβ_pi_div_two (radialTable_coeff_of_even B.laterRadial) h0
  have d1 := ParityAtβ.divCosβ_pi_div_two (polarTable_coeff_of_even B.laterPolar) h1
  have d2 := ParityAtβ.divCosβ_pi_div_two (swirlTable_coeff_of_even B.swirl) h2
  fin_cases k <;>
    simp only [eigenResidualTable, linearizedResidualTable, drift, convection, radialLaplacian,
      angularLaplacian, pressureGradient, swirlDivSinθ, radialDθDivSinβθ, polarDivSinβθ,
      swirlDivSinβθ, laterVelocityTrig, SpectralProfile.CandidateCoefficients.velocityTrig,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

/-- The table of an eigenvalue equation of the later columns, with any pressure table `Q` that
is even in `θ` about `0`, has the parities of an odd axisymmetric velocity about `θ = 0`: the
radial component even, the polar and azimuthal components odd. -/
theorem eigenResidualTable_parityAtθ_zero {Q : TrigPoly2 (2 * M + 3) (2 * L) ℝ}
    (hQ : ParityAtθ 0 true Q) (c : ℝ) (k : Fin 3) :
    ParityAtθ 0 (velocityParityθ₀ k) (eigenResidualTable B.scale A.velocityTrig
      B.laterVelocityTrig Q c (fun k ↦ divCosβ (B.laterVelocityTrig k)) k :
        TrigPoly2 Nβ Nθ ℝ) := by
  obtain ⟨s0, s1, s2, t2, u0, u1, u2, v2⟩ := B.later_supports A
  have h0 := parityAtθ_true_iff.mpr (radialTable_isEvenAtθ_zero B.laterRadial)
  have h1 := parityAtθ_false_iff.mpr (polarTable_isOddAtθ_zero B.laterPolar)
  have h2 := parityAtθ_false_iff.mpr (swirlTable_isOddAtθ_zero B.swirl)
  have g0 := parityAtθ_true_iff.mpr A.radialTrig_isEvenAtθ_zero
  have g1 := parityAtθ_false_iff.mpr A.polarTrig_isOddAtθ_zero
  have g2 := parityAtθ_false_iff.mpr A.swirlTrig_isOddAtθ_zero
  have d0 := ParityAtθ.divCosβ (radialTable_coeff_of_even B.laterRadial) h0
  have d1 := ParityAtθ.divCosβ (polarTable_coeff_of_even B.laterPolar) h1
  have d2 := ParityAtθ.divCosβ (swirlTable_coeff_of_even B.swirl) h2
  fin_cases k <;>
    simp only [eigenResidualTable, linearizedResidualTable, drift, convection, radialLaplacian,
      angularLaplacian, pressureGradient, swirlDivSinθ, radialDθDivSinβθ, polarDivSinβθ,
      swirlDivSinβθ, laterVelocityTrig, SpectralProfile.CandidateCoefficients.velocityTrig,
      velocityParityθ₀, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

/-- The table of an eigenvalue equation of the later columns, with any pressure table `Q` that
is odd in `θ` about `π/2`, has the parities of an odd axisymmetric velocity about `θ = π/2`:
the polar component even, the radial and azimuthal components odd. -/
theorem eigenResidualTable_parityAtθ_pi_div_two {Q : TrigPoly2 (2 * M + 3) (2 * L) ℝ}
    (hQ : ParityAtθ (Real.pi / 2) false Q) (c : ℝ) (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (velocityParityθπ k) (eigenResidualTable B.scale A.velocityTrig
      B.laterVelocityTrig Q c (fun k ↦ divCosβ (B.laterVelocityTrig k)) k :
        TrigPoly2 Nβ Nθ ℝ) := by
  obtain ⟨s0, s1, s2, t2, u0, u1, u2, v2⟩ := B.later_supports A
  have h0 := parityAtθ_false_iff.mpr (radialTable_isOddAtθ_pi_div_two B.laterRadial)
  have h1 := parityAtθ_true_iff.mpr (polarTable_isEvenAtθ_pi_div_two B.laterPolar)
  have h2 := parityAtθ_false_iff.mpr (swirlTable_isOddAtθ_pi_div_two B.swirl)
  have g0 := parityAtθ_true_iff.mpr A.radialTrig_isEvenAtθ_pi_div_two
  have g1 := parityAtθ_false_iff.mpr A.polarTrig_isOddAtθ_pi_div_two
  have g2 := parityAtθ_true_iff.mpr A.swirlTrig_isEvenAtθ_pi_div_two
  have d0 := ParityAtθ.divCosβ (radialTable_coeff_of_even B.laterRadial) h0
  have d1 := ParityAtθ.divCosβ (polarTable_coeff_of_even B.laterPolar) h1
  have d2 := ParityAtθ.divCosβ (swirlTable_coeff_of_even B.swirl) h2
  fin_cases k <;>
    simp only [eigenResidualTable, linearizedResidualTable, drift, convection, radialLaplacian,
      angularLaplacian, pressureGradient, swirlDivSinθ, radialDθDivSinβθ, polarDivSinβθ,
      swirlDivSinβθ, laterVelocityTrig, SpectralProfile.CandidateCoefficients.velocityTrig,
      velocityParityθπ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    trig_parity

/-- **The part of the later columns is even about `β = 0`.** -/
theorem laterResidualTrig_parityAtβ_zero (lam : ℝ) (k : Fin 3) :
    ParityAtβ 0 true (B.laterResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ) :=
  B.eigenResidualTable_parityAtβ_zero A h₁ h₂ (parityAtβ_zero_table _ _) (-lam) k

/-- **The part of the later columns is even about `β = π/2`.** -/
theorem laterResidualTrig_parityAtβ_pi_div_two (lam : ℝ) (k : Fin 3) :
    ParityAtβ (Real.pi / 2) true (B.laterResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ) :=
  B.eigenResidualTable_parityAtβ_pi_div_two A h₁ h₂ (parityAtβ_zero_table _ _) (-lam) k

/-- The part of the later columns has the velocity parities about `θ = 0`. -/
theorem laterResidualTrig_parityAtθ_zero (lam : ℝ) (k : Fin 3) :
    ParityAtθ 0 (velocityParityθ₀ k) (B.laterResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ) :=
  B.eigenResidualTable_parityAtθ_zero A h₁ h₂ (parityAtθ_zero_table _ _) (-lam) k

/-- The part of the later columns has the velocity parities about `θ = π/2`. -/
theorem laterResidualTrig_parityAtθ_pi_div_two (lam : ℝ) (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (velocityParityθπ k)
      (B.laterResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ) :=
  B.eigenResidualTable_parityAtθ_pi_div_two A h₁ h₂ (parityAtθ_zero_table _ _) (-lam) k

/-! ### Parities of the whole table in `θ` -/

/-- **The residual table has the velocity parities about `θ = 0`**: the radial component is
even, the polar and azimuthal components are odd. Both summands have them. -/
theorem rawResidualTrig_parityAtθ_zero (lam : ℝ) (k : Fin 3) :
    ParityAtθ 0 (velocityParityθ₀ k) (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ) :=
  (B.firstColumn.residualTrig_parityAtθ_zero A lam (-1) h₁ h₂ k).add
    (B.laterResidualTrig_parityAtθ_zero A h₁ h₂ lam k)

/-- **The residual table has the velocity parities about `θ = π/2`**: the polar component is
even, the radial and azimuthal components are odd. Both summands have them. -/
theorem rawResidualTrig_parityAtθ_pi_div_two (lam : ℝ) (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (velocityParityθπ k)
      (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ) :=
  (B.firstColumn.residualTrig_parityAtθ_pi_div_two A lam (-1) h₁ h₂ k).add
    (B.laterResidualTrig_parityAtθ_pi_div_two A h₁ h₂ lam k)

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients
