/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Params
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Center
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows00
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows01
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows02
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows03
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows04
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows05
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows06
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows07
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows08
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows09
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows10
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows11
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows12
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows13
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows14
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows15
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows16
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows17
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows18
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows19
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows20
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows21
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows22
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows23
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows24
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows25
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows26
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows27
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows28
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows29
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows30
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows31
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows32
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows33
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows34
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows35
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows36
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows37
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows38
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows39
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows40
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows41
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows42
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows43
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows44
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows45
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows46
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows47
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows48
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Rows49
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Checks
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6VCheck0
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6VCheck1
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6VCheck2
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6GramZetaRows0
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6GramZetaRows1
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6GramZetaRows2
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6GramKappaRows0
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6GramKappaRows1
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6GramKappaRows2
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6GramZetaCheck
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6GramKappaCheck
public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.Grid
public import NavierStokes.Nonuniqueness.Exact.Ball.EnergyTable
public import Upstream.PDEAtlas.Analysis.Matrix.DeflatedSigns
public import PDE.Numerics.Certificates.CaptureCertificateChecks

/-!
# The test of p. 33 for the even sector and the November data

## Motivation

The display (4.74) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) bounds the constant `K₆` of
the even sector by `0.449`. By the test of p. 33 this is the nonnegativity of the deflated matrix
`K B - A + (A C) Λ̄⁻¹ (A C)ᵀ`. Is that matrix nonnegative for the matrices of (6.6), the stored
eigenpairs of `eig.mat` and `K = 449/1000`?

## The idea

The pairing matrix is within a bilinear bound of a rational centre (`Center.lean`). On the centre
the matrix `diag(g) - c + V diag(t) Vᵀ` has an `LDLᵀ` factor with a margin (`K6Rows*`), `V` is
close to the centre times the scaled eigenvectors (`K6VCheck*`), and the two norms `ζ`, `κ` are
bounded (`K6Gram*`). PDEAtlas's `captureMatrix_nonneg_of_packedChecks` turns the checks and the
margin into the nonnegative form for the pairing matrix. The matrix `A` of (6.6) is the pairing
matrix with the signs of the raw modes on both sides; the signs go into the eigenvectors
(`deflatedMatrix_signs_dotProduct`).

## Main results

All for one example, the even sector and the November data.

* `evenK6_rows`: all `1257` row checks.
* `evenSignedCoeff_eq`, `evenEigenvalue_eq`: the stored eigenpairs as integers over powers of two.
* `evenEnergy`, `evenK6G_le_energy`: the diagonal weights against the energies.
* `evenMatrixQ_eq_signed`: the matrix `A` of (6.6) is the pairing matrix with the signs of the raw
  modes.
* `evenK6_pairing`, `evenK6_nonneg`: the nonnegative forms.

## Relations

`captureMatrix_nonneg_of_packedChecks` (PDEAtlas), `evenCenter_bound` (`Center.lean`),
`value_eq_of_storedRowCheck` (`Exact/Ball/Capture/Grid.lean`), `evenEnergyDiag_eq`,
`evenMatrixQ_apply` (`Exact/Ball/MatrixProblem.lean`), level 8's `evenCapEl_le`. Level 8's twin
for its March matrix is `evenCapture_k6`, with a mass shift, `τ² = 1/(4π)` and lowered
eigenvalues. `ExactCert/Capture/Final.lean` concludes (4.74).

## What stays open

Nothing here. (4.74) itself is about the setting, which exists because (4.70) and (4.72) hold:
they are `November.compensation_nonneg` and `compensation_le`
(`ExactCert/Compensation/Instance.lean`). Written by `Computation/Exact/generate-ball-capture.py`;
do not edit.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness Matrix PDE.Analysis.Matrix
open NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball NavierStokes.Nonuniqueness.Exact.Ball.Capture
open NavierStokes.Nonuniqueness.Exact.Ball.Pairing MeasureTheory PDE.Fluid.Stokes.Ball
open scoped RealInnerProductSpace

/-- All rows of the factor pass the row test. -/
theorem evenK6_rows : ∀ i < 1257,
    ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true := by
  have h0 : ∀ i < 178,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_of_forall_fin fun i ↦ by simpa using evenK6_rows_00 i
  have h1 : ∀ i < 252,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h0 evenK6_rows_01
  have h2 : ∀ i < 308,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h1 evenK6_rows_02
  have h3 : ∀ i < 356,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h2 evenK6_rows_03
  have h4 : ∀ i < 398,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h3 evenK6_rows_04
  have h5 : ∀ i < 436,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h4 evenK6_rows_05
  have h6 : ∀ i < 471,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h5 evenK6_rows_06
  have h7 : ∀ i < 503,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h6 evenK6_rows_07
  have h8 : ∀ i < 534,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h7 evenK6_rows_08
  have h9 : ∀ i < 563,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h8 evenK6_rows_09
  have h10 : ∀ i < 590,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h9 evenK6_rows_10
  have h11 : ∀ i < 616,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h10 evenK6_rows_11
  have h12 : ∀ i < 641,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h11 evenK6_rows_12
  have h13 : ∀ i < 666,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h12 evenK6_rows_13
  have h14 : ∀ i < 689,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h13 evenK6_rows_14
  have h15 : ∀ i < 712,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h14 evenK6_rows_15
  have h16 : ∀ i < 733,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h15 evenK6_rows_16
  have h17 : ∀ i < 755,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h16 evenK6_rows_17
  have h18 : ∀ i < 775,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h17 evenK6_rows_18
  have h19 : ∀ i < 795,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h18 evenK6_rows_19
  have h20 : ∀ i < 815,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h19 evenK6_rows_20
  have h21 : ∀ i < 834,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h20 evenK6_rows_21
  have h22 : ∀ i < 853,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h21 evenK6_rows_22
  have h23 : ∀ i < 871,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h22 evenK6_rows_23
  have h24 : ∀ i < 889,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h23 evenK6_rows_24
  have h25 : ∀ i < 907,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h24 evenK6_rows_25
  have h26 : ∀ i < 924,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h25 evenK6_rows_26
  have h27 : ∀ i < 941,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h26 evenK6_rows_27
  have h28 : ∀ i < 958,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h27 evenK6_rows_28
  have h29 : ∀ i < 974,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h28 evenK6_rows_29
  have h30 : ∀ i < 990,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h29 evenK6_rows_30
  have h31 : ∀ i < 1006,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h30 evenK6_rows_31
  have h32 : ∀ i < 1022,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h31 evenK6_rows_32
  have h33 : ∀ i < 1037,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h32 evenK6_rows_33
  have h34 : ∀ i < 1052,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h33 evenK6_rows_34
  have h35 : ∀ i < 1067,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h34 evenK6_rows_35
  have h36 : ∀ i < 1082,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h35 evenK6_rows_36
  have h37 : ∀ i < 1096,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h36 evenK6_rows_37
  have h38 : ∀ i < 1111,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h37 evenK6_rows_38
  have h39 : ∀ i < 1125,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h38 evenK6_rows_39
  have h40 : ∀ i < 1139,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h39 evenK6_rows_40
  have h41 : ∀ i < 1153,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h40 evenK6_rows_41
  have h42 : ∀ i < 1166,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h41 evenK6_rows_42
  have h43 : ∀ i < 1180,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h42 evenK6_rows_43
  have h44 : ∀ i < 1193,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h43 evenK6_rows_44
  have h45 : ∀ i < 1206,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h44 evenK6_rows_45
  have h46 : ∀ i < 1219,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h45 evenK6_rows_46
  have h47 : ∀ i < 1232,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h46 evenK6_rows_47
  have h48 : ∀ i < 1245,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h47 evenK6_rows_48
  have h49 : ∀ i < 1257,
      ldltRowCheck evenK6Params evenK6Mrow evenK6U.getNat (fun _ ↦ 1) i = true :=
    forall_lt_add_of_forall_fin h48 evenK6_rows_49
  exact h49

/-- The coefficients of the stored even eigenvectors with the signs of the raw modes:
`σ_k V_kj`. -/
def evenSignedCoeff : Matrix (Fin 1257) (Fin 18) ℝ :=
  Matrix.of fun k j ↦ evenEigenTable.sign k * evenEigenTable.coeff k j

/-- The signed coefficients are the numerators over `2 ^ 97`. -/
theorem evenSignedCoeff_eq (k : Fin 1257) (j : Fin 18) :
    evenSignedCoeff k j = 1 * ((evenK6Cnum k j : ℝ) / 2 ^ 97) := by
  have hv := (value_eq_of_storedRowCheck (evenVecLit_check k) j.isLt).1
  have hk := (evenRadialMode_spec k).1
  have hc : evenEigenTable.coeff k j =
      ((Data.value Data.BallEigenpairs.evenVectors k j : ℚ) : ℝ) := rfl
  have hs : evenEigenTable.sign k = if (evenMode k).kind = .azimuthal then -1 else 1 := rfl
  rw [evenSignedCoeff, Matrix.of_apply, hc, hv, hs, evenK6Cnum, hk, one_mul]
  split_ifs <;> push_cast <;> ring

/-- The stored eigenvalues are the numerators over `2 ^ 54`. -/
theorem evenEigenvalue_eq (j : Fin 18) :
    evenEigenTable.eigenvalue j = ((evenK6Lam j : ℤ) : ℝ) / 2 ^ 54 :=
  (value_eq_of_storedRowCheck (evenValLit_check 0) j.isLt).1

/-- The energies `‖b_k‖²_{H¹(Ω),η₂}` of the raw even modes: the diagonal of the matrix `B`. -/
def evenEnergy (k : Fin 1257) : ℝ := evenEigenTable.energyDiag eta2 k

/-- Level 8's energy weight of a mode is the energy of the raw mode. -/
theorem evenEnergy_eq (k : Fin 1257) :
    ballEnergyWeight evenRoot evenTrialFunction k = evenEnergy k := by
  rw [evenEnergy, evenEnergyDiag_eq k]
  unfold ballEnergyWeight
  rw [show (Frozen.eta2 : ℝ) = eta2 by norm_num [Frozen.eta2, eta2]]
  rfl

/-- The scaled numerators `Cnum 2 ^ p` of the eigenvectors are at most `2 ^ 115` in absolute
value. -/
theorem evenK6Ct_le (k : Fin 1257) (j : Fin 18) :
    (evenK6Cnum k j * 2 ^ evenCapP k).natAbs ≤ 2 ^ 115 := by
  rw [Int.natAbs_mul, Int.natAbs_pow]
  have h1 : (evenK6Cnum k j).natAbs ≤ 2 ^ 98 := by
    have h := (value_eq_of_storedRowCheck (evenVecLit_check k) j.isLt).2
    rw [slotBias_eq] at h
    unfold evenK6Cnum
    rw [Int.natAbs_mul]
    split_ifs <;> simpa using h
  have h2 := (evenCapModeOk_spec k).2.1
  calc _ ≤ 2 ^ 98 * 2 ^ 17 :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by norm_num) h2)
    _ = 2 ^ 115 := by norm_num

/-- The rounded columns of the product check are at most `1125899906842624` in absolute value. -/
theorem evenK6Cr_bound (j : Fin 18) (l : ℕ) :
    (roundedColumn evenK6Cnum (fun k ↦ evenCapP k) (97 + 3) 50 j l).natAbs ≤ 1125899906842624 := by
  unfold roundedColumn
  split_ifs with hl
  · have := natAll_spec (evenK6Cr_le ⟨l, hl⟩) j.isLt
    simp only [j.isLt, dite_true, Nat.ble_eq] at this
    exact this
  · simp

/-- The stored products are at most `slotBias 32` in absolute value. -/
theorem evenK6Vt_le (k : Fin 1257) (j : Fin 18) :
    (signedSlot 104 k.val (evenK6V.getNat j.val)).natAbs ≤ slotBias 32 :=
  natAbs_signedSlot_le_of_signedGuardCheck (by decide) (evenK6V_guard j) k.isLt

/-- The quotient of a signed coefficient by the scaling of its mode is the scaled numerator
over `2 ^ (97 + 3)`. -/
theorem evenCoeff_div_sigma (l : Fin 1257) (j : Fin 18) :
    evenSignedCoeff l j / evenCapSigma l =
      (((evenK6Cnum l j * 2 ^ evenCapP l : ℤ)) : ℝ) / 2 ^ (97 + 3) := by
  rw [evenSignedCoeff_eq, one_mul, evenCapSigma, pow_add]
  push_cast
  field_simp

/-- The diagonal weights are below `2 ^ 72 K σ² e` for the energies `e` of the raw modes. -/
theorem evenK6G_le_energy (k : Fin 1257) : (evenK6G k.val : ℝ) / 2 ^ 72 ≤
    (449 / 1000 : ℝ) * (evenCapSigma k ^ 2 * evenEnergy k) := by
  have hel := evenCapEl_le k
  rw [evenEnergy_eq] at hel
  have hg : evenK6G k.val * 1000 ≤ 449 * evenCapEl k * 2 ^ 32 := Nat.div_mul_le_self _ _
  have hg' : (evenK6G k.val : ℝ) * 1000 ≤ 449 * (evenCapEl k : ℝ) * 2 ^ 32 := by
    exact_mod_cast hg
  have h1 : (evenK6G k.val : ℝ) / 2 ^ 72 ≤ (449 / 1000 : ℝ) * ((evenCapEl k : ℝ) / 2 ^ 40) := by
    rw [div_le_iff₀ (by positivity)]
    have e : (449 / 1000 : ℝ) * ((evenCapEl k : ℝ) / 2 ^ 40) * 2 ^ 72 =
        449 * (evenCapEl k : ℝ) * 2 ^ 32 / 1000 := by
      ring
    rw [e, le_div_iff₀ (by norm_num)]
    exact hg'
  exact h1.trans (mul_le_mul_of_nonneg_left hel (by norm_num))

/-- **The form of the deflated matrix of the pairings is nonnegative**: with the pairing matrix
`P` of the even modes, the energies `e`, the signed stored eigenvectors `C` and the stored
eigenvalues `λ̄`, `K diag(e) - P + (P C) Λ̄⁻¹ (P C)ᵀ ⪰ 0` for `K = 449/1000`. -/
theorem evenK6_pairing (x : Fin 1257 → ℝ) :
    0 ≤ x ⬝ᵥ (((449 / 1000 : ℝ) • diagonal evenEnergy -
      Matrix.of evenPairing + (Matrix.of evenPairing * evenSignedCoeff) *
        diagonal (fun j ↦ (evenEigenTable.eigenvalue j)⁻¹) *
        (Matrix.of evenPairing * evenSignedCoeff)ᵀ) *ᵥ x) := by
  refine captureMatrix_nonneg_of_packedChecks evenK6Params (Matrix.of evenPairing)
    evenEnergy evenSignedCoeff evenEigenTable.eigenvalue _ 1 evenK6Cnum
    evenK6Lam (fun k ↦ evenCapP k)
    (c := 97)
    (cμ := 54) (q := 3) (Arow := evenCenterRows.getNat) (Vcol := evenK6V.getNat) (t := evenK6Tw)
    (g := evenK6G) (Urow := evenK6U.getNat) (d := fun _ ↦ 1) (α := 562949953421312)
    (αv := 4611686018427387904) (sA := 40) (sC := 50) (tV := 28) (tW := 16)
    (gb := 63) (ab := 43) (vb := 32) (BB := 1125899906842624) (T := 262144)
    (G := 4722366482869645213696) (ζa := 1260503) (ζb := 1000000)
    (κa := 1131979) (κb := 1000000)
    (wζ := 244) (wκ := 76) (sζ := 200) (sκ := 164) (Aζ := 2 ^ 115)
    (Lζ := evenK6Lzf) (Lκ := evenK6Lkf) (dζ := evenK6Dzf) (dκ := evenK6Dkf)
    (τc := 236118324143482261 / 2361183241434822606848)
    (εS := 12796951 / 500000000000) (rowsζ := evenK6GzRows) (rowsκ := evenK6GkRows)
    (Φ := 140173103 / 250000000000000) (η := 2098409 / 562949953421312)
    one_pos evenSignedCoeff_eq evenEigenvalue_eq evenK6Lam_pos
    (by norm_num) evenK6Params_valid (by decide)
    (by decide) evenK6_rows (forall_lt_of_forall_fin evenCenterRows_guard) (by decide)
    (forall_lt_of_forall_fin evenK6V_guard) (by decide) (forall_lt_of_forall_fin evenK6T_le)
    (forall_lt_of_forall_fin evenK6G_le) (by decide) (by decide) (by decide) ?_ ?_ (by decide)
    (by decide) (by decide) evenK6Cr_bound (by decide) (by decide) (by decide)
    (fun j ↦ by
    rcases Nat.lt_or_ge j.val 6 with h0 | h0
    · exact evenK6V_check_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 12 with h1 | h1
    · exact evenK6V_check_1 j h0 h1
    exact evenK6V_check_2 j h1 j.isLt) ?_ (by norm_num) ?_
    evenK6Ct_le (by decide) (fun j ↦ by
    rcases Nat.lt_or_ge j.val 6 with h0 | h0
    · exact evenK6GzRows_eq_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 12 with h1 | h1
    · exact evenK6GzRows_eq_1 j h0 h1
    exact evenK6GzRows_eq_2 j h1 j.isLt) (by decide) (evenK6zeta_check 0)
    (by decide) (fun j ↦ by
    rcases Nat.lt_or_ge j.val 6 with h0 | h0
    · exact evenK6GkRows_eq_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 12 with h1 | h1
    · exact evenK6GkRows_eq_1 j h0 h1
    exact evenK6GkRows_eq_2 j h1 j.isLt) (by decide) (evenK6kappa_check 0) ?_
    evenCenter_bound evenK6G_le_energy x
  · simp only [evenK6Params, slotBias_eq]; norm_num
  · intro j
    have hl : (0 : ℝ) < ((evenK6Lam j : ℤ) : ℝ) := by exact_mod_cast evenK6Lam_pos j
    have hw : ((evenK6Tw j.val : ℤ) : ℝ) * ((evenK6Lam j : ℤ) : ℝ) ≤ 2 ^ (16 + 54) := by
      exact_mod_cast evenK6T_weight j
    rw [evenEigenvalue_eq, one_pow, one_div, inv_div, div_le_div_iff₀ (by positivity) hl]
    rw [pow_add] at hw
    push_cast at hw
    linarith
  · simp only [evenK6Params, slotBias_eq]; norm_num
  · simp only [evenK6Params]; norm_num
  · norm_num

/-- The matrix `A` of (6.6) on the raw even modes is the pairing matrix with the signs of the raw
modes on both sides. -/
theorem evenMatrixQ_eq_signed : evenEigenTable.matrixQ QBall = Matrix.of fun p q : Fin 1257 ↦
    evenEigenTable.sign p * evenEigenTable.sign q * Matrix.of evenPairing p q := by
  funext p q
  have h := evenMatrixQ_apply p q
  have e : (∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪Q x (evenBasisFunction p (evenRoot p) x), evenBasisFunction q (evenRoot q) x⟫) =
      evenPairing p q :=
    (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)).trans
      (Sector.Certificate.integral_comm evenModes compensation q p)
  rw [e] at h
  exact h

/-- The signs of the raw even modes have square `1`. -/
theorem evenSign_sq (p : Fin 1257) : evenEigenTable.sign p ^ 2 = 1 := by
  rw [← sq_abs, abs_evenEigenTable_sign, one_pow]

/-- **The test of p. 33 for the even sector**: the deflated matrix
`K B - A + (A C) Λ̄⁻¹ (A C)ᵀ` of the matrices `A`, `B` of (6.6), the stored eigenvectors `C` and
the stored eigenvalues `Λ̄` of the November data has a nonnegative form, for `K = 449/1000`.
This is the hypothesis of `even_capture_le_of_center` with margin and residue `0`. -/
theorem evenK6_nonneg (x : Fin 1257 → ℝ) :
    0 ≤ x ⬝ᵥ deflatedMatrix (evenEigenTable.matrixQ QBall)
      (Matrix.diagonal (evenEigenTable.energyDiag eta2)) (Matrix.of evenEigenTable.coeff)
      evenEigenTable.eigenvalue (449 / 1000) *ᵥ x := by
  have key := deflatedMatrix_signs_dotProduct (Matrix.of evenPairing) evenEnergy
    (Matrix.of fun (k : Fin 1257) (j : Fin 18) ↦ evenEigenTable.coeff k j)
    evenEigenTable.eigenvalue (449 / 1000) (fun p : Fin 1257 ↦ evenEigenTable.sign p) evenSign_sq x
  have h1 := congrArg (fun A : Matrix (Fin 1257) (Fin 1257) ℝ ↦
    x ⬝ᵥ deflatedMatrix A (diagonal evenEnergy)
      (Matrix.of fun (k : Fin 1257) (j : Fin 18) ↦ evenEigenTable.coeff k j)
      evenEigenTable.eigenvalue (449 / 1000) *ᵥ x) evenMatrixQ_eq_signed
  exact le_of_le_of_eq (evenK6_pairing fun i ↦ evenEigenTable.sign i * x i)
    (key.symm.trans h1.symm)

end NavierStokes.Nonuniqueness.Exact.November
