/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Data
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows00
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows01
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows02
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows03
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows04
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows05
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows06
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows07
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows08
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows09
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows10
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows11
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows12
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows13
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows14
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows15
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows16
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows17
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows18
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows19
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows20
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows21
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows22
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows23
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows24
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows25
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows26
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows27
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows28
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows29
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows30
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows31
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows32
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows33
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows34
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows35
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows36
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows37
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows38
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows39
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows40
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows41
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows42
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows43
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows44
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows45
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Rows46
public import NavierStokes.Nonuniqueness.Exact.Ball.NormTable.Check
public import NavierStokes.Nonuniqueness.Exact.Ball.EnergyTable
public import CAS.Numerics.PackedLDL
public meta import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Data

/-!
# The diagonal of the even matrix `B` of (6.6) to ten digits

## Motivation

The matrix `B` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) is diagonal on the raw
modes, with the energies of the `1257` even Bessel fields. Between which two numbers does each
entry lie, narrowly enough for the bound `2.8·10⁻⁷` of (4.76)?

## The idea

An entry is `((α/32)² + η₂)` times the squared norm of the field. The root `α` is known within
`2⁻⁶⁴`, and the squared norm lies between the two stored bounds of the narrow table, which the
kernel has checked mode by mode in the shards.

## Main results

All for one example, the even sector of the ball of radius `32` below the cut `100`.

* `evenNorm_mem`: the squared norm of every even mode between the stored bounds.
* `evenNorm_width`: the stored bounds are within `10⁻¹⁰` of each other, relatively.
* `evenEnergyDiag_mem_narrow`: every entry of `B` between two explicit numbers.

## Relations

`integral_norm_sq_mem_of_normCheckAt`, `energy_mem_of_bounds` (`Exact/Ball/NormTable/Check.lean`);
`evenEnergyDiag_eq` (`Exact/Ball/MatrixProblem.lean`); level 8's `evenCapRoot_mem`,
`evenRadialMode_spec`. The wider enclosure from level 8's table is `evenEnergyDiag_mem`
(`Exact/Ball/EnergyTable.lean`). The certificates of (4.74), (4.75) and of p. 64 use level 8's
table directly (`evenCapEl_le`, `evenCapEh_abs`); the sums of (4.76) use
`evenEnergyDiag_mem_narrow` (`ExactCert/Capture/Even/Sums.lean`).

## What stays open

Nothing here. The sums of (4.76) use these bounds (`ExactCert/Capture/`). Written by
`Computation/Exact/generate-ball-norms.py`; do not edit.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics MeasureTheory PDE.Fluid.Stokes.Ball NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball NavierStokes.Nonuniqueness.Exact.Ball.NormTable
open scoped RealInnerProductSpace

/-- The checks of all even modes, joined. -/
theorem evenNorm_all : ∀ a < 1257, evenNormOk a = true := by
  have h0 : ∀ a < 27, evenNormOk a = true := forall_lt_of_forall_fin fun a ↦ by
    simpa using evenNorm_00 a
  have h1 : ∀ a < 54, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h0 evenNorm_01
  have h2 : ∀ a < 81, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h1 evenNorm_02
  have h3 : ∀ a < 108, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h2 evenNorm_03
  have h4 : ∀ a < 135, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h3 evenNorm_04
  have h5 : ∀ a < 162, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h4 evenNorm_05
  have h6 : ∀ a < 189, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h5 evenNorm_06
  have h7 : ∀ a < 216, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h6 evenNorm_07
  have h8 : ∀ a < 243, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h7 evenNorm_08
  have h9 : ∀ a < 270, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h8 evenNorm_09
  have h10 : ∀ a < 297, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h9 evenNorm_10
  have h11 : ∀ a < 324, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h10 evenNorm_11
  have h12 : ∀ a < 351, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h11 evenNorm_12
  have h13 : ∀ a < 378, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h12 evenNorm_13
  have h14 : ∀ a < 405, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h13 evenNorm_14
  have h15 : ∀ a < 432, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h14 evenNorm_15
  have h16 : ∀ a < 459, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h15 evenNorm_16
  have h17 : ∀ a < 486, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h16 evenNorm_17
  have h18 : ∀ a < 513, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h17 evenNorm_18
  have h19 : ∀ a < 540, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h18 evenNorm_19
  have h20 : ∀ a < 567, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h19 evenNorm_20
  have h21 : ∀ a < 594, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h20 evenNorm_21
  have h22 : ∀ a < 621, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h21 evenNorm_22
  have h23 : ∀ a < 648, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h22 evenNorm_23
  have h24 : ∀ a < 675, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h23 evenNorm_24
  have h25 : ∀ a < 702, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h24 evenNorm_25
  have h26 : ∀ a < 729, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h25 evenNorm_26
  have h27 : ∀ a < 756, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h26 evenNorm_27
  have h28 : ∀ a < 783, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h27 evenNorm_28
  have h29 : ∀ a < 810, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h28 evenNorm_29
  have h30 : ∀ a < 837, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h29 evenNorm_30
  have h31 : ∀ a < 864, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h30 evenNorm_31
  have h32 : ∀ a < 891, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h31 evenNorm_32
  have h33 : ∀ a < 918, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h32 evenNorm_33
  have h34 : ∀ a < 945, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h33 evenNorm_34
  have h35 : ∀ a < 972, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h34 evenNorm_35
  have h36 : ∀ a < 999, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h35 evenNorm_36
  have h37 : ∀ a < 1026, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h36 evenNorm_37
  have h38 : ∀ a < 1053, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h37 evenNorm_38
  have h39 : ∀ a < 1080, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h38 evenNorm_39
  have h40 : ∀ a < 1107, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h39 evenNorm_40
  have h41 : ∀ a < 1134, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h40 evenNorm_41
  have h42 : ∀ a < 1161, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h41 evenNorm_42
  have h43 : ∀ a < 1188, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h42 evenNorm_43
  have h44 : ∀ a < 1215, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h43 evenNorm_44
  have h45 : ∀ a < 1242, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h44 evenNorm_45
  have h46 : ∀ a < 1257, evenNormOk a = true :=
    forall_lt_add_of_forall_fin h45 evenNorm_46
  exact h46

/-- The two stored bounds of every even mode are within `10⁻¹⁰` of each other,
relative to the lower one. -/
theorem evenNorm_width : ∀ a : Fin 1257,
    (evenNormHi a.val - evenNormLo a.val) * 10 ^ 10 ≤ evenNormLo a.val := by
  cega [fast, batch := 128]

/-- **The squared norms of the even modes, between two stored numbers.** The squared norm of the
Bessel field of the even coordinate `p` on the ball of radius `32` lies between
`evenNormLo p / 2 ^ 64` and `evenNormHi p / 2 ^ 64`, two numbers that the kernel has checked and
that differ by at most `10⁻¹⁰` of their size (`evenNorm_width`). The proof is the check of the
mode with `integral_norm_sq_mem_of_normCheckAt`. -/
theorem evenNorm_mem (p : Fin 1257) :
    (evenNormLo p : ℝ) / 2 ^ 64 ≤ ∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪evenBasisFunction p (evenRoot p) x, evenBasisFunction p (evenRoot p) x⟫ ∧
      ∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪evenBasisFunction p (evenRoot p) x, evenBasisFunction p (evenRoot p) x⟫ ≤
        (evenNormHi p : ℝ) / 2 ^ 64 := by
  have h := evenNorm_all p p.isLt
  obtain ⟨hk, hd, -, -⟩ := evenRadialMode_spec p
  rw [evenNormOk, hk, hd] at h
  exact integral_norm_sq_mem_of_normCheckAt (by norm_num) h (admissible_evenMode p)
    (abs_evenRoot_sub_numerator_lt p) (evenRoot_spec p).2

/-- **The diagonal of the even matrix `B` of (6.6), to ten digits.** With `n_p` level 8's
numerator of the root of the even coordinate `p` and the two stored bounds of the squared norm,

`(((n_p - 1) / 2⁶⁴ / 32)² + η₂) evenNormLo p / 2⁶⁴ ≤ B_pp` and
`B_pp ≤ (((n_p + 1) / 2⁶⁴ / 32)² + η₂) evenNormHi p / 2⁶⁴`.

The two sides differ by about `10⁻¹⁰` of their size, against `4.6·10⁻⁶` at worst for level 8's
table (`evenEnergyDiag_mem`). This is the precision that (4.76) needs for `B`. -/
theorem evenEnergyDiag_mem_narrow (p : Fin 1257) :
    (((((evenRadialMode p).numerator - 1 : ℕ) : ℝ) / 2 ^ 64 / 32) ^ 2 + eta2) *
        ((evenNormLo p : ℝ) / 2 ^ 64) ≤ evenEigenTable.energyDiag eta2 p ∧
      evenEigenTable.energyDiag eta2 p ≤
        (((((evenRadialMode p).numerator : ℝ) + 1) / 2 ^ 64 / 32) ^ 2 + eta2) *
          ((evenNormHi p : ℝ) / 2 ^ 64) := by
  obtain ⟨-, hlo, hhi⟩ := evenCapRoot_mem p
  obtain ⟨mlo, mhi⟩ := evenNorm_mem p
  rw [evenEnergyDiag_eq p]
  exact energy_mem_of_bounds (by positivity) hlo hhi (by positivity) mlo mhi
    (by norm_num [eta2])

end NavierStokes.Nonuniqueness.Exact.November
