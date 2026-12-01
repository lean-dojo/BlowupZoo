/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Data
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows00
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows01
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows02
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows03
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows04
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows05
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows06
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows07
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows08
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows09
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows10
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows11
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows12
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows13
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows14
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows15
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows16
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows17
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows18
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows19
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows20
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows21
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows22
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows23
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows24
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows25
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows26
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows27
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows28
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows29
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows30
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows31
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows32
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows33
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows34
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows35
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows36
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows37
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows38
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows39
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows40
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows41
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows42
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows43
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows44
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows45
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Rows46
public import NavierStokes.Nonuniqueness.Exact.Ball.NormTable.Check
public import NavierStokes.Nonuniqueness.Exact.Ball.EnergyTable
public import CAS.Numerics.PackedLDL
public meta import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Data

/-!
# The diagonal of the odd matrix `B` of (6.6) to ten digits

## Motivation

The matrix `B` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) is diagonal on the raw
modes, with the energies of the `1260` odd Bessel fields. Between which two numbers does each
entry lie, narrowly enough for the bound `2.8·10⁻⁷` of (4.76)?

## The idea

An entry is `((α/32)² + η₂)` times the squared norm of the field. The root `α` is known within
`2⁻⁶⁴`, and the squared norm lies between the two stored bounds of the narrow table, which the
kernel has checked mode by mode in the shards.

## Main results

All for one example, the odd sector of the ball of radius `32` below the cut `100`.

* `oddNorm_mem`: the squared norm of every odd mode other than `e_z` between the stored bounds.
* `oddNorm_width`: the stored bounds are within `10⁻¹⁰` of each other, relatively.
* `oddEnergyDiag_mem_narrow`: every entry of `B` other than `e_z` between two explicit numbers.

## Relations

`integral_norm_sq_mem_of_normCheckAt`, `energy_mem_of_bounds` (`Exact/Ball/NormTable/Check.lean`);
`oddEnergyDiag_eq` (`Exact/Ball/MatrixProblem.lean`); level 8's `oddCapRoot_mem`,
`oddRadialMode_spec`. The wider enclosure from level 8's table is `oddEnergyDiag_mem`
(`Exact/Ball/EnergyTable.lean`). The certificates of (4.74), (4.75) and of p. 64 use level 8's
table directly (`oddCapEl_le`, `oddCapEh_abs`); the sums of (4.76) use `oddEnergyDiag_mem_narrow`
(`ExactCert/Capture/Odd/Sums.lean`).

## What stays open

Nothing here. The sums of (4.76) use these bounds (`ExactCert/Capture/`). The zero mode has its
closed form `oddEnergyDiag_zero`. Written by `Computation/Exact/generate-ball-norms.py`; do not
edit.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics MeasureTheory PDE.Fluid.Stokes.Ball NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball NavierStokes.Nonuniqueness.Exact.Ball.NormTable
open scoped RealInnerProductSpace

/-- The checks of all odd modes other than `e_z`, joined. -/
theorem oddNorm_all : ∀ a < 1259, oddNormOk (1 + a) = true := by
  have h0 : ∀ a < 27, oddNormOk (1 + a) = true := forall_lt_of_forall_fin fun a ↦ by
    simpa using oddNorm_00 a
  have h1 : ∀ a < 54, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h0 oddNorm_01
  have h2 : ∀ a < 81, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h1 oddNorm_02
  have h3 : ∀ a < 108, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h2 oddNorm_03
  have h4 : ∀ a < 135, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h3 oddNorm_04
  have h5 : ∀ a < 162, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h4 oddNorm_05
  have h6 : ∀ a < 189, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h5 oddNorm_06
  have h7 : ∀ a < 216, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h6 oddNorm_07
  have h8 : ∀ a < 243, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h7 oddNorm_08
  have h9 : ∀ a < 270, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h8 oddNorm_09
  have h10 : ∀ a < 297, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h9 oddNorm_10
  have h11 : ∀ a < 324, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h10 oddNorm_11
  have h12 : ∀ a < 351, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h11 oddNorm_12
  have h13 : ∀ a < 378, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h12 oddNorm_13
  have h14 : ∀ a < 405, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h13 oddNorm_14
  have h15 : ∀ a < 432, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h14 oddNorm_15
  have h16 : ∀ a < 459, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h15 oddNorm_16
  have h17 : ∀ a < 486, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h16 oddNorm_17
  have h18 : ∀ a < 513, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h17 oddNorm_18
  have h19 : ∀ a < 540, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h18 oddNorm_19
  have h20 : ∀ a < 567, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h19 oddNorm_20
  have h21 : ∀ a < 594, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h20 oddNorm_21
  have h22 : ∀ a < 621, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h21 oddNorm_22
  have h23 : ∀ a < 648, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h22 oddNorm_23
  have h24 : ∀ a < 675, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h23 oddNorm_24
  have h25 : ∀ a < 702, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h24 oddNorm_25
  have h26 : ∀ a < 729, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h25 oddNorm_26
  have h27 : ∀ a < 756, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h26 oddNorm_27
  have h28 : ∀ a < 783, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h27 oddNorm_28
  have h29 : ∀ a < 810, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h28 oddNorm_29
  have h30 : ∀ a < 837, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h29 oddNorm_30
  have h31 : ∀ a < 864, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h30 oddNorm_31
  have h32 : ∀ a < 891, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h31 oddNorm_32
  have h33 : ∀ a < 918, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h32 oddNorm_33
  have h34 : ∀ a < 945, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h33 oddNorm_34
  have h35 : ∀ a < 972, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h34 oddNorm_35
  have h36 : ∀ a < 999, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h35 oddNorm_36
  have h37 : ∀ a < 1026, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h36 oddNorm_37
  have h38 : ∀ a < 1053, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h37 oddNorm_38
  have h39 : ∀ a < 1080, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h38 oddNorm_39
  have h40 : ∀ a < 1107, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h39 oddNorm_40
  have h41 : ∀ a < 1134, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h40 oddNorm_41
  have h42 : ∀ a < 1161, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h41 oddNorm_42
  have h43 : ∀ a < 1188, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h42 oddNorm_43
  have h44 : ∀ a < 1215, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h43 oddNorm_44
  have h45 : ∀ a < 1242, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h44 oddNorm_45
  have h46 : ∀ a < 1259, oddNormOk (1 + a) = true :=
    forall_lt_add_of_forall_fin h45 oddNorm_46
  exact h46

/-- The two stored bounds of every odd mode other than `e_z` are within `10⁻¹⁰` of each other,
relative to the lower one. The index is shifted by one: the zero mode has no entry. -/
theorem oddNorm_width : ∀ a : Fin 1259,
    (oddNormHi (1 + a.val) - oddNormLo (1 + a.val)) * 10 ^ 10 ≤
      oddNormLo (1 + a.val) := by
  cega [fast, batch := 128]

/-- **The squared norms of the odd modes other than `e_z`, between two stored numbers.** The
squared norm of the Bessel field of the odd coordinate `p` on the ball of radius `32` lies between
`oddNormLo p / 2 ^ 64` and `oddNormHi p / 2 ^ 64`, two numbers that the kernel has checked and
that differ by at most `10⁻¹⁰` of their size (`oddNorm_width`). The proof is the check of the mode
with `integral_norm_sq_mem_of_normCheckAt`. -/
theorem oddNorm_mem {p : Fin 1260} (hp : p ≠ 0) :
    (oddNormLo p : ℝ) / 2 ^ 64 ≤ ∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪oddBasisFunction p (oddRoot p) x, oddBasisFunction p (oddRoot p) x⟫ ∧
      ∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪oddBasisFunction p (oddRoot p) x, oddBasisFunction p (oddRoot p) x⟫ ≤
        (oddNormHi p : ℝ) / 2 ^ 64 := by
  have hlt := p.isLt
  have hv : p.val ≠ 0 := fun h ↦ hp (Fin.ext h)
  have h := oddNorm_all (p.val - 1) (by omega)
  rw [show 1 + (p.val - 1) = p.val by omega] at h
  obtain ⟨hk, hd, -, -⟩ := oddRadialMode_spec p
  rw [oddNormOk, hk, hd] at h
  exact integral_norm_sq_mem_of_normCheckAt (by norm_num) h (admissible_oddMode p)
    (abs_oddRoot_sub_numerator_lt hp) (oddRoot_spec hp).2

/-- **The diagonal of the odd matrix `B` of (6.6), to ten digits.** With `n_p` level 8's
numerator of the root of the odd coordinate `p` and the two stored bounds of the squared norm,

`(((n_p - 1) / 2⁶⁴ / 32)² + η₂) oddNormLo p / 2⁶⁴ ≤ B_pp` and
`B_pp ≤ (((n_p + 1) / 2⁶⁴ / 32)² + η₂) oddNormHi p / 2⁶⁴`.

The two sides differ by about `10⁻¹⁰` of their size, against `4.2·10⁻⁷` at worst for level 8's
table (`oddEnergyDiag_mem`). This is the precision that (4.76) needs for `B`. The zero mode `e_z`
is not in the table: its entry of `B` is `oddEnergyDiag_zero`. -/
theorem oddEnergyDiag_mem_narrow {p : Fin 1260} (hp : p ≠ 0) :
    (((((oddRadialMode p).numerator - 1 : ℕ) : ℝ) / 2 ^ 64 / 32) ^ 2 + eta2) *
        ((oddNormLo p : ℝ) / 2 ^ 64) ≤ oddEigenTable.energyDiag eta2 p ∧
      oddEigenTable.energyDiag eta2 p ≤
        (((((oddRadialMode p).numerator : ℝ) + 1) / 2 ^ 64 / 32) ^ 2 + eta2) *
          ((oddNormHi p : ℝ) / 2 ^ 64) := by
  obtain ⟨-, hlo, hhi⟩ := oddCapRoot_mem p
  obtain ⟨mlo, mhi⟩ := oddNorm_mem hp
  rw [oddEnergyDiag_eq p]
  exact energy_mem_of_bounds (by positivity) hlo hhi (by positivity) mlo mhi
    (by norm_num [eta2])

end NavierStokes.Nonuniqueness.Exact.November
