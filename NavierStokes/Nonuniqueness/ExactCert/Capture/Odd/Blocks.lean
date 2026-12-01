/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block00
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block01
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block02
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block03
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block04
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block05
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block06
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block07
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block08
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block09
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block10
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block11
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block12
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block13
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block14
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block15
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block16
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block17
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block18
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block19
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block20
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block21
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block22
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block23
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block24
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block25
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block26
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block27
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block28
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block29
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block30
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block31
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block32
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block33
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block34
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block35
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block36
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block37
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block38
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block39
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block40
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block41
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Block42
public import CAS.Numerics.PackedLDL

/-!
# The odd centre against all certified entries

## Motivation

Is every entry of the stored centre the rounding of its certified entry?

## The idea

The `43` shards cover the `95` row groups; this module joins them.

## Main results

* `oddCenterBlock_all` (one example, the November `Q`): all `95 × 95` block checks.

## Relations

`oddCenterBlock_00` to `oddCenterBlock_42`; `Center.lean` turns the checks into a bound of the
centre.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The block checks of all pairs of groups. -/
theorem oddCenterBlock_all : ∀ g < 95, ∀ gB : Fin 95, oddCenterBlock g gB = true := by
  have h0 : ∀ g < 1, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_of_forall_fin fun g ↦ by simpa using oddCenterBlock_00 g
  have h1 : ∀ g < 2, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h0 oddCenterBlock_01
  have h2 : ∀ g < 3, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h1 oddCenterBlock_02
  have h3 : ∀ g < 4, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h2 oddCenterBlock_03
  have h4 : ∀ g < 5, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h3 oddCenterBlock_04
  have h5 : ∀ g < 6, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h4 oddCenterBlock_05
  have h6 : ∀ g < 7, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h5 oddCenterBlock_06
  have h7 : ∀ g < 8, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h6 oddCenterBlock_07
  have h8 : ∀ g < 9, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h7 oddCenterBlock_08
  have h9 : ∀ g < 10, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h8 oddCenterBlock_09
  have h10 : ∀ g < 11, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h9 oddCenterBlock_10
  have h11 : ∀ g < 12, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h10 oddCenterBlock_11
  have h12 : ∀ g < 13, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h11 oddCenterBlock_12
  have h13 : ∀ g < 15, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h12 oddCenterBlock_13
  have h14 : ∀ g < 17, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h13 oddCenterBlock_14
  have h15 : ∀ g < 19, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h14 oddCenterBlock_15
  have h16 : ∀ g < 21, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h15 oddCenterBlock_16
  have h17 : ∀ g < 24, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h16 oddCenterBlock_17
  have h18 : ∀ g < 27, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h17 oddCenterBlock_18
  have h19 : ∀ g < 31, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h18 oddCenterBlock_19
  have h20 : ∀ g < 37, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h19 oddCenterBlock_20
  have h21 : ∀ g < 48, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h20 oddCenterBlock_21
  have h22 : ∀ g < 49, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h21 oddCenterBlock_22
  have h23 : ∀ g < 50, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h22 oddCenterBlock_23
  have h24 : ∀ g < 51, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h23 oddCenterBlock_24
  have h25 : ∀ g < 52, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h24 oddCenterBlock_25
  have h26 : ∀ g < 53, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h25 oddCenterBlock_26
  have h27 : ∀ g < 54, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h26 oddCenterBlock_27
  have h28 : ∀ g < 55, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h27 oddCenterBlock_28
  have h29 : ∀ g < 56, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h28 oddCenterBlock_29
  have h30 : ∀ g < 57, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h29 oddCenterBlock_30
  have h31 : ∀ g < 58, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h30 oddCenterBlock_31
  have h32 : ∀ g < 59, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h31 oddCenterBlock_32
  have h33 : ∀ g < 60, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h32 oddCenterBlock_33
  have h34 : ∀ g < 62, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h33 oddCenterBlock_34
  have h35 : ∀ g < 64, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h34 oddCenterBlock_35
  have h36 : ∀ g < 66, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h35 oddCenterBlock_36
  have h37 : ∀ g < 68, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h36 oddCenterBlock_37
  have h38 : ∀ g < 71, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h37 oddCenterBlock_38
  have h39 : ∀ g < 74, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h38 oddCenterBlock_39
  have h40 : ∀ g < 78, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h39 oddCenterBlock_40
  have h41 : ∀ g < 84, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h40 oddCenterBlock_41
  have h42 : ∀ g < 95, ∀ gB : Fin 95, oddCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h41 oddCenterBlock_42
  exact h42

end NavierStokes.Nonuniqueness.Exact.November
