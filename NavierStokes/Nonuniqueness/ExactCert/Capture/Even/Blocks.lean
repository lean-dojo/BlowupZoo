/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block00
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block01
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block02
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block03
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block04
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block05
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block06
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block07
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block08
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block09
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block10
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block11
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block12
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block13
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block14
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block15
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block16
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block17
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block18
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block19
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block20
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block21
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block22
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block23
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block24
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block25
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block26
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block27
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block28
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block29
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block30
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block31
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block32
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block33
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block34
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block35
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block36
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block37
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block38
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block39
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block40
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block41
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block42
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Block43
public import CAS.Numerics.PackedLDL

/-!
# The even centre against all certified entries

## Motivation

Is every entry of the stored centre the rounding of its certified entry?

## The idea

The `44` shards cover the `96` row groups; this module joins them.

## Main results

* `evenCenterBlock_all` (one example, the November `Q`): all `96 × 96` block checks.

## Relations

`evenCenterBlock_00` to `evenCenterBlock_43`; `Center.lean` turns the checks into a bound of the
centre.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The block checks of all pairs of groups. -/
theorem evenCenterBlock_all : ∀ g < 96, ∀ gB : Fin 96, evenCenterBlock g gB = true := by
  have h0 : ∀ g < 1, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_of_forall_fin fun g ↦ by simpa using evenCenterBlock_00 g
  have h1 : ∀ g < 2, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h0 evenCenterBlock_01
  have h2 : ∀ g < 3, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h1 evenCenterBlock_02
  have h3 : ∀ g < 4, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h2 evenCenterBlock_03
  have h4 : ∀ g < 5, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h3 evenCenterBlock_04
  have h5 : ∀ g < 6, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h4 evenCenterBlock_05
  have h6 : ∀ g < 7, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h5 evenCenterBlock_06
  have h7 : ∀ g < 8, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h6 evenCenterBlock_07
  have h8 : ∀ g < 9, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h7 evenCenterBlock_08
  have h9 : ∀ g < 10, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h8 evenCenterBlock_09
  have h10 : ∀ g < 11, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h9 evenCenterBlock_10
  have h11 : ∀ g < 12, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h10 evenCenterBlock_11
  have h12 : ∀ g < 13, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h11 evenCenterBlock_12
  have h13 : ∀ g < 15, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h12 evenCenterBlock_13
  have h14 : ∀ g < 17, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h13 evenCenterBlock_14
  have h15 : ∀ g < 19, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h14 evenCenterBlock_15
  have h16 : ∀ g < 21, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h15 evenCenterBlock_16
  have h17 : ∀ g < 24, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h16 evenCenterBlock_17
  have h18 : ∀ g < 27, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h17 evenCenterBlock_18
  have h19 : ∀ g < 31, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h18 evenCenterBlock_19
  have h20 : ∀ g < 38, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h19 evenCenterBlock_20
  have h21 : ∀ g < 48, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h20 evenCenterBlock_21
  have h22 : ∀ g < 49, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h21 evenCenterBlock_22
  have h23 : ∀ g < 50, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h22 evenCenterBlock_23
  have h24 : ∀ g < 51, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h23 evenCenterBlock_24
  have h25 : ∀ g < 52, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h24 evenCenterBlock_25
  have h26 : ∀ g < 53, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h25 evenCenterBlock_26
  have h27 : ∀ g < 54, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h26 evenCenterBlock_27
  have h28 : ∀ g < 55, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h27 evenCenterBlock_28
  have h29 : ∀ g < 56, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h28 evenCenterBlock_29
  have h30 : ∀ g < 57, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h29 evenCenterBlock_30
  have h31 : ∀ g < 58, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h30 evenCenterBlock_31
  have h32 : ∀ g < 59, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h31 evenCenterBlock_32
  have h33 : ∀ g < 60, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h32 evenCenterBlock_33
  have h34 : ∀ g < 61, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h33 evenCenterBlock_34
  have h35 : ∀ g < 63, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h34 evenCenterBlock_35
  have h36 : ∀ g < 65, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h35 evenCenterBlock_36
  have h37 : ∀ g < 67, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h36 evenCenterBlock_37
  have h38 : ∀ g < 69, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h37 evenCenterBlock_38
  have h39 : ∀ g < 72, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h38 evenCenterBlock_39
  have h40 : ∀ g < 75, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h39 evenCenterBlock_40
  have h41 : ∀ g < 79, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h40 evenCenterBlock_41
  have h42 : ∀ g < 86, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h41 evenCenterBlock_42
  have h43 : ∀ g < 96, ∀ gB : Fin 96, evenCenterBlock g gB = true :=
    forall_lt_add_of_forall_fin h42 evenCenterBlock_43
  exact h43

end NavierStokes.Nonuniqueness.Exact.November
