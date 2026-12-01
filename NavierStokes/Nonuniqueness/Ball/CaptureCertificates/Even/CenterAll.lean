/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center00
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center01
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center02
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center03
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center04
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center05
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center06
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center07
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center08
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center09
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center10
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center11
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center12
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center13
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center14
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center15
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center16
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center17
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center18
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center19
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center20
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center21
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center22
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center23
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center24
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center25
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center26
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center27
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center28
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center29
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center30
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center31
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center32
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center33
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center34
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center35
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center36
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center37
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center38
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center39
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center40
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center41
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center42
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Center43
public import CAS.Numerics.PackedLDL

/-!
# The even center against all certified entries

The block checks of the shards `Center*`, joined.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The block checks of all pairs of groups. -/
theorem evenCapCenter_all : ∀ g < 96, ∀ gB : Fin 96, evenCapBlock g gB = true := by
  have h0 : ∀ g < 1, ∀ gB : Fin 96, evenCapBlock g gB = true := forall_lt_of_forall_fin fun g ↦ by
    simpa using evenCapCenter_00 g
  have h1 : ∀ g < 2, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h0 evenCapCenter_01
  have h2 : ∀ g < 3, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h1 evenCapCenter_02
  have h3 : ∀ g < 4, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h2 evenCapCenter_03
  have h4 : ∀ g < 5, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h3 evenCapCenter_04
  have h5 : ∀ g < 6, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h4 evenCapCenter_05
  have h6 : ∀ g < 7, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h5 evenCapCenter_06
  have h7 : ∀ g < 8, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h6 evenCapCenter_07
  have h8 : ∀ g < 9, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h7 evenCapCenter_08
  have h9 : ∀ g < 10, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h8 evenCapCenter_09
  have h10 : ∀ g < 11, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h9 evenCapCenter_10
  have h11 : ∀ g < 12, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h10 evenCapCenter_11
  have h12 : ∀ g < 13, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h11 evenCapCenter_12
  have h13 : ∀ g < 15, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h12 evenCapCenter_13
  have h14 : ∀ g < 17, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h13 evenCapCenter_14
  have h15 : ∀ g < 19, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h14 evenCapCenter_15
  have h16 : ∀ g < 21, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h15 evenCapCenter_16
  have h17 : ∀ g < 24, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h16 evenCapCenter_17
  have h18 : ∀ g < 27, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h17 evenCapCenter_18
  have h19 : ∀ g < 31, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h18 evenCapCenter_19
  have h20 : ∀ g < 38, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h19 evenCapCenter_20
  have h21 : ∀ g < 48, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h20 evenCapCenter_21
  have h22 : ∀ g < 49, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h21 evenCapCenter_22
  have h23 : ∀ g < 50, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h22 evenCapCenter_23
  have h24 : ∀ g < 51, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h23 evenCapCenter_24
  have h25 : ∀ g < 52, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h24 evenCapCenter_25
  have h26 : ∀ g < 53, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h25 evenCapCenter_26
  have h27 : ∀ g < 54, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h26 evenCapCenter_27
  have h28 : ∀ g < 55, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h27 evenCapCenter_28
  have h29 : ∀ g < 56, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h28 evenCapCenter_29
  have h30 : ∀ g < 57, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h29 evenCapCenter_30
  have h31 : ∀ g < 58, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h30 evenCapCenter_31
  have h32 : ∀ g < 59, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h31 evenCapCenter_32
  have h33 : ∀ g < 60, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h32 evenCapCenter_33
  have h34 : ∀ g < 61, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h33 evenCapCenter_34
  have h35 : ∀ g < 63, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h34 evenCapCenter_35
  have h36 : ∀ g < 65, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h35 evenCapCenter_36
  have h37 : ∀ g < 67, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h36 evenCapCenter_37
  have h38 : ∀ g < 69, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h37 evenCapCenter_38
  have h39 : ∀ g < 72, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h38 evenCapCenter_39
  have h40 : ∀ g < 75, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h39 evenCapCenter_40
  have h41 : ∀ g < 79, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h40 evenCapCenter_41
  have h42 : ∀ g < 86, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h41 evenCapCenter_42
  have h43 : ∀ g < 96, ∀ gB : Fin 96, evenCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h42 evenCapCenter_43
  exact h43

end NavierStokes.Nonuniqueness.Ball
