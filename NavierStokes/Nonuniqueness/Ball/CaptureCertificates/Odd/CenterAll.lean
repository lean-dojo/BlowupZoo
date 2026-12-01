/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center00
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center01
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center02
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center03
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center04
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center05
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center06
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center07
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center08
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center09
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center10
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center11
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center12
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center13
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center14
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center15
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center16
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center17
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center18
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center19
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center20
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center21
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center22
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center23
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center24
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center25
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center26
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center27
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center28
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center29
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center30
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center31
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center32
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center33
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center34
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center35
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center36
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center37
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center38
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center39
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center40
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center41
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Center42
public import CAS.Numerics.PackedLDL

/-!
# The odd center against all certified entries

The block checks of the shards `Center*`, joined.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The block checks of all pairs of groups. -/
theorem oddCapCenter_all : ∀ g < 95, ∀ gB : Fin 95, oddCapBlock g gB = true := by
  have h0 : ∀ g < 1, ∀ gB : Fin 95, oddCapBlock g gB = true := forall_lt_of_forall_fin fun g ↦ by
    simpa using oddCapCenter_00 g
  have h1 : ∀ g < 2, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h0 oddCapCenter_01
  have h2 : ∀ g < 3, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h1 oddCapCenter_02
  have h3 : ∀ g < 4, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h2 oddCapCenter_03
  have h4 : ∀ g < 5, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h3 oddCapCenter_04
  have h5 : ∀ g < 6, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h4 oddCapCenter_05
  have h6 : ∀ g < 7, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h5 oddCapCenter_06
  have h7 : ∀ g < 8, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h6 oddCapCenter_07
  have h8 : ∀ g < 9, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h7 oddCapCenter_08
  have h9 : ∀ g < 10, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h8 oddCapCenter_09
  have h10 : ∀ g < 11, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h9 oddCapCenter_10
  have h11 : ∀ g < 12, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h10 oddCapCenter_11
  have h12 : ∀ g < 13, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h11 oddCapCenter_12
  have h13 : ∀ g < 15, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h12 oddCapCenter_13
  have h14 : ∀ g < 17, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h13 oddCapCenter_14
  have h15 : ∀ g < 19, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h14 oddCapCenter_15
  have h16 : ∀ g < 21, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h15 oddCapCenter_16
  have h17 : ∀ g < 24, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h16 oddCapCenter_17
  have h18 : ∀ g < 27, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h17 oddCapCenter_18
  have h19 : ∀ g < 31, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h18 oddCapCenter_19
  have h20 : ∀ g < 37, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h19 oddCapCenter_20
  have h21 : ∀ g < 48, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h20 oddCapCenter_21
  have h22 : ∀ g < 49, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h21 oddCapCenter_22
  have h23 : ∀ g < 50, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h22 oddCapCenter_23
  have h24 : ∀ g < 51, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h23 oddCapCenter_24
  have h25 : ∀ g < 52, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h24 oddCapCenter_25
  have h26 : ∀ g < 53, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h25 oddCapCenter_26
  have h27 : ∀ g < 54, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h26 oddCapCenter_27
  have h28 : ∀ g < 55, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h27 oddCapCenter_28
  have h29 : ∀ g < 56, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h28 oddCapCenter_29
  have h30 : ∀ g < 57, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h29 oddCapCenter_30
  have h31 : ∀ g < 58, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h30 oddCapCenter_31
  have h32 : ∀ g < 59, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h31 oddCapCenter_32
  have h33 : ∀ g < 60, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h32 oddCapCenter_33
  have h34 : ∀ g < 62, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h33 oddCapCenter_34
  have h35 : ∀ g < 64, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h34 oddCapCenter_35
  have h36 : ∀ g < 66, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h35 oddCapCenter_36
  have h37 : ∀ g < 68, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h36 oddCapCenter_37
  have h38 : ∀ g < 71, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h37 oddCapCenter_38
  have h39 : ∀ g < 74, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h38 oddCapCenter_39
  have h40 : ∀ g < 78, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h39 oddCapCenter_40
  have h41 : ∀ g < 84, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h40 oddCapCenter_41
  have h42 : ∀ g < 95, ∀ gB : Fin 95, oddCapBlock g gB = true :=
    forall_lt_add_of_forall_fin h41 oddCapCenter_42
  exact h42

end NavierStokes.Nonuniqueness.Ball
