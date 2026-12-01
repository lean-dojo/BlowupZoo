/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass00
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass01
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass02
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass03
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass04
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass05
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass06
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass07
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass08
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass09
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass10
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass11
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass12
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass13
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass14
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass15
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass16
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass17
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass18
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass19
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass20
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass21
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass22
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass23
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass24
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass25
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass26
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass27
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass28
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass29
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass30
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass31
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass32
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass33
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass34
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass35
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass36
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass37
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass38
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass39
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass40
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass41
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass42
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass43
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass44
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass45
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Mass46
public import CAS.Numerics.PackedLDL

/-!
# Squared norms of all odd modes

The mass checks of the shards `Mass*`, joined.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The mass checks of all modes. -/
theorem oddCapMass_all : ∀ a < 1260, a = 0 ∨ oddCapMassOk a = true := by
  have hs : ∀ a < 1, a = 0 ∨ oddCapMassOk a = true := fun a ha ↦ Or.inl (by omega)
  have h0 : ∀ a < 20, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin hs fun a ↦ Or.inr (oddCapMass_00 a)
  have h1 : ∀ a < 39, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h0 fun a ↦ Or.inr (oddCapMass_01 a)
  have h2 : ∀ a < 58, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h1 fun a ↦ Or.inr (oddCapMass_02 a)
  have h3 : ∀ a < 77, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h2 fun a ↦ Or.inr (oddCapMass_03 a)
  have h4 : ∀ a < 96, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h3 fun a ↦ Or.inr (oddCapMass_04 a)
  have h5 : ∀ a < 115, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h4 fun a ↦ Or.inr (oddCapMass_05 a)
  have h6 : ∀ a < 134, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h5 fun a ↦ Or.inr (oddCapMass_06 a)
  have h7 : ∀ a < 153, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h6 fun a ↦ Or.inr (oddCapMass_07 a)
  have h8 : ∀ a < 172, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h7 fun a ↦ Or.inr (oddCapMass_08 a)
  have h9 : ∀ a < 191, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h8 fun a ↦ Or.inr (oddCapMass_09 a)
  have h10 : ∀ a < 210, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h9 fun a ↦ Or.inr (oddCapMass_10 a)
  have h11 : ∀ a < 229, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h10 fun a ↦ Or.inr (oddCapMass_11 a)
  have h12 : ∀ a < 248, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h11 fun a ↦ Or.inr (oddCapMass_12 a)
  have h13 : ∀ a < 267, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h12 fun a ↦ Or.inr (oddCapMass_13 a)
  have h14 : ∀ a < 286, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h13 fun a ↦ Or.inr (oddCapMass_14 a)
  have h15 : ∀ a < 305, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h14 fun a ↦ Or.inr (oddCapMass_15 a)
  have h16 : ∀ a < 324, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h15 fun a ↦ Or.inr (oddCapMass_16 a)
  have h17 : ∀ a < 343, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h16 fun a ↦ Or.inr (oddCapMass_17 a)
  have h18 : ∀ a < 362, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h17 fun a ↦ Or.inr (oddCapMass_18 a)
  have h19 : ∀ a < 381, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h18 fun a ↦ Or.inr (oddCapMass_19 a)
  have h20 : ∀ a < 400, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h19 fun a ↦ Or.inr (oddCapMass_20 a)
  have h21 : ∀ a < 419, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h20 fun a ↦ Or.inr (oddCapMass_21 a)
  have h22 : ∀ a < 438, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h21 fun a ↦ Or.inr (oddCapMass_22 a)
  have h23 : ∀ a < 457, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h22 fun a ↦ Or.inr (oddCapMass_23 a)
  have h24 : ∀ a < 476, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h23 fun a ↦ Or.inr (oddCapMass_24 a)
  have h25 : ∀ a < 495, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h24 fun a ↦ Or.inr (oddCapMass_25 a)
  have h26 : ∀ a < 514, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h25 fun a ↦ Or.inr (oddCapMass_26 a)
  have h27 : ∀ a < 533, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h26 fun a ↦ Or.inr (oddCapMass_27 a)
  have h28 : ∀ a < 552, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h27 fun a ↦ Or.inr (oddCapMass_28 a)
  have h29 : ∀ a < 571, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h28 fun a ↦ Or.inr (oddCapMass_29 a)
  have h30 : ∀ a < 590, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h29 fun a ↦ Or.inr (oddCapMass_30 a)
  have h31 : ∀ a < 609, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h30 fun a ↦ Or.inr (oddCapMass_31 a)
  have h32 : ∀ a < 628, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h31 fun a ↦ Or.inr (oddCapMass_32 a)
  have h33 : ∀ a < 647, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h32 fun a ↦ Or.inr (oddCapMass_33 a)
  have h34 : ∀ a < 696, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h33 fun a ↦ Or.inr (oddCapMass_34 a)
  have h35 : ∀ a < 745, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h34 fun a ↦ Or.inr (oddCapMass_35 a)
  have h36 : ∀ a < 794, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h35 fun a ↦ Or.inr (oddCapMass_36 a)
  have h37 : ∀ a < 843, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h36 fun a ↦ Or.inr (oddCapMass_37 a)
  have h38 : ∀ a < 892, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h37 fun a ↦ Or.inr (oddCapMass_38 a)
  have h39 : ∀ a < 941, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h38 fun a ↦ Or.inr (oddCapMass_39 a)
  have h40 : ∀ a < 990, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h39 fun a ↦ Or.inr (oddCapMass_40 a)
  have h41 : ∀ a < 1039, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h40 fun a ↦ Or.inr (oddCapMass_41 a)
  have h42 : ∀ a < 1088, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h41 fun a ↦ Or.inr (oddCapMass_42 a)
  have h43 : ∀ a < 1137, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h42 fun a ↦ Or.inr (oddCapMass_43 a)
  have h44 : ∀ a < 1186, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h43 fun a ↦ Or.inr (oddCapMass_44 a)
  have h45 : ∀ a < 1235, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h44 fun a ↦ Or.inr (oddCapMass_45 a)
  have h46 : ∀ a < 1260, a = 0 ∨ oddCapMassOk a = true :=
    forall_lt_add_of_forall_fin h45 fun a ↦ Or.inr (oddCapMass_46 a)
  exact h46

end NavierStokes.Nonuniqueness.Ball
