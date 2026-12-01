/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass00
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass01
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass02
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass03
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass04
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass05
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass06
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass07
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass08
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass09
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass10
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass11
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass12
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass13
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass14
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass15
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass16
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass17
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass18
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass19
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass20
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass21
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass22
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass23
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass24
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass25
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass26
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass27
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass28
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass29
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass30
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass31
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass32
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass33
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass34
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass35
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass36
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass37
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass38
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass39
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass40
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass41
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass42
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass43
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass44
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Mass45
public import CAS.Numerics.PackedLDL

/-!
# Squared norms of all even modes

The mass checks of the shards `Mass*`, joined.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The mass checks of all modes. -/
theorem evenCapMass_all : ∀ a < 1257, evenCapMassOk a = true := by
  have h0 : ∀ a < 19, evenCapMassOk a = true := forall_lt_of_forall_fin fun a ↦ by
    simpa using evenCapMass_00 a
  have h1 : ∀ a < 38, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h0 evenCapMass_01
  have h2 : ∀ a < 57, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h1 evenCapMass_02
  have h3 : ∀ a < 76, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h2 evenCapMass_03
  have h4 : ∀ a < 95, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h3 evenCapMass_04
  have h5 : ∀ a < 114, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h4 evenCapMass_05
  have h6 : ∀ a < 133, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h5 evenCapMass_06
  have h7 : ∀ a < 152, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h6 evenCapMass_07
  have h8 : ∀ a < 171, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h7 evenCapMass_08
  have h9 : ∀ a < 190, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h8 evenCapMass_09
  have h10 : ∀ a < 209, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h9 evenCapMass_10
  have h11 : ∀ a < 228, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h10 evenCapMass_11
  have h12 : ∀ a < 247, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h11 evenCapMass_12
  have h13 : ∀ a < 266, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h12 evenCapMass_13
  have h14 : ∀ a < 285, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h13 evenCapMass_14
  have h15 : ∀ a < 304, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h14 evenCapMass_15
  have h16 : ∀ a < 323, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h15 evenCapMass_16
  have h17 : ∀ a < 342, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h16 evenCapMass_17
  have h18 : ∀ a < 361, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h17 evenCapMass_18
  have h19 : ∀ a < 380, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h18 evenCapMass_19
  have h20 : ∀ a < 399, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h19 evenCapMass_20
  have h21 : ∀ a < 418, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h20 evenCapMass_21
  have h22 : ∀ a < 437, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h21 evenCapMass_22
  have h23 : ∀ a < 456, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h22 evenCapMass_23
  have h24 : ∀ a < 475, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h23 evenCapMass_24
  have h25 : ∀ a < 494, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h24 evenCapMass_25
  have h26 : ∀ a < 513, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h25 evenCapMass_26
  have h27 : ∀ a < 532, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h26 evenCapMass_27
  have h28 : ∀ a < 551, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h27 evenCapMass_28
  have h29 : ∀ a < 570, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h28 evenCapMass_29
  have h30 : ∀ a < 589, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h29 evenCapMass_30
  have h31 : ∀ a < 608, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h30 evenCapMass_31
  have h32 : ∀ a < 627, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h31 evenCapMass_32
  have h33 : ∀ a < 673, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h32 evenCapMass_33
  have h34 : ∀ a < 722, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h33 evenCapMass_34
  have h35 : ∀ a < 771, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h34 evenCapMass_35
  have h36 : ∀ a < 820, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h35 evenCapMass_36
  have h37 : ∀ a < 869, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h36 evenCapMass_37
  have h38 : ∀ a < 918, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h37 evenCapMass_38
  have h39 : ∀ a < 967, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h38 evenCapMass_39
  have h40 : ∀ a < 1016, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h39 evenCapMass_40
  have h41 : ∀ a < 1065, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h40 evenCapMass_41
  have h42 : ∀ a < 1114, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h41 evenCapMass_42
  have h43 : ∀ a < 1163, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h42 evenCapMass_43
  have h44 : ∀ a < 1212, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h43 evenCapMass_44
  have h45 : ∀ a < 1257, evenCapMassOk a = true :=
    forall_lt_add_of_forall_fin h44 evenCapMass_45
  exact h45

end NavierStokes.Nonuniqueness.Ball
