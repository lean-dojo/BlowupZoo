/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.OverTiltRows
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.PreA_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.PreA_p1
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.PreA_p2
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.PreB_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.PreB_p1
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.PreB_p2
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.PreB_p3
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.PreB_p4
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.PreB_p5
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.PreB_p6
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.PreB_p7

/-!
# Sub-box SB0, pre-crossing certificate

Assembles the undressed pre-crossing certificate `pre` of sub-box SB0, `ψ₀ c₀ ∈ [0, 1/800]`. The
kernel checks that phases A and B chain (`chainOK`), that phase B starts in a box containing phase
A's end (`initBOK`), and reads the crossing clause and W6 off phase B (`preRowsOK`). `pre_ok`
collects these with the per-file piece checks into `PreCert.Valid`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- The phase A chain of SB0: 8 pieces on `u ∈ [0, 0.5]`. -/
def preA : List PieceCert := preA_p0 ++ preA_p1 ++ preA_p2
/-- The phase B chain of SB0: 19 pieces on `u ∈ [0.5, 1.92]`. -/
@[expose]
def preB : List PieceCert := preB_p0 ++ preB_p1 ++ preB_p2 ++ preB_p3 ++ preB_p4 ++ preB_p5 ++
    preB_p6 ++ preB_p7

/-- The kernel checks with `chainOK` that the phase A pieces of SB0 chain from `preInitA`. -/
theorem preA_chain : chainOK (preFieldA hTab) preInitA preA = true := by
  decide +kernel

/-- The kernel checks with `chainOK` that the phase B pieces of SB0 chain from `preInitB`. -/
theorem preB_chain : chainOK (preFieldB hTab) preInitB preB = true := by
  decide +kernel

/-- `initBOK`: phase B of SB0 starts in a box with phase A's walls at `1/2` and `r ≤ 0.0732`. -/
theorem preInitB_ok : initBOK preA preInitB = true := by
  decide +kernel

set_option maxRecDepth 1024 in
/-- `preRowsOK`: the crossing clause and W6 read off phase B of SB0. -/
theorem preRows : preRowsOK preA preB preSLo preSHi ThiM = true := by
  decide +kernel

/-- Every phase A piece of SB0 passes `checkPiece`, from the per-file kernel checks. -/
theorem preA_all : ∀ pc ∈ preA, checkPiece (preFieldA hTab) preP pc = true :=
  List.all_eq_true.1
    (by simp only [preA, List.all_append, preA_p0_ok, preA_p1_ok, preA_p2_ok, Bool.and_self])

/-- Every phase B piece of SB0 passes `checkPiece`, from the per-file kernel checks. -/
theorem preB_all : ∀ pc ∈ preB, checkPiece (preFieldB hTab) preP pc = true :=
  List.all_eq_true.1
    (by simp only [preB, List.all_append, preB_p0_ok, preB_p1_ok, preB_p2_ok, preB_p3_ok,
         preB_p4_ok, preB_p5_ok, preB_p6_ok, preB_p7_ok, Bool.and_self])

/-- The undressed pre-crossing certificate of SB0, `ψ₀ c₀ ∈ [0, 1/800]`. -/
@[expose] def pre : PreCert := ⟨preA, preB, preInitB, preClo, preChi0, preSLo, preSHi⟩

/-- The pre-crossing certificate of SB0 passes every check of `PreCert.Valid`. -/
theorem pre_ok : pre.Valid hTab where
  chainA := by
    change chainOK (preFieldA hTab) #[⟨preClo, preChi0⟩, ⟨0, 0⟩] preA = true
    rw [← preInitA_eq₂]; exact preA_chain
  piecesA := by
    change ∀ pc ∈ preA, checkPiece (preFieldA hTab) BoussinesqBlowup.Num.preP pc = true
    rw [show BoussinesqBlowup.Num.preP = preP from preP_eq.symm]; exact preA_all
  chainB := preB_chain
  piecesB := by
    change ∀ pc ∈ preB, checkPiece (preFieldB hTab) BoussinesqBlowup.Num.preP pc = true
    rw [show BoussinesqBlowup.Num.preP = preP from preP_eq.symm]; exact preB_all
  initB := preInitB_ok
  rows := preRows

end BoussinesqBlowup.Num.Cert.SubBox0
