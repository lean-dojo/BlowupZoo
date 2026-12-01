/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.FlatStepTableData
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.PreParams

/-!
# Sub-box SB0, pre-crossing phase B, part 7

Piece certificates for the undressed pre-crossing run of sub-box SB0, `ψ₀ c₀ ∈ [0, 1/800]`, phase B,
which follows `C`, `Φ` and `r = V / Θ` under `preFieldB` with parameter `e = ψ₀² ∈ [0, 1/10000]`.
`preB_p7` holds 1 piece on about `u ∈ [1.870192, 1.92]`, and `preB_p7_ok` has the kernel check it
with `checkPiece`. `Pre.lean` chains the parts.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- SB0 phase B pieces for `(C, Φ, r)`, part 7: 1 piece on about `u ∈ [1.870192, 1.92]`. -/
@[expose] def preB_p7 : List PieceCert := [
  { u0 := 2156184929288766720, len := 57424359556379648,
    lo := #[[1093253403138864000, 1579685235133777152, 576448550658805376, (-9690555493), 391543537801, (-7215076104390), 49499383361544],
           [1579690423196167424, 1152897101100847616, 143972001, (-11919787749), 461297833231, (-8298036378648), 56055365056689],
           [340845888187376448, (-54122973855741968), (-610143949651954432), (-288229270910409056), (-4363900610112), (-810077987964), 15898488994645]],
    hi := #[[1094747254001964032, 1579739068121667072, 576463346603553536, (-16720998234), 601115212039, (-10288533136279), 67128467442997],
           [1579733880008988416, 1152926692752081664, 244595723, (-19356121134), 723554693434, (-12655104493116), 83564655947272],
           [342683421476876416, (-53096313863400488), (-609350016677318784), (-288311358380419008), 84444638006430, (-71627592252375), 64616342754142]],
    cuts := [0, 7178044944547456, 14356089889094912, 21534134833642368, 28712179778189824, 35890224722737280, 43068269667284736,
      50246314611832192, 57424359556379648] }]

/-- The kernel checks this piece with `checkPiece` against `preFieldB`, `e ∈ [0, 1/10000]`. -/
theorem preB_p7_ok : preB_p7.all (checkPiece (preFieldB hTab) preP) = true := by
  decide +kernel

end BoussinesqBlowup.Num.Cert.SubBox0
