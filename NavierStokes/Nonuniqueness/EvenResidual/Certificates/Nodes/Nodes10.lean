/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Instance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Instance -- shake: keep

/-!
# The even residual pairings at the nodes 250 to 274

For every node `j` of this range, `evNode j` stores the packed pairings of the 19 stored even
fields, each with itself, and the squared norms of their rounded rows at `β = jπ/3612` (computed
beforehand by the compiled code of `evNodePack` and read from its data file by `precomputed%`), and
the kernel checks `evNodeCheck` with it: the bounds of the node constants, the guards of the
scalars, of the series and of the rounded residual rows, and the packed values equal to the stored
value. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The packed values at the node `250`. -/
def evNode250 : ℕ := precomputed% 2280 0x4d4c6d7c0cd2c2cd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 250)
    (fun v ↦ evenKernel.profStage1 v 250) 250)

/-- At `β = 250π/3612`, the stored values `evNode250` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode250_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 250)
      (fun v ↦ evenKernel.profStage1 v 250) 250 evNode250 = true := by
  decide +kernel

/-- The packed values at the node `251`. -/
def evNode251 : ℕ := precomputed% 2280 0x1d74176d7d190baa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 251)
    (fun v ↦ evenKernel.profStage1 v 251) 251)

/-- At `β = 251π/3612`, the stored values `evNode251` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode251_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 251)
      (fun v ↦ evenKernel.profStage1 v 251) 251 evNode251 = true := by
  decide +kernel

/-- The packed values at the node `252`. -/
def evNode252 : ℕ := precomputed% 2280 0x3bc6da3ed25e4ca3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 252)
    (fun v ↦ evenKernel.profStage1 v 252) 252)

/-- At `β = 252π/3612`, the stored values `evNode252` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode252_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 252)
      (fun v ↦ evenKernel.profStage1 v 252) 252 evNode252 = true := by
  decide +kernel

/-- The packed values at the node `253`. -/
def evNode253 : ℕ := precomputed% 2280 0x686468f22e4b1cac
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 253)
    (fun v ↦ evenKernel.profStage1 v 253) 253)

/-- At `β = 253π/3612`, the stored values `evNode253` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode253_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 253)
      (fun v ↦ evenKernel.profStage1 v 253) 253 evNode253 = true := by
  decide +kernel

/-- The packed values at the node `254`. -/
def evNode254 : ℕ := precomputed% 2280 0x5066ad8e5b15f8c5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 254)
    (fun v ↦ evenKernel.profStage1 v 254) 254)

/-- At `β = 254π/3612`, the stored values `evNode254` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode254_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 254)
      (fun v ↦ evenKernel.profStage1 v 254) 254 evNode254 = true := by
  decide +kernel

/-- The packed values at the node `255`. -/
def evNode255 : ℕ := precomputed% 2280 0x10a5a0caf2a6d290
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 255)
    (fun v ↦ evenKernel.profStage1 v 255) 255)

/-- At `β = 255π/3612`, the stored values `evNode255` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode255_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 255)
      (fun v ↦ evenKernel.profStage1 v 255) 255 evNode255 = true := by
  decide +kernel

/-- The packed values at the node `256`. -/
def evNode256 : ℕ := precomputed% 2280 0x1a88688ccf7fa895
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 256)
    (fun v ↦ evenKernel.profStage1 v 256) 256)

/-- At `β = 256π/3612`, the stored values `evNode256` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode256_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 256)
      (fun v ↦ evenKernel.profStage1 v 256) 256 evNode256 = true := by
  decide +kernel

/-- The packed values at the node `257`. -/
def evNode257 : ℕ := precomputed% 2280 0xda120345196d36f9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 257)
    (fun v ↦ evenKernel.profStage1 v 257) 257)

/-- At `β = 257π/3612`, the stored values `evNode257` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode257_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 257)
      (fun v ↦ evenKernel.profStage1 v 257) 257 evNode257 = true := by
  decide +kernel

/-- The packed values at the node `258`. -/
def evNode258 : ℕ := precomputed% 2280 0x09fc11a011872d11
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 258)
    (fun v ↦ evenKernel.profStage1 v 258) 258)

/-- At `β = 258π/3612`, the stored values `evNode258` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode258_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 258)
      (fun v ↦ evenKernel.profStage1 v 258) 258 evNode258 = true := by
  decide +kernel

/-- The packed values at the node `259`. -/
def evNode259 : ℕ := precomputed% 2280 0x7b8e282615596f0e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 259)
    (fun v ↦ evenKernel.profStage1 v 259) 259)

/-- At `β = 259π/3612`, the stored values `evNode259` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode259_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 259)
      (fun v ↦ evenKernel.profStage1 v 259) 259 evNode259 = true := by
  decide +kernel

/-- The packed values at the node `260`. -/
def evNode260 : ℕ := precomputed% 2280 0x8f0a0a745fe6b50b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 260)
    (fun v ↦ evenKernel.profStage1 v 260) 260)

/-- At `β = 260π/3612`, the stored values `evNode260` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode260_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 260)
      (fun v ↦ evenKernel.profStage1 v 260) 260 evNode260 = true := by
  decide +kernel

/-- The packed values at the node `261`. -/
def evNode261 : ℕ := precomputed% 2280 0x0106bf5b108b0e6b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 261)
    (fun v ↦ evenKernel.profStage1 v 261) 261)

/-- At `β = 261π/3612`, the stored values `evNode261` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode261_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 261)
      (fun v ↦ evenKernel.profStage1 v 261) 261 evNode261 = true := by
  decide +kernel

/-- The packed values at the node `262`. -/
def evNode262 : ℕ := precomputed% 2280 0x3aa10e9c47ff1a8a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 262)
    (fun v ↦ evenKernel.profStage1 v 262) 262)

/-- At `β = 262π/3612`, the stored values `evNode262` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode262_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 262)
      (fun v ↦ evenKernel.profStage1 v 262) 262 evNode262 = true := by
  decide +kernel

/-- The packed values at the node `263`. -/
def evNode263 : ℕ := precomputed% 2280 0x28c869baf97afd14
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 263)
    (fun v ↦ evenKernel.profStage1 v 263) 263)

/-- At `β = 263π/3612`, the stored values `evNode263` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode263_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 263)
      (fun v ↦ evenKernel.profStage1 v 263) 263 evNode263 = true := by
  decide +kernel

/-- The packed values at the node `264`. -/
def evNode264 : ℕ := precomputed% 2280 0xc321eb7270a869bb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 264)
    (fun v ↦ evenKernel.profStage1 v 264) 264)

/-- At `β = 264π/3612`, the stored values `evNode264` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode264_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 264)
      (fun v ↦ evenKernel.profStage1 v 264) 264 evNode264 = true := by
  decide +kernel

/-- The packed values at the node `265`. -/
def evNode265 : ℕ := precomputed% 2280 0x44b8d7f49eb4a6f5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 265)
    (fun v ↦ evenKernel.profStage1 v 265) 265)

/-- At `β = 265π/3612`, the stored values `evNode265` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode265_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 265)
      (fun v ↦ evenKernel.profStage1 v 265) 265 evNode265 = true := by
  decide +kernel

/-- The packed values at the node `266`. -/
def evNode266 : ℕ := precomputed% 2280 0x26d1f076dd8083d9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 266)
    (fun v ↦ evenKernel.profStage1 v 266) 266)

/-- At `β = 266π/3612`, the stored values `evNode266` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode266_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 266)
      (fun v ↦ evenKernel.profStage1 v 266) 266 evNode266 = true := by
  decide +kernel

/-- The packed values at the node `267`. -/
def evNode267 : ℕ := precomputed% 2280 0x44ff5b180aa68604
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 267)
    (fun v ↦ evenKernel.profStage1 v 267) 267)

/-- At `β = 267π/3612`, the stored values `evNode267` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode267_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 267)
      (fun v ↦ evenKernel.profStage1 v 267) 267 evNode267 = true := by
  decide +kernel

/-- The packed values at the node `268`. -/
def evNode268 : ℕ := precomputed% 2280 0x200fe1a6b0e49597
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 268)
    (fun v ↦ evenKernel.profStage1 v 268) 268)

/-- At `β = 268π/3612`, the stored values `evNode268` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode268_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 268)
      (fun v ↦ evenKernel.profStage1 v 268) 268 evNode268 = true := by
  decide +kernel

/-- The packed values at the node `269`. -/
def evNode269 : ℕ := precomputed% 2280 0xcfe15d8c3b3ab64b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 269)
    (fun v ↦ evenKernel.profStage1 v 269) 269)

/-- At `β = 269π/3612`, the stored values `evNode269` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode269_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 269)
      (fun v ↦ evenKernel.profStage1 v 269) 269 evNode269 = true := by
  decide +kernel

/-- The packed values at the node `270`. -/
def evNode270 : ℕ := precomputed% 2280 0x425e36003644395c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 270)
    (fun v ↦ evenKernel.profStage1 v 270) 270)

/-- At `β = 270π/3612`, the stored values `evNode270` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode270_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 270)
      (fun v ↦ evenKernel.profStage1 v 270) 270 evNode270 = true := by
  decide +kernel

/-- The packed values at the node `271`. -/
def evNode271 : ℕ := precomputed% 2280 0xd9958501f9254678
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 271)
    (fun v ↦ evenKernel.profStage1 v 271) 271)

/-- At `β = 271π/3612`, the stored values `evNode271` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode271_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 271)
      (fun v ↦ evenKernel.profStage1 v 271) 271 evNode271 = true := by
  decide +kernel

/-- The packed values at the node `272`. -/
def evNode272 : ℕ := precomputed% 2280 0xf40563352742fa84
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 272)
    (fun v ↦ evenKernel.profStage1 v 272) 272)

/-- At `β = 272π/3612`, the stored values `evNode272` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode272_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 272)
      (fun v ↦ evenKernel.profStage1 v 272) 272 evNode272 = true := by
  decide +kernel

/-- The packed values at the node `273`. -/
def evNode273 : ℕ := precomputed% 2280 0xc62e4049f2151f8a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 273)
    (fun v ↦ evenKernel.profStage1 v 273) 273)

/-- At `β = 273π/3612`, the stored values `evNode273` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode273_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 273)
      (fun v ↦ evenKernel.profStage1 v 273) 273 evNode273 = true := by
  decide +kernel

/-- The packed values at the node `274`. -/
def evNode274 : ℕ := precomputed% 2280 0xa45c2d40307640f4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 274)
    (fun v ↦ evenKernel.profStage1 v 274) 274)

/-- At `β = 274π/3612`, the stored values `evNode274` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode274_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 274)
      (fun v ↦ evenKernel.profStage1 v 274) 274 evNode274 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
