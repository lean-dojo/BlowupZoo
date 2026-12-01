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
# The even residual pairings at the nodes 225 to 249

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

/-- The packed values at the node `225`. -/
def evNode225 : ℕ := precomputed% 2280 0x36644d2f67251172
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 225)
    (fun v ↦ evenKernel.profStage1 v 225) 225)

/-- At `β = 225π/3612`, the stored values `evNode225` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode225_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 225)
      (fun v ↦ evenKernel.profStage1 v 225) 225 evNode225 = true := by
  decide +kernel

/-- The packed values at the node `226`. -/
def evNode226 : ℕ := precomputed% 2280 0x00d2f873ef5a93c9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 226)
    (fun v ↦ evenKernel.profStage1 v 226) 226)

/-- At `β = 226π/3612`, the stored values `evNode226` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode226_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 226)
      (fun v ↦ evenKernel.profStage1 v 226) 226 evNode226 = true := by
  decide +kernel

/-- The packed values at the node `227`. -/
def evNode227 : ℕ := precomputed% 2280 0x4808640fda793dc0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 227)
    (fun v ↦ evenKernel.profStage1 v 227) 227)

/-- At `β = 227π/3612`, the stored values `evNode227` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode227_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 227)
      (fun v ↦ evenKernel.profStage1 v 227) 227 evNode227 = true := by
  decide +kernel

/-- The packed values at the node `228`. -/
def evNode228 : ℕ := precomputed% 2280 0x2913c187d0951c32
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 228)
    (fun v ↦ evenKernel.profStage1 v 228) 228)

/-- At `β = 228π/3612`, the stored values `evNode228` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode228_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 228)
      (fun v ↦ evenKernel.profStage1 v 228) 228 evNode228 = true := by
  decide +kernel

/-- The packed values at the node `229`. -/
def evNode229 : ℕ := precomputed% 2280 0xba52102f230150d0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 229)
    (fun v ↦ evenKernel.profStage1 v 229) 229)

/-- At `β = 229π/3612`, the stored values `evNode229` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode229_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 229)
      (fun v ↦ evenKernel.profStage1 v 229) 229 evNode229 = true := by
  decide +kernel

/-- The packed values at the node `230`. -/
def evNode230 : ℕ := precomputed% 2280 0xd5797f8d65701ef1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 230)
    (fun v ↦ evenKernel.profStage1 v 230) 230)

/-- At `β = 230π/3612`, the stored values `evNode230` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode230_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 230)
      (fun v ↦ evenKernel.profStage1 v 230) 230 evNode230 = true := by
  decide +kernel

/-- The packed values at the node `231`. -/
def evNode231 : ℕ := precomputed% 2280 0x6ef7034505ab0c66
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 231)
    (fun v ↦ evenKernel.profStage1 v 231) 231)

/-- At `β = 231π/3612`, the stored values `evNode231` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode231_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 231)
      (fun v ↦ evenKernel.profStage1 v 231) 231 evNode231 = true := by
  decide +kernel

/-- The packed values at the node `232`. -/
def evNode232 : ℕ := precomputed% 2280 0xaa4b6556e9e93cce
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 232)
    (fun v ↦ evenKernel.profStage1 v 232) 232)

/-- At `β = 232π/3612`, the stored values `evNode232` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode232_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 232)
      (fun v ↦ evenKernel.profStage1 v 232) 232 evNode232 = true := by
  decide +kernel

/-- The packed values at the node `233`. -/
def evNode233 : ℕ := precomputed% 2280 0x5abb220be3d7ed93
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 233)
    (fun v ↦ evenKernel.profStage1 v 233) 233)

/-- At `β = 233π/3612`, the stored values `evNode233` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode233_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 233)
      (fun v ↦ evenKernel.profStage1 v 233) 233 evNode233 = true := by
  decide +kernel

/-- The packed values at the node `234`. -/
def evNode234 : ℕ := precomputed% 2280 0x334c3813c3883202
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 234)
    (fun v ↦ evenKernel.profStage1 v 234) 234)

/-- At `β = 234π/3612`, the stored values `evNode234` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode234_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 234)
      (fun v ↦ evenKernel.profStage1 v 234) 234 evNode234 = true := by
  decide +kernel

/-- The packed values at the node `235`. -/
def evNode235 : ℕ := precomputed% 2280 0xa287ac8288f4f3e4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 235)
    (fun v ↦ evenKernel.profStage1 v 235) 235)

/-- At `β = 235π/3612`, the stored values `evNode235` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode235_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 235)
      (fun v ↦ evenKernel.profStage1 v 235) 235 evNode235 = true := by
  decide +kernel

/-- The packed values at the node `236`. -/
def evNode236 : ℕ := precomputed% 2280 0x408621a155b7fa39
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 236)
    (fun v ↦ evenKernel.profStage1 v 236) 236)

/-- At `β = 236π/3612`, the stored values `evNode236` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode236_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 236)
      (fun v ↦ evenKernel.profStage1 v 236) 236 evNode236 = true := by
  decide +kernel

/-- The packed values at the node `237`. -/
def evNode237 : ℕ := precomputed% 2280 0x6b7eab955e88706a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 237)
    (fun v ↦ evenKernel.profStage1 v 237) 237)

/-- At `β = 237π/3612`, the stored values `evNode237` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode237_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 237)
      (fun v ↦ evenKernel.profStage1 v 237) 237 evNode237 = true := by
  decide +kernel

/-- The packed values at the node `238`. -/
def evNode238 : ℕ := precomputed% 2280 0x21e61dd634acfccd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 238)
    (fun v ↦ evenKernel.profStage1 v 238) 238)

/-- At `β = 238π/3612`, the stored values `evNode238` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode238_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 238)
      (fun v ↦ evenKernel.profStage1 v 238) 238 evNode238 = true := by
  decide +kernel

/-- The packed values at the node `239`. -/
def evNode239 : ℕ := precomputed% 2280 0xb8d71ea771fb36fa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 239)
    (fun v ↦ evenKernel.profStage1 v 239) 239)

/-- At `β = 239π/3612`, the stored values `evNode239` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode239_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 239)
      (fun v ↦ evenKernel.profStage1 v 239) 239 evNode239 = true := by
  decide +kernel

/-- The packed values at the node `240`. -/
def evNode240 : ℕ := precomputed% 2280 0x77ae81036c511d2b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 240)
    (fun v ↦ evenKernel.profStage1 v 240) 240)

/-- At `β = 240π/3612`, the stored values `evNode240` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode240_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 240)
      (fun v ↦ evenKernel.profStage1 v 240) 240 evNode240 = true := by
  decide +kernel

/-- The packed values at the node `241`. -/
def evNode241 : ℕ := precomputed% 2280 0x05e3a72f4503d9e2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 241)
    (fun v ↦ evenKernel.profStage1 v 241) 241)

/-- At `β = 241π/3612`, the stored values `evNode241` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode241_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 241)
      (fun v ↦ evenKernel.profStage1 v 241) 241 evNode241 = true := by
  decide +kernel

/-- The packed values at the node `242`. -/
def evNode242 : ℕ := precomputed% 2280 0x9638624700b39398
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 242)
    (fun v ↦ evenKernel.profStage1 v 242) 242)

/-- At `β = 242π/3612`, the stored values `evNode242` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode242_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 242)
      (fun v ↦ evenKernel.profStage1 v 242) 242 evNode242 = true := by
  decide +kernel

/-- The packed values at the node `243`. -/
def evNode243 : ℕ := precomputed% 2280 0x7a98204a4e6b0cb6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 243)
    (fun v ↦ evenKernel.profStage1 v 243) 243)

/-- At `β = 243π/3612`, the stored values `evNode243` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode243_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 243)
      (fun v ↦ evenKernel.profStage1 v 243) 243 evNode243 = true := by
  decide +kernel

/-- The packed values at the node `244`. -/
def evNode244 : ℕ := precomputed% 2280 0x8987639f644529b9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 244)
    (fun v ↦ evenKernel.profStage1 v 244) 244)

/-- At `β = 244π/3612`, the stored values `evNode244` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode244_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 244)
      (fun v ↦ evenKernel.profStage1 v 244) 244 evNode244 = true := by
  decide +kernel

/-- The packed values at the node `245`. -/
def evNode245 : ℕ := precomputed% 2280 0x3366686f452dd197
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 245)
    (fun v ↦ evenKernel.profStage1 v 245) 245)

/-- At `β = 245π/3612`, the stored values `evNode245` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode245_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 245)
      (fun v ↦ evenKernel.profStage1 v 245) 245 evNode245 = true := by
  decide +kernel

/-- The packed values at the node `246`. -/
def evNode246 : ℕ := precomputed% 2280 0xf69cf8c1c8899f37
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 246)
    (fun v ↦ evenKernel.profStage1 v 246) 246)

/-- At `β = 246π/3612`, the stored values `evNode246` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode246_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 246)
      (fun v ↦ evenKernel.profStage1 v 246) 246 evNode246 = true := by
  decide +kernel

/-- The packed values at the node `247`. -/
def evNode247 : ℕ := precomputed% 2280 0x275d8c6f91fd4703
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 247)
    (fun v ↦ evenKernel.profStage1 v 247) 247)

/-- At `β = 247π/3612`, the stored values `evNode247` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode247_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 247)
      (fun v ↦ evenKernel.profStage1 v 247) 247 evNode247 = true := by
  decide +kernel

/-- The packed values at the node `248`. -/
def evNode248 : ℕ := precomputed% 2280 0x581790932f0ae4e2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 248)
    (fun v ↦ evenKernel.profStage1 v 248) 248)

/-- At `β = 248π/3612`, the stored values `evNode248` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode248_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 248)
      (fun v ↦ evenKernel.profStage1 v 248) 248 evNode248 = true := by
  decide +kernel

/-- The packed values at the node `249`. -/
def evNode249 : ℕ := precomputed% 2280 0x328a5557cdc38fb3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 249)
    (fun v ↦ evenKernel.profStage1 v 249) 249)

/-- At `β = 249π/3612`, the stored values `evNode249` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode249_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 249)
      (fun v ↦ evenKernel.profStage1 v 249) 249 evNode249 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
