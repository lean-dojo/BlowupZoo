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
# The even residual pairings at the nodes 1225 to 1249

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

/-- The packed values at the node `1225`. -/
def evNode1225 : ℕ := precomputed% 2280 0xf564c49ca7840b5a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1225)
    (fun v ↦ evenKernel.profStage1 v 1225) 1225)

/-- At `β = 1225π/3612`, the stored values `evNode1225` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1225_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1225)
      (fun v ↦ evenKernel.profStage1 v 1225) 1225 evNode1225 = true := by
  decide +kernel

/-- The packed values at the node `1226`. -/
def evNode1226 : ℕ := precomputed% 2280 0x58a41a1bee33dff9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1226)
    (fun v ↦ evenKernel.profStage1 v 1226) 1226)

/-- At `β = 1226π/3612`, the stored values `evNode1226` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1226_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1226)
      (fun v ↦ evenKernel.profStage1 v 1226) 1226 evNode1226 = true := by
  decide +kernel

/-- The packed values at the node `1227`. -/
def evNode1227 : ℕ := precomputed% 2280 0x8de6459cc73e75b5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1227)
    (fun v ↦ evenKernel.profStage1 v 1227) 1227)

/-- At `β = 1227π/3612`, the stored values `evNode1227` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1227_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1227)
      (fun v ↦ evenKernel.profStage1 v 1227) 1227 evNode1227 = true := by
  decide +kernel

/-- The packed values at the node `1228`. -/
def evNode1228 : ℕ := precomputed% 2280 0xa8d0192c296e9254
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1228)
    (fun v ↦ evenKernel.profStage1 v 1228) 1228)

/-- At `β = 1228π/3612`, the stored values `evNode1228` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1228_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1228)
      (fun v ↦ evenKernel.profStage1 v 1228) 1228 evNode1228 = true := by
  decide +kernel

/-- The packed values at the node `1229`. -/
def evNode1229 : ℕ := precomputed% 2280 0x5abd3d7baf215dab
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1229)
    (fun v ↦ evenKernel.profStage1 v 1229) 1229)

/-- At `β = 1229π/3612`, the stored values `evNode1229` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1229_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1229)
      (fun v ↦ evenKernel.profStage1 v 1229) 1229 evNode1229 = true := by
  decide +kernel

/-- The packed values at the node `1230`. -/
def evNode1230 : ℕ := precomputed% 2280 0xbd4b702b2200ee12
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1230)
    (fun v ↦ evenKernel.profStage1 v 1230) 1230)

/-- At `β = 1230π/3612`, the stored values `evNode1230` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1230_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1230)
      (fun v ↦ evenKernel.profStage1 v 1230) 1230 evNode1230 = true := by
  decide +kernel

/-- The packed values at the node `1231`. -/
def evNode1231 : ℕ := precomputed% 2280 0xbe267f1e792631e5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1231)
    (fun v ↦ evenKernel.profStage1 v 1231) 1231)

/-- At `β = 1231π/3612`, the stored values `evNode1231` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1231_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1231)
      (fun v ↦ evenKernel.profStage1 v 1231) 1231 evNode1231 = true := by
  decide +kernel

/-- The packed values at the node `1232`. -/
def evNode1232 : ℕ := precomputed% 2280 0x50105c05f303a8ba
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1232)
    (fun v ↦ evenKernel.profStage1 v 1232) 1232)

/-- At `β = 1232π/3612`, the stored values `evNode1232` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1232_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1232)
      (fun v ↦ evenKernel.profStage1 v 1232) 1232 evNode1232 = true := by
  decide +kernel

/-- The packed values at the node `1233`. -/
def evNode1233 : ℕ := precomputed% 2280 0xe0c6cc45742eec89
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1233)
    (fun v ↦ evenKernel.profStage1 v 1233) 1233)

/-- At `β = 1233π/3612`, the stored values `evNode1233` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1233_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1233)
      (fun v ↦ evenKernel.profStage1 v 1233) 1233 evNode1233 = true := by
  decide +kernel

/-- The packed values at the node `1234`. -/
def evNode1234 : ℕ := precomputed% 2280 0x867f4746c21f3137
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1234)
    (fun v ↦ evenKernel.profStage1 v 1234) 1234)

/-- At `β = 1234π/3612`, the stored values `evNode1234` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1234_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1234)
      (fun v ↦ evenKernel.profStage1 v 1234) 1234 evNode1234 = true := by
  decide +kernel

/-- The packed values at the node `1235`. -/
def evNode1235 : ℕ := precomputed% 2280 0x8905f7ee590d344b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1235)
    (fun v ↦ evenKernel.profStage1 v 1235) 1235)

/-- At `β = 1235π/3612`, the stored values `evNode1235` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1235_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1235)
      (fun v ↦ evenKernel.profStage1 v 1235) 1235 evNode1235 = true := by
  decide +kernel

/-- The packed values at the node `1236`. -/
def evNode1236 : ℕ := precomputed% 2280 0xdc40081c070f0761
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1236)
    (fun v ↦ evenKernel.profStage1 v 1236) 1236)

/-- At `β = 1236π/3612`, the stored values `evNode1236` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1236_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1236)
      (fun v ↦ evenKernel.profStage1 v 1236) 1236 evNode1236 = true := by
  decide +kernel

/-- The packed values at the node `1237`. -/
def evNode1237 : ℕ := precomputed% 2280 0x2a112ef0c038484c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1237)
    (fun v ↦ evenKernel.profStage1 v 1237) 1237)

/-- At `β = 1237π/3612`, the stored values `evNode1237` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1237_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1237)
      (fun v ↦ evenKernel.profStage1 v 1237) 1237 evNode1237 = true := by
  decide +kernel

/-- The packed values at the node `1238`. -/
def evNode1238 : ℕ := precomputed% 2280 0x6fe652954c89e146
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1238)
    (fun v ↦ evenKernel.profStage1 v 1238) 1238)

/-- At `β = 1238π/3612`, the stored values `evNode1238` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1238_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1238)
      (fun v ↦ evenKernel.profStage1 v 1238) 1238 evNode1238 = true := by
  decide +kernel

/-- The packed values at the node `1239`. -/
def evNode1239 : ℕ := precomputed% 2280 0xc05dad3487cb8f69
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1239)
    (fun v ↦ evenKernel.profStage1 v 1239) 1239)

/-- At `β = 1239π/3612`, the stored values `evNode1239` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1239_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1239)
      (fun v ↦ evenKernel.profStage1 v 1239) 1239 evNode1239 = true := by
  decide +kernel

/-- The packed values at the node `1240`. -/
def evNode1240 : ℕ := precomputed% 2280 0x8fa9b3e1c63cd9b4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1240)
    (fun v ↦ evenKernel.profStage1 v 1240) 1240)

/-- At `β = 1240π/3612`, the stored values `evNode1240` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1240_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1240)
      (fun v ↦ evenKernel.profStage1 v 1240) 1240 evNode1240 = true := by
  decide +kernel

/-- The packed values at the node `1241`. -/
def evNode1241 : ℕ := precomputed% 2280 0x20ab4d5a62d7d3a8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1241)
    (fun v ↦ evenKernel.profStage1 v 1241) 1241)

/-- At `β = 1241π/3612`, the stored values `evNode1241` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1241_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1241)
      (fun v ↦ evenKernel.profStage1 v 1241) 1241 evNode1241 = true := by
  decide +kernel

/-- The packed values at the node `1242`. -/
def evNode1242 : ℕ := precomputed% 2280 0xb1ab02fc407163ef
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1242)
    (fun v ↦ evenKernel.profStage1 v 1242) 1242)

/-- At `β = 1242π/3612`, the stored values `evNode1242` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1242_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1242)
      (fun v ↦ evenKernel.profStage1 v 1242) 1242 evNode1242 = true := by
  decide +kernel

/-- The packed values at the node `1243`. -/
def evNode1243 : ℕ := precomputed% 2280 0x8263cfed7a19f8c3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1243)
    (fun v ↦ evenKernel.profStage1 v 1243) 1243)

/-- At `β = 1243π/3612`, the stored values `evNode1243` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1243_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1243)
      (fun v ↦ evenKernel.profStage1 v 1243) 1243 evNode1243 = true := by
  decide +kernel

/-- The packed values at the node `1244`. -/
def evNode1244 : ℕ := precomputed% 2280 0x7d2ab329c8955a2c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1244)
    (fun v ↦ evenKernel.profStage1 v 1244) 1244)

/-- At `β = 1244π/3612`, the stored values `evNode1244` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1244_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1244)
      (fun v ↦ evenKernel.profStage1 v 1244) 1244 evNode1244 = true := by
  decide +kernel

/-- The packed values at the node `1245`. -/
def evNode1245 : ℕ := precomputed% 2280 0x527e472e28fbe020
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1245)
    (fun v ↦ evenKernel.profStage1 v 1245) 1245)

/-- At `β = 1245π/3612`, the stored values `evNode1245` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1245_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1245)
      (fun v ↦ evenKernel.profStage1 v 1245) 1245 evNode1245 = true := by
  decide +kernel

/-- The packed values at the node `1246`. -/
def evNode1246 : ℕ := precomputed% 2280 0x9a31146e4009293e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1246)
    (fun v ↦ evenKernel.profStage1 v 1246) 1246)

/-- At `β = 1246π/3612`, the stored values `evNode1246` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1246_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1246)
      (fun v ↦ evenKernel.profStage1 v 1246) 1246 evNode1246 = true := by
  decide +kernel

/-- The packed values at the node `1247`. -/
def evNode1247 : ℕ := precomputed% 2280 0x315a05d7c30cf22b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1247)
    (fun v ↦ evenKernel.profStage1 v 1247) 1247)

/-- At `β = 1247π/3612`, the stored values `evNode1247` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1247_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1247)
      (fun v ↦ evenKernel.profStage1 v 1247) 1247 evNode1247 = true := by
  decide +kernel

/-- The packed values at the node `1248`. -/
def evNode1248 : ℕ := precomputed% 2280 0xf875d718571f025e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1248)
    (fun v ↦ evenKernel.profStage1 v 1248) 1248)

/-- At `β = 1248π/3612`, the stored values `evNode1248` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1248_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1248)
      (fun v ↦ evenKernel.profStage1 v 1248) 1248 evNode1248 = true := by
  decide +kernel

/-- The packed values at the node `1249`. -/
def evNode1249 : ℕ := precomputed% 2280 0x703fce0a422febbd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1249)
    (fun v ↦ evenKernel.profStage1 v 1249) 1249)

/-- At `β = 1249π/3612`, the stored values `evNode1249` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1249_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1249)
      (fun v ↦ evenKernel.profStage1 v 1249) 1249 evNode1249 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
