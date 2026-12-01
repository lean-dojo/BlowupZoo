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
# The even residual pairings at the nodes 1300 to 1324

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

/-- The packed values at the node `1300`. -/
def evNode1300 : ℕ := precomputed% 2280 0xd5eb33511bbe94d7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1300)
    (fun v ↦ evenKernel.profStage1 v 1300) 1300)

/-- At `β = 1300π/3612`, the stored values `evNode1300` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1300_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1300)
      (fun v ↦ evenKernel.profStage1 v 1300) 1300 evNode1300 = true := by
  decide +kernel

/-- The packed values at the node `1301`. -/
def evNode1301 : ℕ := precomputed% 2280 0x826cc4df49260179
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1301)
    (fun v ↦ evenKernel.profStage1 v 1301) 1301)

/-- At `β = 1301π/3612`, the stored values `evNode1301` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1301_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1301)
      (fun v ↦ evenKernel.profStage1 v 1301) 1301 evNode1301 = true := by
  decide +kernel

/-- The packed values at the node `1302`. -/
def evNode1302 : ℕ := precomputed% 2280 0xfdc6e37aa23dbadf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1302)
    (fun v ↦ evenKernel.profStage1 v 1302) 1302)

/-- At `β = 1302π/3612`, the stored values `evNode1302` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1302_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1302)
      (fun v ↦ evenKernel.profStage1 v 1302) 1302 evNode1302 = true := by
  decide +kernel

/-- The packed values at the node `1303`. -/
def evNode1303 : ℕ := precomputed% 2280 0x48f14bca3209724b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1303)
    (fun v ↦ evenKernel.profStage1 v 1303) 1303)

/-- At `β = 1303π/3612`, the stored values `evNode1303` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1303_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1303)
      (fun v ↦ evenKernel.profStage1 v 1303) 1303 evNode1303 = true := by
  decide +kernel

/-- The packed values at the node `1304`. -/
def evNode1304 : ℕ := precomputed% 2280 0x4fac5683107a450f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1304)
    (fun v ↦ evenKernel.profStage1 v 1304) 1304)

/-- At `β = 1304π/3612`, the stored values `evNode1304` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1304_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1304)
      (fun v ↦ evenKernel.profStage1 v 1304) 1304 evNode1304 = true := by
  decide +kernel

/-- The packed values at the node `1305`. -/
def evNode1305 : ℕ := precomputed% 2280 0x26cefe35e545be25
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1305)
    (fun v ↦ evenKernel.profStage1 v 1305) 1305)

/-- At `β = 1305π/3612`, the stored values `evNode1305` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1305_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1305)
      (fun v ↦ evenKernel.profStage1 v 1305) 1305 evNode1305 = true := by
  decide +kernel

/-- The packed values at the node `1306`. -/
def evNode1306 : ℕ := precomputed% 2280 0x4e272027836d8900
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1306)
    (fun v ↦ evenKernel.profStage1 v 1306) 1306)

/-- At `β = 1306π/3612`, the stored values `evNode1306` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1306_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1306)
      (fun v ↦ evenKernel.profStage1 v 1306) 1306 evNode1306 = true := by
  decide +kernel

/-- The packed values at the node `1307`. -/
def evNode1307 : ℕ := precomputed% 2280 0x6eef3c051300e6eb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1307)
    (fun v ↦ evenKernel.profStage1 v 1307) 1307)

/-- At `β = 1307π/3612`, the stored values `evNode1307` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1307_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1307)
      (fun v ↦ evenKernel.profStage1 v 1307) 1307 evNode1307 = true := by
  decide +kernel

/-- The packed values at the node `1308`. -/
def evNode1308 : ℕ := precomputed% 2280 0x158ad5352131a713
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1308)
    (fun v ↦ evenKernel.profStage1 v 1308) 1308)

/-- At `β = 1308π/3612`, the stored values `evNode1308` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1308_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1308)
      (fun v ↦ evenKernel.profStage1 v 1308) 1308 evNode1308 = true := by
  decide +kernel

/-- The packed values at the node `1309`. -/
def evNode1309 : ℕ := precomputed% 2280 0xb304f8c9c44657bb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1309)
    (fun v ↦ evenKernel.profStage1 v 1309) 1309)

/-- At `β = 1309π/3612`, the stored values `evNode1309` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1309_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1309)
      (fun v ↦ evenKernel.profStage1 v 1309) 1309 evNode1309 = true := by
  decide +kernel

/-- The packed values at the node `1310`. -/
def evNode1310 : ℕ := precomputed% 2280 0xd62f3987498d97d8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1310)
    (fun v ↦ evenKernel.profStage1 v 1310) 1310)

/-- At `β = 1310π/3612`, the stored values `evNode1310` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1310_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1310)
      (fun v ↦ evenKernel.profStage1 v 1310) 1310 evNode1310 = true := by
  decide +kernel

/-- The packed values at the node `1311`. -/
def evNode1311 : ℕ := precomputed% 2280 0x3affbeeeab8ac619
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1311)
    (fun v ↦ evenKernel.profStage1 v 1311) 1311)

/-- At `β = 1311π/3612`, the stored values `evNode1311` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1311_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1311)
      (fun v ↦ evenKernel.profStage1 v 1311) 1311 evNode1311 = true := by
  decide +kernel

/-- The packed values at the node `1312`. -/
def evNode1312 : ℕ := precomputed% 2280 0x2e60ddfc5ba923f8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1312)
    (fun v ↦ evenKernel.profStage1 v 1312) 1312)

/-- At `β = 1312π/3612`, the stored values `evNode1312` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1312_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1312)
      (fun v ↦ evenKernel.profStage1 v 1312) 1312 evNode1312 = true := by
  decide +kernel

/-- The packed values at the node `1313`. -/
def evNode1313 : ℕ := precomputed% 2280 0x64fcb403ef4bc50c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1313)
    (fun v ↦ evenKernel.profStage1 v 1313) 1313)

/-- At `β = 1313π/3612`, the stored values `evNode1313` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1313_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1313)
      (fun v ↦ evenKernel.profStage1 v 1313) 1313 evNode1313 = true := by
  decide +kernel

/-- The packed values at the node `1314`. -/
def evNode1314 : ℕ := precomputed% 2280 0xc631ce78ef875321
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1314)
    (fun v ↦ evenKernel.profStage1 v 1314) 1314)

/-- At `β = 1314π/3612`, the stored values `evNode1314` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1314_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1314)
      (fun v ↦ evenKernel.profStage1 v 1314) 1314 evNode1314 = true := by
  decide +kernel

/-- The packed values at the node `1315`. -/
def evNode1315 : ℕ := precomputed% 2280 0xf9a38ee967b8faaa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1315)
    (fun v ↦ evenKernel.profStage1 v 1315) 1315)

/-- At `β = 1315π/3612`, the stored values `evNode1315` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1315_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1315)
      (fun v ↦ evenKernel.profStage1 v 1315) 1315 evNode1315 = true := by
  decide +kernel

/-- The packed values at the node `1316`. -/
def evNode1316 : ℕ := precomputed% 2280 0x6c0c4b8205136b8c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1316)
    (fun v ↦ evenKernel.profStage1 v 1316) 1316)

/-- At `β = 1316π/3612`, the stored values `evNode1316` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1316_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1316)
      (fun v ↦ evenKernel.profStage1 v 1316) 1316 evNode1316 = true := by
  decide +kernel

/-- The packed values at the node `1317`. -/
def evNode1317 : ℕ := precomputed% 2280 0x525d3dbd698c8700
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1317)
    (fun v ↦ evenKernel.profStage1 v 1317) 1317)

/-- At `β = 1317π/3612`, the stored values `evNode1317` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1317_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1317)
      (fun v ↦ evenKernel.profStage1 v 1317) 1317 evNode1317 = true := by
  decide +kernel

/-- The packed values at the node `1318`. -/
def evNode1318 : ℕ := precomputed% 2280 0x0b779ba20e9cddc9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1318)
    (fun v ↦ evenKernel.profStage1 v 1318) 1318)

/-- At `β = 1318π/3612`, the stored values `evNode1318` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1318_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1318)
      (fun v ↦ evenKernel.profStage1 v 1318) 1318 evNode1318 = true := by
  decide +kernel

/-- The packed values at the node `1319`. -/
def evNode1319 : ℕ := precomputed% 2280 0x678dce7c00acc7a1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1319)
    (fun v ↦ evenKernel.profStage1 v 1319) 1319)

/-- At `β = 1319π/3612`, the stored values `evNode1319` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1319_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1319)
      (fun v ↦ evenKernel.profStage1 v 1319) 1319 evNode1319 = true := by
  decide +kernel

/-- The packed values at the node `1320`. -/
def evNode1320 : ℕ := precomputed% 2280 0x064d3d19b6ebd91c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1320)
    (fun v ↦ evenKernel.profStage1 v 1320) 1320)

/-- At `β = 1320π/3612`, the stored values `evNode1320` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1320_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1320)
      (fun v ↦ evenKernel.profStage1 v 1320) 1320 evNode1320 = true := by
  decide +kernel

/-- The packed values at the node `1321`. -/
def evNode1321 : ℕ := precomputed% 2280 0x9849a925597bd73b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1321)
    (fun v ↦ evenKernel.profStage1 v 1321) 1321)

/-- At `β = 1321π/3612`, the stored values `evNode1321` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1321_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1321)
      (fun v ↦ evenKernel.profStage1 v 1321) 1321 evNode1321 = true := by
  decide +kernel

/-- The packed values at the node `1322`. -/
def evNode1322 : ℕ := precomputed% 2280 0x309e2c4a3d0392a2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1322)
    (fun v ↦ evenKernel.profStage1 v 1322) 1322)

/-- At `β = 1322π/3612`, the stored values `evNode1322` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1322_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1322)
      (fun v ↦ evenKernel.profStage1 v 1322) 1322 evNode1322 = true := by
  decide +kernel

/-- The packed values at the node `1323`. -/
def evNode1323 : ℕ := precomputed% 2280 0x45b8661b96250db0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1323)
    (fun v ↦ evenKernel.profStage1 v 1323) 1323)

/-- At `β = 1323π/3612`, the stored values `evNode1323` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1323_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1323)
      (fun v ↦ evenKernel.profStage1 v 1323) 1323 evNode1323 = true := by
  decide +kernel

/-- The packed values at the node `1324`. -/
def evNode1324 : ℕ := precomputed% 2280 0x7e1d3182af9d2efd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1324)
    (fun v ↦ evenKernel.profStage1 v 1324) 1324)

/-- At `β = 1324π/3612`, the stored values `evNode1324` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1324_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1324)
      (fun v ↦ evenKernel.profStage1 v 1324) 1324 evNode1324 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
