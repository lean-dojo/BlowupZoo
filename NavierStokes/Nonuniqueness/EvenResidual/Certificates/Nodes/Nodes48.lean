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
# The even residual pairings at the nodes 1200 to 1224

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

/-- The packed values at the node `1200`. -/
def evNode1200 : ℕ := precomputed% 2280 0xed984c4f068ff479
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1200)
    (fun v ↦ evenKernel.profStage1 v 1200) 1200)

/-- At `β = 1200π/3612`, the stored values `evNode1200` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1200_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1200)
      (fun v ↦ evenKernel.profStage1 v 1200) 1200 evNode1200 = true := by
  decide +kernel

/-- The packed values at the node `1201`. -/
def evNode1201 : ℕ := precomputed% 2280 0xe01b2c70595c5622
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1201)
    (fun v ↦ evenKernel.profStage1 v 1201) 1201)

/-- At `β = 1201π/3612`, the stored values `evNode1201` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1201_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1201)
      (fun v ↦ evenKernel.profStage1 v 1201) 1201 evNode1201 = true := by
  decide +kernel

/-- The packed values at the node `1202`. -/
def evNode1202 : ℕ := precomputed% 2280 0x0b29b5af18d24c7c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1202)
    (fun v ↦ evenKernel.profStage1 v 1202) 1202)

/-- At `β = 1202π/3612`, the stored values `evNode1202` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1202_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1202)
      (fun v ↦ evenKernel.profStage1 v 1202) 1202 evNode1202 = true := by
  decide +kernel

/-- The packed values at the node `1203`. -/
def evNode1203 : ℕ := precomputed% 2280 0x942ba6108c60bd33
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1203)
    (fun v ↦ evenKernel.profStage1 v 1203) 1203)

/-- At `β = 1203π/3612`, the stored values `evNode1203` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1203_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1203)
      (fun v ↦ evenKernel.profStage1 v 1203) 1203 evNode1203 = true := by
  decide +kernel

/-- The packed values at the node `1204`. -/
def evNode1204 : ℕ := precomputed% 2280 0xfc667bdda41e0d0e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1204)
    (fun v ↦ evenKernel.profStage1 v 1204) 1204)

/-- At `β = 1204π/3612`, the stored values `evNode1204` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1204_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1204)
      (fun v ↦ evenKernel.profStage1 v 1204) 1204 evNode1204 = true := by
  decide +kernel

/-- The packed values at the node `1205`. -/
def evNode1205 : ℕ := precomputed% 2280 0xa6d78bb4e125f52c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1205)
    (fun v ↦ evenKernel.profStage1 v 1205) 1205)

/-- At `β = 1205π/3612`, the stored values `evNode1205` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1205_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1205)
      (fun v ↦ evenKernel.profStage1 v 1205) 1205 evNode1205 = true := by
  decide +kernel

/-- The packed values at the node `1206`. -/
def evNode1206 : ℕ := precomputed% 2280 0x5067ec77d0da5d04
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1206)
    (fun v ↦ evenKernel.profStage1 v 1206) 1206)

/-- At `β = 1206π/3612`, the stored values `evNode1206` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1206_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1206)
      (fun v ↦ evenKernel.profStage1 v 1206) 1206 evNode1206 = true := by
  decide +kernel

/-- The packed values at the node `1207`. -/
def evNode1207 : ℕ := precomputed% 2280 0x9ba4c6193b66f6a3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1207)
    (fun v ↦ evenKernel.profStage1 v 1207) 1207)

/-- At `β = 1207π/3612`, the stored values `evNode1207` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1207_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1207)
      (fun v ↦ evenKernel.profStage1 v 1207) 1207 evNode1207 = true := by
  decide +kernel

/-- The packed values at the node `1208`. -/
def evNode1208 : ℕ := precomputed% 2280 0x336f56eeedaf5143
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1208)
    (fun v ↦ evenKernel.profStage1 v 1208) 1208)

/-- At `β = 1208π/3612`, the stored values `evNode1208` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1208_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1208)
      (fun v ↦ evenKernel.profStage1 v 1208) 1208 evNode1208 = true := by
  decide +kernel

/-- The packed values at the node `1209`. -/
def evNode1209 : ℕ := precomputed% 2280 0xa3ac23cf68ddbe0a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1209)
    (fun v ↦ evenKernel.profStage1 v 1209) 1209)

/-- At `β = 1209π/3612`, the stored values `evNode1209` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1209_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1209)
      (fun v ↦ evenKernel.profStage1 v 1209) 1209 evNode1209 = true := by
  decide +kernel

/-- The packed values at the node `1210`. -/
def evNode1210 : ℕ := precomputed% 2280 0x2c4069b20d0a92c9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1210)
    (fun v ↦ evenKernel.profStage1 v 1210) 1210)

/-- At `β = 1210π/3612`, the stored values `evNode1210` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1210_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1210)
      (fun v ↦ evenKernel.profStage1 v 1210) 1210 evNode1210 = true := by
  decide +kernel

/-- The packed values at the node `1211`. -/
def evNode1211 : ℕ := precomputed% 2280 0xcb12d525cf14f368
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1211)
    (fun v ↦ evenKernel.profStage1 v 1211) 1211)

/-- At `β = 1211π/3612`, the stored values `evNode1211` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1211_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1211)
      (fun v ↦ evenKernel.profStage1 v 1211) 1211 evNode1211 = true := by
  decide +kernel

/-- The packed values at the node `1212`. -/
def evNode1212 : ℕ := precomputed% 2280 0xd31a8766e899e158
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1212)
    (fun v ↦ evenKernel.profStage1 v 1212) 1212)

/-- At `β = 1212π/3612`, the stored values `evNode1212` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1212_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1212)
      (fun v ↦ evenKernel.profStage1 v 1212) 1212 evNode1212 = true := by
  decide +kernel

/-- The packed values at the node `1213`. -/
def evNode1213 : ℕ := precomputed% 2280 0xb365777d87023184
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1213)
    (fun v ↦ evenKernel.profStage1 v 1213) 1213)

/-- At `β = 1213π/3612`, the stored values `evNode1213` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1213_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1213)
      (fun v ↦ evenKernel.profStage1 v 1213) 1213 evNode1213 = true := by
  decide +kernel

/-- The packed values at the node `1214`. -/
def evNode1214 : ℕ := precomputed% 2280 0x82355cdf0fd83957
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1214)
    (fun v ↦ evenKernel.profStage1 v 1214) 1214)

/-- At `β = 1214π/3612`, the stored values `evNode1214` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1214_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1214)
      (fun v ↦ evenKernel.profStage1 v 1214) 1214 evNode1214 = true := by
  decide +kernel

/-- The packed values at the node `1215`. -/
def evNode1215 : ℕ := precomputed% 2280 0xf505a350f65bb1a4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1215)
    (fun v ↦ evenKernel.profStage1 v 1215) 1215)

/-- At `β = 1215π/3612`, the stored values `evNode1215` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1215_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1215)
      (fun v ↦ evenKernel.profStage1 v 1215) 1215 evNode1215 = true := by
  decide +kernel

/-- The packed values at the node `1216`. -/
def evNode1216 : ℕ := precomputed% 2280 0x9d385c0fd9f4b50e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1216)
    (fun v ↦ evenKernel.profStage1 v 1216) 1216)

/-- At `β = 1216π/3612`, the stored values `evNode1216` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1216_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1216)
      (fun v ↦ evenKernel.profStage1 v 1216) 1216 evNode1216 = true := by
  decide +kernel

/-- The packed values at the node `1217`. -/
def evNode1217 : ℕ := precomputed% 2280 0x789374bf1e36b81d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1217)
    (fun v ↦ evenKernel.profStage1 v 1217) 1217)

/-- At `β = 1217π/3612`, the stored values `evNode1217` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1217_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1217)
      (fun v ↦ evenKernel.profStage1 v 1217) 1217 evNode1217 = true := by
  decide +kernel

/-- The packed values at the node `1218`. -/
def evNode1218 : ℕ := precomputed% 2280 0x44575930d62e92e5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1218)
    (fun v ↦ evenKernel.profStage1 v 1218) 1218)

/-- At `β = 1218π/3612`, the stored values `evNode1218` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1218_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1218)
      (fun v ↦ evenKernel.profStage1 v 1218) 1218 evNode1218 = true := by
  decide +kernel

/-- The packed values at the node `1219`. -/
def evNode1219 : ℕ := precomputed% 2280 0x8bbc8c34e20d626d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1219)
    (fun v ↦ evenKernel.profStage1 v 1219) 1219)

/-- At `β = 1219π/3612`, the stored values `evNode1219` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1219_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1219)
      (fun v ↦ evenKernel.profStage1 v 1219) 1219 evNode1219 = true := by
  decide +kernel

/-- The packed values at the node `1220`. -/
def evNode1220 : ℕ := precomputed% 2280 0x19d32c6042d62948
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1220)
    (fun v ↦ evenKernel.profStage1 v 1220) 1220)

/-- At `β = 1220π/3612`, the stored values `evNode1220` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1220_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1220)
      (fun v ↦ evenKernel.profStage1 v 1220) 1220 evNode1220 = true := by
  decide +kernel

/-- The packed values at the node `1221`. -/
def evNode1221 : ℕ := precomputed% 2280 0xf1ed7e7650f247fb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1221)
    (fun v ↦ evenKernel.profStage1 v 1221) 1221)

/-- At `β = 1221π/3612`, the stored values `evNode1221` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1221_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1221)
      (fun v ↦ evenKernel.profStage1 v 1221) 1221 evNode1221 = true := by
  decide +kernel

/-- The packed values at the node `1222`. -/
def evNode1222 : ℕ := precomputed% 2280 0x8f53a1fb725976ee
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1222)
    (fun v ↦ evenKernel.profStage1 v 1222) 1222)

/-- At `β = 1222π/3612`, the stored values `evNode1222` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1222_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1222)
      (fun v ↦ evenKernel.profStage1 v 1222) 1222 evNode1222 = true := by
  decide +kernel

/-- The packed values at the node `1223`. -/
def evNode1223 : ℕ := precomputed% 2280 0x95672379ce91964d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1223)
    (fun v ↦ evenKernel.profStage1 v 1223) 1223)

/-- At `β = 1223π/3612`, the stored values `evNode1223` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1223_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1223)
      (fun v ↦ evenKernel.profStage1 v 1223) 1223 evNode1223 = true := by
  decide +kernel

/-- The packed values at the node `1224`. -/
def evNode1224 : ℕ := precomputed% 2280 0x459eb9345e623f82
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1224)
    (fun v ↦ evenKernel.profStage1 v 1224) 1224)

/-- At `β = 1224π/3612`, the stored values `evNode1224` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1224_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1224)
      (fun v ↦ evenKernel.profStage1 v 1224) 1224 evNode1224 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
