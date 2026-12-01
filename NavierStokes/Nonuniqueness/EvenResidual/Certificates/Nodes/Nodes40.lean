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
# The even residual pairings at the nodes 1000 to 1024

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

/-- The packed values at the node `1000`. -/
def evNode1000 : ℕ := precomputed% 2280 0xbdc27b90053201c2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1000)
    (fun v ↦ evenKernel.profStage1 v 1000) 1000)

/-- At `β = 1000π/3612`, the stored values `evNode1000` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1000_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1000)
      (fun v ↦ evenKernel.profStage1 v 1000) 1000 evNode1000 = true := by
  decide +kernel

/-- The packed values at the node `1001`. -/
def evNode1001 : ℕ := precomputed% 2280 0x8a37a44d9f2af76d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1001)
    (fun v ↦ evenKernel.profStage1 v 1001) 1001)

/-- At `β = 1001π/3612`, the stored values `evNode1001` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1001_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1001)
      (fun v ↦ evenKernel.profStage1 v 1001) 1001 evNode1001 = true := by
  decide +kernel

/-- The packed values at the node `1002`. -/
def evNode1002 : ℕ := precomputed% 2280 0x851bcc1c259e0464
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1002)
    (fun v ↦ evenKernel.profStage1 v 1002) 1002)

/-- At `β = 1002π/3612`, the stored values `evNode1002` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1002_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1002)
      (fun v ↦ evenKernel.profStage1 v 1002) 1002 evNode1002 = true := by
  decide +kernel

/-- The packed values at the node `1003`. -/
def evNode1003 : ℕ := precomputed% 2280 0x3a5aca5b632f7f75
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1003)
    (fun v ↦ evenKernel.profStage1 v 1003) 1003)

/-- At `β = 1003π/3612`, the stored values `evNode1003` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1003_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1003)
      (fun v ↦ evenKernel.profStage1 v 1003) 1003 evNode1003 = true := by
  decide +kernel

/-- The packed values at the node `1004`. -/
def evNode1004 : ℕ := precomputed% 2280 0x74f9523a01f94d9c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1004)
    (fun v ↦ evenKernel.profStage1 v 1004) 1004)

/-- At `β = 1004π/3612`, the stored values `evNode1004` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1004_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1004)
      (fun v ↦ evenKernel.profStage1 v 1004) 1004 evNode1004 = true := by
  decide +kernel

/-- The packed values at the node `1005`. -/
def evNode1005 : ℕ := precomputed% 2280 0xcc3be85952c20b64
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1005)
    (fun v ↦ evenKernel.profStage1 v 1005) 1005)

/-- At `β = 1005π/3612`, the stored values `evNode1005` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1005_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1005)
      (fun v ↦ evenKernel.profStage1 v 1005) 1005 evNode1005 = true := by
  decide +kernel

/-- The packed values at the node `1006`. -/
def evNode1006 : ℕ := precomputed% 2280 0x86a7f2ab81d1696d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1006)
    (fun v ↦ evenKernel.profStage1 v 1006) 1006)

/-- At `β = 1006π/3612`, the stored values `evNode1006` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1006_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1006)
      (fun v ↦ evenKernel.profStage1 v 1006) 1006 evNode1006 = true := by
  decide +kernel

/-- The packed values at the node `1007`. -/
def evNode1007 : ℕ := precomputed% 2280 0xbc4ba12509922085
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1007)
    (fun v ↦ evenKernel.profStage1 v 1007) 1007)

/-- At `β = 1007π/3612`, the stored values `evNode1007` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1007_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1007)
      (fun v ↦ evenKernel.profStage1 v 1007) 1007 evNode1007 = true := by
  decide +kernel

/-- The packed values at the node `1008`. -/
def evNode1008 : ℕ := precomputed% 2280 0x9003d17089c988d1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1008)
    (fun v ↦ evenKernel.profStage1 v 1008) 1008)

/-- At `β = 1008π/3612`, the stored values `evNode1008` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1008_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1008)
      (fun v ↦ evenKernel.profStage1 v 1008) 1008 evNode1008 = true := by
  decide +kernel

/-- The packed values at the node `1009`. -/
def evNode1009 : ℕ := precomputed% 2280 0x4312da8b0c9eb81d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1009)
    (fun v ↦ evenKernel.profStage1 v 1009) 1009)

/-- At `β = 1009π/3612`, the stored values `evNode1009` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1009_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1009)
      (fun v ↦ evenKernel.profStage1 v 1009) 1009 evNode1009 = true := by
  decide +kernel

/-- The packed values at the node `1010`. -/
def evNode1010 : ℕ := precomputed% 2280 0x2b5451f2fdb5d62e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1010)
    (fun v ↦ evenKernel.profStage1 v 1010) 1010)

/-- At `β = 1010π/3612`, the stored values `evNode1010` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1010_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1010)
      (fun v ↦ evenKernel.profStage1 v 1010) 1010 evNode1010 = true := by
  decide +kernel

/-- The packed values at the node `1011`. -/
def evNode1011 : ℕ := precomputed% 2280 0x5301175d2c41c98c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1011)
    (fun v ↦ evenKernel.profStage1 v 1011) 1011)

/-- At `β = 1011π/3612`, the stored values `evNode1011` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1011_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1011)
      (fun v ↦ evenKernel.profStage1 v 1011) 1011 evNode1011 = true := by
  decide +kernel

/-- The packed values at the node `1012`. -/
def evNode1012 : ℕ := precomputed% 2280 0x0cde29fd6c489bec
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1012)
    (fun v ↦ evenKernel.profStage1 v 1012) 1012)

/-- At `β = 1012π/3612`, the stored values `evNode1012` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1012_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1012)
      (fun v ↦ evenKernel.profStage1 v 1012) 1012 evNode1012 = true := by
  decide +kernel

/-- The packed values at the node `1013`. -/
def evNode1013 : ℕ := precomputed% 2280 0x17a53b96d2972187
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1013)
    (fun v ↦ evenKernel.profStage1 v 1013) 1013)

/-- At `β = 1013π/3612`, the stored values `evNode1013` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1013_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1013)
      (fun v ↦ evenKernel.profStage1 v 1013) 1013 evNode1013 = true := by
  decide +kernel

/-- The packed values at the node `1014`. -/
def evNode1014 : ℕ := precomputed% 2280 0x76904cedb80e3e08
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1014)
    (fun v ↦ evenKernel.profStage1 v 1014) 1014)

/-- At `β = 1014π/3612`, the stored values `evNode1014` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1014_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1014)
      (fun v ↦ evenKernel.profStage1 v 1014) 1014 evNode1014 = true := by
  decide +kernel

/-- The packed values at the node `1015`. -/
def evNode1015 : ℕ := precomputed% 2280 0x0f444d9ec31b726f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1015)
    (fun v ↦ evenKernel.profStage1 v 1015) 1015)

/-- At `β = 1015π/3612`, the stored values `evNode1015` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1015_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1015)
      (fun v ↦ evenKernel.profStage1 v 1015) 1015 evNode1015 = true := by
  decide +kernel

/-- The packed values at the node `1016`. -/
def evNode1016 : ℕ := precomputed% 2280 0x7f0332fccd71b2e9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1016)
    (fun v ↦ evenKernel.profStage1 v 1016) 1016)

/-- At `β = 1016π/3612`, the stored values `evNode1016` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1016_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1016)
      (fun v ↦ evenKernel.profStage1 v 1016) 1016 evNode1016 = true := by
  decide +kernel

/-- The packed values at the node `1017`. -/
def evNode1017 : ℕ := precomputed% 2280 0xfe49ddcb19a6de3a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1017)
    (fun v ↦ evenKernel.profStage1 v 1017) 1017)

/-- At `β = 1017π/3612`, the stored values `evNode1017` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1017_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1017)
      (fun v ↦ evenKernel.profStage1 v 1017) 1017 evNode1017 = true := by
  decide +kernel

/-- The packed values at the node `1018`. -/
def evNode1018 : ℕ := precomputed% 2280 0x49898cd2c748e3cc
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1018)
    (fun v ↦ evenKernel.profStage1 v 1018) 1018)

/-- At `β = 1018π/3612`, the stored values `evNode1018` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1018_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1018)
      (fun v ↦ evenKernel.profStage1 v 1018) 1018 evNode1018 = true := by
  decide +kernel

/-- The packed values at the node `1019`. -/
def evNode1019 : ℕ := precomputed% 2280 0xfc9573633df8b632
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1019)
    (fun v ↦ evenKernel.profStage1 v 1019) 1019)

/-- At `β = 1019π/3612`, the stored values `evNode1019` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1019_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1019)
      (fun v ↦ evenKernel.profStage1 v 1019) 1019 evNode1019 = true := by
  decide +kernel

/-- The packed values at the node `1020`. -/
def evNode1020 : ℕ := precomputed% 2280 0x83a23bb2fecedd61
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1020)
    (fun v ↦ evenKernel.profStage1 v 1020) 1020)

/-- At `β = 1020π/3612`, the stored values `evNode1020` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1020_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1020)
      (fun v ↦ evenKernel.profStage1 v 1020) 1020 evNode1020 = true := by
  decide +kernel

/-- The packed values at the node `1021`. -/
def evNode1021 : ℕ := precomputed% 2280 0xcbf333aadbb4b20d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1021)
    (fun v ↦ evenKernel.profStage1 v 1021) 1021)

/-- At `β = 1021π/3612`, the stored values `evNode1021` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1021_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1021)
      (fun v ↦ evenKernel.profStage1 v 1021) 1021 evNode1021 = true := by
  decide +kernel

/-- The packed values at the node `1022`. -/
def evNode1022 : ℕ := precomputed% 2280 0x1f86a17bc85a142f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1022)
    (fun v ↦ evenKernel.profStage1 v 1022) 1022)

/-- At `β = 1022π/3612`, the stored values `evNode1022` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1022_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1022)
      (fun v ↦ evenKernel.profStage1 v 1022) 1022 evNode1022 = true := by
  decide +kernel

/-- The packed values at the node `1023`. -/
def evNode1023 : ℕ := precomputed% 2280 0xd9d48bc56d423a19
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1023)
    (fun v ↦ evenKernel.profStage1 v 1023) 1023)

/-- At `β = 1023π/3612`, the stored values `evNode1023` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1023_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1023)
      (fun v ↦ evenKernel.profStage1 v 1023) 1023 evNode1023 = true := by
  decide +kernel

/-- The packed values at the node `1024`. -/
def evNode1024 : ℕ := precomputed% 2280 0x3fdf4f58023f83a1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1024)
    (fun v ↦ evenKernel.profStage1 v 1024) 1024)

/-- At `β = 1024π/3612`, the stored values `evNode1024` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1024_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1024)
      (fun v ↦ evenKernel.profStage1 v 1024) 1024 evNode1024 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
