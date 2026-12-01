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
# The even residual pairings at the nodes 950 to 974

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

/-- The packed values at the node `950`. -/
def evNode950 : ℕ := precomputed% 2280 0x323ed9c1c4d54041
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 950)
    (fun v ↦ evenKernel.profStage1 v 950) 950)

/-- At `β = 950π/3612`, the stored values `evNode950` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode950_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 950)
      (fun v ↦ evenKernel.profStage1 v 950) 950 evNode950 = true := by
  decide +kernel

/-- The packed values at the node `951`. -/
def evNode951 : ℕ := precomputed% 2280 0xc4f027f60344fbea
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 951)
    (fun v ↦ evenKernel.profStage1 v 951) 951)

/-- At `β = 951π/3612`, the stored values `evNode951` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode951_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 951)
      (fun v ↦ evenKernel.profStage1 v 951) 951 evNode951 = true := by
  decide +kernel

/-- The packed values at the node `952`. -/
def evNode952 : ℕ := precomputed% 2280 0xef10a18cbb709e3e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 952)
    (fun v ↦ evenKernel.profStage1 v 952) 952)

/-- At `β = 952π/3612`, the stored values `evNode952` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode952_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 952)
      (fun v ↦ evenKernel.profStage1 v 952) 952 evNode952 = true := by
  decide +kernel

/-- The packed values at the node `953`. -/
def evNode953 : ℕ := precomputed% 2280 0xbde3748bb08668de
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 953)
    (fun v ↦ evenKernel.profStage1 v 953) 953)

/-- At `β = 953π/3612`, the stored values `evNode953` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode953_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 953)
      (fun v ↦ evenKernel.profStage1 v 953) 953 evNode953 = true := by
  decide +kernel

/-- The packed values at the node `954`. -/
def evNode954 : ℕ := precomputed% 2280 0x7c3d43ae7a710e8f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 954)
    (fun v ↦ evenKernel.profStage1 v 954) 954)

/-- At `β = 954π/3612`, the stored values `evNode954` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode954_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 954)
      (fun v ↦ evenKernel.profStage1 v 954) 954 evNode954 = true := by
  decide +kernel

/-- The packed values at the node `955`. -/
def evNode955 : ℕ := precomputed% 2280 0x1ba03569ed38a7df
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 955)
    (fun v ↦ evenKernel.profStage1 v 955) 955)

/-- At `β = 955π/3612`, the stored values `evNode955` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode955_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 955)
      (fun v ↦ evenKernel.profStage1 v 955) 955 evNode955 = true := by
  decide +kernel

/-- The packed values at the node `956`. -/
def evNode956 : ℕ := precomputed% 2280 0x93fe6f2d2c155c88
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 956)
    (fun v ↦ evenKernel.profStage1 v 956) 956)

/-- At `β = 956π/3612`, the stored values `evNode956` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode956_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 956)
      (fun v ↦ evenKernel.profStage1 v 956) 956 evNode956 = true := by
  decide +kernel

/-- The packed values at the node `957`. -/
def evNode957 : ℕ := precomputed% 2280 0x944f461a35df9648
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 957)
    (fun v ↦ evenKernel.profStage1 v 957) 957)

/-- At `β = 957π/3612`, the stored values `evNode957` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode957_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 957)
      (fun v ↦ evenKernel.profStage1 v 957) 957 evNode957 = true := by
  decide +kernel

/-- The packed values at the node `958`. -/
def evNode958 : ℕ := precomputed% 2280 0xd7e48817ccbaa244
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 958)
    (fun v ↦ evenKernel.profStage1 v 958) 958)

/-- At `β = 958π/3612`, the stored values `evNode958` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode958_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 958)
      (fun v ↦ evenKernel.profStage1 v 958) 958 evNode958 = true := by
  decide +kernel

/-- The packed values at the node `959`. -/
def evNode959 : ℕ := precomputed% 2280 0x55c87178c5b5f15c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 959)
    (fun v ↦ evenKernel.profStage1 v 959) 959)

/-- At `β = 959π/3612`, the stored values `evNode959` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode959_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 959)
      (fun v ↦ evenKernel.profStage1 v 959) 959 evNode959 = true := by
  decide +kernel

/-- The packed values at the node `960`. -/
def evNode960 : ℕ := precomputed% 2280 0x57569e64a27a9c4f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 960)
    (fun v ↦ evenKernel.profStage1 v 960) 960)

/-- At `β = 960π/3612`, the stored values `evNode960` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode960_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 960)
      (fun v ↦ evenKernel.profStage1 v 960) 960 evNode960 = true := by
  decide +kernel

/-- The packed values at the node `961`. -/
def evNode961 : ℕ := precomputed% 2280 0x331ebeb098c2efb0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 961)
    (fun v ↦ evenKernel.profStage1 v 961) 961)

/-- At `β = 961π/3612`, the stored values `evNode961` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode961_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 961)
      (fun v ↦ evenKernel.profStage1 v 961) 961 evNode961 = true := by
  decide +kernel

/-- The packed values at the node `962`. -/
def evNode962 : ℕ := precomputed% 2280 0x0eca5ed220cde8e2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 962)
    (fun v ↦ evenKernel.profStage1 v 962) 962)

/-- At `β = 962π/3612`, the stored values `evNode962` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode962_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 962)
      (fun v ↦ evenKernel.profStage1 v 962) 962 evNode962 = true := by
  decide +kernel

/-- The packed values at the node `963`. -/
def evNode963 : ℕ := precomputed% 2280 0x36d165cb1438eff0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 963)
    (fun v ↦ evenKernel.profStage1 v 963) 963)

/-- At `β = 963π/3612`, the stored values `evNode963` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode963_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 963)
      (fun v ↦ evenKernel.profStage1 v 963) 963 evNode963 = true := by
  decide +kernel

/-- The packed values at the node `964`. -/
def evNode964 : ℕ := precomputed% 2280 0x0e0715896c00b0ff
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 964)
    (fun v ↦ evenKernel.profStage1 v 964) 964)

/-- At `β = 964π/3612`, the stored values `evNode964` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode964_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 964)
      (fun v ↦ evenKernel.profStage1 v 964) 964 evNode964 = true := by
  decide +kernel

/-- The packed values at the node `965`. -/
def evNode965 : ℕ := precomputed% 2280 0x98810e21779ca0ea
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 965)
    (fun v ↦ evenKernel.profStage1 v 965) 965)

/-- At `β = 965π/3612`, the stored values `evNode965` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode965_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 965)
      (fun v ↦ evenKernel.profStage1 v 965) 965 evNode965 = true := by
  decide +kernel

/-- The packed values at the node `966`. -/
def evNode966 : ℕ := precomputed% 2280 0x3a7f2efdb18bd16f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 966)
    (fun v ↦ evenKernel.profStage1 v 966) 966)

/-- At `β = 966π/3612`, the stored values `evNode966` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode966_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 966)
      (fun v ↦ evenKernel.profStage1 v 966) 966 evNode966 = true := by
  decide +kernel

/-- The packed values at the node `967`. -/
def evNode967 : ℕ := precomputed% 2280 0x0ba9ccf1f5231927
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 967)
    (fun v ↦ evenKernel.profStage1 v 967) 967)

/-- At `β = 967π/3612`, the stored values `evNode967` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode967_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 967)
      (fun v ↦ evenKernel.profStage1 v 967) 967 evNode967 = true := by
  decide +kernel

/-- The packed values at the node `968`. -/
def evNode968 : ℕ := precomputed% 2280 0x6f0b37873b8d6b83
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 968)
    (fun v ↦ evenKernel.profStage1 v 968) 968)

/-- At `β = 968π/3612`, the stored values `evNode968` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode968_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 968)
      (fun v ↦ evenKernel.profStage1 v 968) 968 evNode968 = true := by
  decide +kernel

/-- The packed values at the node `969`. -/
def evNode969 : ℕ := precomputed% 2280 0x127c57fe18b5e803
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 969)
    (fun v ↦ evenKernel.profStage1 v 969) 969)

/-- At `β = 969π/3612`, the stored values `evNode969` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode969_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 969)
      (fun v ↦ evenKernel.profStage1 v 969) 969 evNode969 = true := by
  decide +kernel

/-- The packed values at the node `970`. -/
def evNode970 : ℕ := precomputed% 2280 0x1d4ff73587fa2157
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 970)
    (fun v ↦ evenKernel.profStage1 v 970) 970)

/-- At `β = 970π/3612`, the stored values `evNode970` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode970_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 970)
      (fun v ↦ evenKernel.profStage1 v 970) 970 evNode970 = true := by
  decide +kernel

/-- The packed values at the node `971`. -/
def evNode971 : ℕ := precomputed% 2280 0x420b9c7cbdea1033
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 971)
    (fun v ↦ evenKernel.profStage1 v 971) 971)

/-- At `β = 971π/3612`, the stored values `evNode971` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode971_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 971)
      (fun v ↦ evenKernel.profStage1 v 971) 971 evNode971 = true := by
  decide +kernel

/-- The packed values at the node `972`. -/
def evNode972 : ℕ := precomputed% 2280 0x2fb2fc1ecb9f31d8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 972)
    (fun v ↦ evenKernel.profStage1 v 972) 972)

/-- At `β = 972π/3612`, the stored values `evNode972` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode972_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 972)
      (fun v ↦ evenKernel.profStage1 v 972) 972 evNode972 = true := by
  decide +kernel

/-- The packed values at the node `973`. -/
def evNode973 : ℕ := precomputed% 2280 0x7c38ba88dfb6a61a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 973)
    (fun v ↦ evenKernel.profStage1 v 973) 973)

/-- At `β = 973π/3612`, the stored values `evNode973` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode973_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 973)
      (fun v ↦ evenKernel.profStage1 v 973) 973 evNode973 = true := by
  decide +kernel

/-- The packed values at the node `974`. -/
def evNode974 : ℕ := precomputed% 2280 0xfdd8e169fb071f5d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 974)
    (fun v ↦ evenKernel.profStage1 v 974) 974)

/-- At `β = 974π/3612`, the stored values `evNode974` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode974_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 974)
      (fun v ↦ evenKernel.profStage1 v 974) 974 evNode974 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
