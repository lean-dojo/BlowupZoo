/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0673
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5480` to `5487` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5480` to `5487`
add?

## The idea

For each of these nodes the kernel computes the rows of the 25 residual tables and of the
weighted velocity of the eigenfunction from the stored coefficients, and tests the stored
value of the node: the form `⟨V, V⟩`, and for every field the forms `⟨R_j, V⟩` and
`⟨T_j, T_j⟩`, each against a stored number with a tolerance, with the caps of the rows. The
stored numbers are floating point values written here as literals; they prove nothing. A
node is two declarations, because the kernel keeps every value that it computes until the
end of a declaration. Each is closed by `cega`, which in the default build has the kernel
evaluate the test.

## Main results

All for one example, the November data.

* `node5480` to `node5487`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5480_first`, `_second` to `node5487_first`, `_second`: the two tests of a
  node.

## Relations

`firstCheck` and `fieldsCheck` are those of `NodeCheck.lean`. The import of an earlier module of
nodes orders the build only: nothing of that module is used here.

## What stays open

That a passed test encloses the integrals in `θ` at the node is not proved in this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `5480`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5480 : ℕ :=
  consChunk 288 0x800000000000000092f84ee58000000000000001ff6844807ffffffffffffffa49bfda8f <|
  consChunk 288 0x8000000000000000589bd0457fffffffffffffff7326cbca7fffffffffffffff5f3906a4 <|
  consChunk 288 0x7fffffffffffffffce15adb4800000000000000043e182d67fffffffffffffffb61a5e86 <|
  consChunk 288 0x80000000000000001b106a597fffffffffffffffe64c9f928000000000000000378f1877 <|
  consChunk 288 0x7fffffffffffffffeb2c53d47fffffffffffffffebf2664480000000000000001ade43f6 <|
  consChunk 288 0x7ffffffffffffffff9532afc8000000000000000185d6e5d80000000000000000036add5 <|
  consChunk 288 0x7ffffffffffffffffc33e2a780000000000000000e7f6f6e7ffffffffffffffff48eb1a6 <|
  consChunk 288 0x7ffffffffffffffff5de8efb7ffffffffffffffffd58d0657ffffffffffffffff088ec2f <|
  consChunk 288 0x8000000000026df8f1fb407680000000006bbe9c625699f57fffffffffffffffff240ab1 <|
  consChunk 288 0x8000000000000370836b2f958000000000000d90f4fd04618000000000001d0365de97f6 <|
  consChunk 288 0x800000000000091dcf39bed0800000000000001c2f965b928000000000000208894ebceb <|
  consChunk 288 0x8000000000000044202d0bfb8000000000000031e6c2668580000000000001333a98226e <|
  consChunk 288 0x8000000000000001621df13d8000000000000002d692bdb78000000000000002f55eee6d <|
  consChunk 288 0x8000000000000000a00cb7bb8000000000000001718825ed80000000000000084cd1ecf2 <|
  consChunk 288 0x80000000000000005979b66f8000000000000008f948f58180000000000000001dfadcf5 <|
  consChunk 288 0x8000000000000001d7108c9d80000000000000004bf20c7a8000000000000006a26ff9d4 <|
  consChunk 288 0x80000000000000004281369b800000000000000121f68372800000000000000376ddd03d <|
  0x8000000000008483e201961d8000000000002475f52b84f680000000000000001c9029f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5480` pass. -/
theorem node5480_first : firstCheck 5480 node5480 = true := by
  cega

/-- The fields `13` to `24` of the node `5480` pass. -/
theorem node5480_second : fieldsCheck 13 12 5480 node5480 = true := by
  cega

/-- The stored value of the node `5481`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5481 : ℕ :=
  consChunk 288 0x80000000000000009047ac0b8000000000000001f70e59917ffffffffffffffa5eb0411b <|
  consChunk 288 0x800000000000000056d706eb7fffffffffffffff75b20d177fffffffffffffff62238856 <|
  consChunk 288 0x7fffffffffffffffcf34a1ba800000000000000042c204bf7fffffffffffffffb798dc67 <|
  consChunk 288 0x80000000000000001a7f0bd17fffffffffffffffe6f3334f80000000000000003668cb06 <|
  consChunk 288 0x7fffffffffffffffebad5f857fffffffffffffffec3bfd6280000000000000001a3e3ac6 <|
  consChunk 288 0x7ffffffffffffffff9923567800000000000000017e5d0038000000000000000004d2ae3 <|
  consChunk 288 0x7ffffffffffffffffc2d883780000000000000000e26671d7ffffffffffffffff4b839d1 <|
  consChunk 288 0x7ffffffffffffffff60db35d7ffffffffffffffffd4e9a6a7ffffffffffffffff0d5f04e <|
  consChunk 288 0x80000000000269d46dbd469080000000006b15100f0d81877fffffffffffffffff3804fe <|
  consChunk 288 0x800000000000036c819c90168000000000000d76370551f78000000000001cde9344940c <|
  consChunk 288 0x800000000000091032b526cd800000000000001bd011748580000000000002040695e1a0 <|
  consChunk 288 0x8000000000000043912e13128000000000000031a89d33e08000000000000130d1e671cc <|
  consChunk 288 0x80000000000000015b4920388000000000000002d118a7948000000000000002f06df146 <|
  consChunk 288 0x80000000000000009ee0a14e800000000000000170461aa2800000000000000836898f99 <|
  consChunk 288 0x8000000000000000575f67aa8000000000000008e383d60380000000000000001c97477c <|
  consChunk 288 0x8000000000000001d23c9aae80000000000000004b8401c980000000000000069af45dff <|
  consChunk 288 0x800000000000000041841a1f80000000000000011f04864f80000000000000036e64d4d9 <|
  0x8000000000008447983e6098800000000000245297fc62e680000000000000001c74ecba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5481` pass. -/
theorem node5481_first : firstCheck 5481 node5481 = true := by
  cega

/-- The fields `13` to `24` of the node `5481` pass. -/
theorem node5481_second : fieldsCheck 13 12 5481 node5481 = true := by
  cega

/-- The stored value of the node `5482`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5482 : ℕ :=
  consChunk 288 0x80000000000000008d95167e8000000000000001eec816227ffffffffffffffa7364c8bd <|
  consChunk 288 0x8000000000000000550f9bd27fffffffffffffff783db8c17fffffffffffffff650dd1dc <|
  consChunk 288 0x7fffffffffffffffd056f27e800000000000000041a3998e7fffffffffffffffb91a0066 <|
  consChunk 288 0x800000000000000019ec80157fffffffffffffffe79cbc7c8000000000000000353ff19a <|
  consChunk 288 0x7fffffffffffffffec307ee27fffffffffffffffec845f278000000000000000199bd015 <|
  consChunk 288 0x7ffffffffffffffff9d34a888000000000000000176dbdeb8000000000000000006503aa <|
  consChunk 288 0x7ffffffffffffffffc25c87280000000000000000dcbea5f7ffffffffffffffff4e10afa <|
  consChunk 288 0x7ffffffffffffffff63cea797ffffffffffffffffd42fc517ffffffffffffffff123563e <|
  consChunk 288 0x80000000000265bb323dece880000000006a6c6a50e82b157fffffffffffffffff4cffbc <|
  consChunk 288 0x80000000000003687232b2aa8000000000000d5c678c90398000000000001cb96290aec3 <|
  consChunk 288 0x80000000000009028e34b28f800000000000001b935f757480000000000001ffdf0a7f8e <|
  consChunk 288 0x8000000000000043177609ef8000000000000031708d9451800000000000012ea0ad3790 <|
  consChunk 288 0x8000000000000001548365b98000000000000002d141920b8000000000000002edf9139b <|
  consChunk 288 0x80000000000000009f6165fa8000000000000001702abb8b8000000000000008284fdf5a <|
  consChunk 288 0x800000000000000057f8d1d28000000000000008cdcec85d80000000000000001d9b0136 <|
  consChunk 288 0x8000000000000001cd8b92f480000000000000004becb1e8800000000000000694de859a <|
  consChunk 288 0x8000000000000000408aae7780000000000000011c3673a1800000000000000366898bf4 <|
  0x800000000000840b55167a2b800000000000242f55860adc80000000000000001c59cc94

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5482` pass. -/
theorem node5482_first : firstCheck 5482 node5482 = true := by
  cega

/-- The fields `13` to `24` of the node `5482` pass. -/
theorem node5482_second : fieldsCheck 13 12 5482 node5482 = true := by
  cega

/-- The stored value of the node `5483`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5483 : ℕ :=
  consChunk 288 0x80000000000000008b02c33f8000000000000001e6b817dd7ffffffffffffffa87bda74d <|
  consChunk 288 0x80000000000000005360b04b7fffffffffffffff7aad2e5b7fffffffffffffff67d90e79 <|
  consChunk 288 0x7fffffffffffffffd165fe4f8000000000000000408ebd8a7fffffffffffffffba85b3ba <|
  consChunk 288 0x80000000000000001962d8237fffffffffffffffe83911938000000000000000342880cc <|
  consChunk 288 0x7fffffffffffffffeca9e9017fffffffffffffffeccc1e7080000000000000001904d0e1 <|
  consChunk 288 0x7ffffffffffffffffa0d8205800000000000000016fba96180000000000000000078d1b6 <|
  consChunk 288 0x7ffffffffffffffffc216a5680000000000000000d7808a37ffffffffffffffff509a06c <|
  consChunk 288 0x7ffffffffffffffff66a29077ffffffffffffffffd3ac4bc7ffffffffffffffff16cc1ee <|
  consChunk 288 0x80000000000261a9c564bdc7800000000069c4bdccbed2927fffffffffffffffff5f06d3 <|
  consChunk 288 0x8000000000000364689359838000000000000d42f8e051da8000000000001c9443b368d4 <|
  consChunk 288 0x80000000000008f4f4cabba7800000000000001b63b7e03680000000000001fbd93c6cf1 <|
  consChunk 288 0x8000000000000042a6069daf80000000000000313da6498e800000000000012c8431cd85 <|
  consChunk 288 0x80000000000000014db75b908000000000000002d4afbb378000000000000002ed1256ee <|
  consChunk 288 0x8000000000000000a06edeed800000000000000170bf899380000000000000081d81bcd4 <|
  consChunk 288 0x800000000000000059d7120d8000000000000008b80d3d2c80000000000000002021a29b <|
  consChunk 288 0x8000000000000001c933927980000000000000004c748a9f80000000000000068f7a0062 <|
  consChunk 288 0x80000000000000003f94e591800000000000000119b1352a80000000000000035eb09fa9 <|
  0x80000000000083cf12159045800000000000240c2a5c820780000000000000001c3ecbeb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5483` pass. -/
theorem node5483_first : firstCheck 5483 node5483 = true := by
  cega

/-- The fields `13` to `24` of the node `5483` pass. -/
theorem node5483_second : fieldsCheck 13 12 5483 node5483 = true := by
  cega

/-- The stored value of the node `5484`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5484 : ℕ :=
  consChunk 288 0x800000000000000088ad0eda8000000000000001defb1f8e7ffffffffffffffa9ba099ba <|
  consChunk 288 0x800000000000000051e0c3187fffffffffffffff7ce8b1ee7fffffffffffffff6a6ba38b <|
  consChunk 288 0x7fffffffffffffffd24f086e80000000000000003f8a7d0c7fffffffffffffffbbc7fcd2 <|
  consChunk 288 0x800000000000000018ea65157fffffffffffffffe8bad12e800000000000000033330535 <|
  consChunk 288 0x7fffffffffffffffed0fdafe7fffffffffffffffed13b30080000000000000001884af6a <|
  consChunk 288 0x7ffffffffffffffffa397c4d80000000000000001694e94c80000000000000000084222f <|
  consChunk 288 0x7ffffffffffffffffc245d9280000000000000000d31717b7ffffffffffffffff5325dd1 <|
  consChunk 288 0x7ffffffffffffffff693b9ac7ffffffffffffffffd39ec3c7ffffffffffffffff1ae9558 <|
  consChunk 288 0x8000000000025d9cb9734f038000000000691e1f1d243a2c7fffffffffffffffff6ad5ab <|
  consChunk 288 0x800000000000036073f80a3e8000000000000d29585108ce8000000000001c6fa536a1ec <|
  consChunk 288 0x80000000000008e77a17d051800000000000001b2623f58380000000000001f7b57bac18 <|
  consChunk 288 0x80000000000000422cb1d16b80000000000000310ae7e5bc800000000000012a541b1cff <|
  consChunk 288 0x800000000000000146e71a0a8000000000000002d6c2a6c18000000000000002eb9f28d5 <|
  consChunk 288 0x8000000000000000a0b09fee8000000000000001710b8dc280000000000000080fd15133 <|
  consChunk 288 0x80000000000000005acd0bf58000000000000008a2488a2b800000000000000022257f6e <|
  consChunk 288 0x8000000000000001c50c136380000000000000004c6a0384800000000000000689a4d20e <|
  consChunk 288 0x80000000000000003ea2b18d80000000000000011756c029800000000000000356645c2c <|
  0x8000000000008392d6bf789780000000000023e91a03bb3580000000000000001c23e7a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5484` pass. -/
theorem node5484_first : firstCheck 5484 node5484 = true := by
  cega

/-- The fields `13` to `24` of the node `5484` pass. -/
theorem node5484_second : fieldsCheck 13 12 5484 node5484 = true := by
  cega

/-- The stored value of the node `5485`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5485 : ℕ :=
  consChunk 288 0x800000000000000086a469ea8000000000000001d7a1d4897ffffffffffffffaaefeafc0 <|
  consChunk 288 0x8000000000000000509cdf597fffffffffffffff7ee282c57fffffffffffffff6cb6af36 <|
  consChunk 288 0x7fffffffffffffffd3073af380000000000000003e9af0947fffffffffffffffbcd5460b <|
  consChunk 288 0x80000000000000001887f0aa7fffffffffffffffe91a3e1b8000000000000000326918c3 <|
  consChunk 288 0x7fffffffffffffffed5cae247fffffffffffffffed5b60e9800000000000000018221098 <|
  consChunk 288 0x7ffffffffffffffffa52f5ac8000000000000000163c95638000000000000000008468ba <|
  consChunk 288 0x7ffffffffffffffffc30e3c680000000000000000cfc06a57ffffffffffffffff55b7a8d <|
  consChunk 288 0x7ffffffffffffffff6b89adf7ffffffffffffffffd42bc8e7ffffffffffffffff1e6b6d1 <|
  consChunk 288 0x80000000000259917cac9b0f80000000006878a01a3190d97fffffffffffffffff6e89a7 <|
  consChunk 288 0x800000000000035caacf98b78000000000000d0f1eea79608000000000001c4bf2e454a9 <|
  consChunk 288 0x80000000000008da2f4758a8800000000000001aca0bc0c480000000000001f34833e1ee <|
  consChunk 288 0x80000000000000419fb660878000000000000030d6c3b2f48000000000000127f38172e9 <|
  consChunk 288 0x8000000000000001403262368000000000000002d49487a28000000000000002e8680f14 <|
  consChunk 288 0x80000000000000009f9d1e5780000000000000017031f5038000000000000007fad3c684 <|
  consChunk 288 0x80000000000000005970318380000000000000088cb65c9a8000000000000000221eac6e <|
  consChunk 288 0x8000000000000001c0e90d3480000000000000004ba713828000000000000006825e7fd3 <|
  consChunk 288 0x80000000000000003db404bf8000000000000001150471fb80000000000000034d8da55b <|
  0x8000000000008356b9f7a5cc80000000000023c62fa47ccd80000000000000001c0916b6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5485` pass. -/
theorem node5485_first : firstCheck 5485 node5485 = true := by
  cega

/-- The fields `13` to `24` of the node `5485` pass. -/
theorem node5485_second : fieldsCheck 13 12 5485 node5485 = true := by
  cega

/-- The stored value of the node `5486`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5486 : ℕ :=
  consChunk 288 0x800000000000000084e9ef888000000000000001d0ad3cdd7ffffffffffffffac1d78f42 <|
  consChunk 288 0x80000000000000004f95e8057fffffffffffffff8099b74a7fffffffffffffff6eb9218e <|
  consChunk 288 0x7fffffffffffffffd38de4c980000000000000003dc061d47fffffffffffffffbdacc46c <|
  consChunk 288 0x8000000000000000183bbf897fffffffffffffffe956d8d1800000000000000031cb6573 <|
  consChunk 288 0x7fffffffffffffffed9003127fffffffffffffffeda32b77800000000000000017dd6c0a <|
  consChunk 288 0x7ffffffffffffffffa59a79e800000000000000015f2e1e48000000000000000007985c8 <|
  consChunk 288 0x7ffffffffffffffffc4719be80000000000000000cd80e7b7ffffffffffffffff584f6e9 <|
  consChunk 288 0x7ffffffffffffffff6d8b4a37ffffffffffffffffd5558147ffffffffffffffff2150092 <|
  consChunk 288 0x8000000000025586e1dfb918800000000067d44bb85d2d3a7fffffffffffffffff6a05a1 <|
  consChunk 288 0x80000000000003592ab1ffba8000000000000cf42b34a6778000000000001c29832b2075 <|
  consChunk 288 0x80000000000008cd20003af3800000000000001a510c088e80000000000001ee87e87891 <|
  consChunk 288 0x8000000000000040fca3992c8000000000000030a6fc434180000000000001255b38b972 <|
  consChunk 288 0x800000000000000139c48b088000000000000002cf6e418f8000000000000002e455babd <|
  consChunk 288 0x80000000000000009dd247a180000000000000016e00efea8000000000000007de3b2590 <|
  consChunk 288 0x800000000000000055fe31fe8000000000000008779cc2688000000000000000203800ea <|
  consChunk 288 0x8000000000000001bcf1209580000000000000004aa21a398000000000000006794b3c21 <|
  consChunk 288 0x80000000000000003cc8d1b0800000000000000112ce71b180000000000000034465ddf4 <|
  0x800000000000831aff11fbf780000000000023a38cfc8caf80000000000000001bee3e6a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5486` pass. -/
theorem node5486_first : firstCheck 5486 node5486 = true := by
  cega

/-- The fields `13` to `24` of the node `5486` pass. -/
theorem node5486_second : fieldsCheck 13 12 5486 node5486 = true := by
  cega

/-- The stored value of the node `5487`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5487 : ℕ :=
  consChunk 288 0x8000000000000000836f59268000000000000001ca0ea4267ffffffffffffffad4398392 <|
  consChunk 288 0x80000000000000004ec08e647fffffffffffffff821a47817fffffffffffffff707fcd3a <|
  consChunk 288 0x7fffffffffffffffd3ec7ded80000000000000003cf746b67fffffffffffffffbe58802c <|
  consChunk 288 0x8000000000000000180191617fffffffffffffffe9776238800000000000000031519e21 <|
  consChunk 288 0x7fffffffffffffffedaec45e7fffffffffffffffedead63d800000000000000017b10721 <|
  consChunk 288 0x7ffffffffffffffffa514a15800000000000000015b51d9580000000000000000065c4bf <|
  consChunk 288 0x7ffffffffffffffffc64f90880000000000000000cc230ff7ffffffffffffffff5ae9d57 <|
  consChunk 288 0x7ffffffffffffffff6f4dae77ffffffffffffffffd6fba327ffffffffffffffff23b4291 <|
  consChunk 288 0x800000000002517d42e178ca80000000006731235b7103887fffffffffffffffff5ef1e2 <|
  consChunk 288 0x8000000000000356090e543a8000000000000cd89af330098000000000001c0873da40d8 <|
  consChunk 288 0x80000000000008c04f7681ec8000000000000019c9d4754a80000000000001e987d49da2 <|
  consChunk 288 0x8000000000000040497c7a3d8000000000000030852540ef800000000000012297a9e3cf <|
  consChunk 288 0x800000000000000133b7333b8000000000000002cba894528000000000000002e1c96d1b <|
  consChunk 288 0x80000000000000009c7b555f80000000000000016b0379918000000000000007bd31f02c <|
  consChunk 288 0x800000000000000051f890ee80000000000000086327183e80000000000000001e1e6deb <|
  consChunk 288 0x8000000000000001b99d6315800000000000000049ff0e0c80000000000000066ed013c3 <|
  consChunk 288 0x80000000000000003be10b1d80000000000000011100beec80000000000000033b340acf <|
  0x80000000000082df6e2352ab80000000000023811490dcf180000000000000001bd37581

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5487` pass. -/
theorem node5487_first : firstCheck 5487 node5487 = true := by
  cega

/-- The fields `13` to `24` of the node `5487` pass. -/
theorem node5487_second : fieldsCheck 13 12 5487 node5487 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
