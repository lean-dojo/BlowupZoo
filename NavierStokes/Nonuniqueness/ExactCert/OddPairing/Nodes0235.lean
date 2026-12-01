/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0223
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1880` to `1887` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1880` to `1887`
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

* `node1880` to `node1887`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1880_first`, `_second` to `node1887_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1880`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1880 : ℕ :=
  consChunk 288 0x80000000000000000000139b8000000000000000000a8b3f7ffffffffffffffffff6b606 <|
  consChunk 288 0x80000000000000000000366d7fffffffffffffffffff33417ffffffffffffffffffe6d29 <|
  consChunk 288 0x8000000000000000000064c080000000000000000000715c7ffffffffffffffffffff00a <|
  consChunk 288 0x7fffffffffffffffffffe1ac800000000000000000006b7a7fffffffffffffffffffca59 <|
  consChunk 288 0x800000000000000000004a757fffffffffffffffffff91867fffffffffffffffffffade0 <|
  consChunk 288 0x800000000000000000006dd9800000000000000000001120800000000000000000005657 <|
  consChunk 288 0x7fffffffffffffffffffa3ea7fffffffffffffffffffcff87fffffffffffffffffffba79 <|
  consChunk 288 0x7fffffffffffffffffffeb6f7fffffffffffffffffffa7e87ffffffffffffffffffffbd5 <|
  consChunk 288 0x80000000000000005f9b2b998000000000000000586a2fb2800000000000000000003f76 <|
  consChunk 288 0x80000000000000003484a1458000000000000000417357a5800000000000000057457c86 <|
  consChunk 288 0x800000000000000003f2dda480000000000000002063022580000000000000002bd12e82 <|
  consChunk 288 0x80000000000000000c45d4c280000000000000001389880f80000000000000001a6ee5a6 <|
  consChunk 288 0x8000000000000000003959fc800000000000000008afbc47800000000000000004a8143d <|
  consChunk 288 0x800000000000000002a78130800000000000000000e321d48000000000000000067f81c8 <|
  consChunk 288 0x8000000000000000031e469f8000000000000000004e165b8000000000000000030df6d7 <|
  consChunk 288 0x800000000000000000b3e3ab800000000000000001888c70800000000000000000a6a0fe <|
  consChunk 288 0x8000000000000000000154ca80000000000000000075edcf800000000000000000b8c506 <|
  0x80000000000001d3d3e4ebf3800000000000000676b09e15800000000000000171ad087a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1880` pass. -/
theorem node1880_first : firstCheck 1880 node1880 = true := by
  cega

/-- The fields `13` to `24` of the node `1880` pass. -/
theorem node1880_second : fieldsCheck 13 12 1880 node1880 = true := by
  cega

/-- The stored value of the node `1881`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1881 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff50c88000000000000000000946d17ffffffffffffffffff7dd76 <|
  consChunk 288 0x7fffffffffffffffffff9ad97fffffffffffffffffffde887fffffffffffffffffff2edf <|
  consChunk 288 0x80000000000000000000dfc8800000000000000000003bab800000000000000000007834 <|
  consChunk 288 0x7fffffffffffffffffffaa4880000000000000000000c0fa7fffffffffffffffffff5c39 <|
  consChunk 288 0x8000000000000000000089187fffffffffffffffffff93c17fffffffffffffffffff6415 <|
  consChunk 288 0x800000000000000000009ac77fffffffffffffffffffebf4800000000000000000007086 <|
  consChunk 288 0x7fffffffffffffffffff8d867fffffffffffffffffffa4fc7fffffffffffffffffffbb53 <|
  consChunk 288 0x7ffffffffffffffffffff8347fffffffffffffffffff913b8000000000000000000014ac <|
  consChunk 288 0x800000000000000094849658800000000000000086fed8aa8000000000000000000052a0 <|
  consChunk 288 0x80000000000000005392e91a8000000000000000674297488000000000000000884936e5 <|
  consChunk 288 0x8000000000000000066ccaca80000000000000003474ba2c800000000000000046707a11 <|
  consChunk 288 0x8000000000000000146f6bda8000000000000000206082ed80000000000000002b6f1464 <|
  consChunk 288 0x8000000000000000004fa52380000000000000000e8ed99b800000000000000007d07992 <|
  consChunk 288 0x80000000000000000439a1e88000000000000000019ee61680000000000000000ad5cd96 <|
  consChunk 288 0x8000000000000000052bde268000000000000000006be5748000000000000000054abb0f <|
  consChunk 288 0x800000000000000001470bf08000000000000000025ed5e680000000000000000134fe02 <|
  consChunk 288 0x8000000000000000000144e7800000000000000000d86db08000000000000000010d6606 <|
  0x80000000000001f954a0f4d8800000000000000665e35d4c80000000000000016cc2dc3c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1881` pass. -/
theorem node1881_first : firstCheck 1881 node1881 = true := by
  cega

/-- The fields `13` to `24` of the node `1881` pass. -/
theorem node1881_second : fieldsCheck 13 12 1881 node1881 = true := by
  cega

/-- The stored value of the node `1882`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1882 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff38bd80000000000000000008b5567ffffffffffffffffff85dc9 <|
  consChunk 288 0x7fffffffffffffffffff86727ffffffffffffffffffffac77fffffffffffffffffff5615 <|
  consChunk 288 0x80000000000000000000ea8280000000000000000000308f800000000000000000008899 <|
  consChunk 288 0x7fffffffffffffffffffa51880000000000000000000c6a57fffffffffffffffffff513f <|
  consChunk 288 0x800000000000000000008d757fffffffffffffffffff98617fffffffffffffffffff5ea8 <|
  consChunk 288 0x800000000000000000009bb97fffffffffffffffffffe6e2800000000000000000007015 <|
  consChunk 288 0x7fffffffffffffffffff8e977fffffffffffffffffffa1ea7fffffffffffffffffffbe2e <|
  consChunk 288 0x7ffffffffffffffffffffa8b7fffffffffffffffffff922b8000000000000000000017da <|
  consChunk 288 0x800000000000000090048550800000000000000081be164a800000000000000000005270 <|
  consChunk 288 0x800000000000000052cd7ab580000000000000006574ad3c800000000000000084c34350 <|
  consChunk 288 0x800000000000000006783004800000000000000034e4e389800000000000000046630e3e <|
  consChunk 288 0x800000000000000015048c85800000000000000021185bc880000000000000002c0c8c97 <|
  consChunk 288 0x80000000000000000045b51c80000000000000000f0a9b268000000000000000080ff8bd <|
  consChunk 288 0x8000000000000000042f141d800000000000000001c5f5c980000000000000000b267e9f <|
  consChunk 288 0x80000000000000000550cd588000000000000000005dc52f80000000000000000596e063 <|
  consChunk 288 0x800000000000000001673bff8000000000000000024a21068000000000000000015536c2 <|
  consChunk 288 0x8000000000000000000135a4800000000000000000ed2acb800000000000000000f72b70 <|
  0x800000000000020ce48d142180000000000000064b07d31080000000000000016a21ad74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1882` pass. -/
theorem node1882_first : firstCheck 1882 node1882 = true := by
  cega

/-- The fields `13` to `24` of the node `1882` pass. -/
theorem node1882_second : fieldsCheck 13 12 1882 node1882 = true := by
  cega

/-- The stored value of the node `1883`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1883 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffc2df80000000000000000008ce117ffffffffffffffffff83f6d <|
  consChunk 288 0x7ffffffffffffffffffff26e7fffffffffffffffffff8f2a7ffffffffffffffffffeea7a <|
  consChunk 288 0x800000000000000000008a9a800000000000000000004deb800000000000000000002736 <|
  consChunk 288 0x7fffffffffffffffffffcf8a8000000000000000000080827fffffffffffffffffffa475 <|
  consChunk 288 0x800000000000000000005a797fffffffffffffffffff9f467fffffffffffffffffff9a2f <|
  consChunk 288 0x8000000000000000000072e880000000000000000000004d800000000000000000005663 <|
  consChunk 288 0x7fffffffffffffffffffa5e87fffffffffffffffffffc4c27fffffffffffffffffffc2ef <|
  consChunk 288 0x7ffffffffffffffffffff2f87fffffffffffffffffffa985800000000000000000000673 <|
  consChunk 288 0x800000000000000055de3dd080000000000000004d11fb47800000000000000000003fe0 <|
  consChunk 288 0x800000000000000032ee57cf80000000000000003d96a26a80000000000000004fab697d <|
  consChunk 288 0x8000000000000000040b773c8000000000000000216fd23d80000000000000002bca12b9 <|
  consChunk 288 0x80000000000000000d93643880000000000000001523007e80000000000000001bcaf085 <|
  consChunk 288 0x80000000000000000023b724800000000000000009c376da800000000000000005347588 <|
  consChunk 288 0x80000000000000000291756080000000000000000138c61180000000000000000733aa8c <|
  consChunk 288 0x8000000000000000037178178000000000000000002f575d800000000000000003b5a162 <|
  consChunk 288 0x800000000000000000fadd2d8000000000000000015bbe86800000000000000000ed363b <|
  consChunk 288 0x8000000000000000000126fb800000000000000000a33676800000000000000000888e13 <|
  0x80000000000001e8d65e59bd800000000000000625b49ffa800000000000000169f26e3d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1883` pass. -/
theorem node1883_first : firstCheck 1883 node1883 = true := by
  cega

/-- The fields `13` to `24` of the node `1883` pass. -/
theorem node1883_second : fieldsCheck 13 12 1883 node1883 = true := by
  cega

/-- The stored value of the node `1884`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1884 : ℕ :=
  consChunk 288 0x80000000000000000000c4538000000000000000000965507ffffffffffffffffff7ab6d <|
  consChunk 288 0x80000000000000000000bcea7ffffffffffffffffffebf7c7ffffffffffffffffffe129a <|
  consChunk 288 0x7fffffffffffffffffffdc4e8000000000000000000089217fffffffffffffffffff7215 <|
  consChunk 288 0x800000000000000000001cfa8000000000000000000002a4800000000000000000003cf9 <|
  consChunk 288 0x7ffffffffffffffffffffecb7fffffffffffffffffffa7cc80000000000000000000057d <|
  consChunk 288 0x800000000000000000002b68800000000000000000003027800000000000000000002a2e <|
  consChunk 288 0x7fffffffffffffffffffcd8980000000000000000000037c7fffffffffffffffffffc90f <|
  consChunk 288 0x7fffffffffffffffffffe4177fffffffffffffffffffd1507fffffffffffffffffffe5e6 <|
  consChunk 288 0x8000000000000000162e8fc880000000000000001497b91d800000000000000000001fd0 <|
  consChunk 288 0x80000000000000000e6f11b2800000000000000010b0fc0a800000000000000014f63496 <|
  consChunk 288 0x8000000000000000012715f180000000000000000a50bb2380000000000000000cc22c50 <|
  consChunk 288 0x80000000000000000450921980000000000000000670d659800000000000000008211083 <|
  consChunk 288 0x80000000000000000005a88d8000000000000000032017378000000000000000019de2d2 <|
  consChunk 288 0x800000000000000000b7ec0e8000000000000000006cfbd080000000000000000247d281 <|
  consChunk 288 0x8000000000000000011e6e4380000000000000000006dc7e80000000000000000137c1ff <|
  consChunk 288 0x8000000000000000005ce89880000000000000000058f46f800000000000000000539d93 <|
  consChunk 288 0x8000000000000000000118e880000000000000000037e6c28000000000000000001d1e2f <|
  0x80000000000001c6387d4b4480000000000000060873e68280000000000000016801fdd6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1884` pass. -/
theorem node1884_first : firstCheck 1884 node1884 = true := by
  cega

/-- The fields `13` to `24` of the node `1884` pass. -/
theorem node1884_second : fieldsCheck 13 12 1884 node1884 = true := by
  cega

/-- The stored value of the node `1885`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1885 : ℕ :=
  consChunk 288 0x80000000000000000001face8000000000000000000a37707ffffffffffffffffff6e121 <|
  consChunk 288 0x80000000000000000001b1737ffffffffffffffffffdc3237ffffffffffffffffffd0a26 <|
  consChunk 288 0x7fffffffffffffffffff0b4880000000000000000000d1c37ffffffffffffffffffe97b4 <|
  consChunk 288 0x8000000000000000000079e37fffffffffffffffffff6c1e80000000000000000000f445 <|
  consChunk 288 0x7fffffffffffffffffff91197fffffffffffffffffffb0f48000000000000000000085fa <|
  consChunk 288 0x7fffffffffffffffffffd6608000000000000000000069fe7ffffffffffffffffffff5dd <|
  consChunk 288 0x7ffffffffffffffffffffc4f800000000000000000004e927fffffffffffffffffffcfb9 <|
  consChunk 288 0x7fffffffffffffffffffd1f080000000000000000000004f7fffffffffffffffffffbe9a <|
  consChunk 288 0x800000000000000005bce4cb8000000000000000072305177ffffffffffffffffffff9ce <|
  consChunk 288 0x800000000000000003ab1e6280000000000000000404de908000000000000000055190c2 <|
  consChunk 288 0x8000000000000000002ee4cc800000000000000002d534aa8000000000000000031ec9e0 <|
  consChunk 288 0x800000000000000000f5167b8000000000000000013a168b8000000000000000015b7cc4 <|
  consChunk 288 0x800000000000000000044e9d800000000000000000a9587c80000000000000000047cd59 <|
  consChunk 288 0x8000000000000000002bd6f48000000000000000000c07bd8000000000000000007d11a7 <|
  consChunk 288 0x80000000000000000048e5f180000000000000000005b923800000000000000000300a94 <|
  consChunk 288 0x800000000000000000116faf8000000000000000001846f6800000000000000000080bbb <|
  consChunk 288 0x800000000000000000010b65800000000000000000041f268000000000000000000e072f <|
  0x80000000000001cb53885718800000000000000608b9d3fc80000000000000015f4b4641

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1885` pass. -/
theorem node1885_first : firstCheck 1885 node1885 = true := by
  cega

/-- The fields `13` to `24` of the node `1885` pass. -/
theorem node1885_second : fieldsCheck 13 12 1885 node1885 = true := by
  cega

/-- The stored value of the node `1886`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1886 : ℕ :=
  consChunk 288 0x800000000000000000031bf78000000000000000000af8847ffffffffffffffffff62783 <|
  consChunk 288 0x8000000000000000000295367ffffffffffffffffffcd8407ffffffffffffffffffc1419 <|
  consChunk 288 0x7ffffffffffffffffffe487f80000000000000000001155a7ffffffffffffffffffdcc39 <|
  consChunk 288 0x80000000000000000000d0667ffffffffffffffffffedfc6800000000000000000019f23 <|
  consChunk 288 0x7fffffffffffffffffff2ad27fffffffffffffffffffb99e80000000000000000000fdcf <|
  consChunk 288 0x7fffffffffffffffffff870a800000000000000000009fda7fffffffffffffffffffc517 <|
  consChunk 288 0x8000000000000000000027f38000000000000000000094987fffffffffffffffffffd602 <|
  consChunk 288 0x7fffffffffffffffffffc10a800000000000000000002c2b7fffffffffffffffffff99fb <|
  consChunk 288 0x8000000000000000326d86dc80000000000000003018dbe47fffffffffffffffffffd651 <|
  consChunk 288 0x80000000000000001bcad10380000000000000002249f72680000000000000002df6cfc2 <|
  consChunk 288 0x800000000000000001f15bf4800000000000000011657ecb80000000000000001712333b <|
  consChunk 288 0x8000000000000000065b154a800000000000000009e57ff080000000000000000d274b94 <|
  consChunk 288 0x80000000000000000020d3fa80000000000000000476580e80000000000000000252512e <|
  consChunk 288 0x80000000000000000163e66d80000000000000000067053180000000000000000358a2b9 <|
  consChunk 288 0x800000000000000001a740418000000000000000002cf9c18000000000000000017c611c <|
  consChunk 288 0x8000000000000000005837b0800000000000000000d0716b80000000000000000049948b <|
  consChunk 288 0x80000000000000000000fe6e80000000000000000032df84800000000000000000687ef9 <|
  0x80000000000001cbb4797af78000000000000005f9cc19f080000000000000015a21a8f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1886` pass. -/
theorem node1886_first : firstCheck 1886 node1886 = true := by
  cega

/-- The fields `13` to `24` of the node `1886` pass. -/
theorem node1886_second : fieldsCheck 13 12 1886 node1886 = true := by
  cega

/-- The stored value of the node `1887`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1887 : ℕ :=
  consChunk 288 0x80000000000000000003e5d68000000000000000000b65157ffffffffffffffffff5bd87 <|
  consChunk 288 0x8000000000000000000333fd7ffffffffffffffffffc35fa7ffffffffffffffffffb6bed <|
  consChunk 288 0x7ffffffffffffffffffdbf658000000000000000000143847ffffffffffffffffffd3df5 <|
  consChunk 288 0x800000000000000000010d1b7ffffffffffffffffffe7c8a800000000000000000021735 <|
  consChunk 288 0x7ffffffffffffffffffee2887fffffffffffffffffffc0c980000000000000000001527f <|
  consChunk 288 0x7fffffffffffffffffff4e7880000000000000000000c5567fffffffffffffffffffa230 <|
  consChunk 288 0x80000000000000000000475880000000000000000000c6167fffffffffffffffffffdb18 <|
  consChunk 288 0x7fffffffffffffffffffb56b800000000000000000004bb67fffffffffffffffffff8069 <|
  consChunk 288 0x800000000000000077bb2f6980000000000000006dfc67397fffffffffffffffffffbcdf <|
  consChunk 288 0x800000000000000043268b8e800000000000000052c943dd80000000000000006db161fe <|
  consChunk 288 0x800000000000000004fcec7080000000000000002a2e7c458000000000000000385d4e74 <|
  consChunk 288 0x8000000000000000101ef9b7800000000000000019616b71800000000000000021deb449 <|
  consChunk 288 0x80000000000000000043d05880000000000000000b6fd5b2800000000000000006132e4b <|
  consChunk 288 0x800000000000000003618ca980000000000000000133939a800000000000000008877885 <|
  consChunk 288 0x8000000000000000041d3c128000000000000000005c70838000000000000000040dcd39 <|
  consChunk 288 0x800000000000000000f7c88d800000000000000001eaf8a7800000000000000000e28f14 <|
  consChunk 288 0x80000000000000000000f1fd8000000000000000009dbc05800000000000000000e2b853 <|
  0x80000000000001e886e82fc58000000000000005d5d46555800000000000000159d058ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1887` pass. -/
theorem node1887_first : firstCheck 1887 node1887 = true := by
  cega

/-- The fields `13` to `24` of the node `1887` pass. -/
theorem node1887_second : fieldsCheck 13 12 1887 node1887 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
