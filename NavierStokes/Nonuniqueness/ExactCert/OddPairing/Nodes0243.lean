/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0231
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1944` to `1951` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1944` to `1951`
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

* `node1944` to `node1951`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1944_first`, `_second` to `node1951_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1944`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1944 : ℕ :=
  consChunk 288 0x800000000000000000002dbf80000000000000000000552a7fffffffffffffffffffb28d <|
  consChunk 288 0x8000000000000000000026cb7fffffffffffffffffffd5327fffffffffffffffffffd0a7 <|
  consChunk 288 0x7fffffffffffffffffffe38a800000000000000000000c747fffffffffffffffffffdcb0 <|
  consChunk 288 0x800000000000000000000d6b7fffffffffffffffffffea88800000000000000000001acb <|
  consChunk 288 0x7ffffffffffffffffffff05c7fffffffffffffffffffff5380000000000000000000127f <|
  consChunk 288 0x7ffffffffffffffffffff5318000000000000000000009097ffffffffffffffffffff9c4 <|
  consChunk 288 0x800000000000000000000546800000000000000000000b1b7fffffffffffffffffffffb0 <|
  consChunk 288 0x7ffffffffffffffffffffcd98000000000000000000005cd7ffffffffffffffffffffa32 <|
  consChunk 288 0x800000000000000018df40718000000000000000199523317ffffffffffffffffffffbaa <|
  consChunk 288 0x80000000000000000f67a9d980000000000000001243a01d8000000000000000172b71a0 <|
  consChunk 288 0x800000000000000001443b5880000000000000000a91bb5e80000000000000000d7e162e <|
  consChunk 288 0x8000000000000000046b5765800000000000000006c48c76800000000000000008c7071c <|
  consChunk 288 0x8000000000000000000700d7800000000000000003327516800000000000000001b2071f <|
  consChunk 288 0x800000000000000000c66fd28000000000000000006e5e9580000000000000000257f612 <|
  consChunk 288 0x80000000000000000120759380000000000000000008e725800000000000000001402839 <|
  consChunk 288 0x80000000000000000059c0d9800000000000000000632bb680000000000000000054711d <|
  consChunk 288 0x8000000000000000000004ee80000000000000000039bad280000000000000000021b8a2 <|
  0x8000000000000001300691968000000000000001931c76b38000000000000000000134af

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1944` pass. -/
theorem node1944_first : firstCheck 1944 node1944 = true := by
  cega

/-- The fields `13` to `24` of the node `1944` pass. -/
theorem node1944_second : fieldsCheck 13 12 1944 node1944 = true := by
  cega

/-- The stored value of the node `1945`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1945 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffffe48000000000000000000022dc7fffffffffffffffffffe166 <|
  consChunk 288 0x8000000000000000000002557ffffffffffffffffffffbe07ffffffffffffffffffffa81 <|
  consChunk 288 0x80000000000000000000019f8000000000000000000000f27ffffffffffffffffffffd0c <|
  consChunk 288 0x7fffffffffffffffffffffed7ffffffffffffffffffffffc800000000000000000000023 <|
  consChunk 288 0x8000000000000000000000057ffffffffffffffffffffec180000000000000000000001d <|
  consChunk 288 0x8000000000000000000000f58000000000000000000000648000000000000000000000e0 <|
  consChunk 288 0x7fffffffffffffffffffff0680000000000000000000005c7fffffffffffffffffffff30 <|
  consChunk 288 0x7fffffffffffffffffffffaa7fffffffffffffffffffff7b800000000000000000000003 <|
  consChunk 288 0x8000000000000000046b88b280000000000000000993a1478000000000000000000000d3 <|
  consChunk 288 0x800000000000000002569802800000000000000002e42dc7800000000000000003f6283e <|
  consChunk 288 0x8000000000000000002fbbef8000000000000000018a90b4800000000000000001efbd0d <|
  consChunk 288 0x8000000000000000008a839f800000000000000000cf47368000000000000000011d8081 <|
  consChunk 288 0x80000000000000000002fce78000000000000000005fd1af800000000000000000315160 <|
  consChunk 288 0x8000000000000000001dfa9a800000000000000000080b99800000000000000000481dde <|
  consChunk 288 0x800000000000000000260c7280000000000000000003f44f8000000000000000001e54fc <|
  consChunk 288 0x800000000000000000080f3f800000000000000000120bbd800000000000000000058b66 <|
  consChunk 288 0x8000000000000000000004798000000000000000000455df800000000000000000093003 <|
  0x800000000000000108c39d5680000000000000012fbeb21f800000000000000000012715

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1945` pass. -/
theorem node1945_first : firstCheck 1945 node1945 = true := by
  cega

/-- The fields `13` to `24` of the node `1945` pass. -/
theorem node1945_second : fieldsCheck 13 12 1945 node1945 = true := by
  cega

/-- The stored value of the node `1946`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1946 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffd8007ffffffffffffffffffff6df800000000000000000000a4e <|
  consChunk 288 0x7fffffffffffffffffffe298800000000000000000001d8d800000000000000000001ef6 <|
  consChunk 288 0x800000000000000000001bc87ffffffffffffffffffff6ec800000000000000000001939 <|
  consChunk 288 0x7ffffffffffffffffffff4328000000000000000000012a67fffffffffffffffffffe8f0 <|
  consChunk 288 0x800000000000000000000da57ffffffffffffffffffffe437ffffffffffffffffffff01d <|
  consChunk 288 0x800000000000000000000b307ffffffffffffffffffff8dd80000000000000000000070d <|
  consChunk 288 0x7ffffffffffffffffffff9987ffffffffffffffffffff7017ffffffffffffffffffffec3 <|
  consChunk 288 0x80000000000000000000021e7ffffffffffffffffffff9fd800000000000000000000512 <|
  consChunk 288 0x80000000000000002d32e49680000000000000002e89a51080000000000000000000054e <|
  consChunk 288 0x80000000000000001830c19880000000000000001e78ad528000000000000000291a0306 <|
  consChunk 288 0x800000000000000001cf291d80000000000000000e96a432800000000000000013f652e9 <|
  consChunk 288 0x8000000000000000056234ed800000000000000008a744ea80000000000000000bdffed2 <|
  consChunk 288 0x8000000000000000001d901e800000000000000003c8fd6380000000000000000209e35d <|
  consChunk 288 0x8000000000000000013976888000000000000000005a0b83800000000000000002d919f9 <|
  consChunk 288 0x8000000000000000015eaa5c800000000000000000286e9480000000000000000149aff3 <|
  consChunk 288 0x80000000000000000046c55e800000000000000000ba7be180000000000000000040c02f <|
  consChunk 288 0x80000000000000000000040d8000000000000000002f2c628000000000000000005bece1 <|
  0x80000000000000013e190f90800000000000000153fd16eb8000000000000000000119e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1946` pass. -/
theorem node1946_first : firstCheck 1946 node1946 = true := by
  cega

/-- The fields `13` to `24` of the node `1946` pass. -/
theorem node1946_second : fieldsCheck 13 12 1946 node1946 = true := by
  cega

/-- The stored value of the node `1947`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1947 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffbdc57fffffffffffffffffffd90b8000000000000000000025f6 <|
  consChunk 288 0x7fffffffffffffffffffcdae8000000000000000000033cb800000000000000000003715 <|
  consChunk 288 0x800000000000000000002cee7ffffffffffffffffffff04d800000000000000000002bcf <|
  consChunk 288 0x7fffffffffffffffffffec80800000000000000000001ee87fffffffffffffffffffd9af <|
  consChunk 288 0x8000000000000000000016987ffffffffffffffffffffdf97fffffffffffffffffffe59a <|
  consChunk 288 0x8000000000000000000011e27ffffffffffffffffffff3e8800000000000000000000b13 <|
  consChunk 288 0x7ffffffffffffffffffff60f7ffffffffffffffffffff0d97ffffffffffffffffffffe81 <|
  consChunk 288 0x8000000000000000000003be7ffffffffffffffffffff666800000000000000000000867 <|
  consChunk 288 0x8000000000000000715e92c6800000000000000069c69efb80000000000000000000083b <|
  consChunk 288 0x80000000000000003ec6483e80000000000000004e18b40d800000000000000067c31356 <|
  consChunk 288 0x800000000000000004caa336800000000000000026d063818000000000000000348ec508 <|
  consChunk 288 0x80000000000000000ee7d9e3800000000000000017c5560c800000000000000020204ad7 <|
  consChunk 288 0x80000000000000000040d07480000000000000000a955fef800000000000000005b27ea3 <|
  consChunk 288 0x8000000000000000032d32df800000000000000001202750800000000000000007e6dd15 <|
  consChunk 288 0x800000000000000003c4eebd8000000000000000005838e2800000000000000003c8e0c4 <|
  consChunk 288 0x800000000000000000e1690e800000000000000001d0b86c800000000000000000d4dfad <|
  consChunk 288 0x8000000000000000000003aa80000000000000000096c3a2800000000000000000d53f7b <|
  0x8000000000000001b471daeb8000000000000001ab0945b5800000000000000000010d27

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1947` pass. -/
theorem node1947_first : firstCheck 1947 node1947 = true := by
  cega

/-- The fields `13` to `24` of the node `1947` pass. -/
theorem node1947_second : fieldsCheck 13 12 1947 node1947 = true := by
  cega

/-- The stored value of the node `1948`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1948 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffb5537fffffffffffffffffffcd94800000000000000000003074 <|
  consChunk 288 0x7fffffffffffffffffffc6dc800000000000000000003b25800000000000000000003f26 <|
  consChunk 288 0x80000000000000000000325b7fffffffffffffffffffee1b8000000000000000000031e5 <|
  consChunk 288 0x7fffffffffffffffffffea0e8000000000000000000022d17fffffffffffffffffffd4c9 <|
  consChunk 288 0x8000000000000000000019737ffffffffffffffffffffdf47fffffffffffffffffffe23c <|
  consChunk 288 0x8000000000000000000013f97ffffffffffffffffffff24c800000000000000000000c4e <|
  consChunk 288 0x7ffffffffffffffffffff4fd7fffffffffffffffffffeedf7ffffffffffffffffffffe79 <|
  consChunk 288 0x8000000000000000000004497ffffffffffffffffffff54b80000000000000000000097a <|
  consChunk 288 0x800000000000000098bfe59080000000000000008a85a31a80000000000000000000091f <|
  consChunk 288 0x8000000000000000564fb64a80000000000000006a87cc8780000000000000008c4f6788 <|
  consChunk 288 0x800000000000000006ad70df80000000000000003646db3f800000000000000048e1e562 <|
  consChunk 288 0x800000000000000015463902800000000000000021b8cfc680000000000000002d327806 <|
  consChunk 288 0x8000000000000000004fb98e80000000000000000f2d8e24800000000000000008289c30 <|
  consChunk 288 0x8000000000000000045d9138800000000000000001b7d07880000000000000000b492587 <|
  consChunk 288 0x8000000000000000055f989d8000000000000000006bf30e8000000000000000058e90a8 <|
  consChunk 288 0x800000000000000001593bed8000000000000000026f73068000000000000000014872dd <|
  consChunk 288 0x80000000000000000000034f800000000000000000e61263800000000000000001111176 <|
  0x8000000000000001f65605538000000000000001da4dd0418000000000000000000100cd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1948` pass. -/
theorem node1948_first : firstCheck 1948 node1948 = true := by
  cega

/-- The fields `13` to `24` of the node `1948` pass. -/
theorem node1948_second : fieldsCheck 13 12 1948 node1948 = true := by
  cega

/-- The stored value of the node `1949`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1949 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffbead7fffffffffffffffffffd47b8000000000000000000029ca <|
  consChunk 288 0x7fffffffffffffffffffce22800000000000000000003399800000000000000000003726 <|
  consChunk 288 0x800000000000000000002c0f7ffffffffffffffffffff056800000000000000000002b7c <|
  consChunk 288 0x7fffffffffffffffffffecd8800000000000000000001e637fffffffffffffffffffda3d <|
  consChunk 288 0x8000000000000000000016387ffffffffffffffffffffe327fffffffffffffffffffe603 <|
  consChunk 288 0x8000000000000000000011757ffffffffffffffffffff407800000000000000000000abe <|
  consChunk 288 0x7ffffffffffffffffffff6607ffffffffffffffffffff1107ffffffffffffffffffffea9 <|
  consChunk 288 0x8000000000000000000003bf7ffffffffffffffffffff6aa80000000000000000000084c <|
  consChunk 288 0x80000000000000008304c1248000000000000000760fc08b8000000000000000000007fd <|
  consChunk 288 0x80000000000000004b8f420280000000000000005c792727800000000000000078c59b06 <|
  consChunk 288 0x800000000000000005eae669800000000000000030621a38800000000000000040557d0f <|
  consChunk 288 0x8000000000000000134d55ce80000000000000001e610af28000000000000000286132dd <|
  consChunk 288 0x8000000000000000003e0baa80000000000000000dd38e0180000000000000000769a665 <|
  consChunk 288 0x800000000000000003d178e0800000000000000001a5966a80000000000000000a3e183b <|
  consChunk 288 0x800000000000000004e0bbf980000000000000000053608180000000000000000528faf4 <|
  consChunk 288 0x8000000000000000014d4134800000000000000002146b7c8000000000000000013d6ecf <|
  consChunk 288 0x8000000000000000000002fc800000000000000000dc5380800000000000000000de4283 <|
  0x800000000000000203a4d6448000000000000001d954772e80000000000000000000f4d9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1949` pass. -/
theorem node1949_first : firstCheck 1949 node1949 = true := by
  cega

/-- The fields `13` to `24` of the node `1949` pass. -/
theorem node1949_second : fieldsCheck 13 12 1949 node1949 = true := by
  cega

/-- The stored value of the node `1950`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1950 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffd60f7fffffffffffffffffffe9ec800000000000000000001592 <|
  consChunk 288 0x7fffffffffffffffffffe08480000000000000000000204f800000000000000000002278 <|
  consChunk 288 0x800000000000000000001c897ffffffffffffffffffff610800000000000000000001b38 <|
  consChunk 288 0x7ffffffffffffffffffff3c18000000000000000000013637fffffffffffffffffffe7d9 <|
  consChunk 288 0x800000000000000000000e307ffffffffffffffffffffea57fffffffffffffffffffef6b <|
  consChunk 288 0x800000000000000000000b537ffffffffffffffffffff8668000000000000000000006ff <|
  consChunk 288 0x7ffffffffffffffffffff9b17ffffffffffffffffffff68b7fffffffffffffffffffff04 <|
  consChunk 288 0x8000000000000000000002597ffffffffffffffffffff9fb800000000000000000000556 <|
  consChunk 288 0x80000000000000004237e55f80000000000000003d90c3c4800000000000000000000543 <|
  consChunk 288 0x80000000000000002792900a80000000000000002fa7d2fc80000000000000003d676aaf <|
  consChunk 288 0x800000000000000003239d2480000000000000001a3008de80000000000000002223b323 <|
  consChunk 288 0x80000000000000000ab06677800000000000000010943b2f800000000000000015b34a35 <|
  consChunk 288 0x8000000000000000001a5c88800000000000000007b22e8a800000000000000004180e17 <|
  consChunk 288 0x800000000000000001fe6315800000000000000000fa040e800000000000000005ab8475 <|
  consChunk 288 0x800000000000000002b6b16780000000000000000022c250800000000000000002f04741 <|
  consChunk 288 0x800000000000000000c95e6e8000000000000000010b3e38800000000000000000be09f5 <|
  consChunk 288 0x8000000000000000000002af80000000000000000081ffd480000000000000000066fbac <|
  0x8000000000000001a3ee17dc80000000000000019e76adfd80000000000000000000e948

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1950` pass. -/
theorem node1950_first : firstCheck 1950 node1950 = true := by
  cega

/-- The fields `13` to `24` of the node `1950` pass. -/
theorem node1950_second : fieldsCheck 13 12 1950 node1950 = true := by
  cega

/-- The stored value of the node `1951`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1951 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffff50a8000000000000000000007577ffffffffffffffffffff9ee <|
  consChunk 288 0x7ffffffffffffffffffff8eb8000000000000000000006a68000000000000000000006e7 <|
  consChunk 288 0x8000000000000000000008067ffffffffffffffffffffdaf80000000000000000000059e <|
  consChunk 288 0x7ffffffffffffffffffffce48000000000000000000004d57ffffffffffffffffffff9df <|
  consChunk 288 0x8000000000000000000003917fffffffffffffffffffff337ffffffffffffffffffffbdf <|
  consChunk 288 0x80000000000000000000033b7ffffffffffffffffffffe33800000000000000000000213 <|
  consChunk 288 0x7ffffffffffffffffffffe0d7ffffffffffffffffffffdcd7fffffffffffffffffffff75 <|
  consChunk 288 0x80000000000000000000007c7ffffffffffffffffffffe58800000000000000000000169 <|
  consChunk 288 0x80000000000000000bd40a8b80000000000000000fc743a68000000000000000000001ad <|
  consChunk 288 0x8000000000000000082c4a948000000000000000091da7d280000000000000000b3c1a05 <|
  consChunk 288 0x800000000000000000a084188000000000000000062aa53480000000000000000756dc85 <|
  consChunk 288 0x80000000000000000298eb2a800000000000000003c15448800000000000000004933fd9 <|
  consChunk 288 0x80000000000000000002145c800000000000000001e2444e800000000000000000f380dd <|
  consChunk 288 0x80000000000000000066d25580000000000000000043669d8000000000000000015e4678 <|
  consChunk 288 0x800000000000000000af5b59800000000000000000022a5e800000000000000000bc4240 <|
  consChunk 288 0x8000000000000000003be6998000000000000000002ed85280000000000000000033de7a <|
  consChunk 288 0x8000000000000000000002698000000000000000002198468000000000000000000de00f <|
  0x8000000000000001788638ed80000000000000019da222ee80000000000000000000de1a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1951` pass. -/
theorem node1951_first : firstCheck 1951 node1951 = true := by
  cega

/-- The fields `13` to `24` of the node `1951` pass. -/
theorem node1951_second : fieldsCheck 13 12 1951 node1951 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
