/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0208
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1760` to `1767` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1760` to `1767`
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

* `node1760` to `node1767`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1760_first`, `_second` to `node1767_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1760`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1760 : ℕ :=
  consChunk 288 0x800000000000000000797314800000000000000002e1a2d17ffffffffffffffffd6fb6ed <|
  consChunk 288 0x8000000000000000006412ad7fffffffffffffffff73e8cb7fffffffffffffffff3bc0f7 <|
  consChunk 288 0x7fffffffffffffffffc9d0ce8000000000000000003837947fffffffffffffffffb20f9a <|
  consChunk 288 0x8000000000000000001a55b47fffffffffffffffffe5e5c3800000000000000000351160 <|
  consChunk 288 0x7fffffffffffffffffebce677fffffffffffffffffe7fb2280000000000000000018bbd5 <|
  consChunk 288 0x7ffffffffffffffffffc57ab8000000000000000001949bd800000000000000000023e38 <|
  consChunk 288 0x7ffffffffffffffffffa62e58000000000000000000da5c37ffffffffffffffffff14bd1 <|
  consChunk 288 0x7ffffffffffffffffff468c47ffffffffffffffffffa57f97ffffffffffffffffff026cf <|
  consChunk 288 0x80000000000000006434ce3080000000000000005c3dfa0b800000000000000000014989 <|
  consChunk 288 0x80000000000000003631faf8800000000000000043dc0af380000000000000005b0ea734 <|
  consChunk 288 0x800000000000000003fb132d8000000000000000211a7aed80000000000000002cea3aa8 <|
  consChunk 288 0x80000000000000000c4612b18000000000000000138d56bf80000000000000001a8fa9d8 <|
  consChunk 288 0x8000000000000000004098fc800000000000000008a3f41c8000000000000000049ce149 <|
  consChunk 288 0x800000000000000002bc7135800000000000000000d1822f8000000000000000067d3096 <|
  consChunk 288 0x80000000000000000322628c8000000000000000005824c9800000000000000002f3e46b <|
  consChunk 288 0x800000000000000000a7f8528000000000000000019c8190800000000000000000979305 <|
  consChunk 288 0x8000000000000000004dfbb58000000000000000006b893e800000000000000000c9f079 <|
  0x80000000000001e6ef131789800000000000002b82bda82d80000000000000019ebd62a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1760` pass. -/
theorem node1760_first : firstCheck 1760 node1760 = true := by
  cega

/-- The fields `13` to `24` of the node `1760` pass. -/
theorem node1760_second : fieldsCheck 13 12 1760 node1760 = true := by
  cega

/-- The stored value of the node `1761`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1761 : ℕ :=
  consChunk 288 0x8000000000000000006fce8a800000000000000002c869a47ffffffffffffffffd866c4c <|
  consChunk 288 0x8000000000000000005c58f77fffffffffffffffff7cee597fffffffffffffffff46a026 <|
  consChunk 288 0x7fffffffffffffffffcf85d88000000000000000003529b57fffffffffffffffffb8a30f <|
  consChunk 288 0x80000000000000000017bd3e7fffffffffffffffffe9a43b8000000000000000002fe5ff <|
  consChunk 288 0x7fffffffffffffffffee919d7fffffffffffffffffe87b288000000000000000001576e5 <|
  consChunk 288 0x7ffffffffffffffffffe244c800000000000000000176a4f8000000000000000000337ba <|
  consChunk 288 0x7ffffffffffffffffff99dc18000000000000000000bc2af7ffffffffffffffffff194c0 <|
  consChunk 288 0x7ffffffffffffffffff519e37ffffffffffffffffff991ba7ffffffffffffffffff1632d <|
  consChunk 288 0x8000000000000000961193b68000000000000000885de736800000000000000000020275 <|
  consChunk 288 0x800000000000000054359492800000000000000068145fd380000000000000008991d572 <|
  consChunk 288 0x8000000000000000066e3791800000000000000034d6a41d800000000000000046e13d27 <|
  consChunk 288 0x800000000000000014794b3980000000000000002064351780000000000000002b748db7 <|
  consChunk 288 0x800000000000000000523a7380000000000000000e90c28a800000000000000007cd1308 <|
  consChunk 288 0x800000000000000004411f8a80000000000000000199043d80000000000000000ad95aec <|
  consChunk 288 0x800000000000000005315f698000000000000000006f679f800000000000000005428015 <|
  consChunk 288 0x800000000000000001445cb580000000000000000265a8648000000000000000012fe318 <|
  consChunk 288 0x8000000000000000004c0817800000000000000000d4a57180000000000000000113737f <|
  0x800000000000020316646096800000000000002afb12e49780000000000000019e92d7f3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1761` pass. -/
theorem node1761_first : firstCheck 1761 node1761 = true := by
  cega

/-- The fields `13` to `24` of the node `1761` pass. -/
theorem node1761_second : fieldsCheck 13 12 1761 node1761 = true := by
  cega

/-- The stored value of the node `1762`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1762 : ℕ :=
  consChunk 288 0x8000000000000000006b2e44800000000000000002b4a1327ffffffffffffffffd980f56 <|
  consChunk 288 0x8000000000000000005898367fffffffffffffffff81bd307fffffffffffffffff4ceeef <|
  consChunk 288 0x7fffffffffffffffffd1efc7800000000000000000335e267fffffffffffffffffbbb235 <|
  consChunk 288 0x800000000000000000169dd27fffffffffffffffffeb0c458000000000000000002da32a <|
  consChunk 288 0x7fffffffffffffffffef9fed7fffffffffffffffffe90b6d800000000000000000143279 <|
  consChunk 288 0x7ffffffffffffffffffea805800000000000000000167c8d800000000000000000036a47 <|
  consChunk 288 0x7ffffffffffffffffff987a58000000000000000000b0ab57ffffffffffffffffff1ebd4 <|
  consChunk 288 0x7ffffffffffffffffff57c897ffffffffffffffffff97b997ffffffffffffffffff1fc98 <|
  consChunk 288 0x80000000000000008f1ec816800000000000000080dfcee2800000000000000000022ab8 <|
  consChunk 288 0x8000000000000000531257948000000000000000655ed1898000000000000000843cd044 <|
  consChunk 288 0x80000000000000000686378a800000000000000035878ec6800000000000000046d95422 <|
  consChunk 288 0x80000000000000001566986080000000000000002190b2a080000000000000002c834482 <|
  consChunk 288 0x80000000000000000042859380000000000000000f55df7880000000000000000833e907 <|
  consChunk 288 0x80000000000000000431c233800000000000000001d7257c80000000000000000b59fa04 <|
  consChunk 288 0x8000000000000000056b5a90800000000000000000591fa7800000000000000005bc19f6 <|
  consChunk 288 0x80000000000000000176ea0b80000000000000000245ee668000000000000000016313db <|
  consChunk 288 0x8000000000000000004a1f38800000000000000000f61f89800000000000000000f09c1e <|
  0x80000000000002190b8be4fe800000000000002a6b9bb13880000000000000019ebfb4a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1762` pass. -/
theorem node1762_first : firstCheck 1762 node1762 = true := by
  cega

/-- The fields `13` to `24` of the node `1762` pass. -/
theorem node1762_second : fieldsCheck 13 12 1762 node1762 = true := by
  cega

/-- The stored value of the node `1763`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1763 : ℕ :=
  consChunk 288 0x8000000000000000006bb811800000000000000002a670617ffffffffffffffffda47df8 <|
  consChunk 288 0x80000000000000000058ee947fffffffffffffffff8235837fffffffffffffffff4e8a8e <|
  consChunk 288 0x7fffffffffffffffffd0f5c480000000000000000032de8b7fffffffffffffffffbb2222 <|
  consChunk 288 0x80000000000000000017023a7fffffffffffffffffea0c108000000000000000002e5f3c <|
  consChunk 288 0x7fffffffffffffffffeeec467fffffffffffffffffe9ac9880000000000000000014fe13 <|
  consChunk 288 0x7ffffffffffffffffffdd8fa80000000000000000016879480000000000000000002d031 <|
  consChunk 288 0x7ffffffffffffffffffa25a38000000000000000000b86e37ffffffffffffffffff25188 <|
  consChunk 288 0x7ffffffffffffffffff58e527ffffffffffffffffffa1acd7ffffffffffffffffff1ee30 <|
  consChunk 288 0x80000000000000005521cb6380000000000000004bfc656680000000000000000001bdf5 <|
  consChunk 288 0x800000000000000033ca4a0d80000000000000003e03be9880000000000000004f814392 <|
  consChunk 288 0x8000000000000000042f1f29800000000000000022ae036080000000000000002ce9d2cb <|
  consChunk 288 0x80000000000000000e50e34c80000000000000001621eae980000000000000001ce07d16 <|
  consChunk 288 0x8000000000000000001e5c5180000000000000000a55657e8000000000000000057e2926 <|
  consChunk 288 0x8000000000000000029bb78e800000000000000001590d76800000000000000007984fc6 <|
  consChunk 288 0x800000000000000003a29641800000000000000000279e32800000000000000003fdc6a7 <|
  consChunk 288 0x80000000000000000116809780000000000000000157acea80000000000000000107317b <|
  consChunk 288 0x8000000000000000004840e4800000000000000000b474868000000000000000007e43f2 <|
  0x80000000000001f95b0964f68000000000000029dbf3f89b80000000000000019efbff9d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1763` pass. -/
theorem node1763_first : firstCheck 1763 node1763 = true := by
  cega

/-- The fields `13` to `24` of the node `1763` pass. -/
theorem node1763_second : fieldsCheck 13 12 1763 node1763 = true := by
  cega

/-- The stored value of the node `1764`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1764 : ℕ :=
  consChunk 288 0x8000000000000000007076e28000000000000000029cdd857ffffffffffffffffdaca383 <|
  consChunk 288 0x8000000000000000005c9a4a7fffffffffffffffff7f24057fffffffffffffffff4c4f2d <|
  consChunk 288 0x7fffffffffffffffffcd396c800000000000000000336e457fffffffffffffffffb79e8e <|
  consChunk 288 0x80000000000000000018a2027fffffffffffffffffe7168e800000000000000000318bf4 <|
  consChunk 288 0x7fffffffffffffffffecca827fffffffffffffffffea5af1800000000000000000177785 <|
  consChunk 288 0x7ffffffffffffffffffbf69c800000000000000000175d55800000000000000000019030 <|
  consChunk 288 0x7ffffffffffffffffffb55a18000000000000000000cfde17ffffffffffffffffff2c2be <|
  consChunk 288 0x7ffffffffffffffffff55e0a7ffffffffffffffffffb4d187ffffffffffffffffff156f8 <|
  consChunk 288 0x800000000000000018172c4880000000000000001579859880000000000000000000d822 <|
  consChunk 288 0x80000000000000001059fae9800000000000000012a05a498000000000000000170861dd <|
  consChunk 288 0x80000000000000000157c19a80000000000000000c036fac80000000000000000ea2fcb0 <|
  consChunk 288 0x80000000000000000520b3c580000000000000000798f7af80000000000000000980a659 <|
  consChunk 288 0x8000000000000000000377ed800000000000000003bb36d6800000000000000001ec89f5 <|
  consChunk 288 0x800000000000000000cfe70b80000000000000000087d473800000000000000002b5fdf0 <|
  consChunk 288 0x80000000000000000154c8a780000000000000000003a1598000000000000000017b5240 <|
  consChunk 288 0x800000000000000000740a1980000000000000000060131480000000000000000068c71e <|
  consChunk 288 0x800000000000000000466ce88000000000000000004623c78000000000000000001b0d3b <|
  0x80000000000001e3654f89d880000000000000296793fb7380000000000000019e34c9d9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1764` pass. -/
theorem node1764_first : firstCheck 1764 node1764 = true := by
  cega

/-- The fields `13` to `24` of the node `1764` pass. -/
theorem node1764_second : fieldsCheck 13 12 1764 node1764 = true := by
  cega

/-- The stored value of the node `1765`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1765 : ℕ :=
  consChunk 288 0x8000000000000000007796dc800000000000000002960b417ffffffffffffffffdb23f59 <|
  consChunk 288 0x80000000000000000062291f7fffffffffffffffff7a0fc37fffffffffffffffff47e1f7 <|
  consChunk 288 0x7fffffffffffffffffc7ef2b80000000000000000034994a7fffffffffffffffffb26fb8 <|
  consChunk 288 0x8000000000000000001af33b7fffffffffffffffffe3073d80000000000000000036195c <|
  consChunk 288 0x7fffffffffffffffffe9dacc7fffffffffffffffffeb0f538000000000000000001ae309 <|
  consChunk 288 0x7ffffffffffffffffff97a1380000000000000000018a5e67ffffffffffffffffffff3e4 <|
  consChunk 288 0x7ffffffffffffffffffcd6b78000000000000000000f020f7ffffffffffffffffff33985 <|
  consChunk 288 0x7ffffffffffffffffff5080a7ffffffffffffffffffcd1317ffffffffffffffffff07240 <|
  consChunk 288 0x80000000000000000aa103f780000000000000000a91ca0a7fffffffffffffffffffaeaa <|
  consChunk 288 0x800000000000000006434e2b8000000000000000073df10a800000000000000009b03991 <|
  consChunk 288 0x800000000000000000599d3d8000000000000000047950458000000000000000053e1b9e <|
  consChunk 288 0x80000000000000000181166c8000000000000000020e4be8800000000000000002762893 <|
  consChunk 288 0x80000000000000000007fa048000000000000000010996da80000000000000000077078b <|
  consChunk 288 0x8000000000000000004ca77d80000000000000000011766a800000000000000000c60410 <|
  consChunk 288 0x8000000000000000006f34cf8000000000000000000ad4258000000000000000004b9f41 <|
  consChunk 288 0x80000000000000000017530a8000000000000000002c8e548000000000000000000b75ba <|
  consChunk 288 0x80000000000000000044a3128000000000000000000696df800000000000000000196957 <|
  0x80000000000001e727e724368000000000000028fd3e65bb80000000000000019d105a9c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1765` pass. -/
theorem node1765_first : firstCheck 1765 node1765 = true := by
  cega

/-- The fields `13` to `24` of the node `1765` pass. -/
theorem node1765_second : fieldsCheck 13 12 1765 node1765 = true := by
  cega

/-- The stored value of the node `1766`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1766 : ℕ :=
  consChunk 288 0x8000000000000000007ed0288000000000000000028fa52f7ffffffffffffffffdb77f1a <|
  consChunk 288 0x80000000000000000067ccee7fffffffffffffffff74e0de7fffffffffffffffff4350fa <|
  consChunk 288 0x7fffffffffffffffffc297d080000000000000000035ce9e7fffffffffffffffffad2f72 <|
  consChunk 288 0x8000000000000000001d49f47fffffffffffffffffdef00d8000000000000000003ab3dc <|
  consChunk 288 0x7fffffffffffffffffe6e5147fffffffffffffffffebc0cc8000000000000000001e5622 <|
  consChunk 288 0x7ffffffffffffffffff6fa9380000000000000000019f38e7ffffffffffffffffffe56fd <|
  consChunk 288 0x7ffffffffffffffffffe57ff800000000000000000110a847ffffffffffffffffff3ae77 <|
  consChunk 288 0x7ffffffffffffffffff4afc57ffffffffffffffffffe55ac7fffffffffffffffffef8a18 <|
  consChunk 288 0x8000000000000000383ac8158000000000000000349e3e3e7ffffffffffffffffffe8437 <|
  consChunk 288 0x80000000000000001e294d698000000000000000258e1ec3800000000000000032d911a8 <|
  consChunk 288 0x8000000000000000020865fc8000000000000000128b7c17800000000000000018c242f4 <|
  consChunk 288 0x80000000000000000686fd1380000000000000000a313b9580000000000000000daa6119 <|
  consChunk 288 0x800000000000000000283add8000000000000000048a0317800000000000000002586ec4 <|
  consChunk 288 0x80000000000000000181cfea80000000000000000058d8bd8000000000000000036da7f8 <|
  consChunk 288 0x800000000000000001b638b88000000000000000003768d28000000000000000016e1634 <|
  consChunk 288 0x8000000000000000004e80db800000000000000000e935d38000000000000000003d0962 <|
  consChunk 288 0x80000000000000000042e3328000000000000000002a8d248000000000000000007b9408 <|
  0x80000000000001e792c2d4298000000000000028852484b680000000000000019c7e6fcf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1766` pass. -/
theorem node1766_first : firstCheck 1766 node1766 = true := by
  cega

/-- The fields `13` to `24` of the node `1766` pass. -/
theorem node1766_second : fieldsCheck 13 12 1766 node1766 = true := by
  cega

/-- The stored value of the node `1767`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1767 : ℕ :=
  consChunk 288 0x80000000000000000083e8218000000000000000028763927ffffffffffffffffdbe838a <|
  consChunk 288 0x8000000000000000006bc1ea7fffffffffffffffff7174927fffffffffffffffff409ec5 <|
  consChunk 288 0x7fffffffffffffffffbeab6980000000000000000036806b7fffffffffffffffffa96e72 <|
  consChunk 288 0x8000000000000000001efe497fffffffffffffffffdbdcb98000000000000000003e0f6a <|
  consChunk 288 0x7fffffffffffffffffe4acc77fffffffffffffffffec669f80000000000000000020eb81 <|
  consChunk 288 0x7ffffffffffffffffff50be38000000000000000001adb0d7ffffffffffffffffffd12f8 <|
  consChunk 288 0x7fffffffffffffffffff8a828000000000000000001291637ffffffffffffffffff41a5c <|
  consChunk 288 0x7ffffffffffffffffff477e97fffffffffffffffffff8b017fffffffffffffffffeee6ea <|
  consChunk 288 0x80000000000000007ba77cb9800000000000000071496b6b7ffffffffffffffffffd99f5 <|
  consChunk 288 0x8000000000000000449c3134800000000000000054d7dfb8800000000000000070eacad3 <|
  consChunk 288 0x80000000000000000502bc2880000000000000002ad66f2b800000000000000039535471 <|
  consChunk 288 0x80000000000000001020896e800000000000000019633678800000000000000021f61319 <|
  consChunk 288 0x80000000000000000049c87680000000000000000b66136280000000000000000608f3ab <|
  consChunk 288 0x800000000000000003738e5980000000000000000123dddb80000000000000000885eb07 <|
  consChunk 288 0x800000000000000004219b4c80000000000000000064d962800000000000000003f6b08b <|
  consChunk 288 0x800000000000000000ed2f2e800000000000000001fc02ee800000000000000000d510f2 <|
  consChunk 288 0x800000000000000000412d1a800000000000000000947d57800000000000000000f18528 <|
  0x80000000000001f85952d21d8000000000000027fcb6242680000000000000019c9df8ef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1767` pass. -/
theorem node1767_first : firstCheck 1767 node1767 = true := by
  cega

/-- The fields `13` to `24` of the node `1767` pass. -/
theorem node1767_second : fieldsCheck 13 12 1767 node1767 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
