/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0706
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5744` to `5751` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5744` to `5751`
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

* `node5744` to `node5751`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5744_first`, `_second` to `node5751_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5744`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5744 : ℕ :=
  consChunk 288 0x800000000000000001a7b288800000000000000004f5b0667fffffffffffffffefcc7182 <|
  consChunk 288 0x800000000000000000fa40727ffffffffffffffffe7811cb7ffffffffffffffffe5106cd <|
  consChunk 288 0x7fffffffffffffffff6d58b7800000000000000000bbc9077fffffffffffffffff2b87ad <|
  consChunk 288 0x8000000000000000004ee7677fffffffffffffffffaef229800000000000000000a230e3 <|
  consChunk 288 0x7fffffffffffffffffbf40387fffffffffffffffffcda0ed80000000000000000052ad60 <|
  consChunk 288 0x7fffffffffffffffffe611828000000000000000004468047ffffffffffffffffffb7fba <|
  consChunk 288 0x7ffffffffffffffffffa9aa28000000000000000002d493a7fffffffffffffffffe3a8da <|
  consChunk 288 0x7fffffffffffffffffe45b8f7ffffffffffffffffffe73017fffffffffffffffffd4633d <|
  consChunk 288 0x80000000000060c4caa0e7fd800000000011ec10fb07d6be7ffffffffffffffffff9eb1f <|
  consChunk 288 0x80000000000000bbe6136c3b80000000000001cd4824ef3b80000000000005aafc288fe6 <|
  consChunk 288 0x8000000000000196748e527380000000000000012ba16c25800000000000003a1d19036e <|
  consChunk 288 0x8000000000000007a2cef981800000000000000c014bcb7d8000000000000025dd6aa043 <|
  consChunk 288 0x800000000000000004f5eaed8000000000000000fb67b6468000000000000000d2f384a7 <|
  consChunk 288 0x80000000000000004047f92a80000000000000004d99b8ff80000000000000009911d19b <|
  consChunk 288 0x8000000000000000074adc788000000000000000ffd98c2280000000000000001053a4be <|
  consChunk 288 0x80000000000000004658bcd180000000000000001eb45d5680000000000000013b4139aa <|
  consChunk 288 0x800000000000000000a7d37680000000000000002eae087e8000000000000000564744b7 <|
  0x800000000000501cf184acd98000000000000cc0136a97b28000000000000000081d5e13

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5744` pass. -/
theorem node5744_first : firstCheck 5744 node5744 = true := by
  cega

/-- The fields `13` to `24` of the node `5744` pass. -/
theorem node5744_second : fieldsCheck 13 12 5744 node5744 = true := by
  cega

/-- The stored value of the node `5745`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5745 : ℕ :=
  consChunk 288 0x8000000000000000019eb6bd800000000000000004d9a0e97ffffffffffffffff028a822 <|
  consChunk 288 0x800000000000000000f50db37ffffffffffffffffe806b777ffffffffffffffffe5a3b0b <|
  consChunk 288 0x7fffffffffffffffff704f25800000000000000000b7b53d7fffffffffffffffff2fe971 <|
  consChunk 288 0x8000000000000000004d46a67fffffffffffffffffb083b78000000000000000009edd3f <|
  consChunk 288 0x7fffffffffffffffffc085117fffffffffffffffffcec547800000000000000000510b53 <|
  consChunk 288 0x7fffffffffffffffffe6835e80000000000000000042f7d27ffffffffffffffffffb8697 <|
  consChunk 288 0x7ffffffffffffffffffacad48000000000000000002c66c27fffffffffffffffffe44da4 <|
  consChunk 288 0x7fffffffffffffffffe4f1ae7ffffffffffffffffffe8efa7fffffffffffffffffd54ccf <|
  consChunk 288 0x8000000000005ff63fcc8272800000000011c65b02d3134b7ffffffffffffffffff9fed4 <|
  consChunk 288 0x80000000000000ba6e679e8880000000000001c92dbd9be2800000000000059f7256357e <|
  consChunk 288 0x80000000000001932a629255800000000000000120ae916b8000000000000039873186aa <|
  consChunk 288 0x80000000000000078d809f22800000000000000be9b6ca3780000000000000257de0f01a <|
  consChunk 288 0x800000000000000004cd331c8000000000000000f9020ed28000000000000000d12c0803 <|
  consChunk 288 0x80000000000000003f5975ad80000000000000004cd5bab88000000000000000962abe62 <|
  consChunk 288 0x800000000000000006c7bcca8000000000000000fd88fe698000000000000000100dcb1e <|
  consChunk 288 0x800000000000000045ec290580000000000000001e1a803f800000000000000138751a46 <|
  consChunk 288 0x800000000000000000a40ceb80000000000000002e645fbe8000000000000000553065cb <|
  0x8000000000004feee932aab58000000000000cb11298a5db8000000000000000080f62d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5745` pass. -/
theorem node5745_first : firstCheck 5745 node5745 = true := by
  cega

/-- The fields `13` to `24` of the node `5745` pass. -/
theorem node5745_second : fieldsCheck 13 12 5745 node5745 = true := by
  cega

/-- The stored value of the node `5746`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5746 : ℕ :=
  consChunk 288 0x8000000000000000018e88a8800000000000000004b6983a7ffffffffffffffff08a1ce3 <|
  consChunk 288 0x800000000000000000ea1ea77ffffffffffffffffe8ec5977ffffffffffffffffe69e65d <|
  consChunk 288 0x7fffffffffffffffff7812d6800000000000000000b1e0d77fffffffffffffffff3962db <|
  consChunk 288 0x8000000000000000004982bd7fffffffffffffffffb58381800000000000000000974fcb <|
  consChunk 288 0x7fffffffffffffffffc44a4c7fffffffffffffffffcfc6a88000000000000000004c7aba <|
  consChunk 288 0x7fffffffffffffffffe8dc14800000000000000000402c1c7ffffffffffffffffffcb588 <|
  consChunk 288 0x7ffffffffffffffffff9f49b80000000000000000029cdc57fffffffffffffffffe4d708 <|
  consChunk 288 0x7fffffffffffffffffe5f75b7ffffffffffffffffffda3197fffffffffffffffffd7215d <|
  consChunk 288 0x8000000000005f284830e310800000000011a0dc2f47973d7ffffffffffffffffffae9f8 <|
  consChunk 288 0x80000000000000b8ea0ce61e80000000000001c4ef61600b8000000000000593f2d995b9 <|
  consChunk 288 0x800000000000018fe7e300d68000000000000001057bad4d8000000000000038d9111665 <|
  consChunk 288 0x800000000000000770bba3db800000000000000bc982d3e780000000000000250e5461f7 <|
  consChunk 288 0x8000000000000000049bd9ac8000000000000000f21199f28000000000000000cd094bfa <|
  consChunk 288 0x80000000000000003d4e15a480000000000000004b50f69b80000000000000008f85997f <|
  consChunk 288 0x80000000000000000499cf938000000000000000fb32b2b380000000000000000de42737 <|
  consChunk 288 0x8000000000000000450b699580000000000000001cf1f59a8000000000000001350295f2 <|
  consChunk 288 0x800000000000000000a0593680000000000000002dc98b19800000000000000053deb891 <|
  0x8000000000004fc10b12269e8000000000000ca2287074998000000000000000080169c7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5746` pass. -/
theorem node5746_first : firstCheck 5746 node5746 = true := by
  cega

/-- The fields `13` to `24` of the node `5746` pass. -/
theorem node5746_second : fieldsCheck 13 12 5746 node5746 = true := by
  cega

/-- The stored value of the node `5747`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5747 : ℕ :=
  consChunk 288 0x80000000000000000178f83b8000000000000000048e6b867ffffffffffffffff0ef1d0f <|
  consChunk 288 0x800000000000000000dae28d7ffffffffffffffffea19ca67ffffffffffffffffe7e67f9 <|
  consChunk 288 0x7fffffffffffffffff837155800000000000000000aabe757fffffffffffffffff46ae4f <|
  consChunk 288 0x8000000000000000004424e07fffffffffffffffffbd175a8000000000000000008c9655 <|
  consChunk 288 0x7fffffffffffffffffc9f0c87fffffffffffffffffd0ac6680000000000000000045b5f3 <|
  consChunk 288 0x7fffffffffffffffffeca32c8000000000000000003c5c1c7ffffffffffffffffffec311 <|
  consChunk 288 0x7ffffffffffffffffff858c480000000000000000025eb157fffffffffffffffffe54b1f <|
  consChunk 288 0x7fffffffffffffffffe750a07ffffffffffffffffffbf06e7fffffffffffffffffd9a61a <|
  consChunk 288 0x8000000000005e5b5eae1b9c8000000000117b8eb5aa63377ffffffffffffffffffc775f <|
  consChunk 288 0x80000000000000b7700cf06180000000000001c0bd2c91ef8000000000000588972b80f2 <|
  consChunk 288 0x800000000000018caba63c3a8000000000000000ecff69de80000000000000382f6f2589 <|
  consChunk 288 0x80000000000000075465ef30800000000000000baad6e4c58000000000000024a088f792 <|
  consChunk 288 0x8000000000000000047f87508000000000000000eb6edf618000000000000000c91bab21 <|
  consChunk 288 0x80000000000000003b9c020e800000000000000049a4ea02800000000000000089147d78 <|
  consChunk 288 0x8000000000000000028c593d8000000000000000f8fd325080000000000000000ba1e3d7 <|
  consChunk 288 0x800000000000000044173ea380000000000000001c119661800000000000000131680361 <|
  consChunk 288 0x8000000000000000009cb80680000000000000002d1fdd61800000000000000052bbdd0d <|
  0x8000000000004f93b33f33748000000000000c93717cbaec800000000000000007f36100

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5747` pass. -/
theorem node5747_first : firstCheck 5747 node5747 = true := by
  cega

/-- The fields `13` to `24` of the node `5747` pass. -/
theorem node5747_second : fieldsCheck 13 12 5747 node5747 = true := by
  cega

/-- The stored value of the node `5748`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5748 : ℕ :=
  consChunk 288 0x80000000000000000160fe67800000000000000004641fc77ffffffffffffffff154da9a <|
  consChunk 288 0x800000000000000000c9b3e57ffffffffffffffffeb674a07ffffffffffffffffe9512fe <|
  consChunk 288 0x7fffffffffffffffff907476800000000000000000a30aa57fffffffffffffffff55b577 <|
  consChunk 288 0x8000000000000000003e0d857fffffffffffffffffc5d9ac800000000000000000806ba8 <|
  consChunk 288 0x7fffffffffffffffffd073997fffffffffffffffffd1826e8000000000000000003deed7 <|
  consChunk 288 0x7ffffffffffffffffff113348000000000000000003816e080000000000000000001373c <|
  consChunk 288 0x7ffffffffffffffffff661298000000000000000002171457fffffffffffffffffe5b3ca <|
  consChunk 288 0x7fffffffffffffffffe8cf737ffffffffffffffffff9e16d7fffffffffffffffffdc7a80 <|
  consChunk 288 0x8000000000005d8ffc0ddc1a800000000011566df95f8da47ffffffffffffffffffe4fe7 <|
  consChunk 288 0x80000000000000b611986f9b80000000000001bcc031379a800000000000057d6bed0d7f <|
  consChunk 288 0x800000000000018973bef6308000000000000000e7e0e2e18000000000000037a3593c94 <|
  consChunk 288 0x8000000000000007400a0770800000000000000b96ee6188800000000000002444e02304 <|
  consChunk 288 0x800000000000000004851a6b8000000000000000e9be9d258000000000000000c7d44209 <|
  consChunk 288 0x80000000000000003b719f498000000000000000488779ff80000000000000008699c060 <|
  consChunk 288 0x8000000000000000024fba448000000000000000f6f779f380000000000000000b282f41 <|
  consChunk 288 0x8000000000000000438545c180000000000000001c15cb6880000000000000012e3ebfde <|
  consChunk 288 0x80000000000000000099290e80000000000000002cb810fe800000000000000052085fb8 <|
  0x8000000000004f6663f35cd68000000000000c84c66fb81d800000000000000007e5617e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5748` pass. -/
theorem node5748_first : firstCheck 5748 node5748 = true := by
  cega

/-- The fields `13` to `24` of the node `5748` pass. -/
theorem node5748_second : fieldsCheck 13 12 5748 node5748 = true := by
  cega

/-- The stored value of the node `5749`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5749 : ℕ :=
  consChunk 288 0x8000000000000000014a11868000000000000000043b3b127ffffffffffffffff1b80f97 <|
  consChunk 288 0x800000000000000000b950997ffffffffffffffffeca687c7ffffffffffffffffeaac8f1 <|
  consChunk 288 0x7fffffffffffffffff9cd3868000000000000000009ba1557fffffffffffffffff6409b9 <|
  consChunk 288 0x8000000000000000003841c37fffffffffffffffffce2a0880000000000000000074d3b4 <|
  consChunk 288 0x7fffffffffffffffffd6a2d97fffffffffffffffffd2569a8000000000000000003689cf <|
  consChunk 288 0x7ffffffffffffffffff5464880000000000000000034030680000000000000000003869e <|
  consChunk 288 0x7ffffffffffffffffff488d88000000000000000001d306b7fffffffffffffffffe61c7b <|
  consChunk 288 0x7fffffffffffffffffea3e1e7ffffffffffffffffff7f1ef7fffffffffffffffffdf2e0f <|
  consChunk 288 0x8000000000005cc664b4209b800000000011317764cc564a800000000000000000000e1b <|
  consChunk 288 0x80000000000000b4c77a172f80000000000001b8ffd60ae7800000000000057257488054 <|
  consChunk 288 0x80000000000001863ceb44a28000000000000000f712057c800000000000003737f3e36e <|
  consChunk 288 0x8000000000000007351cf48f800000000000000b8db15b0a8000000000000023fe695aa2 <|
  consChunk 288 0x8000000000000000049dd5fa8000000000000000ed793b748000000000000000c96561cb <|
  consChunk 288 0x80000000000000003cb477ac8000000000000000483e4445800000000000000088a9f488 <|
  consChunk 288 0x80000000000000000414964c8000000000000000f50b34e080000000000000000cdc9e2b <|
  consChunk 288 0x80000000000000004376e52d80000000000000001cdc928980000000000000012bcc87cb <|
  consChunk 288 0x80000000000000000095ac0180000000000000002caa4dc0800000000000000051aafc80 <|
  0x8000000000004f38f7feb6eb8000000000000c761bc1272c800000000000000007d77263

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5749` pass. -/
theorem node5749_first : firstCheck 5749 node5749 = true := by
  cega

/-- The fields `13` to `24` of the node `5749` pass. -/
theorem node5749_second : fieldsCheck 13 12 5749 node5749 = true := by
  cega

/-- The stored value of the node `5750`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5750 : ℕ :=
  consChunk 288 0x80000000000000000137627e80000000000000000416fde47ffffffffffffffff215b7e8 <|
  consChunk 288 0x800000000000000000ac3fb57ffffffffffffffffedacd1c7ffffffffffffffffebca951 <|
  consChunk 288 0x7fffffffffffffffffa673c7800000000000000000954d6e7fffffffffffffffff6f6d15 <|
  consChunk 288 0x80000000000000000033b1fa7fffffffffffffffffd488ae8000000000000000006baa2d <|
  consChunk 288 0x7fffffffffffffffffdb666f7fffffffffffffffffd335ad80000000000000000030cf7c <|
  consChunk 288 0x7ffffffffffffffffff8688e80000000000000000030ba218000000000000000000530f5 <|
  consChunk 288 0x7ffffffffffffffffff3411180000000000000000019e8647fffffffffffffffffe68fb5 <|
  consChunk 288 0x7fffffffffffffffffeb6b097ffffffffffffffffff694037fffffffffffffffffe1590d <|
  consChunk 288 0x8000000000005bfe9dd0ac458000000000110caaeb628cbb80000000000000000001547f <|
  consChunk 288 0x80000000000000b37456379680000000000001b561da60b1800000000000056721776ef2 <|
  consChunk 288 0x80000000000001830337dd1680000000000000010b4e81ff8000000000000036d9e921d6 <|
  consChunk 288 0x80000000000000072e3246b0800000000000000b851a85ca8000000000000023c1abb397 <|
  consChunk 288 0x800000000000000004ab3af78000000000000000f26886f18000000000000000cb8092e7 <|
  consChunk 288 0x80000000000000003e105ca58000000000000000486da6df80000000000000008c486e67 <|
  consChunk 288 0x800000000000000006636b848000000000000000f30de03180000000000000000f51610b <|
  consChunk 288 0x800000000000000043969c7c80000000000000001d9ebf1d800000000000000129d86a9d <|
  consChunk 288 0x80000000000000000092408f80000000000000002cbe789e800000000000000051499818 <|
  0x8000000000004f0b677726348000000000000c676f0dbc5d800000000000000007c9952e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5750` pass. -/
theorem node5750_first : firstCheck 5750 node5750 = true := by
  cega

/-- The fields `13` to `24` of the node `5750` pass. -/
theorem node5750_second : fieldsCheck 13 12 5750 node5750 = true := by
  cega

/-- The stored value of the node `5751`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5751 : ℕ :=
  consChunk 288 0x8000000000000000012b2d58800000000000000003f9b0007ffffffffffffffff26bb86e <|
  consChunk 288 0x800000000000000000a4467f7ffffffffffffffffee5c3f87ffffffffffffffffec8afc7 <|
  consChunk 288 0x7fffffffffffffffffabdc11800000000000000000909d3b7fffffffffffffffff764d58 <|
  consChunk 288 0x80000000000000000031063a7fffffffffffffffffd7e8e3800000000000000000663c6c <|
  consChunk 288 0x7fffffffffffffffffddfa2b7fffffffffffffffffd4289c8000000000000000002da631 <|
  consChunk 288 0x7ffffffffffffffffff9e5ab8000000000000000002ea7b980000000000000000005dcac <|
  consChunk 288 0x7ffffffffffffffffff2d8f8800000000000000000181fa57fffffffffffffffffe714cb <|
  consChunk 288 0x7fffffffffffffffffec33657ffffffffffffffffff617737fffffffffffffffffe2b2c6 <|
  consChunk 288 0x8000000000005b38891a9eae800000000010e80b15e311c080000000000000000001e199 <|
  consChunk 288 0x80000000000000b1faa817c880000000000001b1c3b39349800000000000055b9b207fb5 <|
  consChunk 288 0x800000000000017fc3ff9463800000000000000111dcd341800000000000003670919dcc <|
  consChunk 288 0x800000000000000723b13a57800000000000000b710fe4dd80000000000000237ee2f933 <|
  consChunk 288 0x80000000000000000497dcc18000000000000000f30e26e88000000000000000cb2e090e <|
  consChunk 288 0x80000000000000003e0bdd6c8000000000000000486a1b1580000000000000008d6bd355 <|
  consChunk 288 0x8000000000000000075229078000000000000000f0e2ff6780000000000000001070aeac <|
  consChunk 288 0x80000000000000004359de5180000000000000001d9257c0800000000000000127e3c98c <|
  consChunk 288 0x8000000000000000008ee66d80000000000000002c982508800000000000000050968491 <|
  0x8000000000004eddb09e2c658000000000000c58bfddf236800000000000000007bbca25

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5751` pass. -/
theorem node5751_first : firstCheck 5751 node5751 = true := by
  cega

/-- The fields `13` to `24` of the node `5751` pass. -/
theorem node5751_second : fieldsCheck 13 12 5751 node5751 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
