/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0700
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5696` to `5703` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5696` to `5703`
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

* `node5696` to `node5703`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5696_first`, `_second` to `node5703_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5696`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5696 : ℕ :=
  consChunk 288 0x8000000000000000040d705880000000000000000d40b2237fffffffffffffffd3f46a93 <|
  consChunk 288 0x8000000000000000024b3c1a7ffffffffffffffffc33d5ee7ffffffffffffffffbccc3e3 <|
  consChunk 288 0x7ffffffffffffffffec0bf0c800000000000000001e5edd47ffffffffffffffffe12b496 <|
  consChunk 288 0x800000000000000000b319de7fffffffffffffffff5eaf85800000000000000001732409 <|
  consChunk 288 0x7fffffffffffffffff7aca477fffffffffffffffff725f95800000000000000000aec427 <|
  consChunk 288 0x7fffffffffffffffffdae55e800000000000000000a4538b80000000000000000008865f <|
  consChunk 288 0x7fffffffffffffffffde97f18000000000000000005d96767fffffffffffffffffafb6e1 <|
  consChunk 288 0x7fffffffffffffffffbb7fee7fffffffffffffffffe8b53e7fffffffffffffffff9809d5 <|
  consChunk 288 0x8000000000008d5cecd16d3380000000001a16f13bd852327ffffffffffffffffffe553a <|
  consChunk 288 0x800000000000010e2a3e9d4e80000000000002a6bbc0007e800000000000082f42562efc <|
  consChunk 288 0x800000000000024e783ffc8f8000000000000001a27c20218000000000000055fb0f809c <|
  consChunk 288 0x800000000000000b39bdc25280000000000000112229a7298000000000000037b0b024cb <|
  consChunk 288 0x800000000000000008ebeb6a800000000000000157c4da4d800000000000000127d94c6e <|
  consChunk 288 0x800000000000000055b1e99b80000000000000006c70eacf8000000000000000dc586994 <|
  consChunk 288 0x8000000000000000051ee78180000000000000017d4295c080000000000000001228a50e <|
  consChunk 288 0x800000000000000066f8bce280000000000000002891b47c8000000000000001c4666bd2 <|
  consChunk 288 0x800000000000000001d0bc6d800000000000000043dbd3ba800000000000000080469d69 <|
  0x80000000000058b5464800248000000000000fba0b22b3fc80000000000000000af06e15

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5696` pass. -/
theorem node5696_first : firstCheck 5696 node5696 = true := by
  cega

/-- The fields `13` to `24` of the node `5696` pass. -/
theorem node5696_second : fieldsCheck 13 12 5696 node5696 = true := by
  cega

/-- The stored value of the node `5697`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5697 : ℕ :=
  consChunk 288 0x800000000000000003e7dae380000000000000000cebe7277fffffffffffffffd4e14a67 <|
  consChunk 288 0x80000000000000000232086b7ffffffffffffffffc555bfe7ffffffffffffffffbf18953 <|
  consChunk 288 0x7ffffffffffffffffed26426800000000000000001d817137ffffffffffffffffe287fc5 <|
  consChunk 288 0x800000000000000000aa86767fffffffffffffffff69ef1980000000000000000161d011 <|
  consChunk 288 0x7fffffffffffffffff834e4b7fffffffffffffffff74e652800000000000000000a468a1 <|
  consChunk 288 0x7fffffffffffffffffe014ab8000000000000000009ddacd8000000000000000000b0b97 <|
  consChunk 288 0x7fffffffffffffffffdce03480000000000000000057b5c87fffffffffffffffffb11433 <|
  consChunk 288 0x7fffffffffffffffffbde5827fffffffffffffffffe6c71c7fffffffffffffffff9c4678 <|
  consChunk 288 0x8000000000008c4df11281b5800000000019e554f374d44c800000000000000000005584 <|
  consChunk 288 0x800000000000010c4c52c30c80000000000002a1bb2f1db08000000000000820228386c7 <|
  consChunk 288 0x800000000000024a1c250f7e8000000000000001b2cf816380000000000000556dcf4684 <|
  consChunk 288 0x800000000000000b2d37431080000000000000110d89250d800000000000003758248e41 <|
  consChunk 288 0x800000000000000008db2a8780000000000000015ae6cbc6800000000000000128ac8c56 <|
  consChunk 288 0x80000000000000005682e7f280000000000000006c94c4208000000000000000df31521f <|
  consChunk 288 0x8000000000000000071f867780000000000000017a3e7535800000000000000014506142 <|
  consChunk 288 0x800000000000000066bbf82880000000000000002902d52e8000000000000001c1e82867 <|
  consChunk 288 0x800000000000000001c791f4800000000000000043b511ea80000000000000007f7bd8e5 <|
  0x8000000000005886f2165e6d8000000000000fa919bdf84780000000000000000ae070e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5697` pass. -/
theorem node5697_first : firstCheck 5697 node5697 = true := by
  cega

/-- The fields `13` to `24` of the node `5697` pass. -/
theorem node5697_second : fieldsCheck 13 12 5697 node5697 = true := by
  cega

/-- The stored value of the node `5698`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5698 : ℕ :=
  consChunk 288 0x800000000000000003ce6f8580000000000000000ca450a77fffffffffffffffd5bf260a <|
  consChunk 288 0x8000000000000000022262f07ffffffffffffffffc6cac797ffffffffffffffffc0b4cad <|
  consChunk 288 0x7ffffffffffffffffedc2176800000000000000001cd58fb7ffffffffffffffffe35d3b4 <|
  consChunk 288 0x800000000000000000a57e4d7fffffffffffffffff6f931b800000000000000001577cb8 <|
  consChunk 288 0x7fffffffffffffffff87b9817fffffffffffffffff7790248000000000000000009edc2b <|
  consChunk 288 0x7fffffffffffffffffe2301c80000000000000000099a90f8000000000000000000bb50c <|
  consChunk 288 0x7fffffffffffffffffdcca2180000000000000000054a3107fffffffffffffffffb29202 <|
  consChunk 288 0x7fffffffffffffffffbf8e777fffffffffffffffffe67ddf7fffffffffffffffff9efa3a <|
  consChunk 288 0x8000000000008b40cc8b0560800000000019b3f83f6ec6a980000000000000000000fb1a <|
  consChunk 288 0x800000000000010a47087df1800000000000029cafda66198000000000000810bba8136f <|
  consChunk 288 0x8000000000000245bcc5638e8000000000000001b1a0d95a8000000000000054cef872c8 <|
  consChunk 288 0x800000000000000b1b1adbf58000000000000010ebaa33558000000000000036f5387af5 <|
  consChunk 288 0x800000000000000008a7f215800000000000000158b674898000000000000001268605d1 <|
  consChunk 288 0x800000000000000055b765ca80000000000000006c544a4f8000000000000000dea30422 <|
  consChunk 288 0x8000000000000000075c2bd18000000000000001770c006b800000000000000014ad8674 <|
  consChunk 288 0x80000000000000006604d3f78000000000000000288877ec8000000000000001bf3e232a <|
  consChunk 288 0x800000000000000001be902b80000000000000004340dcea80000000000000007e544ad2 <|
  0x80000000000058588a3696a08000000000000f982bdd65df80000000000000000ad083f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5698` pass. -/
theorem node5698_first : firstCheck 5698 node5698 = true := by
  cega

/-- The fields `13` to `24` of the node `5698` pass. -/
theorem node5698_second : fieldsCheck 13 12 5698 node5698 = true := by
  cega

/-- The stored value of the node `5699`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5699 : ℕ :=
  consChunk 288 0x800000000000000003c1f57c80000000000000000c6abba87fffffffffffffffd68d4b3f <|
  consChunk 288 0x8000000000000000021cea237ffffffffffffffffc7920537ffffffffffffffffc195824 <|
  consChunk 288 0x7ffffffffffffffffedd73f2800000000000000001c5e5a57ffffffffffffffffe3a2384 <|
  consChunk 288 0x800000000000000000a43af87fffffffffffffffff6f3dee800000000000000001549ed8 <|
  consChunk 288 0x7fffffffffffffffff87c76e7fffffffffffffffff7a60368000000000000000009e6faa <|
  consChunk 288 0x7fffffffffffffffffe1040880000000000000000097e3c88000000000000000000a6457 <|
  consChunk 288 0x7fffffffffffffffffde70b9800000000000000000548d8a7fffffffffffffffffb432c1 <|
  consChunk 288 0x7fffffffffffffffffc06e557fffffffffffffffffe7f50f7fffffffffffffffffa00b94 <|
  consChunk 288 0x8000000000008a354259041080000000001982e12612487a800000000000000000002f33 <|
  consChunk 288 0x800000000000010822813de28000000000000297924e214580000000000008012a12ba68 <|
  consChunk 288 0x80000000000002415d3e36d980000000000000019e158ab180000000000000541b678299 <|
  consChunk 288 0x800000000000000b01c7c7b08000000000000010bc9fffbc8000000000000036849ddbe9 <|
  consChunk 288 0x8000000000000000086384d6800000000000000150b0bbd48000000000000001212a50cf <|
  consChunk 288 0x80000000000000005371d2f280000000000000006b64ead58000000000000000da0dd704 <|
  consChunk 288 0x800000000000000005a1ef31800000000000000173c5e89a800000000000000012ced8e8 <|
  consChunk 288 0x800000000000000064aa93078000000000000000274c157c8000000000000001bc20d71a <|
  consChunk 288 0x800000000000000001b5b66f80000000000000004263303180000000000000007cf2626d <|
  0x800000000000582a348b29ab8000000000000f874e5a8a9f80000000000000000ac09e35

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5699` pass. -/
theorem node5699_first : firstCheck 5699 node5699 = true := by
  cega

/-- The fields `13` to `24` of the node `5699` pass. -/
theorem node5699_second : fieldsCheck 13 12 5699 node5699 = true := by
  cega

/-- The stored value of the node `5700`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5700 : ℕ :=
  consChunk 288 0x800000000000000003c0766080000000000000000c3d29427fffffffffffffffd74da439 <|
  consChunk 288 0x8000000000000000022010ca7ffffffffffffffffc7c5b5c7ffffffffffffffffc1d6e6e <|
  consChunk 288 0x7ffffffffffffffffed7a759800000000000000001c140d37ffffffffffffffffe36cf53 <|
  consChunk 288 0x800000000000000000a627847fffffffffffffffff69dba28000000000000000015812c2 <|
  consChunk 288 0x7fffffffffffffffff84242d7fffffffffffffffff7d4eba800000000000000000a259d0 <|
  consChunk 288 0x7fffffffffffffffffdd12b8800000000000000000982c82800000000000000000076953 <|
  consChunk 288 0x7fffffffffffffffffe18da380000000000000000056ffae7fffffffffffffffffb5efca <|
  consChunk 288 0x7fffffffffffffffffc0a3247fffffffffffffffffeae6377fffffffffffffffff9fba17 <|
  consChunk 288 0x800000000000892b31bd2b0d8000000000195215cde00f4d7ffffffffffffffffffe2b5e <|
  consChunk 288 0x8000000000000105ff881e6480000000000002927620151180000000000007f1b23a3108 <|
  consChunk 288 0x800000000000023d0362426a800000000000000186d6d8e5800000000000005363ebae1b <|
  consChunk 288 0x800000000000000ae60458e480000000000000108ada2e488000000000000036100b0806 <|
  consChunk 288 0x8000000000000000082d13eb8000000000000001470c0db980000000000000011aec7103 <|
  consChunk 288 0x80000000000000005108e63380000000000000006a1727658000000000000000d43f5cca <|
  consChunk 288 0x8000000000000000035ebdad8000000000000001709991f680000000000000001018527f <|
  consChunk 288 0x800000000000000063038e2b8000000000000000261621578000000000000001b8bc2a66 <|
  consChunk 288 0x800000000000000001ad042180000000000000004154924e80000000000000007bb02847 <|
  0x80000000000057fc5061a8388000000000000f76a1b2c95980000000000000000ab0a93b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5700` pass. -/
theorem node5700_first : firstCheck 5700 node5700 = true := by
  cega

/-- The fields `13` to `24` of the node `5700` pass. -/
theorem node5700_second : fieldsCheck 13 12 5700 node5700 = true := by
  cega

/-- The stored value of the node `5701`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5701 : ℕ :=
  consChunk 288 0x800000000000000003c5b88880000000000000000c174a727fffffffffffffffd8044343 <|
  consChunk 288 0x800000000000000002287ece7ffffffffffffffffc79e6027ffffffffffffffffc1b5cf7 <|
  consChunk 288 0x7ffffffffffffffffecd854f800000000000000001be5e247ffffffffffffffffe2ece5f <|
  consChunk 288 0x800000000000000000aa04bc7fffffffffffffffff61685b8000000000000000015f6369 <|
  consChunk 288 0x7fffffffffffffffff7e42757fffffffffffffffff804add800000000000000000a8e83e <|
  consChunk 288 0x7fffffffffffffffffd7749e80000000000000000099b7e2800000000000000000036ea2 <|
  consChunk 288 0x7fffffffffffffffffe58a598000000000000000005afbe77fffffffffffffffffb7bb01 <|
  consChunk 288 0x7fffffffffffffffffc06e127fffffffffffffffffeeba147fffffffffffffffff9e8eec <|
  consChunk 288 0x80000000000088227ecb79e6800000000019219afedad5887ffffffffffffffffffb6b76 <|
  consChunk 288 0x800000000000010401100e89800000000000028d7214f7f980000000000007e297f04a7c <|
  consChunk 288 0x8000000000000238b559590e80000000000000017d9a617e8000000000000052bcd122fc <|
  consChunk 288 0x800000000000000ace80f30280000000000000106357a5f38000000000000035a481215f <|
  consChunk 288 0x800000000000000008186c8180000000000000014162e59f800000000000000116de8510 <|
  consChunk 288 0x80000000000000004ff4fdb68000000000000000690acfb88000000000000000d1036b24 <|
  consChunk 288 0x80000000000000000273513180000000000000016da3bbcf80000000000000000ea1b91f <|
  consChunk 288 0x800000000000000061a5d8e8800000000000000025abeb288000000000000001b57bb235 <|
  consChunk 288 0x800000000000000001a478a380000000000000004077d5dd80000000000000007ad17188 <|
  0x80000000000057ce7913f9af8000000000000f6602fbb23780000000000000000aa0bd22

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5701` pass. -/
theorem node5701_first : firstCheck 5701 node5701 = true := by
  cega

/-- The fields `13` to `24` of the node `5701` pass. -/
theorem node5701_second : fieldsCheck 13 12 5701 node5701 = true := by
  cega

/-- The stored value of the node `5702`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5702 : ℕ :=
  consChunk 288 0x800000000000000003cc348580000000000000000bf379c87fffffffffffffffd8b67917 <|
  consChunk 288 0x80000000000000000231d3957ffffffffffffffffc7660147ffffffffffffffffc181efa <|
  consChunk 288 0x7ffffffffffffffffec2b34c800000000000000001bbddf27ffffffffffffffffe2602a0 <|
  consChunk 288 0x800000000000000000ae31a67fffffffffffffffff587ce9800000000000000001675930 <|
  consChunk 288 0x7fffffffffffffffff7807647fffffffffffffffff833ea5800000000000000000afe22a <|
  consChunk 288 0x7fffffffffffffffffd1989a8000000000000000009b7bce7fffffffffffffffffff52e9 <|
  consChunk 288 0x7fffffffffffffffffe9a25e8000000000000000005f36267fffffffffffffffffb98212 <|
  consChunk 288 0x7fffffffffffffffffc024aa7ffffffffffffffffff2aafb7fffffffffffffffff9d3dae <|
  consChunk 288 0x800000000000871af9f1e2f3800000000018f172f0f8a51f7ffffffffffffffffff8917d <|
  consChunk 288 0x8000000000000102338c5b8a8000000000000288863cedca80000000000007d3f4f7e7f0 <|
  consChunk 288 0x800000000000023476efd49c80000000000000018828295980000000000000522ab49fa7 <|
  consChunk 288 0x800000000000000abdd37fad80000000000000104bb02783800000000000003545fc61ee <|
  consChunk 288 0x8000000000000000081e0f4680000000000000014235777180000000000000011663e217 <|
  consChunk 288 0x800000000000000050a09ea0800000000000000068a1ac278000000000000000d1e4f301 <|
  consChunk 288 0x800000000000000003a5ef8980000000000000016adacc4e80000000000000000f8067fe <|
  consChunk 288 0x800000000000000060f366ad8000000000000000262f85fc8000000000000001b2a230db <|
  consChunk 288 0x8000000000000000019c135b8000000000000000400ca77c80000000000000007a47d64c <|
  0x80000000000057a078ef28028000000000000f555fb239d280000000000000000a90e6c1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5702` pass. -/
theorem node5702_first : firstCheck 5702 node5702 = true := by
  cega

/-- The fields `13` to `24` of the node `5702` pass. -/
theorem node5702_second : fieldsCheck 13 12 5702 node5702 = true := by
  cega

/-- The stored value of the node `5703`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5703 : ℕ :=
  consChunk 288 0x800000000000000003ce4e0c80000000000000000bcbfa537fffffffffffffffd969aac9 <|
  consChunk 288 0x800000000000000002379dd47ffffffffffffffffc767b157ffffffffffffffffc18c39a <|
  consChunk 288 0x7ffffffffffffffffebae428800000000000000001b85afe7ffffffffffffffffe205cfc <|
  consChunk 288 0x800000000000000000b107ad7fffffffffffffffff51bbb68000000000000000016cb018 <|
  consChunk 288 0x7fffffffffffffffff735f347fffffffffffffffff8613d6800000000000000000b50632 <|
  consChunk 288 0x7fffffffffffffffffccf2d58000000000000000009c6a467ffffffffffffffffffbf792 <|
  consChunk 288 0x7fffffffffffffffffed0eb6800000000000000000625d587fffffffffffffffffbb3284 <|
  consChunk 288 0x7fffffffffffffffffc01dec7ffffffffffffffffff5f0917fffffffffffffffff9c7cb5 <|
  consChunk 288 0x800000000000861463b912df800000000018c19cbe0902347ffffffffffffffffff641c4 <|
  consChunk 288 0x80000000000001008598331b800000000000028396d0320580000000000007c5ae17b056 <|
  consChunk 288 0x8000000000000230484c1ca580000000000000019b4a904080000000000000519cee9192 <|
  consChunk 288 0x800000000000000aaffc2e1080000000000000103e038ef08000000000000034eb087e8d <|
  consChunk 288 0x80000000000000000821ad2d800000000000000146f0660d8000000000000001181ff874 <|
  consChunk 288 0x80000000000000005214c8e0800000000000000068a73f8d8000000000000000d4d235e2 <|
  consChunk 288 0x800000000000000005fdb4d3800000000000000168182702800000000000000011e510e9 <|
  consChunk 288 0x800000000000000060cfa9b2800000000000000027050df78000000000000001b005dd56 <|
  consChunk 288 0x80000000000000000193d3b280000000000000003ffdffc2800000000000000079baab4a <|
  0x8000000000005772438532428000000000000f44b3b865a780000000000000000a8128b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5703` pass. -/
theorem node5703_first : firstCheck 5703 node5703 = true := by
  cega

/-- The fields `13` to `24` of the node `5703` pass. -/
theorem node5703_second : fieldsCheck 13 12 5703 node5703 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
