/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0714
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5808` to `5815` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5808` to `5815`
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

* `node5808` to `node5815`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5808_first`, `_second` to `node5815_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5808`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5808 : ℕ :=
  consChunk 288 0x8000000000000000004ec279800000000000000000f2dd467ffffffffffffffffccc7a3b <|
  consChunk 288 0x8000000000000000002d8f1d7fffffffffffffffffb6ac767fffffffffffffffffafd7ed <|
  consChunk 288 0x7fffffffffffffffffe66ec280000000000000000023c6817fffffffffffffffffd9357d <|
  consChunk 288 0x8000000000000000000e29df7ffffffffffffffffff21e128000000000000000001d3ac9 <|
  consChunk 288 0x7ffffffffffffffffff4c6247ffffffffffffffffff6107b8000000000000000000e81ff <|
  consChunk 288 0x7ffffffffffffffffffc10848000000000000000000c91887fffffffffffffffffffd1db <|
  consChunk 288 0x7ffffffffffffffffffe4faf80000000000000000007ed677ffffffffffffffffffa658a <|
  consChunk 288 0x7ffffffffffffffffffadb177fffffffffffffffffff237f7ffffffffffffffffff80cac <|
  consChunk 288 0x80000000000035ece17e3b0180000000000a037bd52481bf7fffffffffffffffffff5901 <|
  consChunk 288 0x8000000000000069cc5b2f4b80000000000000ff47b098b5800000000000032f659977ec <|
  consChunk 288 0x80000000000000e37f00df558000000000000000837253c0800000000000001fd34ada18 <|
  consChunk 288 0x8000000000000004295045b28000000000000006bb3620428000000000000014d317894a <|
  consChunk 288 0x8000000000000000023e060880000000000000008873ff42800000000000000073e0008c <|
  consChunk 288 0x80000000000000002347182180000000000000002ac8e01780000000000000004d04ce7e <|
  consChunk 288 0x800000000000000001a5e9c680000000000000008c81fb9b8000000000000000068241a2 <|
  consChunk 288 0x80000000000000002668a572800000000000000010c31d678000000000000000b023657e <|
  consChunk 288 0x80000000000000000020f1d68000000000000000198b293880000000000000002eadeebe <|
  0x80000000000044a55842418c800000000000094caa7a338b800000000000000004ef39a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5808` pass. -/
theorem node5808_first : firstCheck 5808 node5808 = true := by
  cega

/-- The fields `13` to `24` of the node `5808` pass. -/
theorem node5808_second : fieldsCheck 13 12 5808 node5808 = true := by
  cega

/-- The stored value of the node `5809`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5809 : ℕ :=
  consChunk 288 0x80000000000000000053540a800000000000000000f2deac7ffffffffffffffffcdd02be <|
  consChunk 288 0x80000000000000000031a6a57fffffffffffffffffb3104a7fffffffffffffffffabff16 <|
  consChunk 288 0x7fffffffffffffffffe2aea48000000000000000002473737fffffffffffffffffd58704 <|
  consChunk 288 0x8000000000000000000fc32f7fffffffffffffffffef5156800000000000000000205bc5 <|
  consChunk 288 0x7ffffffffffffffffff2c2eb7ffffffffffffffffff6739980000000000000000010d4f7 <|
  consChunk 288 0x7ffffffffffffffffffa6a018000000000000000000d7d597ffffffffffffffffffec219 <|
  consChunk 288 0x7fffffffffffffffffff4ce8800000000000000000094cf57ffffffffffffffffffaa466 <|
  consChunk 288 0x7ffffffffffffffffffa96a8800000000000000000001cea7ffffffffffffffffff769af <|
  consChunk 288 0x800000000000356313f9dee4800000000009e9a5cd701ca17ffffffffffffffffffe9706 <|
  consChunk 288 0x8000000000000068c57e6b3280000000000000fd0110f47c80000000000003271df60c48 <|
  consChunk 288 0x80000000000000e12b823d05800000000000000097126170800000000000001fa79dc7f6 <|
  consChunk 288 0x800000000000000428604eef8000000000000006b15f951f8000000000000014b544950f <|
  consChunk 288 0x800000000000000002597b6480000000000000008b7648d4800000000000000074e5ba1a <|
  consChunk 288 0x8000000000000000245efbf280000000000000002b14bdce800000000000000050a72bd0 <|
  consChunk 288 0x8000000000000000037542ec80000000000000008b3cf18980000000000000000823d4c1 <|
  consChunk 288 0x8000000000000000263d3da280000000000000001175dfa08000000000000000af1e0bea <|
  consChunk 288 0x8000000000000000002002848000000000000000197335f380000000000000002ec18e08 <|
  0x8000000000004476e0de6d7b800000000000093fdf61d10a800000000000000004e3ec0f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5809` pass. -/
theorem node5809_first : firstCheck 5809 node5809 = true := by
  cega

/-- The fields `13` to `24` of the node `5809` pass. -/
theorem node5809_second : fieldsCheck 13 12 5809 node5809 = true := by
  cega

/-- The stored value of the node `5810`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5810 : ℕ :=
  consChunk 288 0x80000000000000000055e82a800000000000000000f0f7707ffffffffffffffffceeef93 <|
  consChunk 288 0x80000000000000000034283c7fffffffffffffffffb11c5e7fffffffffffffffffa9ee94 <|
  consChunk 288 0x7fffffffffffffffffe042fe80000000000000000024a5247fffffffffffffffffd340be <|
  consChunk 288 0x80000000000000000010c4957fffffffffffffffffed77b28000000000000000002251db <|
  consChunk 288 0x7ffffffffffffffffff170df7ffffffffffffffffff6ccf480000000000000000012588a <|
  consChunk 288 0x7ffffffffffffffffff94a548000000000000000000e09107ffffffffffffffffffe04c3 <|
  consChunk 288 0x8000000000000000000001278000000000000000000a334e7ffffffffffffffffffadb9f <|
  consChunk 288 0x7ffffffffffffffffffa710380000000000000000000cd187ffffffffffffffffff70796 <|
  consChunk 288 0x80000000000034d9aa00ca12800000000009d0042718b5d67ffffffffffffffffffe10a7 <|
  consChunk 288 0x8000000000000067d16a1a4380000000000000faaef01961800000000000031f13e37cd8 <|
  consChunk 288 0x80000000000000dee2e033ff8000000000000000adb7e4ed800000000000001f7a4cf627 <|
  consChunk 288 0x8000000000000004282ebce28000000000000006acefe406800000000000001497191a07 <|
  consChunk 288 0x8000000000000000026da50d80000000000000009071c874800000000000000077110609 <|
  consChunk 288 0x800000000000000025c8af8880000000000000002b95a42e8000000000000000551a6e9e <|
  consChunk 288 0x800000000000000005c97a09800000000000000089f2423c80000000000000000a8dd58b <|
  consChunk 288 0x800000000000000026653a448000000000000000124008128000000000000000ae2f5a75 <|
  consChunk 288 0x8000000000000000001f18fb80000000000000001991342d80000000000000002ebf99ff <|
  0x80000000000044480fac7b1280000000000009330609db4d800000000000000004d8b567

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5810` pass. -/
theorem node5810_first : firstCheck 5810 node5810 = true := by
  cega

/-- The fields `13` to `24` of the node `5810` pass. -/
theorem node5810_second : fieldsCheck 13 12 5810 node5810 = true := by
  cega

/-- The stored value of the node `5811`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5811 : ℕ :=
  consChunk 288 0x8000000000000000005589d2800000000000000000ec2c577ffffffffffffffffd032d04 <|
  consChunk 288 0x8000000000000000003451e07fffffffffffffffffb19db37fffffffffffffffffaa839c <|
  consChunk 288 0x7fffffffffffffffffdfcd21800000000000000000241e857fffffffffffffffffd30ec8 <|
  consChunk 288 0x80000000000000000010e6287fffffffffffffffffed0408800000000000000000228e67 <|
  consChunk 288 0x7ffffffffffffffffff123e37ffffffffffffffffff718ce80000000000000000012aa37 <|
  consChunk 288 0x7ffffffffffffffffff8f0e68000000000000000000e06a27ffffffffffffffffffdc01f <|
  consChunk 288 0x800000000000000000004aa18000000000000000000a66f17ffffffffffffffffffb0823 <|
  consChunk 288 0x7ffffffffffffffffffa79198000000000000000000111f67ffffffffffffffffff70581 <|
  consChunk 288 0x80000000000034503df9bd27800000000009b694451ecb317ffffffffffffffffffde1da <|
  consChunk 288 0x8000000000000066d49198fa80000000000000f82879146d80000000000003171f505f9c <|
  consChunk 288 0x80000000000000dca3c6ca738000000000000000b4181136800000000000001f308c2567 <|
  consChunk 288 0x800000000000000420c44f668000000000000006a22d294c80000000000000146793bee2 <|
  consChunk 288 0x80000000000000000263d1c6800000000000000091f27d1c8000000000000000777722c3 <|
  consChunk 288 0x80000000000000002605dcb080000000000000002b98f25a80000000000000005637d071 <|
  consChunk 288 0x800000000000000006b2af4480000000000000008883a09480000000000000000bac6635 <|
  consChunk 288 0x8000000000000000265e8b36800000000000000012531ef08000000000000000acc9dbad <|
  consChunk 288 0x8000000000000000001e351e8000000000000000198d5de480000000000000002e4fdb19 <|
  0x8000000000004418f258567a800000000000092620e04eec800000000000000004cd9420

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5811` pass. -/
theorem node5811_first : firstCheck 5811 node5811 = true := by
  cega

/-- The fields `13` to `24` of the node `5811` pass. -/
theorem node5811_second : fieldsCheck 13 12 5811 node5811 = true := by
  cega

/-- The stored value of the node `5812`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5812 : ℕ :=
  consChunk 288 0x80000000000000000051f0da800000000000000000e4323e7ffffffffffffffffd1a0298 <|
  consChunk 288 0x80000000000000000031ea617fffffffffffffffffb4d0cc7fffffffffffffffffadffbd <|
  consChunk 288 0x7fffffffffffffffffe17c6d80000000000000000022cd697fffffffffffffffffd523f3 <|
  consChunk 288 0x8000000000000000001012e67fffffffffffffffffee182280000000000000000020e74d <|
  consChunk 288 0x7ffffffffffffffffff1f4aa7ffffffffffffffffff7561280000000000000000011ace6 <|
  consChunk 288 0x7ffffffffffffffffff970598000000000000000000d68807ffffffffffffffffffdff48 <|
  consChunk 288 0x800000000000000000001f8180000000000000000009d6e57ffffffffffffffffffb2911 <|
  consChunk 288 0x7ffffffffffffffffffab35880000000000000000000e18e7ffffffffffffffffff76ca1 <|
  consChunk 288 0x80000000000033c6b80a3f8a8000000000099d51d18fad787ffffffffffffffffffe12d9 <|
  consChunk 288 0x8000000000000065c519e12280000000000000f5647f9c46800000000000030f30717c7a <|
  consChunk 288 0x80000000000000da6cbde46e8000000000000000a3afc03c800000000000001ec29151b6 <|
  consChunk 288 0x80000000000000040f2bb80c80000000000000068c4aa00b80000000000000142117f489 <|
  consChunk 288 0x8000000000000000023e645a80000000000000008dafc5f0800000000000000074dd42ce <|
  consChunk 288 0x800000000000000024a14e7780000000000000002ac11ebd80000000000000005262c847 <|
  consChunk 288 0x8000000000000000056d9644800000000000000086f497e980000000000000000a86c03f <|
  consChunk 288 0x800000000000000025ddd62f8000000000000000117edafc8000000000000000aaa40bf2 <|
  consChunk 288 0x8000000000000000001d56d18000000000000000193531f780000000000000002d6c4a89 <|
  0x80000000000043e9a838ea0a800000000000091939705021800000000000000004c28333

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5812` pass. -/
theorem node5812_first : firstCheck 5812 node5812 = true := by
  cega

/-- The fields `13` to `24` of the node `5812` pass. -/
theorem node5812_second : fieldsCheck 13 12 5812 node5812 = true := by
  cega

/-- The stored value of the node `5813`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5813 : ℕ :=
  consChunk 288 0x8000000000000000004b8c8f800000000000000000d979157ffffffffffffffffd3308f5 <|
  consChunk 288 0x8000000000000000002d49c27fffffffffffffffffba58d67fffffffffffffffffb3ff3c <|
  consChunk 288 0x7fffffffffffffffffe5075f80000000000000000020cd307fffffffffffffffffd93243 <|
  consChunk 288 0x8000000000000000000e6bcd7ffffffffffffffffff07fb68000000000000000001d9d26 <|
  consChunk 288 0x7ffffffffffffffffff3bd117ffffffffffffffffff7867c8000000000000000000f8d33 <|
  consChunk 288 0x7ffffffffffffffffffaabcd8000000000000000000c43957ffffffffffffffffffeb08f <|
  consChunk 288 0x7fffffffffffffffffff8f57800000000000000000089d3a7ffffffffffffffffffb3fdd <|
  consChunk 288 0x7ffffffffffffffffffb190a800000000000000000004b7d7ffffffffffffffffff82ee2 <|
  consChunk 288 0x800000000000333d5a82dc2d8000000000098437ad80c7f17ffffffffffffffffffe96eb <|
  consChunk 288 0x8000000000000064b26e45d180000000000000f281a35eaa80000000000003075a8ea76b <|
  consChunk 288 0x80000000000000d83cfca8508000000000000000882e29b5800000000000001e424229a5 <|
  consChunk 288 0x8000000000000003f7f28d3f80000000000000067149e2198000000000000013ce3c6700 <|
  consChunk 288 0x80000000000000000216ef5d8000000000000000866bc3f3800000000000000070b9f67d <|
  consChunk 288 0x8000000000000000228eac85800000000000000029538e0680000000000000004be0e2dd <|
  consChunk 288 0x80000000000000000304dbd68000000000000000856776f28000000000000000080c695c <|
  consChunk 288 0x8000000000000000250c6bec80000000000000001058c05b8000000000000000a7f562b7 <|
  consChunk 288 0x8000000000000000001c7df8800000000000000018a5052b80000000000000002c65d522 <|
  0x80000000000043ba9b60be57800000000000090c6ce2d1dd800000000000000004b7733a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5813` pass. -/
theorem node5813_first : firstCheck 5813 node5813 = true := by
  cega

/-- The fields `13` to `24` of the node `5813` pass. -/
theorem node5813_second : fieldsCheck 13 12 5813 node5813 = true := by
  cega

/-- The stored value of the node `5814`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5814 : ℕ :=
  consChunk 288 0x800000000000000000436644800000000000000000cd0e207ffffffffffffffffd4d45d6 <|
  consChunk 288 0x8000000000000000002741fe7fffffffffffffffffc158297fffffffffffffffffbb9373 <|
  consChunk 288 0x7fffffffffffffffffe9bef38000000000000000001e5f877fffffffffffffffffde7f8f <|
  consChunk 288 0x8000000000000000000c3f247ffffffffffffffffff3be33800000000000000000194a34 <|
  consChunk 288 0x7ffffffffffffffffff622357ffffffffffffffffff7ae258000000000000000000cb5a7 <|
  consChunk 288 0x7ffffffffffffffffffc5e7b8000000000000000000ac9be7fffffffffffffffffffaa25 <|
  consChunk 288 0x7ffffffffffffffffffebf0280000000000000000006f8257ffffffffffffffffffb4fea <|
  consChunk 288 0x7ffffffffffffffffffb9a1b7fffffffffffffffffff74d87ffffffffffffffffff92aa1 <|
  consChunk 288 0x80000000000032b49ceec5e58000000000096b40f12b40ba7fffffffffffffffffff4fbf <|
  consChunk 288 0x8000000000000063b627533480000000000000efb0bdeb8280000000000002ffbb9cd994 <|
  consChunk 288 0x80000000000000d613bd108d800000000000000075fee3d0800000000000001dcdb2276b <|
  consChunk 288 0x8000000000000003e3abb22680000000000000065c9d147f800000000000001381e2f8a6 <|
  consChunk 288 0x8000000000000000020929718000000000000000819a49ff80000000000000006df21c73 <|
  consChunk 288 0x8000000000000000215d42e080000000000000002803d2ab8000000000000000470890d8 <|
  consChunk 288 0x800000000000000001751d5a800000000000000084007e9c8000000000000000064d52d4 <|
  consChunk 288 0x800000000000000024628f4680000000000000000fbf432f8000000000000000a54fb674 <|
  consChunk 288 0x8000000000000000001baa788000000000000000182e8d0580000000000000002ba38343 <|
  0x800000000000438c26b13faf80000000000008ffd1a7fd93800000000000000004ac58f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5814` pass. -/
theorem node5814_first : firstCheck 5814 node5814 = true := by
  cega

/-- The fields `13` to `24` of the node `5814` pass. -/
theorem node5814_second : fieldsCheck 13 12 5814 node5814 = true := by
  cega

/-- The stored value of the node `5815`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5815 : ℕ :=
  consChunk 288 0x8000000000000000003ae380800000000000000000c05d027ffffffffffffffffd6766fc <|
  consChunk 288 0x80000000000000000020ee157fffffffffffffffffc8a3ff7fffffffffffffffffc37a7d <|
  consChunk 288 0x7fffffffffffffffffeeb76c8000000000000000001bdd0f7fffffffffffffffffe410e3 <|
  consChunk 288 0x80000000000000000009f6427ffffffffffffffffff72bc880000000000000000014be6e <|
  consChunk 288 0x7ffffffffffffffffff8a99d7ffffffffffffffffff7d29480000000000000000009b5e2 <|
  consChunk 288 0x7ffffffffffffffffffe2bbe800000000000000000093e2980000000000000000000b3d2 <|
  consChunk 288 0x7ffffffffffffffffffde01b800000000000000000053b827ffffffffffffffffffb5dc5 <|
  consChunk 288 0x7ffffffffffffffffffc20d57ffffffffffffffffffe8f897ffffffffffffffffffa3286 <|
  consChunk 288 0x800000000000322cf036e43c8000000000095269d52bb3e980000000000000000000147c <|
  consChunk 288 0x8000000000000062db38a03b80000000000000ed12932cd680000000000002f856951052 <|
  consChunk 288 0x80000000000000d3eee6fdef800000000000000079b58d9d800000000000001d784d051e <|
  consChunk 288 0x8000000000000003d84544c48000000000000006550d9915800000000000001348f0a9e8 <|
  consChunk 288 0x8000000000000000021c094a800000000000000082c30ccc80000000000000006e5ed2ab <|
  consChunk 288 0x800000000000000021e7da8780000000000000002766ecfa800000000000000046c356bc <|
  consChunk 288 0x80000000000000000208e0f8800000000000000082c72831800000000000000006c24e28 <|
  consChunk 288 0x8000000000000000243e05198000000000000000101f9d0e8000000000000000a3335252 <|
  consChunk 288 0x8000000000000000001adc3580000000000000001811e17e80000000000000002b50fc82 <|
  0x800000000000435da6b4a68780000000000008f33c4edd3b800000000000000004a14ad8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5815` pass. -/
theorem node5815_first : firstCheck 5815 node5815 = true := by
  cega

/-- The fields `13` to `24` of the node `5815` pass. -/
theorem node5815_second : fieldsCheck 13 12 5815 node5815 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
