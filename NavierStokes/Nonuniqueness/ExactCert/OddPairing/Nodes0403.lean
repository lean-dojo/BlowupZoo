/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0391
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3224` to `3231` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3224` to `3231`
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

* `node3224` to `node3231`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3224_first`, `_second` to `node3231_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3224`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3224 : ℕ :=
  consChunk 288 0x80000000000043cb7481fedc8000000000003f06e06ba27e7fffffffffffd9221051c549 <|
  consChunk 288 0x800000000000218be5a45fb47fffffffffffe5662d0114d67fffffffffffd9b21a285500 <|
  consChunk 288 0x7fffffffffffeea2531a775f800000000000072f2923fedd7ffffffffffff26ac2004311 <|
  consChunk 288 0x80000000000007043bb237537ffffffffffffc7b407e6e4c8000000000000e901bf353c6 <|
  consChunk 288 0x7ffffffffffffab20536d9c87ffffffffffffa24a624cfa7800000000000094962c058cf <|
  consChunk 288 0x7ffffffffffffe988ac78502800000000000030b8b0ffee280000000000000009772809e <|
  consChunk 288 0x8000000000000130bcc52a3580000000000005ce6b5701667ffffffffffff9d82d77a9f7 <|
  consChunk 288 0x7ffffffffffffac6b3b098ad7ffffffffffffe8218bef3fa7fffffffffffff39c1f01629 <|
  consChunk 288 0x80000006456d5d784034ba6a800000039bdf02940c75b7af80000000000001eb99ad91b1 <|
  consChunk 288 0x80000000cd3452f4eba7b9cd80000001220434eca1184b258000000316b23fbd4a9d91c1 <|
  consChunk 288 0x800000000cb937f7325ed39e8000000039d0fa0a6e2212dd80000000af4b3ec866788b12 <|
  consChunk 288 0x800000000a1156b01f4ee8fb8000000025d4d25ccc9baab28000000038820c7adf912167 <|
  consChunk 288 0x80000000056df29db3ab4f44800000000ebdc7c20aef93f08000000004f435e6a824811d <|
  consChunk 288 0x8000000005c0971a2ddd9299800000000017f2d44a26c8c280000000061fd335ff3ef0a8 <|
  consChunk 288 0x8000000003fafb503b0ec2838000000003d3528e7758d7fd80000000008c10d21d6411f2 <|
  consChunk 288 0x80000000007ac1b9ac74c27f8000000001c3bc2b14c209118000000000290140aff6aece <|
  consChunk 288 0x80000000000003d69d745958800000000036bb075b36213b8000000002e21439882593a1 <|
  0x800000000013c43f4984d6c6800000000013b6791cdd2595800000000000000188d21f4a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3224` pass. -/
theorem node3224_first : firstCheck 3224 node3224 = true := by
  cega

/-- The fields `13` to `24` of the node `3224` pass. -/
theorem node3224_second : fieldsCheck 13 12 3224 node3224 = true := by
  cega

/-- The stored value of the node `3225`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3225 : ℕ :=
  consChunk 288 0x8000000000003dda68eb949f80000000000037ea23f6e29a7fffffffffffdcee32c696ad <|
  consChunk 288 0x8000000000001ec1bb1710537fffffffffffe83c34d2925e7fffffffffffdd38f1399cd2 <|
  consChunk 288 0x7ffffffffffff04013c72fce800000000000066b3df82bc57ffffffffffff3e2d2a3aa08 <|
  consChunk 288 0x800000000000066ac764b5a57ffffffffffffd0df00c919e8000000000000d5d863e9e38 <|
  consChunk 288 0x7ffffffffffffb1d2ee5c9077ffffffffffffaa51630562f800000000000087ca271cb44 <|
  consChunk 288 0x7ffffffffffffeccd23cb64f800000000000028f9d2d49bd7ffffffffffffff650bcca3c <|
  consChunk 288 0x800000000000013368d5b8de8000000000000562882850937ffffffffffffa3e351972af <|
  consChunk 288 0x7ffffffffffffb333638f63f7ffffffffffffea622b22d247fffffffffffff6fb2cd41a7 <|
  consChunk 288 0x80000006023b5d62d97803a38000000385873bfaa8956c7f80000000000001e770944ab5 <|
  consChunk 288 0x80000000c35b1a1b999cad228000000115197c59fed9ad9d80000002f308cf6a18bc8eae <|
  consChunk 288 0x800000000c0db8db8d85209b80000000373342c634e5d6e480000000a7d83a0034c89004 <|
  consChunk 288 0x800000000991547c3036fa71800000002471b52e9ac425498000000035b7e5e7717a14fc <|
  consChunk 288 0x80000000052dfd0edc1d8655800000000e18d9586f3899aa8000000004a4cf1cf81e8e2d <|
  consChunk 288 0x8000000005764ca041245796800000000017a1736852300a8000000005ed8f37917d089a <|
  consChunk 288 0x8000000003ce958cd096f46c8000000003b1c2365cbdb278800000000081e22699771662 <|
  consChunk 288 0x800000000076bc4a81e4d1928000000001b02d9db4aac8ec80000000002a65bf82bda530 <|
  consChunk 288 0x80000000000003bca4d81c31800000000038beb8bac948ca8000000002bef6eb83d8b460 <|
  0x80000000001333a4a75ebb8180000000001323ab6e89fd2e8000000000000001820b4023

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3225` pass. -/
theorem node3225_first : firstCheck 3225 node3225 = true := by
  cega

/-- The fields `13` to `24` of the node `3225` pass. -/
theorem node3225_second : fieldsCheck 13 12 3225 node3225 = true := by
  cega

/-- The stored value of the node `3226`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3226 : ℕ :=
  consChunk 288 0x80000000000038542bf0e69d800000000000316b419894d87fffffffffffe0614d3f3816 <|
  consChunk 288 0x8000000000001c278f2d89ba7fffffffffffead61fea067a7fffffffffffe07e46e2477a <|
  consChunk 288 0x7ffffffffffff1be5b5adff780000000000005b74c38cf0a7ffffffffffff53c9be77dda <|
  consChunk 288 0x80000000000005dca9820ff67ffffffffffffd9236c9ff738000000000000c3ed92ac4f3 <|
  consChunk 288 0x7ffffffffffffb80cf4e75977ffffffffffffb1c465fde7780000000000007bd8ccebbe4 <|
  consChunk 288 0x7ffffffffffffefbe7b10f93800000000000021e8f16cd677fffffffffffffed353ed8b5 <|
  consChunk 288 0x80000000000001342e85201480000000000004fd03ba52df7ffffffffffffa9e0dfbe287 <|
  consChunk 288 0x7ffffffffffffb98d23b7cdc7ffffffffffffec890bf527c7fffffffffffff9ffd6d03bc <|
  consChunk 288 0x80000005c35b0314069ae51d8000000370ba8c833b28c06e80000000000001e275b064fc <|
  consChunk 288 0x80000000ba21965bc52477468000000108e7a5df30d82d6f80000002d14925bc94c37878 <|
  consChunk 288 0x800000000b6cea5bf1e276378000000034bf8fdecef460db80000000a0c4ebbc9b315d90 <|
  consChunk 288 0x80000000091ade838ab5652f80000000231f13de41d9f2b180000000331802b32742b93e <|
  consChunk 288 0x8000000004f1a9b3e81b54be800000000d7b8d7f6adcc6f880000000045a82301b1563c5 <|
  consChunk 288 0x800000000530f83af01d904d8000000000176c87dc52c3b78000000005bdf0d9ca1cd4a0 <|
  consChunk 288 0x8000000003a3db352bf4e740800000000391cbab0ed73d17800000000078bdb1f7cd53bc <|
  consChunk 288 0x800000000072bd50192c0cf280000000019e2603202c80ca80000000002bd6b75ecfeb4c <|
  consChunk 288 0x80000000000003a349ea65c480000000003ac3495f28a21d80000000029da4082bdff8ae <|
  0x800000000012a6b440250c6a800000000012949d65782dc980000000000000017b5fada9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3226` pass. -/
theorem node3226_first : firstCheck 3226 node3226 = true := by
  cega

/-- The fields `13` to `24` of the node `3226` pass. -/
theorem node3226_second : fieldsCheck 13 12 3226 node3226 = true := by
  cega

/-- The stored value of the node `3227`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3227 : ℕ :=
  consChunk 288 0x8000000000003332c6b662738000000000002b8064f3987c7fffffffffffe38136fa7e6d <|
  consChunk 288 0x80000000000019bad2193be77fffffffffffed3793431b727fffffffffffe385e3575225 <|
  consChunk 288 0x7ffffffffffff31eeb9a398380000000000005126159757d7ffffffffffff67a077a3789 <|
  consChunk 288 0x8000000000000559447f9dd57ffffffffffffe0918f449008000000000000b3304b29d19 <|
  consChunk 288 0x7ffffffffffffbdd60a9261c7ffffffffffffb8abedde159800000000000070b7f81358f <|
  consChunk 288 0x7fffffffffffff261e7cd0d580000000000001b7ad36e8f57fffffffffffffe53bd2a7f4 <|
  consChunk 288 0x8000000000000133356aecb8800000000000049da27b52317ffffffffffffaf80c9a68c0 <|
  consChunk 288 0x7ffffffffffffbf7d72457117ffffffffffffee96105d6e17fffffffffffffcb136b99a2 <|
  consChunk 288 0x80000005888ea486a66e9f3a800000035d618c5f86dc238e80000000000001dcaca1f971 <|
  consChunk 288 0x80000000b17f20fc2b52bee180000000fd658a5be6877f3480000002b15c31a098b293fa <|
  consChunk 288 0x800000000ad63d3b0d1e31b78000000032737d48b7eb1fef800000009a0d2229f24cf051 <|
  consChunk 288 0x8000000008ad4d8d9d60f4d08000000021dc303c27d6a2908000000030a05cc0fa118e49 <|
  consChunk 288 0x8000000004b8cac943b0fabc800000000ce5a81d9759bfe88000000004150ffef9c429e2 <|
  consChunk 288 0x8000000004f04d5688a6536080000000001753f1a688e867800000000590cd42dc9ed644 <|
  consChunk 288 0x80000000037ac9035252e8118000000003735d10a0c5cac88000000000708fbb3fc5497a <|
  consChunk 288 0x80000000006ec8a1ef1f9e5280000000018d879108fcc24e80000000002d4f2b2ae6e920 <|
  consChunk 288 0x800000000000038a8a0486f280000000003cc6ad55427bec80000000027e0bad22ee330b <|
  0x8000000000121d657b7ab5328000000000120946432c0c9a800000000000000174e2316c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3227` pass. -/
theorem node3227_first : firstCheck 3227 node3227 = true := by
  cega

/-- The fields `13` to `24` of the node `3227` pass. -/
theorem node3227_second : fieldsCheck 13 12 3227 node3227 = true := by
  cega

/-- The stored value of the node `3228`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3228 : ℕ :=
  consChunk 288 0x8000000000002e7085271cff80000000000026202f8379757fffffffffffe6537b600d7b <|
  consChunk 288 0x80000000000017790ff210e87fffffffffffef6408f25cbe7fffffffffffe6536315589d <|
  consChunk 288 0x7ffffffffffff4637383ef88800000000000047b956082be7ffffffffffff79ce6c85dcf <|
  consChunk 288 0x80000000000004e0007085857ffffffffffffe738d4919e08000000000000a39059db09a <|
  consChunk 288 0x7ffffffffffffc33557a0ec77ffffffffffffbf101f7832a8000000000000665ddb04736 <|
  consChunk 288 0x7fffffffffffff4bc75e3823800000000000015a4c509ea37fffffffffffffde5ad8a214 <|
  consChunk 288 0x8000000000000130a428035880000000000004442a5ac6437ffffffffffffb4c81d341c8 <|
  consChunk 288 0x7ffffffffffffc50931929947fffffffffffff0892af374a7ffffffffffffff15f22bb84 <|
  consChunk 288 0x80000005519b4e9d6a3011ba800000034b66008c4c7cc43880000000000001d61a8f1f22 <|
  consChunk 288 0x80000000a96b713dabf30ce380000000f28a5fd68161956e80000002932bbf564312959c <|
  consChunk 288 0x800000000a4927902f991dc580000000304cc4650c1277828000000093acd082856b0816 <|
  consChunk 288 0x80000000084803e3eaff75768000000020a853e95778aace800000002e4eff8661a1d5a6 <|
  consChunk 288 0x8000000004833440f5c5ba53800000000c56edcba90bb1048000000003d43adf4511fc2f <|
  consChunk 288 0x8000000004b402fc05715696800000000017576b58c4bece800000000565fc4ba45b9e2d <|
  consChunk 288 0x8000000003535b5bf1e4f2598000000003566532626dfbcd8000000000694530971057d7 <|
  consChunk 288 0x80000000006ae1ffd3a97e2380000000017e36831e5fa92680000000002eca56a317b471 <|
  consChunk 288 0x80000000000003726283093f80000000003ec6c46804ef828000000002601db64ddfffb9 <|
  0x80000000001197ad1a7eb7d380000000001181998ea0086c80000000000000016e6e69b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3228` pass. -/
theorem node3228_first : firstCheck 3228 node3228 = true := by
  cega

/-- The fields `13` to `24` of the node `3228` pass. -/
theorem node3228_second : fieldsCheck 13 12 3228 node3228 = true := by
  cega

/-- The stored value of the node `3229`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3229 : ℕ :=
  consChunk 288 0x8000000000002a07f25b912c8000000000002141b37f12457fffffffffffe8dd5e839af5 <|
  consChunk 288 0x800000000000155fee9ac35d7ffffffffffff15ed2daf48c7fffffffffffe8ea399c4d42 <|
  consChunk 288 0x7ffffffffffff58d90ee058d80000000000003f20a32392d7ffffffffffff8a6f4f75c38 <|
  consChunk 288 0x80000000000004704a6f7ec77ffffffffffffed27e403a97800000000000094fe40fc55b <|
  consChunk 288 0x7ffffffffffffc83198850b57ffffffffffffc4f8c3b0e6380000000000005cc0f30716d <|
  consChunk 288 0x7fffffffffffff6d30dcea418000000000000105c8fc44667fffffffffffffd8888a077d <|
  consChunk 288 0x800000000000012ca016869680000000000003f062492e947ffffffffffffb9bbafb2bc4 <|
  consChunk 288 0x7ffffffffffffca352f8e6f67fffffffffffff2625b399188000000000000013442822b0 <|
  consChunk 288 0x800000051e48b4440fced7ec800000033ab2cf536fb52d7780000000000001cec62fa078 <|
  consChunk 288 0x80000000a1de9a5209cd9c5780000000e84db84ecdbc84678000000276a27554af4d69ab <|
  consChunk 288 0x8000000009c524bb265c4e27800000002e493b4ca263dbf0800000008da00ee87897b311 <|
  consChunk 288 0x8000000007ea6d01515ffbad800000001f82d04abc51efba800000002c2207ee8a7747e4 <|
  consChunk 288 0x800000000450bbbd48cd6adb800000000bcf23e10577bc8b800000000397c6b5aa7482a5 <|
  consChunk 288 0x80000000047bd3c25f9ee1d3800000000017768b509796a780000000053d586575cd0462 <|
  consChunk 288 0x80000000032d8e47881e593380000000033ad37ff49052eb800000000062cbb44cc8b027 <|
  consChunk 288 0x8000000000670d0ae74779d980000000017019013d0aa81780000000003043b4458e5e84 <|
  consChunk 288 0x800000000000035ad0c554eb800000000040c15dfdbb91d2800000000243c9d2a7f8090c <|
  0x800000000011157ff0884f9b800000000010fd8c5425c0e5800000000000000168055e6e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3229` pass. -/
theorem node3229_first : firstCheck 3229 node3229 = true := by
  cega

/-- The fields `13` to `24` of the node `3229` pass. -/
theorem node3229_second : fieldsCheck 13 12 3229 node3229 = true := by
  cega

/-- The stored value of the node `3230`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3230 : ℕ :=
  consChunk 288 0x80000000000025f3d567588b8000000000001cdc6f1a98a77fffffffffffeb23e13224a9 <|
  consChunk 288 0x800000000000136d2bf563f47ffffffffffff32b1d0ba7dd7fffffffffffeb4db3d1f7b5 <|
  consChunk 288 0x7ffffffffffff69ed1de87968000000000000374eaf3ae0e7ffffffffffff999d8953834 <|
  consChunk 288 0x80000000000004099426a59f7fffffffffffff26cb1380358000000000000876b255de9f <|
  consChunk 288 0x7ffffffffffffccd12ae241f7ffffffffffffca6d498c471800000000000053d7fdd777d <|
  consChunk 288 0x7fffffffffffff8aa794fdca80000000000000b9873669e67fffffffffffffd3bb39c6a8 <|
  consChunk 288 0x80000000000001274d0affe180000000000003a211d3577a7ffffffffffffbe601f25f38 <|
  consChunk 288 0x7ffffffffffffcf06256a65d7fffffffffffff421aaa509380000000000000311fbf15f0 <|
  consChunk 288 0x80000004ee611bba91790b00800000032b33f4341bc9558580000000000001c6b7cc87b1 <|
  consChunk 288 0x800000009ad108fcba6f509a80000000dea780398939b85d800000025babd097a9e3a9c7 <|
  consChunk 288 0x800000000949b551594aff18800000002c66d40334ff522f8000000087e31a136d48db91 <|
  consChunk 288 0x800000000793fd37803f4824800000001e6afe762450f42e800000002a17a41db21a9136 <|
  consChunk 288 0x800000000421388a97d475b0800000000b4e10794a590de080000000035f7909d2d8d990 <|
  consChunk 288 0x8000000004477dbb9ecf99a3800000000017b0c5c57a355b800000000516be7fc88833f1 <|
  consChunk 288 0x8000000003095d6b0616b2548000000003209809f156a20f80000000005d11a703e71074 <|
  consChunk 288 0x8000000000634d3f8b1da45f8000000001631705448b1f79800000000031b70332cb446c <|
  consChunk 288 0x8000000000000343d22d6f99800000000042b43cb6d67910800000000228ff97fef079b0 <|
  0x80000000001096d4466e622c8000000000107d13af4d4b35800000000000000161a71561

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3230` pass. -/
theorem node3230_first : firstCheck 3230 node3230 = true := by
  cega

/-- The fields `13` to `24` of the node `3230` pass. -/
theorem node3230_second : fieldsCheck 13 12 3230 node3230 = true := by
  cega

/-- The stored value of the node `3231`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3231 : ℕ :=
  consChunk 288 0x800000000000222f2edd3b6980000000000018e84870d7967fffffffffffed2bc4393f75 <|
  consChunk 288 0x800000000000119e9ca376557ffffffffffff4cbef83e2d57fffffffffffed80f9ca0545 <|
  consChunk 288 0x7ffffffffffff798b56e1da380000000000003036b9a01df7ffffffffffffa7724ca8218 <|
  consChunk 288 0x80000000000003ab538cf6027fffffffffffff7148725e5280000000000007ac8c1b1ff7 <|
  consChunk 288 0x7ffffffffffffd11a1697c757ffffffffffffcf74c8672da80000000000004b99f3a8c2a <|
  consChunk 288 0x7fffffffffffffa4765655348000000000000074f20f69a67fffffffffffffcfe977986d <|
  consChunk 288 0x8000000000000120cd30df05800000000000035900e972707ffffffffffffc2b9d3b3efe <|
  consChunk 288 0x7ffffffffffffd380b6afd637fffffffffffff5c72b17819800000000000004b4933420d <|
  consChunk 288 0x80000004c1b14a8630da762e800000031cd673ca5230099480000000000001bdf92cfa31 <|
  consChunk 288 0x80000000943b80eec33c1cf480000000d58ffc90ccf57810800000024234204d3aa68031 <|
  consChunk 288 0x8000000008d65f059a68398d800000002aa39b8d789d7b0e80000000827252c710a8b680 <|
  consChunk 288 0x800000000744314d7b493efc800000001d603f0fb4bbc2e180000000282e131a392f66b8 <|
  consChunk 288 0x8000000003f483986f9e9aeb800000000ad37a725bfaa25b80000000032b1915dbdcdfb3 <|
  consChunk 288 0x800000000416c25e602ea47c800000000018056f4aa389638000000004f20deba8f7f758 <|
  consChunk 288 0x8000000002e6c3ff84e23605800000000307a37e4f6fcded800000000058062f9587e7b9 <|
  consChunk 288 0x80000000005fa5f01969c33e8000000001571a4084d6a666800000000033204cb467a970 <|
  consChunk 288 0x800000000000032d641fd1348000000000449d1a1744e6ee80000000020fae958f592177 <|
  0x8000000000101b9cc247f1c480000000001000220c9e4d4980000000000000015b542c57

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3231` pass. -/
theorem node3231_first : firstCheck 3231 node3231 = true := by
  cega

/-- The fields `13` to `24` of the node `3231` pass. -/
theorem node3231_second : fieldsCheck 13 12 3231 node3231 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
