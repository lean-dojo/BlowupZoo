/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0155
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1336` to `1343` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1336` to `1343`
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

* `node1336` to `node1343`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1336_first`, `_second` to `node1343_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1336`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1336 : ℕ :=
  consChunk 288 0x80000000000000032387342880000000000000114d9e4d027ffffffffffffff096bec69c <|
  consChunk 288 0x80000000000000028e467e0c7ffffffffffffffc81fd8cf97ffffffffffffffb2ec6ce1f <|
  consChunk 288 0x7ffffffffffffffe864cc66b800000000000000162016e3f7ffffffffffffffdfeb77355 <|
  consChunk 288 0x8000000000000000b40844017fffffffffffffff40b62ff38000000000000001695f9b86 <|
  consChunk 288 0x7fffffffffffffff6d71dd5a7fffffffffffffff739be0298000000000000000b1e7d527 <|
  consChunk 288 0x7fffffffffffffffd4d3cccd8000000000000000a4e56dbb7ffffffffffffffffffb8534 <|
  consChunk 288 0x7fffffffffffffffeaa6ac078000000000000000626e64357fffffffffffffffaa68452b <|
  consChunk 288 0x7fffffffffffffffb6a6fcca7fffffffffffffffe9695aaf7fffffffffffffff97686ffe <|
  consChunk 288 0x8000000000000000506fccfd8000000000000000462892d07ffffffffffffffffd7849cc <|
  consChunk 288 0x8000000000000000367f7d7a80000000000000003ec08d6380000000000000004cf2b379 <|
  consChunk 288 0x800000000000000004b393968000000000000000276839cd80000000000000003110d356 <|
  consChunk 288 0x8000000000000000115be17e80000000000000001a1e5ba8800000000000000021238823 <|
  consChunk 288 0x80000000000000000005decb80000000000000000ca90fea800000000000000006a7fc5a <|
  consChunk 288 0x800000000000000002bb4646800000000000000001e1b5f780000000000000000938d46e <|
  consChunk 288 0x8000000000000000046c9fa58000000000000000000475708000000000000000052b544d <|
  consChunk 288 0x8000000000000000018b4b7e8000000000000000013e1d52800000000000000001760215 <|
  consChunk 288 0x8000000000000001ca9b0c96800000000000000000fee31e8000000000000000004ea5c5 <|
  0x80000000000000bf7a867b4c800000000000068323d02c5f8000000000000001a7a08278

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1336` pass. -/
theorem node1336_first : firstCheck 1336 node1336 = true := by
  cega

/-- The fields `13` to `24` of the node `1336` pass. -/
theorem node1336_second : fieldsCheck 13 12 1336 node1336 = true := by
  cega

/-- The stored value of the node `1337`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1337 : ℕ :=
  consChunk 288 0x800000000000000317f8f9fe80000000000000110a0217ef7ffffffffffffff0d2e83a32 <|
  consChunk 288 0x800000000000000284d8fbab7ffffffffffffffc8f15ee547ffffffffffffffb41113899 <|
  consChunk 288 0x7ffffffffffffffe8b8ffca280000000000000015cbeec227ffffffffffffffe060ab98b <|
  consChunk 288 0x8000000000000000b181e2c27fffffffffffffff43416f568000000000000001644a445d <|
  consChunk 288 0x7fffffffffffffff6f68f9e17fffffffffffffff75cb85cb8000000000000000af80d2f0 <|
  consChunk 288 0x7fffffffffffffffd544ab048000000000000000a282af687fffffffffffffffffd7a6b7 <|
  consChunk 288 0x7fffffffffffffffeb1ae41f8000000000000000611d09037fffffffffffffffabbe8af2 <|
  consChunk 288 0x7fffffffffffffffb7bc98c67fffffffffffffffe9e26fae7fffffffffffffff98ea1e1a <|
  consChunk 288 0x80000000000000003666d7de800000000000000030642be67ffffffffffffffffd685a22 <|
  consChunk 288 0x80000000000000002256c92d80000000000000002845d7f9800000000000000032e437f4 <|
  consChunk 288 0x800000000000000002b727b480000000000000001813b00a80000000000000001e273770 <|
  consChunk 288 0x800000000000000009eaa2c580000000000000000edf6697800000000000000012ee9ac5 <|
  consChunk 288 0x80000000000000000010d59780000000000000000725f384800000000000000003b03587 <|
  consChunk 288 0x800000000000000001b5e4d3800000000000000000ed000c8000000000000000053ffadd <|
  consChunk 288 0x80000000000000000294d22480000000000000000015afa8800000000000000002bbdc15 <|
  consChunk 288 0x800000000000000000ca52c1800000000000000000daa313800000000000000000b4e774 <|
  consChunk 288 0x8000000000000001c38416ce8000000000000000007ac6988000000000000000004f4b74 <|
  0x80000000000000baabd259dc8000000000000675f5247ffb8000000000000001a79a4fbf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1337` pass. -/
theorem node1337_first : firstCheck 1337 node1337 = true := by
  cega

/-- The fields `13` to `24` of the node `1337` pass. -/
theorem node1337_second : fieldsCheck 13 12 1337 node1337 = true := by
  cega

/-- The stored value of the node `1338`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1338 : ℕ :=
  consChunk 288 0x80000000000000030d0a1db68000000000000010c7f3bbf77ffffffffffffff10dac7e2f <|
  consChunk 288 0x80000000000000027beadfa87ffffffffffffffc9b9a65c87ffffffffffffffb52aa5c85 <|
  consChunk 288 0x7ffffffffffffffe90743873800000000000000157ae54687ffffffffffffffe0cf12280 <|
  consChunk 288 0x8000000000000000af2648eb7fffffffffffffff458de90680000000000000015f8af975 <|
  consChunk 288 0x7fffffffffffffff7131ce9f7fffffffffffffff77f3bf118000000000000000ad50a4a3 <|
  consChunk 288 0x7fffffffffffffffd5970a0e8000000000000000a03edaa47fffffffffffffffffa34363 <|
  consChunk 288 0x7fffffffffffffffeb9c5a2680000000000000005feb54417fffffffffffffffad10b185 <|
  consChunk 288 0x7fffffffffffffffb8c6f1c37fffffffffffffffea68e3317fffffffffffffff9a5741f7 <|
  consChunk 288 0x8000000000000000469de04a80000000000000004191d6d57ffffffffffffffffd4c00c1 <|
  consChunk 288 0x800000000000000024308fbe80000000000000002dc9d0d280000000000000003ef0e741 <|
  consChunk 288 0x8000000000000000024d324f8000000000000000159c126f80000000000000001d2b89c4 <|
  consChunk 288 0x800000000000000007182dc380000000000000000b1e357180000000000000000f21bf11 <|
  consChunk 288 0x80000000000000000039dd54800000000000000004d79fc6800000000000000002749a25 <|
  consChunk 288 0x800000000000000001ce5bfc8000000000000000003b1804800000000000000003b75918 <|
  consChunk 288 0x800000000000000001e6b91b800000000000000000505b708000000000000000015867ce <|
  consChunk 288 0x8000000000000000003baf9280000000000000000126a99080000000000000000022a311 <|
  consChunk 288 0x8000000000000001bc8acc64800000000000000000197db6800000000000000000aa2698 <|
  0x80000000000000bd626f83f98000000000000668dee552338000000000000001a795ba2f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1338` pass. -/
theorem node1338_first : firstCheck 1338 node1338 = true := by
  cega

/-- The fields `13` to `24` of the node `1338` pass. -/
theorem node1338_second : fieldsCheck 13 12 1338 node1338 = true := by
  cega

/-- The stored value of the node `1339`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1339 : ℕ :=
  consChunk 288 0x8000000000000003026ee8138000000000000010872241ab7ffffffffffffff14757768c <|
  consChunk 288 0x800000000000000273402fba7ffffffffffffffca7ca9a0b7ffffffffffffffb63d6d5be <|
  consChunk 288 0x7ffffffffffffffe952b7271800000000000000152bcb3117ffffffffffffffe139fd8f6 <|
  consChunk 288 0x8000000000000000acdf318c7fffffffffffffff47bf42aa80000000000000015af5d375 <|
  consChunk 288 0x7fffffffffffffff72e651ce7fffffffffffffff7a136c9f8000000000000000ab390967 <|
  consChunk 288 0x7fffffffffffffffd5de692780000000000000009e0ba4dc7fffffffffffffffff6a3f50 <|
  consChunk 288 0x7fffffffffffffffec20922680000000000000005ec795ee7fffffffffffffffae5db439 <|
  consChunk 288 0x7fffffffffffffffb9ca7a607fffffffffffffffeaf231bf7fffffffffffffff9bb987c2 <|
  consChunk 288 0x8000000000000000743a4a8280000000000000006c033e2b7ffffffffffffffffd2bea46 <|
  consChunk 288 0x80000000000000003adcd35e80000000000000004b1c0110800000000000000067a1bfca <|
  consChunk 288 0x800000000000000003cec0008000000000000000224a617a80000000000000002f351f4f <|
  consChunk 288 0x80000000000000000b4b38138000000000000000120b2cbc800000000000000018f58aef <|
  consChunk 288 0x8000000000000000005f6f55800000000000000007b1b84c800000000000000003fe4833 <|
  consChunk 288 0x800000000000000002f465828000000000000000005ec73a800000000000000005ec4776 <|
  consChunk 288 0x800000000000000002f7acfc800000000000000000849a5480000000000000000228b282 <|
  consChunk 288 0x80000000000000000055a2e4800000000000000001e5b23580000000000000000037a842 <|
  consChunk 288 0x8000000000000001b5aea6648000000000000000002af4b280000000000000000115d0d3 <|
  0x80000000000000be69be7b2b800000000000065bda5f1a928000000000000001a7947296

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1339` pass. -/
theorem node1339_first : firstCheck 1339 node1339 = true := by
  cega

/-- The fields `13` to `24` of the node `1339` pass. -/
theorem node1339_second : fieldsCheck 13 12 1339 node1339 = true := by
  cega

/-- The stored value of the node `1340`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1340 : ℕ :=
  consChunk 288 0x8000000000000002f7d5a070800000000000001047362cc57ffffffffffffff1803a9319 <|
  consChunk 288 0x80000000000000026a982d497ffffffffffffffcb3eb41317ffffffffffffffb74e0dbd1 <|
  consChunk 288 0x7ffffffffffffffe99eb7e6180000000000000014dd582787ffffffffffffffe1a504b12 <|
  consChunk 288 0x8000000000000000aa94af8f7fffffffffffffff49fbe1528000000000000001565b5eca <|
  consChunk 288 0x7fffffffffffffff74a27fc67fffffffffffffff7c295e118000000000000000a9194b56 <|
  consChunk 288 0x7fffffffffffffffd62fccb180000000000000009bd9a1d77fffffffffffffffff395528 <|
  consChunk 288 0x7fffffffffffffffec9c50f380000000000000005d9eb1327fffffffffffffffafa48172 <|
  consChunk 288 0x7fffffffffffffffbacc0d0f7fffffffffffffffeb730ee77fffffffffffffff9d1b6301 <|
  consChunk 288 0x80000000000000009a1cc3da80000000000000008d2e3f0d7ffffffffffffffffd116afb <|
  consChunk 288 0x800000000000000053f5f35d800000000000000068643e3a80000000000000008bdacd03 <|
  consChunk 288 0x8000000000000000060055fe800000000000000033df89d5800000000000000045a36dc8 <|
  consChunk 288 0x8000000000000000131dff6480000000000000001e06d140800000000000000028679e2e <|
  consChunk 288 0x80000000000000000062e99880000000000000000d65ad7a8000000000000000070d77f5 <|
  consChunk 288 0x800000000000000004391ac48000000000000000013afc4080000000000000000a157596 <|
  consChunk 288 0x800000000000000004eb72cb80000000000000000087da4780000000000000000483bc3b <|
  consChunk 288 0x8000000000000000010378318000000000000000027c45b2800000000000000000e2bfee <|
  consChunk 288 0x8000000000000001aeef208a800000000000000000a0b2d68000000000000000013ad0c1 <|
  0x80000000000000bdf1e7079c800000000000064ee3ef4d498000000000000001a7976a14

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1340` pass. -/
theorem node1340_first : firstCheck 1340 node1340 = true := by
  cega

/-- The fields `13` to `24` of the node `1340` pass. -/
theorem node1340_second : fieldsCheck 13 12 1340 node1340 = true := by
  cega

/-- The stored value of the node `1341`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1341 : ℕ :=
  consChunk 288 0x8000000000000002ecf80ca0800000000000001007e35b657ffffffffffffff1b89c24bc <|
  consChunk 288 0x800000000000000261bb31b17ffffffffffffffcc03777577ffffffffffffffb86087bb8 <|
  consChunk 288 0x7ffffffffffffffe9ee27b9f800000000000000148e707557ffffffffffffffe2133da64 <|
  consChunk 288 0x8000000000000000a83250497fffffffffffffff4c64a58a80000000000000015192cc13 <|
  consChunk 288 0x7fffffffffffffff767e550c7fffffffffffffff7e349c838000000000000000a6d54a1f <|
  consChunk 288 0x7fffffffffffffffd69d33e88000000000000000999b90667fffffffffffffffff1b5518 <|
  consChunk 288 0x7fffffffffffffffed060bb180000000000000005c6039c77fffffffffffffffb0e43b1d <|
  consChunk 288 0x7fffffffffffffffbbcfe3697fffffffffffffffebe1d8b97fffffffffffffff9e85d1bd <|
  consChunk 288 0x80000000000000009929b060800000000000000089d919207ffffffffffffffffd047a0a <|
  consChunk 288 0x80000000000000005ae14f8780000000000000006d96a55b80000000000000008ddd8f72 <|
  consChunk 288 0x80000000000000000713f33180000000000000003bee284380000000000000004e0c0d00 <|
  consChunk 288 0x80000000000000001824114d800000000000000025393391800000000000000030c63190 <|
  consChunk 288 0x8000000000000000004185ee80000000000000001144b7bd8000000000000000091ec160 <|
  consChunk 288 0x80000000000000000491d7108000000000000000021abec980000000000000000cc82e2d <|
  consChunk 288 0x80000000000000000627cec380000000000000000057854f8000000000000000067a0f89 <|
  consChunk 288 0x800000000000000001b681ee8000000000000000026ec14f8000000000000000019749ea <|
  consChunk 288 0x8000000000000001a84bb93180000000000000000119d96a800000000000000000fadb92 <|
  0x80000000000000d81ce8a6708000000000000641feddbf1b8000000000000001a79dc5e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1341` pass. -/
theorem node1341_first : firstCheck 1341 node1341 = true := by
  cega

/-- The fields `13` to `24` of the node `1341` pass. -/
theorem node1341_second : fieldsCheck 13 12 1341 node1341 = true := by
  cega

/-- The stored value of the node `1342`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1342 : ℕ :=
  consChunk 288 0x8000000000000002e1aa3e03800000000000000fc8f83d847ffffffffffffff1f0a94a54 <|
  consChunk 288 0x80000000000000025886680a7ffffffffffffffcccd4563a7ffffffffffffffb977634e0 <|
  consChunk 288 0x7ffffffffffffffea42d1418800000000000000143e604c87ffffffffffffffe28696ff2 <|
  consChunk 288 0x8000000000000000a5ab6d7d7fffffffffffffff4f0df2e780000000000000014c829112 <|
  consChunk 288 0x7fffffffffffffff7888b8a97fffffffffffffff8034a7928000000000000000a45b71ca <|
  consChunk 288 0x7fffffffffffffffd731c4118000000000000000974924c07fffffffffffffffff16d66c <|
  consChunk 288 0x7fffffffffffffffed57f22580000000000000005b01efa47fffffffffffffffb21c6b08 <|
  consChunk 288 0x7fffffffffffffffbcd8b35c7fffffffffffffffec38a7457fffffffffffffff9ffe7760 <|
  consChunk 288 0x800000000000000071c981288000000000000000646a7ff17ffffffffffffffffd09fe85 <|
  consChunk 288 0x800000000000000049b5a3828000000000000000562c557c80000000000000006bac2618 <|
  consChunk 288 0x800000000000000006246180800000000000000033b0a5f9800000000000000041568536 <|
  consChunk 288 0x800000000000000016302d67800000000000000021a6984380000000000000002b1bf42b <|
  consChunk 288 0x800000000000000000168f8580000000000000001017f92f8000000000000000087b62bd <|
  consChunk 288 0x800000000000000003b2ef2680000000000000000245e3a080000000000000000bc66797 <|
  consChunk 288 0x800000000000000005a53d4f8000000000000000001b09fa8000000000000000066cb1a9 <|
  consChunk 288 0x800000000000000001db4d65800000000000000001c6aae4800000000000000001c0cd04 <|
  consChunk 288 0x8000000000000001a1c3f14480000000000000000132c260800000000000000000898f02 <|
  0x80000000000000dc5e50f746800000000000063539db02df8000000000000001a7a398eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1342` pass. -/
theorem node1342_first : firstCheck 1342 node1342 = true := by
  cega

/-- The fields `13` to `24` of the node `1342` pass. -/
theorem node1342_second : fieldsCheck 13 12 1342 node1342 = true := by
  cega

/-- The stored value of the node `1343`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1343 : ℕ :=
  consChunk 288 0x8000000000000002d5e383a4800000000000000f8a6725067ffffffffffffff2286d75c0 <|
  consChunk 288 0x80000000000000024ef2e4397ffffffffffffffcd9c973567ffffffffffffffba932d4a4 <|
  consChunk 288 0x7ffffffffffffffea9d09e6a80000000000000013ecffe337ffffffffffffffe2ff72d60 <|
  consChunk 288 0x8000000000000000a2fdc3287fffffffffffffff51fb7f7380000000000000014725a2e4 <|
  consChunk 288 0x7fffffffffffffff7ac46c627fffffffffffffff822997d98000000000000000a1a857ee <|
  consChunk 288 0x7fffffffffffffffd7ef7a4a800000000000000094e0b8317fffffffffffffffff2cd9cb <|
  consChunk 288 0x7fffffffffffffffed91248d80000000000000005981da987fffffffffffffffb34d2008 <|
  consChunk 288 0x7fffffffffffffffbde722c47fffffffffffffffec7687ac7fffffffffffffffa18676e3 <|
  consChunk 288 0x800000000000000043b7c67c80000000000000003b12ce377ffffffffffffffffd22cb15 <|
  consChunk 288 0x80000000000000002e294211800000000000000034f30610800000000000000040cd18b9 <|
  consChunk 288 0x800000000000000003f269e2800000000000000021a47a2a8000000000000000299f7990 <|
  consChunk 288 0x80000000000000000ec5b6198000000000000000161ea8ba80000000000000001beda7c5 <|
  consChunk 288 0x8000000000000000000512ec80000000000000000ac6868b800000000000000005a2a8d7 <|
  consChunk 288 0x8000000000000000024ec8ac800000000000000001984757800000000000000007d7eb95 <|
  consChunk 288 0x800000000000000003c84cab80000000000000000003a2a9800000000000000004626741 <|
  consChunk 288 0x80000000000000000152b96e8000000000000000010b7aa48000000000000000013cd7cd <|
  consChunk 288 0x80000000000000019b574c2f800000000000000000d6cc538000000000000000004271a2 <|
  0x80000000000000bdd7201b588000000000000628afac49158000000000000001a7a19724

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1343` pass. -/
theorem node1343_first : firstCheck 1343 node1343 = true := by
  cega

/-- The fields `13` to `24` of the node `1343` pass. -/
theorem node1343_second : fieldsCheck 13 12 1343 node1343 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
