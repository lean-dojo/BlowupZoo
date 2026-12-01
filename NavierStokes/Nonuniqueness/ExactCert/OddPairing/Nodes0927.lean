/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0915
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7416` to `7423` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7416` to `7423`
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

* `node7416` to `node7423`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7416_first`, `_second` to `node7423_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7416`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7416 : ℕ :=
  consChunk 288 0x7ffffffffffff4676eed505d7fffffffffffeefa0ca39c8680000000000013027fc77dc0 <|
  consChunk 288 0x7ffffffffffffaac2e3662c18000000000000501ddd34d87800000000000068727ac9269 <|
  consChunk 288 0x800000000000024c525759d57ffffffffffffebd69b2dbb780000000000003fb26710074 <|
  consChunk 288 0x7fffffffffffff0408fe1a8f800000000000021dabe820777ffffffffffffdfce53dee8a <|
  consChunk 288 0x80000000000000abdfa7920a800000000000010b449823357ffffffffffffec1450b6721 <|
  consChunk 288 0x80000000000000916b47b9187fffffffffffff433fb8289a7fffffffffffffedd8e7f943 <|
  consChunk 288 0x800000000000002a3b9f47397fffffffffffff0165a43ec480000000000000ee398d7553 <|
  consChunk 288 0x800000000000002999a917a280000000000000221f534e868000000000000083f510e54c <|
  consChunk 288 0x800000036116cf7f8eb1257d80000003af91e007e5e6c7c07ffffffffffffffac2fef911 <|
  consChunk 288 0x800000006feffb12a56f5d6480000000bbcf8e9450385e3a80000001dabe76a066457bdd <|
  consChunk 288 0x80000000053ebfd61ecd017e8000000033dfad32f0570bca800000005ecc31fb63094c9f <|
  consChunk 288 0x800000000bd1f8d0a9f48bef8000000012d9e1c5f99de905800000001a9c6500f157f605 <|
  consChunk 288 0x800000000361b399bb3633af800000000546dd711611dbac800000000327540ba4ec122f <|
  consChunk 288 0x80000000039682f60d393fdc80000000001935f5402d8a8d8000000003946120c6845abf <|
  consChunk 288 0x80000000021e68dcbed7bb628000000001d3e27fe0af9ef58000000000e2e849e1e82d24 <|
  consChunk 288 0x800000000014dcf372901b8180000000018ddf91b764613a800000000034210a0bbb6646 <|
  consChunk 288 0x800000000000000db423269280000000000c357edd504f228000000000df128b2a8f1896 <|
  0x80000000000a2a3ec33ffbc180000000000a258429394a1180000000000000001d7b0da9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7416` pass. -/
theorem node7416_first : firstCheck 7416 node7416 = true := by
  cega

/-- The fields `13` to `24` of the node `7416` pass. -/
theorem node7416_second : fieldsCheck 13 12 7416 node7416 = true := by
  cega

/-- The stored value of the node `7417`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7417 : ℕ :=
  consChunk 288 0x7ffffffffffff46f0a33c3847fffffffffffef153fe1577880000000000012d78e3ccf4e <|
  consChunk 288 0x7ffffffffffffab3b42cce9980000000000004fe245412f580000000000006875680ce5a <|
  consChunk 288 0x800000000000024dac5996b67ffffffffffffebd207c1a1980000000000003f9e8b9cd68 <|
  consChunk 288 0x7fffffffffffff0390834be28000000000000219ef5b629a7ffffffffffffe00fdf30f33 <|
  consChunk 288 0x80000000000000ad057227d7800000000000010a38e4f4717ffffffffffffebf5043a7fe <|
  consChunk 288 0x800000000000008e6f879bbb7fffffffffffff458721832e7fffffffffffffec84ad11f4 <|
  consChunk 288 0x800000000000002924d629f77fffffffffffff0236b67b8b80000000000000ec45cf580a <|
  consChunk 288 0x800000000000002812fb24e18000000000000021d103c98480000000000000875cdc6262 <|
  consChunk 288 0x8000000361e026dbb2176f8b80000003b35e97af5f8b5fa97ffffffffffffff9c947def9 <|
  consChunk 288 0x8000000070005271a9ebfb0880000000bc7bcd74004834ee80000001dc16f15ff524b44f <|
  consChunk 288 0x800000000544578d17412c918000000034226c97ef5d7b62800000005ede1a8ca1b5cad1 <|
  consChunk 288 0x800000000bda7f8ce175d1268000000012cad01e0063c715800000001ab272b1258c4655 <|
  consChunk 288 0x80000000036488a29ac131bd80000000055216c4fa4a8c1380000000032dd6975ffd304b <|
  consChunk 288 0x800000000390dfaf0161a3e080000000001956dd4c72fed6800000000394e00a665ab4ce <|
  consChunk 288 0x8000000002244e4e124ef6ea8000000001d485df722f56648000000000e10e6e5f9fe5f8 <|
  consChunk 288 0x80000000001512ed062f538b8000000001922446884ded18800000000033bce2bc3cae52 <|
  consChunk 288 0x800000000000000d6fcb1fb980000000000c2860441303c48000000000dc301386e0a0c8 <|
  0x80000000000a28c3f2249f9a80000000000a241ca0750a0880000000000000001d281019

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7417` pass. -/
theorem node7417_first : firstCheck 7417 node7417 = true := by
  cega

/-- The fields `13` to `24` of the node `7417` pass. -/
theorem node7417_second : fieldsCheck 13 12 7417 node7417 = true := by
  cega

/-- The stored value of the node `7418`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7418 : ℕ :=
  consChunk 288 0x7ffffffffffff476ea78b2ae7fffffffffffef30758f7bcb80000000000012acd77c1252 <|
  consChunk 288 0x7ffffffffffffabb453d4a5780000000000004fa56c1204280000000000006874c26f2cd <|
  consChunk 288 0x800000000000024ef3ff3dbc7ffffffffffffebce597296180000000000003f884281f73 <|
  consChunk 288 0x7fffffffffffff03308e2c828000000000000216246ef4917ffffffffffffe050986faf1 <|
  consChunk 288 0x80000000000000ae3313b4a48000000000000109279251ac7ffffffffffffebd73e0a2e8 <|
  consChunk 288 0x800000000000008b78b644927fffffffffffff47c03ee50c7fffffffffffffeb41f02377 <|
  consChunk 288 0x800000000000002815346b7c7fffffffffffff0328f43d3380000000000000ea5299c171 <|
  consChunk 288 0x8000000000000026adf12865800000000000002173b4d2ec800000000000008ab42e063a <|
  consChunk 288 0x8000000362bf0eb8e73c3ddc80000003b736b4476d5fbb8c7ffffffffffffff8dc690f29 <|
  consChunk 288 0x8000000070141701b10f24e780000000bd2cecbbd8f43ff580000001dd78df0ec999aca7 <|
  consChunk 288 0x80000000054a1e76ebc4bbe6800000003465fcdf02ef3e75800000005ef1131c0ec8e958 <|
  consChunk 288 0x800000000be2baa0f44454eb8000000012bc38449b39667c800000001ac9da5b44ad7575 <|
  consChunk 288 0x80000000036769fb5aa8ef5780000000055da40e1d9c2d3f800000000334586828fe6a18 <|
  consChunk 288 0x80000000038b4cae107640358000000000197b02c48b144b800000000395bd57f1648b9c <|
  consChunk 288 0x80000000022a0c20429d15438000000001d528c31c6492328000000000df20be67a464f5 <|
  consChunk 288 0x8000000000154331e69feaae800000000196a85e1ff3e1068000000000335797d678aad2 <|
  consChunk 288 0x800000000000000d2ce341bc80000000000c1e0693ecd50b8000000000d968c292407539 <|
  0x80000000000a2740091c42d980000000000a22ab947d5a6080000000000000001cd5c7da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7418` pass. -/
theorem node7418_first : firstCheck 7418 node7418 = true := by
  cega

/-- The fields `13` to `24` of the node `7418` pass. -/
theorem node7418_second : fieldsCheck 13 12 7418 node7418 = true := by
  cega

/-- The stored value of the node `7419`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7419 : ℕ :=
  consChunk 288 0x7ffffffffffff47f0eedbaaf7fffffffffffef4baeac8a1a80000000000012825a6c993a <|
  consChunk 288 0x7ffffffffffffac2e11ce25e80000000000004f675422c7780000000000006870955cd27 <|
  consChunk 288 0x8000000000000250295fdc127ffffffffffffebcb8d35fe280000000000003f6f99a5ed9 <|
  consChunk 288 0x7fffffffffffff02e871e76c80000000000002124c05ca7a7ffffffffffffe090805e09b <|
  consChunk 288 0x80000000000000af67f22fbe800000000000010810b43e1f7ffffffffffffebbafd2b700 <|
  consChunk 288 0x800000000000008887ae62ac7fffffffffffff49eb0c2dac7fffffffffffffea1082d979 <|
  consChunk 288 0x80000000000000270cf1c1857fffffffffffff043b4a204f80000000000000e85fee323b <|
  consChunk 288 0x80000000000000256a000998800000000000002108238e7b800000000000008dfa40f5a1 <|
  consChunk 288 0x8000000363b383dc13eabedc80000003bb1a32fea0bf135d7ffffffffffffff7fcb376b0 <|
  consChunk 288 0x80000000702b5513889a8af780000000bde302bc7477a3d480000001dee46304d590968c <|
  consChunk 288 0x80000000055014d366516c348000000034aa61a9a1f4567b800000005f0528e28ced80ae <|
  consChunk 288 0x800000000beaabd476489cee8000000012ae220cb7c37dc6800000001ae29fc3bfcce8e2 <|
  consChunk 288 0x80000000036a57c4b9e436c28000000005698498a64118e580000000033ad8a54cb2e198 <|
  consChunk 288 0x800000000385cca94a8d7cb7800000000019a21cbd6a0e5f800000000396fa0128de243a <|
  consChunk 288 0x80000000022f9fb3f5fd32928000000001d5cb2f4ca678da8000000000dd214b05146ac7 <|
  consChunk 288 0x8000000000156d7e413e2de180000000019b6ba5b83dbf4a800000000032f1a3dc19a671 <|
  consChunk 288 0x800000000000000ceb62eae680000000000c167d67c453888000000000d6bdaedcf09d20 <|
  0x80000000000a25b3324546ad80000000000a21313232dfb880000000000000001c8434c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7419` pass. -/
theorem node7419_first : firstCheck 7419 node7419 = true := by
  cega

/-- The fields `13` to `24` of the node `7419` pass. -/
theorem node7419_second : fieldsCheck 13 12 7419 node7419 = true := by
  cega

/-- The stored value of the node `7420`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7420 : ℕ :=
  consChunk 288 0x7ffffffffffff487769b3c847fffffffffffef66ebfaaf9f800000000000125816276200 <|
  consChunk 288 0x7ffffffffffffaca875ff5df80000000000004f28023ae9180000000000006868ee7c6bb <|
  consChunk 288 0x80000000000002514caff4a37ffffffffffffebc99f4ee4a80000000000003f54a07af4f <|
  consChunk 288 0x7fffffffffffff02b7776ccb800000000000020e671024407ffffffffffffe0cf963bfdb <|
  consChunk 288 0x80000000000000b0a383fe6c8000000000000106f45db0fc7ffffffffffffeba03f49304 <|
  consChunk 288 0x80000000000000859d4cdfd67fffffffffffff4c0781b38f7fffffffffffffe8f03b86cf <|
  consChunk 288 0x80000000000000260c39bb2a7fffffffffffff056c99b60280000000000000e66dccff1a <|
  consChunk 288 0x80000000000000244697502280000000000000208f063bf880000000000000912e5dee9d <|
  consChunk 288 0x8000000364bd84f409a59cfc80000003bf0914a41bc82fb87ffffffffffffff72a730ca7 <|
  consChunk 288 0x80000000704618abd1453fc880000000be9e24f077b999a680000001e059a0f9809f02b7 <|
  consChunk 288 0x8000000005563ad473745eae8000000034ef9ecba2a41ad4800000005f1a69994bfefe47 <|
  consChunk 288 0x800000000bf2553a6cc4024c8000000012a095297c84ea4f800000001afcc642a8fded9e <|
  consChunk 288 0x80000000036d522305d7b3e0800000000575b798bea855098000000003415689f387c05c <|
  consChunk 288 0x800000000380624c0091f490800000000019cbdced5553ee80000000039896d54ba09140 <|
  consChunk 288 0x800000000235069422d2ea1c8000000001d66d29b23e47a58000000000db1231e22a47a2 <|
  consChunk 288 0x800000000015919d6c1a97e38000000001a06dd17aa4d3a68000000000328b7f8cbfbc47 <|
  consChunk 288 0x800000000000000cab41b34a80000000000c11c51c5ca3018000000000d42fd5cac2d8e9 <|
  0x80000000000a241dc1d38fae80000000000a1fadd07a468080000000000000001c33569f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7420` pass. -/
theorem node7420_first : firstCheck 7420 node7420 = true := by
  cega

/-- The fields `13` to `24` of the node `7420` pass. -/
theorem node7420_second : fieldsCheck 13 12 7420 node7420 = true := by
  cega

/-- The stored value of the node `7421`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7421 : ℕ :=
  consChunk 288 0x7ffffffffffff4902088fee17fffffffffffef822e28531b800000000000122e09cfc03c <|
  consChunk 288 0x7ffffffffffffad2379bdc0a80000000000004ee77b3d0eb8000000000000685ddb626dc <|
  consChunk 288 0x80000000000002525e23eb627ffffffffffffebc88bfa53880000000000003f37661f110 <|
  consChunk 288 0x7fffffffffffff029ceadd47800000000000020a7676c8ed7ffffffffffffe10dd95fe5a <|
  consChunk 288 0x80000000000000b1e540d1fa8000000000000105d2a22a4f7ffffffffffffeb8701d760f <|
  consChunk 288 0x8000000000000082ba64d6a77fffffffffffff4e159bfd967fffffffffffffe7e0ed5885 <|
  consChunk 288 0x8000000000000025133309097fffffffffffff06bbc41f2680000000000000e47c36d0d5 <|
  consChunk 288 0x8000000000000023431f9f30800000000000002009130c3580000000000000944fd635cf <|
  consChunk 288 0x8000000365dd074b2097168c80000003c303533c8fdbcee27ffffffffffffff665e9734d <|
  consChunk 288 0x8000000070646a839149982d80000000bf5e63c8a44c08bb80000001e1d8b51cae0b8b1b <|
  consChunk 288 0x80000000055c9072e7b44a41800000003535b6a96aad7375800000005f30e0d439907327 <|
  consChunk 288 0x800000000bf9b8adbe963f9c800000001293986693839106800000001b184fce9d96f1b6 <|
  consChunk 288 0x8000000003705939677019498000000005823be9ced8e731800000000347d13ec0f823bf <|
  consChunk 288 0x80000000037b101797a91cc4800000000019f7f08e42bb2a80000000039a94539b0a3913 <|
  consChunk 288 0x80000000023a3e5bc3b51c068000000001d70eb50f6da5418000000000d8f58895805110 <|
  consChunk 288 0x800000000015af6c36e90dca8000000001a5ae6e8d17b32a80000000003225a3a7491485 <|
  consChunk 288 0x800000000000000c6c776b1e80000000000c0fd369a3aba58000000000d1c015996aad92 <|
  0x80000000000a22802150ba1980000000000a1e21db7cd72f80000000000000001be32d28

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7421` pass. -/
theorem node7421_first : firstCheck 7421 node7421 = true := by
  cega

/-- The fields `13` to `24` of the node `7421` pass. -/
theorem node7421_second : fieldsCheck 13 12 7421 node7421 = true := by
  cega

/-- The stored value of the node `7422`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7422 : ℕ :=
  consChunk 288 0x7ffffffffffff4990be365ec7fffffffffffef9d75f566ef8000000000001204346f2de3 <|
  consChunk 288 0x7ffffffffffffad9f185e3b480000000000004ea5c2238868000000000000684f6773718 <|
  consChunk 288 0x80000000000002535dd542c27ffffffffffffebc8500f31e80000000000003f17f7a0ff7 <|
  consChunk 288 0x7fffffffffffff029827f77180000000000002067b07f79c7ffffffffffffe14b4ab26c9 <|
  consChunk 288 0x80000000000000b32c93b4ec8000000000000104ab972f337ffffffffffffeb6f4322489 <|
  consChunk 288 0x800000000000007fdfb46b307fffffffffffff501562d5cf7fffffffffffffe6e2611c86 <|
  consChunk 288 0x800000000000002422063f227fffffffffffff0827b3e41980000000000000e28b2e0fac <|
  consChunk 288 0x80000000000000225ef94f82800000000000001f7706760780000000000000975dfefd7f <|
  consChunk 288 0x800000036711ed4d10b57d6080000003c708d8db0e1beea57ffffffffffffff5af48ff4e <|
  consChunk 288 0x8000000070864db5e3d0c33280000000c023c77748dd173280000001e361ad9bb13eab37 <|
  consChunk 288 0x800000000563154e9ac0173380000000357ca8dd27fa6b1c800000005f4895ca55853410 <|
  consChunk 288 0x800000000c00d76004772805800000001287310d4c735746800000001b353c4e61726b71 <|
  consChunk 288 0x8000000003736d25a942a8b080000000058f0fdb6da5c51d80000000034e47b736c9a510 <|
  consChunk 288 0x800000000375d84b8d450ef080000000001a2601deac608e80000000039cf292835ebc18 <|
  consChunk 288 0x80000000023f449d7699ce368000000001d7afcda0c457a28000000000d6cd4b9a34bb22 <|
  consChunk 288 0x800000000015c6da5ac75f168000000001ab2cd8967dbfdc800000000031c0898c16219f <|
  consChunk 288 0x800000000000000c2efc191d80000000000c10944aaa20818000000000cf6f29a95fa769 <|
  0x80000000000a20dab721c0ec80000000000a1c8dbc2e783780000000000000001b989ce9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7422` pass. -/
theorem node7422_first : firstCheck 7422 node7422 = true := by
  cega

/-- The fields `13` to `24` of the node `7422` pass. -/
theorem node7422_second : fieldsCheck 13 12 7422 node7422 = true := by
  cega

/-- The stored value of the node `7423`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7423 : ℕ :=
  consChunk 288 0x7ffffffffffff4a2381542da7fffffffffffefb8c44da28680000000000011da94dc0254 <|
  consChunk 288 0x7ffffffffffffae1b508fa8780000000000004e62d698b1a8000000000000683d9a69715 <|
  consChunk 288 0x80000000000002544bafee207ffffffffffffebc8e96f4f680000000000003ef65eca47a <|
  consChunk 288 0x7fffffffffffff02a8a2d5c18000000000000202756a36667ffffffffffffe187edba94f <|
  consChunk 288 0x80000000000000b478d14f6280000000000001037f55589a7ffffffffffffeb59030ee70 <|
  consChunk 288 0x800000000000007d0ddcfb6e7fffffffffffff5206ee27577fffffffffffffe5f45035b4 <|
  consChunk 288 0x800000000000002338e29f9c7fffffffffffff09af63f5c980000000000000e09ab7ea57 <|
  consChunk 288 0x8000000000000021997b8a5b800000000000001ed9a79d46800000000000009a582e3fec <|
  consChunk 288 0x80000003685c00f31a16c4b980000003cb1979bec388d39c7ffffffffffffff506b14ac5 <|
  consChunk 288 0x8000000070abbe9d354ab2dc80000000c0ee4e6f34f8932180000001e4f486fd8496f1ae <|
  consChunk 288 0x800000000569c8a0c9b8981b8000000035c4716f10935ba4800000005f618a085ee07227 <|
  consChunk 288 0x800000000c07b193ad547b6980000000127b6298a266712d800000001b5389573d1589b2 <|
  consChunk 288 0x8000000003768dfd6082acdc80000000059c31170fc7475d800000000354b89a9a50c323 <|
  consChunk 288 0x800000000370bcd9c66c5d8480000000001a55b9ff6c063180000000039fb13ad880b0f1 <|
  consChunk 288 0x80000000024416d30de4f5a28000000001d85066e431bda68000000000d49b546d769666 <|
  consChunk 288 0x800000000015d7eaadc7dde28000000001b0e834bc8a12b08000000000315caa8590c92f <|
  consChunk 288 0x800000000000000bf2c7f8f980000000000c13eb058ef8dc8000000000cd3daa0ae2a2a2 <|
  0x80000000000a1f2dc6d5fcf180000000000a1af1b89d038780000000000000001b52e272

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7423` pass. -/
theorem node7423_first : firstCheck 7423 node7423 = true := by
  cega

/-- The fields `13` to `24` of the node `7423` pass. -/
theorem node7423_second : fieldsCheck 13 12 7423 node7423 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
