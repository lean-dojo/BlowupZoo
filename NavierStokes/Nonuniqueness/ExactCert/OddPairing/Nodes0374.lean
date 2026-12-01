/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0362
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2992` to `2999` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2992` to `2999`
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

* `node2992` to `node2999`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2992_first`, `_second` to `node2999_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2992`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2992 : ℕ :=
  consChunk 288 0x8000000000003fa57e08db8c800000000000589a6dcba3dd7fffffffffffbe184735301b <|
  consChunk 288 0x80000000000018a7f73852727fffffffffffda8a718714727fffffffffffde42887450e5 <|
  consChunk 288 0x7fffffffffffed2f62f6b2bf800000000000059fc5c831207fffffffffffec69d0ffbdcb <|
  consChunk 288 0x7ffffffffffffec563df02297fffffffffffefaa034cc468800000000000080385da7bdd <|
  consChunk 288 0x7ffffffffffff45a178a68c07ffffffffffffcb7534e5a27800000000000042c8a68a230 <|
  consChunk 288 0x80000000000000a6246b21ae800000000000030ed0cea40c800000000000030683c87c27 <|
  consChunk 288 0x7ffffffffffffb91b2c9c948800000000000088176e062da7ffffffffffffec9304e5667 <|
  consChunk 288 0x7ffffffffffffb1aab13140480000000000000777f82ae817ffffffffffffed6bff855fd <|
  consChunk 288 0x80000000a56bc4a5d7fb085480000000453b54bb99f5cefb7fffffffffffff520ab9033f <|
  consChunk 288 0x80000000180a7cd80723eaef8000000019008854c1e47e7280000000406f6d46d1f61691 <|
  consChunk 288 0x8000000000d0cd9415fd642580000000085db638ba7d185c800000000a94d40aab8f8e3d <|
  consChunk 288 0x8000000002335a98bb868bb28000000002c9d9adb03f467a800000000487a8f7baa52430 <|
  consChunk 288 0x8000000000533405b9a4bb898000000001310cc1453e2fa180000000001e2ee1d28308b6 <|
  consChunk 288 0x800000000074aa18d04c2c2f800000000022d91eb7da6a948000000000e3c7a8ad3946af <|
  consChunk 288 0x80000000006aa962aea907428000000000222b09d9f018d980000000002544f607377901 <|
  consChunk 288 0x80000000000ce20570762c4f80000000003b2f008eeef84f800000000033c22709807bf9 <|
  consChunk 288 0x80000000000008652ce0ae6380000000000accd917d9d19f80000000002e3ca983b74b9c <|
  0x800000000005a2677f5d24dc800000000005ddd858f5769880000000000000022acf2cdf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2992` pass. -/
theorem node2992_first : firstCheck 2992 node2992 = true := by
  cega

/-- The fields `13` to `24` of the node `2992` pass. -/
theorem node2992_second : fieldsCheck 13 12 2992 node2992 = true := by
  cega

/-- The stored value of the node `2993`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2993 : ℕ :=
  consChunk 288 0x800000000000428c4d90e63d8000000000005d58f8037fb57fffffffffffbb4e11a7d0d3 <|
  consChunk 288 0x8000000000001a125988ec427fffffffffffd8e5a21b56197fffffffffffdc4f374aaba4 <|
  consChunk 288 0x7fffffffffffec31461419e4800000000000061a37dc83657fffffffffffeb9e94929daa <|
  consChunk 288 0x7ffffffffffffef8cdc14f8b7fffffffffffeeed8a3678ac8000000000000862b0325f2c <|
  consChunk 288 0x7ffffffffffff3c9d7a039377ffffffffffffc7ed733af0a8000000000000442aa1f397a <|
  consChunk 288 0x80000000000000c18c1522a58000000000000345b333ff0e800000000000030709e1eacd <|
  consChunk 288 0x7ffffffffffffb7c9b9a864280000000000008e33605b62a7ffffffffffffeae926ee924 <|
  consChunk 288 0x7ffffffffffffae708ceff82800000000000005bdfccff307ffffffffffffebcbeed4f14 <|
  consChunk 288 0x80000000ac80ef2f44831bc6800000004828564d7917fee97fffffffffffff33721d9006 <|
  consChunk 288 0x8000000019102edc1ab10c64800000001a04be5fb35caf9d800000004321520f59f5163b <|
  consChunk 288 0x8000000000d9e082dea484da8000000008b5455966a0550a800000000b061b9032f11b6a <|
  consChunk 288 0x80000000024c4607d2ebb8658000000002e64141d7af4d148000000004b9dc5c57188db7 <|
  consChunk 288 0x800000000056a58d98f011ef80000000013c098db648373080000000001e486ee32640eb <|
  consChunk 288 0x800000000079392e965febc3800000000023b6d5e13fca8f8000000000eef98ec1fb9c59 <|
  consChunk 288 0x800000000070167bda92ee568000000000236720f2a9b512800000000026584ef8e50f29 <|
  consChunk 288 0x80000000000cfcc9522b33e880000000003d2e9205a6775c8000000000356734b4b4a33d <|
  consChunk 288 0x80000000000008be632212b280000000000ae911286960208000000000306d7b8be024a4 <|
  0x800000000005c259a3b56c118000000000060295bbde817580000000000000023878a43d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2993` pass. -/
theorem node2993_first : firstCheck 2993 node2993 = true := by
  cega

/-- The fields `13` to `24` of the node `2993` pass. -/
theorem node2993_second : fieldsCheck 13 12 2993 node2993 = true := by
  cega

/-- The stored value of the node `2994`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2994 : ℕ :=
  consChunk 288 0x8000000000004588815109f3800000000000624053141d317fffffffffffb874c30a3ebb <|
  consChunk 288 0x8000000000001b8b86b1ffb17fffffffffffd7369a9c23837fffffffffffda48a1c3901b <|
  consChunk 288 0x7fffffffffffeb2952e11ef8800000000000069b3fc2a7467fffffffffffead02af178e1 <|
  consChunk 288 0x7fffffffffffff31c483f60a7fffffffffffee2b2f690d3180000000000008c37e5a3a8e <|
  consChunk 288 0x7ffffffffffff33480f7a54e7ffffffffffffc43ba612f9d8000000000000456c50f0dbf <|
  consChunk 288 0x80000000000000df8e25faaa800000000000037f2e36ae2a800000000000030518725d58 <|
  consChunk 288 0x7ffffffffffffb693863882c8000000000000947bfcd11477ffffffffffffe928031fa39 <|
  consChunk 288 0x7ffffffffffffab270e2a6c7800000000000003cd6f399487ffffffffffffea14794cb76 <|
  consChunk 288 0x80000000b3f6304e5860b0fe800000004b3ec389a966d8077fffffffffffff120797a1b1 <|
  consChunk 288 0x800000001a22d940023a4efd800000001b1641dd00eff0518000000045f449fd702260ba <|
  consChunk 288 0x8000000000e38673855c32e08000000009110f6df95ece7e800000000b7d33fe6c18b879 <|
  consChunk 288 0x8000000002665eb34538958a80000000030410974c5820ab8000000004ee9d41e06d647f <|
  consChunk 288 0x80000000005a4759366e792480000000014783ba90658a1c80000000001e676ca0358f44 <|
  consChunk 288 0x80000000007e06113179aa66800000000024983a0a20c4168000000000fabd273bbbf9d5 <|
  consChunk 288 0x800000000075c6433e8b20b2800000000024b409a06b82fc8000000000277756a702da29 <|
  consChunk 288 0x80000000000d1641bf6f276280000000003f4737b0fa4eea8000000000371353cd40d1de <|
  consChunk 288 0x800000000000091bc0c953ee80000000000b06001a2d1da1800000000032b7d0aed4f8d5 <|
  0x800000000005e2e4a276eb778000000000062822cf2ef4ba80000000000000024690f05f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2994` pass. -/
theorem node2994_first : firstCheck 2994 node2994 = true := by
  cega

/-- The fields `13` to `24` of the node `2994` pass. -/
theorem node2994_second : fieldsCheck 13 12 2994 node2994 = true := by
  cega

/-- The stored value of the node `2995`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2995 : ℕ :=
  consChunk 288 0x8000000000004898eb1c9f18800000000000674ef26a17607fffffffffffb58e9304a0e1 <|
  consChunk 288 0x8000000000001d137da8bf347fffffffffffd57e5b4a326e7fffffffffffd82f023b72be <|
  consChunk 288 0x7fffffffffffea1796229a3b80000000000007230e75f8d27fffffffffffe9ff56ad1e00 <|
  consChunk 288 0x7fffffffffffff70b8b6c9357fffffffffffed63265d29ad80000000000009259019259a <|
  consChunk 288 0x7ffffffffffff29a26bb48857ffffffffffffc05f4fd8e688000000000000468690705b1 <|
  consChunk 288 0x8000000000000100649f8a3580000000000003bb47a7934480000000000003005b41cddf <|
  consChunk 288 0x7ffffffffffffb57dd9e0b0980000000000009aef01076517ffffffffffffe74f02e14f9 <|
  consChunk 288 0x7ffffffffffffa7d08c3b684800000000000001a16e959b57ffffffffffffe84517f4c4e <|
  consChunk 288 0x80000000bbd12efec6331986800000004e814ba86b1d4fbe7ffffffffffffeed937a408a <|
  consChunk 288 0x800000001b432fa88af89c2e800000001c35cf6013dce55c8000000048e9fab399455daa <|
  consChunk 288 0x8000000000edc95f4ebb23928000000009715022e757bff7800000000bfa6d5d43ff0381 <|
  consChunk 288 0x800000000281b1bdc2c28b9b8000000003235cea119359d48000000005260d697d536532 <|
  consChunk 288 0x80000000005e1c582798bcf280000000015382bb1cf77b8e80000000001e8d8e4f68bfde <|
  consChunk 288 0x80000000008314a96f5edd468000000000257d815b4aa1a180000000010718f248fa6cd3 <|
  consChunk 288 0x80000000007bbb35ffa5848380000000002612ddc5d77f13800000000028a2eff8816d3a <|
  consChunk 288 0x80000000000d2ec2584df0a78000000000417a9a67be7d3b800000000038c6535968feba <|
  consChunk 288 0x800000000000097d74ebb13f80000000000b240c38764ea78000000000351c9a6f67ee49 <|
  0x800000000006065a3536b7108000000000064e7a2547f59c8000000000000002551bcfca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2995` pass. -/
theorem node2995_first : firstCheck 2995 node2995 = true := by
  cega

/-- The fields `13` to `24` of the node `2995` pass. -/
theorem node2995_second : fieldsCheck 13 12 2995 node2995 = true := by
  cega

/-- The stored value of the node `2996`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2996 : ℕ :=
  consChunk 288 0x8000000000004bbbf906c8848000000000006c82a27d16a97fffffffffffb29e45570c5a <|
  consChunk 288 0x8000000000001eaa1ced6be67fffffffffffd3be28ce493d7fffffffffffd602c8b31306 <|
  consChunk 288 0x7fffffffffffe8fc33cd7b5580000000000007b1ced5683b7fffffffffffe92d04457be2 <|
  consChunk 288 0x7fffffffffffffb621c0c2217fffffffffffec95b739b69e80000000000009886fd93497 <|
  consChunk 288 0x7ffffffffffff1fae976ba5b7ffffffffffffbc58415ab38800000000000047713add069 <|
  consChunk 288 0x80000000000001244e4bfc2180000000000003f9fff6e9f380000000000002f8751102eb <|
  consChunk 288 0x7ffffffffffffb48ea00bdb78000000000000a189758e8467ffffffffffffe55db1a1638 <|
  consChunk 288 0x7ffffffffffffa46fdecf3b77ffffffffffffff34c21d2d27ffffffffffffe65d6cb9dd2 <|
  consChunk 288 0x80000000c417ea60184920b18000000051f2d21f915021447ffffffffffffec5da6de03b <|
  consChunk 288 0x800000001c71ef4d014454cb800000001d642c31772585b7800000004c041bbb81089eb6 <|
  consChunk 288 0x8000000000f8b3d2a4b74c138000000009d64677f5ab4e67800000000c7e1ab8787cea9b <|
  consChunk 288 0x80000000029e4c855cb3e3f18000000003443ca59d606ef58000000005604fa43b462ed1 <|
  consChunk 288 0x80000000006227a79b60c8248000000001600e820507962e80000000001ebcbe1f1e441b <|
  consChunk 288 0x80000000008869182b7a67d380000000002666f6fcfdf2ac80000000011413862125092b <|
  consChunk 288 0x800000000081f7cfc30843a780000000002784cb6159b4ed800000000029dc0d74d7bf85 <|
  consChunk 288 0x80000000000d46b80b510d13800000000043ca7e1aa2d61780000000003a800b73b2ca74 <|
  consChunk 288 0x80000000000009e3af70fd0f80000000000b43ae98964b3f8000000000379ccf029381ab <|
  0x8000000000062d11ab62f9bc80000000000675947e2ae3e28000000000000002641d108a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2996` pass. -/
theorem node2996_first : firstCheck 2996 node2996 = true := by
  cega

/-- The fields `13` to `24` of the node `2996` pass. -/
theorem node2996_second : fieldsCheck 13 12 2996 node2996 = true := by
  cega

/-- The stored value of the node `2997`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2997 : ℕ :=
  consChunk 288 0x8000000000004eefa4bf0eb280000000000071d86aad53247fffffffffffafa73fee2146 <|
  consChunk 288 0x800000000000204f1c17d6d37fffffffffffd1f797157a707fffffffffffd3c4a51aa6e4 <|
  consChunk 288 0x7fffffffffffe7d76b5fe18a8000000000000847a3f5c8427fffffffffffe85a506d305c <|
  consChunk 288 0x80000000000000027df90cf27fffffffffffebc3422713bb80000000000009eb8f698d45 <|
  consChunk 288 0x7ffffffffffff156f95e0c417ffffffffffffb826ac63e8d800000000000048230863d63 <|
  consChunk 288 0x800000000000014b8f0b19a0800000000000043b5109a56a80000000000002ecfeb2f225 <|
  consChunk 288 0x7ffffffffffffb3cc791bf118000000000000a8479269d607ffffffffffffe353c716833 <|
  consChunk 288 0x7ffffffffffffa1087060ae67fffffffffffffc81d75658e7ffffffffffffe45d4cc7e5a <|
  consChunk 288 0x80000000ccd0bfdc464e003a80000000559674776a0455b07ffffffffffffe9a9d4e0ddd <|
  consChunk 288 0x800000001dafdfa458f8817b800000001ea2267c8bf40d4b800000004f4477556a2b80f2 <|
  consChunk 288 0x80000000010450f24be3b5f7800000000a4034fbcfd9cf50800000000d089213784a8cc0 <|
  consChunk 288 0x8000000002bc3c9e9b8f0e48800000000366c773da74b2a880000000059d87c91c7c1595 <|
  consChunk 288 0x8000000000666c94f4370a9580000000016d2f8be20356c480000000001ef7218d80ff2b <|
  consChunk 288 0x80000000008e07b87dc73c3c80000000002754ff8951f0db800000000121b38951ec951d <|
  consChunk 288 0x8000000000887e87c09f741e8000000000290b15fb2fbf4980000000002b23b21ea6bfd4 <|
  consChunk 288 0x80000000000d5eaccd6c8f9d80000000004638c34e1a9aa580000000003c4061d4f9a8c0 <|
  consChunk 288 0x8000000000000a4ea0da4cf380000000000b657548f66e4680000000003a39699e007ee3 <|
  0x80000000000654a5ec04c9738000000000069fbf4b6c4229800000000000000273988d3e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2997` pass. -/
theorem node2997_first : firstCheck 2997 node2997 = true := by
  cega

/-- The fields `13` to `24` of the node `2997` pass. -/
theorem node2997_second : fieldsCheck 13 12 2997 node2997 = true := by
  cega

/-- The stored value of the node `2998`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2998 : ℕ :=
  consChunk 288 0x8000000000005231605dcf54800000000000774c6a874a9d7fffffffffffacada41c0ae4 <|
  consChunk 288 0x80000000000022020432484f7fffffffffffd02c95db0b347fffffffffffd1759364827c <|
  consChunk 288 0x7fffffffffffe6a99d0bd34880000000000008e4a71652137fffffffffffe7888f4ba5dd <|
  consChunk 288 0x800000000000005652967e897fffffffffffeaec433525908000000000000a4e442ad629 <|
  consChunk 288 0x7ffffffffffff0ae98fd5e6a7ffffffffffffb3cb394d29a8000000000000489169fd96e <|
  consChunk 288 0x80000000000001767033a1b3800000000000047f2cd0ee4980000000000002dd861fb0ed <|
  consChunk 288 0x7ffffffffffffb33ecc4b19b8000000000000af249f2e3dd7ffffffffffffe131334486c <|
  consChunk 288 0x7ffffffffffff9d9e53083a57fffffffffffff982c08673d7ffffffffffffe244cd63a86 <|
  consChunk 288 0x80000000d6027347a0222f9d80000000596f91772ad996d37ffffffffffffe6b9912e95f <|
  consChunk 288 0x800000001efdd376ade132fa800000001ff095dd3e6020848000000052acebf70d9d3045 <|
  consChunk 288 0x800000000110ac83d3a74089800000000aaf6239215da4f4800000000d9a2c892903ff9d <|
  consChunk 288 0x8000000002db8fd8da9600d780000000038b16625fbed6588000000005dddac0b35405fe <|
  consChunk 288 0x80000000006aeea0593e433080000000017aeef48989d9be80000000001f3f208cae8421 <|
  consChunk 288 0x800000000093f52476dcf037800000000028481e1142bb7f80000000012fffb09aad889d <|
  consChunk 288 0x80000000008f51cfb1eead6280000000002aa7180b6bb6e280000000002c7af45d5416e7 <|
  consChunk 288 0x80000000000d774b72ee807e800000000048c769dd98c86d80000000003e074f38957042 <|
  consChunk 288 0x8000000000000abe79fe59ea80000000000b8a0574bda4ae80000000003cf36b8bd4e824 <|
  0x8000000000067d0f6aef0403800000000006cf0d95a433638000000000000002839229b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2998` pass. -/
theorem node2998_first : firstCheck 2998 node2998 = true := by
  cega

/-- The fields `13` to `24` of the node `2998` pass. -/
theorem node2998_second : fieldsCheck 13 12 2998 node2998 = true := by
  cega

/-- The stored value of the node `2999`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2999 : ℕ :=
  consChunk 288 0x800000000000557e004564588000000000007cd9b1e9beec7fffffffffffa9b66b5d137f <|
  consChunk 288 0x80000000000023c226b5d3307fffffffffffce5f7f1b39377fffffffffffcf16e999672d <|
  consChunk 288 0x7fffffffffffe5734fd55e838000000000000988e522eacd7fffffffffffe6b954de2c80 <|
  consChunk 288 0x80000000000000b22b692b177fffffffffffea1156ec091b8000000000000aafc2916810 <|
  consChunk 288 0x7ffffffffffff002205ffba27ffffffffffffaf471fdb9a7800000000000048b05e912c0 <|
  consChunk 288 0x80000000000001a5410d310c80000000000004c57b97be1e80000000000002c98d850292 <|
  consChunk 288 0x7ffffffffffffb2edda238918000000000000b61ace3fefc7ffffffffffffdef62c6c963 <|
  consChunk 288 0x7ffffffffffff9a3657b60247fffffffffffff631334b3227ffffffffffffe01453db048 <|
  consChunk 288 0x80000000dfb43965ec3fbcfb800000005d81d1d3a94710507ffffffffffffe3886c7dfdf <|
  consChunk 288 0x80000000205caa5f14f0538e8000000021505c586f88a66b80000000563f6e89a710ce15 <|
  consChunk 288 0x80000000011dd2f91f617164800000000b24195ba4c20435800000000e3346996012727f <|
  consChunk 288 0x8000000002fc544c3419c3e68000000003b144204460de1d8000000006216ea67ea0b3ab <|
  consChunk 288 0x80000000006fb17f454fb433800000000189569844de574a80000000001f976f4fe1cc14 <|
  consChunk 288 0x80000000009a363c78409a0580000000002940f9e28e19db80000000013efec0939d716f <|
  consChunk 288 0x8000000000967415044db00980000000002c5a445829ed0f80000000002de3030d69d49f <|
  consChunk 288 0x80000000000d91639cdef32d80000000004b78950ac3e2af80000000003fd4e5caea4d0c <|
  consChunk 288 0x8000000000000b336bbae86680000000000bb21d70d58f1a80000000003fcbde37a30fa9 <|
  0x800000000006a644348fa932800000000006ffbd32e58e188000000000000002940dcf05

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2999` pass. -/
theorem node2999_first : firstCheck 2999 node2999 = true := by
  cega

/-- The fields `13` to `24` of the node `2999` pass. -/
theorem node2999_second : fieldsCheck 13 12 2999 node2999 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
