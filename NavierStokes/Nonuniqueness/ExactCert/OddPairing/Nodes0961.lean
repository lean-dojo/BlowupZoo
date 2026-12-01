/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0949
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7688` to `7695` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7688` to `7695`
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

* `node7688` to `node7695`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7688_first`, `_second` to `node7695_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7688`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7688 : ℕ :=
  consChunk 288 0x80000000000000f5456551f1800000000000010f341689827ffffffffffffef31ad8ddb8 <|
  consChunk 288 0x8000000000000080443338db7fffffffffffff5f5c332fdf7fffffffffffff3a2e6f292d <|
  consChunk 288 0x7fffffffffffffb8d404be91800000000000001f9e74cbda7fffffffffffffa39ade8e22 <|
  consChunk 288 0x800000000000001544117dc17fffffffffffffd72e6bc12e80000000000000358f99065b <|
  consChunk 288 0x7fffffffffffffe2658e81f47fffffffffffffe62971fe368000000000000021467009da <|
  consChunk 288 0x7ffffffffffffff55a3a24b6800000000000001b01f8d624800000000000000295ad49d4 <|
  consChunk 288 0x7ffffffffffffffd31e03a718000000000000010ea79bd847ffffffffffffff1b5953b6c <|
  consChunk 288 0x7ffffffffffffff4aa9ab90f7ffffffffffffffefb5480727ffffffffffffff0bb385de1 <|
  consChunk 288 0x80000005b1e1c51fc71bb69180000005c912f38e7532706e80000000000000011891d376 <|
  consChunk 288 0x80000001831466aed048a4d9800000028ce830ef634735bb8000000462cb80fc6864cb8e <|
  consChunk 288 0x800000000d656374f12902d8800000007b76bf0ebd3ce41480000000e8485fcccd654ab0 <|
  consChunk 288 0x800000001bc06f6021b049f980000000309f14aae9d6e98d800000004f1c1f16d5344f30 <|
  consChunk 288 0x8000000007bf62b35ee097e3800000001091ebbbacc6b0518000000008f58dd34c7aa4f0 <|
  consChunk 288 0x800000000c3835e21f8c31f08000000000c1495059415d09800000000df607a14d4f2a89 <|
  consChunk 288 0x800000000401118a09b9c7f68000000005653309b5a5631a8000000001490407e3ed2b42 <|
  consChunk 288 0x80000000000dc19829e3aa7e8000000003ee00f6c31549fd800000000032533e8ca225f5 <|
  consChunk 288 0x800000000000000029c13d2b80000000000d2829d6f6a99f80000000022c728791f1c279 <|
  0x800000000009c458e8136380800000000009c3e695f215838000000000000000030a8cd2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7688` pass. -/
theorem node7688_first : firstCheck 7688 node7688 = true := by
  cega

/-- The fields `13` to `24` of the node `7688` pass. -/
theorem node7688_second : fieldsCheck 13 12 7688 node7688 = true := by
  cega

/-- The stored value of the node `7689`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7689 : ℕ :=
  consChunk 288 0x80000000000000f40142da17800000000000010d50333a7b7ffffffffffffef572a204a4 <|
  consChunk 288 0x80000000000000802ce9012d7fffffffffffff5f867d00767fffffffffffff3ab64c314c <|
  consChunk 288 0x7fffffffffffffb914e1bf56800000000000001f8f47a31d7fffffffffffffa3c2c4b4ee <|
  consChunk 288 0x8000000000000015380a3a3e7fffffffffffffd75074c7d48000000000000035568904c9 <|
  consChunk 288 0x7fffffffffffffe2691d20257fffffffffffffe633d0a7fb80000000000000213c92f58c <|
  consChunk 288 0x7ffffffffffffff562ac59dd800000000000001affae717f800000000000000296fb662a <|
  consChunk 288 0x7ffffffffffffffd2c229c8e8000000000000010dbccbd417ffffffffffffff1ae9c45f9 <|
  consChunk 288 0x7ffffffffffffff4c1604a8d7ffffffffffffffefe4a098e7ffffffffffffff0cf072aff <|
  consChunk 288 0x80000005ae935f45ff26c84280000005c4b83122168ac49a80000000000000010a60ce19 <|
  consChunk 288 0x80000001839e333ef040726f800000028cf6654cc70c9b96800000046164cfc57ca2ec4b <|
  consChunk 288 0x800000000d69e67b325672af800000007bab22487aceedaa80000000e8c4b2eb373a9fd4 <|
  consChunk 288 0x800000001bb3b852e2623bcc80000000308ba120aaa843ee800000004f1b24dff7738d35 <|
  consChunk 288 0x8000000007b858024fea56208000000010941a86995fa3bb8000000008f3851bb8dd8532 <|
  consChunk 288 0x800000000c410968498a817e8000000000c005f199feb1e1800000000dfd52906de09710 <|
  consChunk 288 0x80000000040419f7f772bde380000000056e314566542701800000000149da6cc9dfb610 <|
  consChunk 288 0x80000000000dd1edd48558918000000003f0fe5926f552a08000000000339ef5f4cccd43 <|
  consChunk 288 0x800000000000000029822c9c80000000000d0435c0fccc2480000000022966816af4d124 <|
  0x800000000009bfb5949ef3dd800000000009bf434cfba3748000000000000000030898f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7689` pass. -/
theorem node7689_first : firstCheck 7689 node7689 = true := by
  cega

/-- The fields `13` to `24` of the node `7689` pass. -/
theorem node7689_second : fieldsCheck 13 12 7689 node7689 = true := by
  cega

/-- The stored value of the node `7690`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7690 : ℕ :=
  consChunk 288 0x80000000000000f2aba6b3c3800000000000010b5b74534f7ffffffffffffef7d8549893 <|
  consChunk 288 0x80000000000000800eb719977fffffffffffff5fbbc1403c7fffffffffffff3b4d0579ab <|
  consChunk 288 0x7fffffffffffffb959175782800000000000001f7ec0f93d7fffffffffffffa3ee890d40 <|
  consChunk 288 0x800000000000001529f770557fffffffffffffd7761bde60800000000000003519a70921 <|
  consChunk 288 0x7fffffffffffffe26e2263287fffffffffffffe63fdb604f80000000000000213026302c <|
  consChunk 288 0x7ffffffffffffff56a9e30d5800000000000001afc457dc68000000000000002976f5c46 <|
  consChunk 288 0x7ffffffffffffffd265881ac8000000000000010cd0a3b0e7ffffffffffffff1a88fb67d <|
  consChunk 288 0x7ffffffffffffff4d97cc7837fffffffffffffff0085a16d7ffffffffffffff0e39ab083 <|
  consChunk 288 0x80000005ab35e22326ea4f7780000005c05055cf59fc13638000000000000000fcf5db56 <|
  consChunk 288 0x8000000184238017cd45fff3800000028cfc51b9f16f5b5e800000045ff0de3ae04d93a3 <|
  consChunk 288 0x800000000d6e68aa4255742f800000007bdf44009a01911380000000e93f48c38a22aca3 <|
  consChunk 288 0x800000001ba6979ae75952138000000030780e0bc5df51bf800000004f1a3bb942bd8e7b <|
  consChunk 288 0x8000000007b133c62a24a448800000001095cbfe83d34ae28000000008f144823b7fc163 <|
  consChunk 288 0x800000000c49ae27700743bb8000000000bec05cede12b04800000000e044ff726b684f6 <|
  consChunk 288 0x800000000407323b3c7a74b68000000005771c313752b00b80000000014abe2416a32147 <|
  consChunk 288 0x80000000000de964e09a521e8000000003f4237c065d16c4800000000034ef173f1ac1d8 <|
  consChunk 288 0x80000000000000002944cc2880000000000cdfdd1939ed488000000002267c39117aef61 <|
  0x800000000009bb002e9cb8fd800000000009ba8dee6d20cf800000000000000003069ce2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7690` pass. -/
theorem node7690_first : firstCheck 7690 node7690 = true := by
  cega

/-- The fields `13` to `24` of the node `7690` pass. -/
theorem node7690_second : fieldsCheck 13 12 7690 node7690 = true := by
  cega

/-- The stored value of the node `7691`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7691 : ℕ :=
  consChunk 288 0x80000000000000f144c2228b800000000000010956163aab7ffffffffffffefa4bb7b502 <|
  consChunk 288 0x800000000000007fe995f9677fffffffffffff5ffbfe04557fffffffffffff3bf282e5ea <|
  consChunk 288 0x7fffffffffffffb9a096c7ac800000000000001f6ce2a7457fffffffffffffa41e2bf7a1 <|
  consChunk 288 0x800000000000001519d7e2da7fffffffffffffd79f59f7cd8000000000000034d905591f <|
  consChunk 288 0x7fffffffffffffe274acc9627fffffffffffffe64d8d7f158000000000000021211f34a2 <|
  consChunk 288 0x7ffffffffffffff57212c171800000000000001af7b78466800000000000000297117344 <|
  consChunk 288 0x7ffffffffffffffd208df5a68000000000000010be3bacf07ffffffffffffff1a372d424 <|
  consChunk 288 0x7ffffffffffffff4f2e6d4417fffffffffffffff0210e62b7ffffffffffffff0f8e4a449 <|
  consChunk 288 0x80000005a7c92e67099fd7b980000005bbdb4ba945374e0c8000000000000000f053878f <|
  consChunk 288 0x8000000184a42e6f518bf035800000028cf9d2884f636436800000045e6f85c92ab9e10b <|
  consChunk 288 0x800000000d72e8b9edabe9a3800000007c1317de45ade83c80000000e9b80a43a244c1b3 <|
  consChunk 288 0x800000001b990dcf45cd12308000000030645a15f91492c7800000004f195d634e529892 <|
  consChunk 288 0x8000000007a9f644df3eb6b6800000001096fe0f1fad73188000000008eecbf52bb442e7 <|
  consChunk 288 0x800000000c5221790a1134958000000000bd78f5493a7c46800000000e0afc0764a6ac8d <|
  consChunk 288 0x80000000040a59bd00b4539180000000057ff2a01618f45880000000014baf2297d9e305 <|
  consChunk 288 0x80000000000e07fabb87a0828000000003f76f3e8ba98707800000000036434a0a56d2f9 <|
  consChunk 288 0x80000000000000002909111280000000000cbb749ef53093800000000223b4d8df750c0a <|
  0x800000000009b638c54e2f49800000000009b5c689981c988000000000000000030498b4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7691` pass. -/
theorem node7691_first : firstCheck 7691 node7691 = true := by
  cega

/-- The fields `13` to `24` of the node `7691` pass. -/
theorem node7691_second : fieldsCheck 13 12 7691 node7691 = true := by
  cega

/-- The stored value of the node `7692`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7692 : ℕ :=
  consChunk 288 0x80000000000000efcc8a4b7b800000000000010740159d247ffffffffffffefccccfb92a <|
  consChunk 288 0x800000000000007fbd5536967fffffffffffff60475e7e857fffffffffffff3ca6df8185 <|
  consChunk 288 0x7fffffffffffffb9eb7073b0800000000000001f59a261e17fffffffffffffa451d0a581 <|
  consChunk 288 0x8000000000000015079e77b67fffffffffffffd7cc3ba6218000000000000034949c6453 <|
  consChunk 288 0x7fffffffffffffe27cd96f6d7fffffffffffffe65ce53ac980000000000000210f634e4e <|
  consChunk 288 0x7ffffffffffffff57917032a800000000000001af1f38307800000000000000295edd75a <|
  consChunk 288 0x7ffffffffffffffd1acc3c238000000000000010af5f800d7ffffffffffffff19f4c47af <|
  consChunk 288 0x7ffffffffffffff50d9a2e747fffffffffffffff02f2d5cd7ffffffffffffff10edef01e <|
  consChunk 288 0x80000005a44d05391a64122a80000005b758dff0be77d2688000000000000000e47e02ea <|
  consChunk 288 0x8000000185201263e18cfce2800000028ceeb07873948945800000045ce0836c127e361d <|
  consChunk 288 0x800000000d7764df269e932d800000007c468d1d19e716ac80000000ea2ed80ca03378fe <|
  consChunk 288 0x800000001b8b19c3629678a7800000003050816703249991800000004f188082f312ecf1 <|
  consChunk 288 0x8000000007a29fa203026769800000001097ad6ee20e05748000000008ec1ac7ce2c248e <|
  consChunk 288 0x800000000c5a603a6b2872af8000000000bc30172df2c2f2800000000e115218d76e597e <|
  consChunk 288 0x80000000040d8fd3cadfd700800000000588b34226575ea980000000014cad44016c69be <|
  consChunk 288 0x80000000000e2da6e9d949578000000003fae052baff995f8000000000379b3b6b722f47 <|
  consChunk 288 0x800000000000000028cef0c580000000000c9750aede1223800000000221114872ffff09 <|
  0x800000000009b15f6b386ce0800000000009b0ed3111965d800000000000000003028c84

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7692` pass. -/
theorem node7692_first : firstCheck 7692 node7692 = true := by
  cega

/-- The fields `13` to `24` of the node `7692` pass. -/
theorem node7692_second : fieldsCheck 13 12 7692 node7692 = true := by
  cega

/-- The stored value of the node `7693`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7693 : ℕ :=
  consChunk 288 0x80000000000000ee42cc1dcd8000000000000105194490417ffffffffffffeff5bc9f0d9 <|
  consChunk 288 0x800000000000007f89a8b1487fffffffffffff609e2c35c97fffffffffffff3d6a589a3b <|
  consChunk 288 0x7fffffffffffffba39ca3b7a800000000000001f44ed83247fffffffffffffa489b22284 <|
  consChunk 288 0x8000000000000014f335faa57fffffffffffffd7fcdae57d80000000000000344c52cd93 <|
  consChunk 288 0x7fffffffffffffe286cf84887fffffffffffffe66de27cad8000000000000020faccbace <|
  consChunk 288 0x7ffffffffffffff57fbf2459800000000000001aeae144d780000000000000029413b0d1 <|
  consChunk 288 0x7ffffffffffffffd151a525e8000000000000010a06c384b7ffffffffffffff19c24bb00 <|
  consChunk 288 0x7ffffffffffffff52995aeee7fffffffffffffff03307c1b7ffffffffffffff125890d08 <|
  consChunk 288 0x80000005a0c1184086ce6d4880000005b2c8d1af86b7aa0a8000000000000000d97a8d90 <|
  consChunk 288 0x800000018596f9e4fa5f7ba9800000028cdaaaae59f46a62800000045b43860559ecc825 <|
  consChunk 288 0x800000000d7bdb2132f66c13800000007c79916db369d99180000000eaa38f35537359fa <|
  consChunk 288 0x800000001b7cb9789db7868280000000303c7f29a2dfedfb800000004f179abf1ac28d14 <|
  consChunk 288 0x80000000079b2fe9b2d06849800000001097d63b16f1c4d48000000008e93007febe1dd7 <|
  consChunk 288 0x800000000c62670da02d53028000000000bae60f69e66d90800000000e174d1a76a6ca93 <|
  consChunk 288 0x800000000410d3e252a9cdb48000000005915cb03213754080000000014db8572ab725c8 <|
  consChunk 288 0x80000000000e5a59e6b111828000000003fe755d862672e1800000000038f699f514da6d <|
  consChunk 288 0x8000000000000000289660d680000000000c73c4b5e5457f80000000021e923ec4620a72 <|
  0x800000000009ac7436f68a56800000000009ac01fb84676180000000000000000300786c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7693` pass. -/
theorem node7693_first : firstCheck 7693 node7693 = true := by
  cega

/-- The fields `13` to `24` of the node `7693` pass. -/
theorem node7693_second : fieldsCheck 13 12 7693 node7693 = true := by
  cega

/-- The stored value of the node `7694`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7694 : ℕ :=
  consChunk 288 0x80000000000000eca74920578000000000000102e1690da67fffffffffffff01f8df4a8f <|
  consChunk 288 0x800000000000007f4e3be2667fffffffffffff6100b975387fffffffffffff3e3d35347f <|
  consChunk 288 0x7fffffffffffffba8bd12a11800000000000001f2eaea4937fffffffffffffa4c6132b85 <|
  consChunk 288 0x8000000000000014dc86c5cb7fffffffffffffd83155cf4e8000000000000034000969b4 <|
  consChunk 288 0x7fffffffffffffe292b97eb57fffffffffffffe6808557668000000000000020e3326028 <|
  consChunk 288 0x7ffffffffffffff586227014800000000000001ae26642ec80000000000000029193995b <|
  consChunk 288 0x7ffffffffffffffd0f7dea2b80000000000000109155202c7ffffffffffffff19a050728 <|
  consChunk 288 0x7ffffffffffffff546d8787f7fffffffffffffff02ce2a747ffffffffffffff13ce42f1e <|
  consChunk 288 0x800000059d251d3471f64f1080000005ae2ae38d3a98c4408000000000000000cf4e7391 <|
  consChunk 288 0x800000018608b506529ad371800000028cbd82d90bba9f4a8000000459983febf642b79a <|
  consChunk 288 0x800000000d8049b8b13dcf05800000007cac142cb6741cb680000000eb160ed96fba2afd <|
  consChunk 288 0x800000001b6deb3f80f3dddb8000000030284f42fa91b7bb800000004f16a31290a6f400 <|
  consChunk 288 0x800000000793a720d3c1ffd280000000109774bdfd0f42d78000000008e60ae5a9aa027b <|
  consChunk 288 0x800000000c6a32a7316a65d08000000000b99b14b35670a8800000000e1ce81f13bcde74 <|
  consChunk 288 0x8000000004142575042973c8800000000599ed7c33b98dd480000000014ed02bb1b52243 <|
  consChunk 288 0x80000000000e8dfb7d205ef88000000004022d1803d5868880000000003a55117e528519 <|
  consChunk 288 0x8000000000000000285f570480000000000c512236be3b7880000000021c385833155474 <|
  0x800000000009a77740e5d727800000000009a705015d776e800000000000000002fe5c85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7694` pass. -/
theorem node7694_first : firstCheck 7694 node7694 = true := by
  cega

/-- The fields `13` to `24` of the node `7694` pass. -/
theorem node7694_second : fieldsCheck 13 12 7694 node7694 = true := by
  cega

/-- The stored value of the node `7695`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7695 : ℕ :=
  consChunk 288 0x80000000000000eaf9d6d16d8000000000000100985e16277fffffffffffff04a4348776 <|
  consChunk 288 0x800000000000007f0ac710707fffffffffffff616f49ad3d7fffffffffffff3f1fab3d4b <|
  consChunk 288 0x7fffffffffffffbae1a9a0cd800000000000001f16d3ce6e7fffffffffffffa5072c5fc0 <|
  consChunk 288 0x8000000000000014c37d11597fffffffffffffd869c441dc8000000000000033afa88f71 <|
  consChunk 288 0x7fffffffffffffe2a0bd8b6a7fffffffffffffe694cc75f98000000000000020c8706608 <|
  consChunk 288 0x7ffffffffffffff58c56a8d1800000000000001ad86afad280000000000000028e7dc617 <|
  consChunk 288 0x7ffffffffffffffd09fca4d38000000000000010820f80447ffffffffffffff198f45664 <|
  consChunk 288 0x7ffffffffffffff5655ef3cd7fffffffffffffff01d0f2037ffffffffffffff154ef1b7b <|
  consChunk 288 0x800000059978e0b319375f6480000005a97eecfd7433148c8000000000000000c5fdd31f <|
  consChunk 288 0x8000000186751defa54eea3b800000028c9708e9c1a24da18000000457de77e1cbc13ea2 <|
  consChunk 288 0x800000000d84af63cd422649800000007cde093dcacda84c80000000eb863d41a73b31b0 <|
  consChunk 288 0x800000001b5eaec87a2f9c74800000003013efdb4f24aea0800000004f1593cfdba6eae6 <|
  consChunk 288 0x80000000078c0557245f05598000000010968633e4652f928000000008e2ab153d7fa990 <|
  consChunk 288 0x800000000c71c0184cfedbcd8000000000b84f45b0d7ab5a800000000e221ee730083e0a <|
  consChunk 288 0x8000000004178457fba54a958000000005a264437197346580000000014ff49e6c6be811 <|
  consChunk 288 0x80000000000ec869109291ab800000000406066abffa5d6f80000000003bb647c06017e4 <|
  consChunk 288 0x80000000000000002829c93e80000000000c2fb76be776d780000000021a042b81e144c9 <|
  0x800000000009a268a3defe33800000000009a1f65d84e210800000000000000002fc38e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7695` pass. -/
theorem node7695_first : firstCheck 7695 node7695 = true := by
  cega

/-- The fields `13` to `24` of the node `7695` pass. -/
theorem node7695_second : fieldsCheck 13 12 7695 node7695 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
