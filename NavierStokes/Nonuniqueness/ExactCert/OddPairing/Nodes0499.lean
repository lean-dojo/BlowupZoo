/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0487
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3992` to `3999` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3992` to `3999`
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

* `node3992` to `node3999`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3992_first`, `_second` to `node3999_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3992`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3992 : ℕ :=
  consChunk 288 0x7fffffffffffffcb7d900e447fffffffffffffc793cae1f38000000000000036ba0be319 <|
  consChunk 288 0x7fffffffffffffdf0ec2e5318000000000000025b3ae3f45800000000000002bd8eece89 <|
  consChunk 288 0x800000000000001710e376c67ffffffffffffff6cca42100800000000000001ad89c5a97 <|
  consChunk 288 0x7ffffffffffffff7a8000fec800000000000000e08d9ddc87fffffffffffffed4be6fdef <|
  consChunk 288 0x8000000000000009a1038a438000000000000002f11d839f7ffffffffffffff4f1bd4eeb <|
  consChunk 288 0x8000000000000004f90ec7277ffffffffffffff8ba5bcdc280000000000000013300f8e7 <|
  consChunk 288 0x7fffffffffffffffc8a9c7d17ffffffffffffff9f1cbe8658000000000000003b9b16f79 <|
  consChunk 288 0x800000000000000417564d107fffffffffffffff9a5050ba80000000000000058014394d <|
  consChunk 288 0x800000003f445771576bac3f800000003b83a4194c36189580000000000000002f7110ef <|
  consChunk 288 0x800000001c3bf0e1eb98caaa80000000262ff84a4f8340248000000036c08630d94c5c4d <|
  consChunk 288 0x8000000001aeb01cc7dde9d7800000000e519fef6275e61280000000158e95e47682bdb0 <|
  consChunk 288 0x8000000003ea8c31bb4e7aef8000000006f4205218d45073800000000a927dbe168e2037 <|
  consChunk 288 0x80000000002bfee6c63fd52780000000026e80c212c88e128000000001628230f719978e <|
  consChunk 288 0x80000000010d20b8728826f78000000000079358641be2aa8000000001d8440057a6d3f8 <|
  consChunk 288 0x8000000000bb2b75e2fd6d41800000000046870c02bfeb1a80000000007e7962c087ee3b <|
  consChunk 288 0x80000000000133b55cdcc43c80000000009a2180a1e9f0b08000000000008ba21b286672 <|
  consChunk 288 0x800000000000000000c9a1d580000000000084a2dee4b7a88000000000554cff31b8e929 <|
  0x8000000000016dccb971d791800000000001053633f7d91f8000000000000000003948f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3992` pass. -/
theorem node3992_first : firstCheck 3992 node3992 = true := by
  cega

/-- The fields `13` to `24` of the node `3992` pass. -/
theorem node3992_second : fieldsCheck 13 12 3992 node3992 = true := by
  cega

/-- The stored value of the node `3993`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3993 : ℕ :=
  consChunk 288 0x7fffffffffffffcf9fc768237fffffffffffffcc069e4787800000000000003268a1d547 <|
  consChunk 288 0x7fffffffffffffe1a1dead5d8000000000000022bf490c248000000000000028671ef531 <|
  consChunk 288 0x8000000000000015468b37157ffffffffffffff783e51a678000000000000018c12e215d <|
  consChunk 288 0x7ffffffffffffff84c025954800000000000000cf405675f7fffffffffffffeebe159585 <|
  consChunk 288 0x8000000000000008e3cb2deb8000000000000002b3cb3fa27ffffffffffffff5cad09bdf <|
  consChunk 288 0x8000000000000004999116987ffffffffffffff94b23314e80000000000000011e937ae8 <|
  consChunk 288 0x7fffffffffffffffc9b750d17ffffffffffffffa684620d780000000000000036cd53116 <|
  consChunk 288 0x8000000000000003c4ed9df17fffffffffffffff9f4f976480000000000000051256381c <|
  consChunk 288 0x800000003a5a06ba5d9262c58000000036e23bb1534f356080000000000000002deb60cd <|
  consChunk 288 0x800000001a1108c3e542cac080000000233ddf253c8e92ec800000003282df6c2ae91ad4 <|
  consChunk 288 0x80000000018e172d50390c63800000000d3b73e0f41368fe8000000013e92d2d703f5fae <|
  consChunk 288 0x8000000003a013d96d40542d80000000066f094995f3ad4b8000000009c693f63d5f46ba <|
  consChunk 288 0x8000000000285a591649ec12800000000240a70b143cac1180000000014858fd72ad1b04 <|
  consChunk 288 0x8000000000f8c2205f68103d80000000000721e3388d49a08000000001b56901812dce1f <|
  consChunk 288 0x8000000000ad6d43cc4ef315800000000040ce12433566948000000000758283708f6129 <|
  consChunk 288 0x8000000000011a67a65ad0d280000000008e63a632acb9628000000000007dabf7fbdc22 <|
  consChunk 288 0x800000000000000000b97b4e80000000000072d30956740c80000000004eabd157fba513 <|
  0x800000000001662a7e6d1aab800000000000fa6c5abd9d9b80000000000000000038212f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3993` pass. -/
theorem node3993_first : firstCheck 3993 node3993 = true := by
  cega

/-- The fields `13` to `24` of the node `3993` pass. -/
theorem node3993_second : fieldsCheck 13 12 3993 node3993 = true := by
  cega

/-- The stored value of the node `3994`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3994 : ℕ :=
  consChunk 288 0x7fffffffffffffd39b343e1a7fffffffffffffd04f6888ee800000000000002e4027c670 <|
  consChunk 288 0x7fffffffffffffe41d9a4b3c800000000000001fe60e50dc8000000000000025155485a9 <|
  consChunk 288 0x80000000000000138bef9fa77ffffffffffffff834c949088000000000000016bc754d4d <|
  consChunk 288 0x7ffffffffffffff8eaae2e16800000000000000be85c32287ffffffffffffff023cc83ae <|
  consChunk 288 0x80000000000000082cba461b8000000000000002790df2aa7ffffffffffffff69cdcfd80 <|
  consChunk 288 0x80000000000000043cd005d77ffffffffffffff9d6e4e0d080000000000000010a4a5885 <|
  consChunk 288 0x7fffffffffffffffcb42cef07ffffffffffffffadafb08d880000000000000032313f485 <|
  consChunk 288 0x800000000000000375882bc97fffffffffffffffa49b0bd68000000000000004a870a08c <|
  consChunk 288 0x80000000359b3291ec68ccb580000000326a1356d358c4c880000000000000002c19d899 <|
  consChunk 288 0x8000000017f838ad9c320c24800000002064f2f4733fb01a800000002e6a325d5b9fe219 <|
  consChunk 288 0x80000000016e7afca3ec0125800000000c2dd31bbccf88ea80000000125123a929019776 <|
  consChunk 288 0x800000000357a39c8b38903f8000000005edb6ce3bf53e89800000000900b0b3dcfd3130 <|
  consChunk 288 0x800000000024df91c5f635c2800000000213fe1e5083afd980000000012edf76fd09be44 <|
  consChunk 288 0x8000000000e5024b3102e9a7800000000006af60417bb9c680000000019379330900b0d3 <|
  consChunk 288 0x8000000000a009f7c32d7d3d80000000003b51d2f10bd72e80000000006cb9d65002108c <|
  consChunk 288 0x8000000000010371e4811c9b80000000008304e908ca7ad580000000000071c8cc11a789 <|
  consChunk 288 0x800000000000000000a9f86780000000000063ca0d713f1180000000004845d2a0400dcf <|
  0x8000000000015e542cdb7d2f800000000000ef957ab62c9c800000000000000000382080

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3994` pass. -/
theorem node3994_first : firstCheck 3994 node3994 = true := by
  cega

/-- The fields `13` to `24` of the node `3994` pass. -/
theorem node3994_second : fieldsCheck 13 12 3994 node3994 = true := by
  cega

/-- The stored value of the node `3995`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3995 : ℕ :=
  consChunk 288 0x7fffffffffffffd76f15a0fd7fffffffffffffd46d62bbc0800000000000002a415abc80 <|
  consChunk 288 0x7fffffffffffffe681664b96800000000000001d2898abf78000000000000021e4395730 <|
  consChunk 288 0x8000000000000011e18385327ffffffffffffff8df24cf3c8000000000000014caee9c9e <|
  consChunk 288 0x7ffffffffffffff983d213e6800000000000000ae62d26c07ffffffffffffff17ca8148b <|
  consChunk 288 0x80000000000000077c09bd29800000000000000240e6dcf37ffffffffffffff767a00ba4 <|
  consChunk 288 0x8000000000000003e2f2c6d47ffffffffffffffa5d7e6f698000000000000000f63ac174 <|
  consChunk 288 0x7fffffffffffffffcd3d29be7ffffffffffffffb49c4d7868000000000000002dc7396d3 <|
  consChunk 288 0x8000000000000003293574de7fffffffffffffffaa2470ae8000000000000004427c8886 <|
  consChunk 288 0x8000000031090539eb3add89800000002e1c3bf1a2263dea80000000000000002a066347 <|
  consChunk 288 0x8000000015f2228c8d4b27d1800000001da5ff840be82fb5800000002a778fdbb642d93e <|
  consChunk 288 0x80000000014fe712d280dd77800000000b291cf08bbcbf248000000010c6fe574329a9b4 <|
  consChunk 288 0x8000000003115b52b54e434c8000000005705e960fcb549d8000000008411ff7ec6e9201 <|
  consChunk 288 0x8000000000218e540192130e8000000001e89ae1d56239b680000000011621742cba3830 <|
  consChunk 288 0x8000000000d1e823909b6e378000000000063c2d5f51b93780000000017284006ed6d596 <|
  consChunk 288 0x8000000000930788d42d33598000000000361291fe086f18800000000064246420c9774c <|
  consChunk 288 0x800000000000ee603467d42080000000007808cf38996ec48000000000006788040b2cfe <|
  consChunk 288 0x8000000000000000009b1a9a8000000000005713504dfd178000000000421c70415097ad <|
  0x8000000000015644c889608b800000000000e4afb2381aba800000000000000000382321

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3995` pass. -/
theorem node3995_first : firstCheck 3995 node3995 = true := by
  cega

/-- The fields `13` to `24` of the node `3995` pass. -/
theorem node3995_second : fieldsCheck 13 12 3995 node3995 = true := by
  cega

/-- The stored value of the node `3996`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3996 : ℕ :=
  consChunk 288 0x7fffffffffffffdb1aacb13a7fffffffffffffd85fc81fa980000000000000266cf5b4d1 <|
  consChunk 288 0x7fffffffffffffe8ccb49eb3800000000000001a87812b85800000000000001ed47579a6 <|
  consChunk 288 0x800000000000001047b8c5ae7ffffffffffffff982cc32268000000000000012ed15a9eb <|
  consChunk 288 0x7ffffffffffffffa173cdfea8000000000000009edc6a6aa7ffffffffffffff2c84555ad <|
  consChunk 288 0x8000000000000006d1f2367a80000000000000020b5738077ffffffffffffff82ad7b9a1 <|
  consChunk 288 0x80000000000000038c2078f27ffffffffffffffadecda3d28000000000000000e279e755 <|
  consChunk 288 0x7fffffffffffffffcf97215c7ffffffffffffffbb47ddc52800000000000000298f9bd38 <|
  consChunk 288 0x8000000000000002e004bffc7fffffffffffffffafdd55598000000000000003e092d67a <|
  consChunk 288 0x800000002ca4aa7f674c45998000000029f9c7cb406f2a7b800000000000000027bb1fda <|
  consChunk 288 0x8000000013ff69c91ec93882800000001b01d2252bab83f38000000026ac0a6e312db9bb <|
  consChunk 288 0x80000000013267238c1f1fa4800000000a2db1fb09941963800000000f4b43b24b13a1f4 <|
  consChunk 288 0x8000000002cd5b95327e6f198000000004f7376c78dc878e8000000007882f06fd4da31d <|
  consChunk 288 0x80000000001e666532052d078000000001be92d9441fc1f98000000000fe2b1cb1ea798a <|
  consChunk 288 0x8000000000bf7ab9ba76fcc8800000000005c8c465588cd6800000000152994d9d7a090c <|
  consChunk 288 0x8000000000866c3491f7254f800000000031108ebe8b2bed80000000005bc783e872d191 <|
  consChunk 288 0x800000000000dad5fa86758f80000000006d72f647300fc18000000000005e8e6edcb3a5 <|
  consChunk 288 0x8000000000000000008ce3538000000000004c4a42efde0a80000000003c311eb3b7f775 <|
  0x8000000000014df8f2f12237800000000000d9bc0016d94d80000000000000000038294f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3996` pass. -/
theorem node3996_first : firstCheck 3996 node3996 = true := by
  cega

/-- The fields `13` to `24` of the node `3996` pass. -/
theorem node3996_second : fieldsCheck 13 12 3996 node3996 = true := by
  cega

/-- The stored value of the node `3997`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3997 : ℕ :=
  consChunk 288 0x7fffffffffffffde9d3eb3ff7fffffffffffffdc25d84a718000000000000022c3af8af8 <|
  consChunk 288 0x7fffffffffffffeafefa11188000000000000018035db064800000000000001be6ad68f0 <|
  consChunk 288 0x800000000000000ebeff21d27ffffffffffffffa1f94cac080000000000000112363a8fe <|
  consChunk 288 0x7ffffffffffffffaa4be35778000000000000008ff75c2cd7ffffffffffffff40643145c <|
  consChunk 288 0x80000000000000062eab78368000000000000001d8602d537ffffffffffffff8e64301d6 <|
  consChunk 288 0x8000000000000003387fbf637ffffffffffffffb5ab0d79b8000000000000000cf1cc89f <|
  consChunk 288 0x7fffffffffffffffd2417bbc7ffffffffffffffc1b00ea76800000000000000258abc381 <|
  consChunk 288 0x80000000000000029a04ea4b7fffffffffffffffb5b74631800000000000000382cbf64f <|
  consChunk 288 0x80000000286f4b7eaf3edea0800000002603c6aacabf727e800000000000000025423a09 <|
  consChunk 288 0x800000001220b0cef1d0e15c80000000187936a902ff276a800000002308b25697036712 <|
  consChunk 288 0x80000000011606dd7e373a7880000000093bf2959bb5ea7f800000000dde799987a7833f <|
  consChunk 288 0x80000000028bc529eaf77d2b800000000482784024573c0f8000000006d62b20d0f602fa <|
  consChunk 288 0x80000000001b678cf34ad91d800000000195fbbe24e831ad8000000000e708afbb2f6694 <|
  consChunk 288 0x8000000000adc125359db5db80000000000555b2d99256e9800000000133c92a6cc12b67 <|
  consChunk 288 0x80000000007a3e5c3bb705de80000000002c4c038b918dba800000000053a8b918aa0f39 <|
  consChunk 288 0x800000000000c88ae61f091e800000000063470186b2d4b58000000000005693338a57af <|
  consChunk 288 0x8000000000000000007f53f780000000000043191900d6e38000000000368551f3bb2d3e <|
  0x800000000001456ed80429ca800000000000cebdf189707d8000000000000000003832a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3997` pass. -/
theorem node3997_first : firstCheck 3997 node3997 = true := by
  cega

/-- The fields `13` to `24` of the node `3997` pass. -/
theorem node3997_second : fieldsCheck 13 12 3997 node3997 = true := by
  cega

/-- The stored value of the node `3998`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3998 : ℕ :=
  consChunk 288 0x7fffffffffffffe1f6173f957fffffffffffffdfbed96831800000000000001f4638cdaf <|
  consChunk 288 0x7fffffffffffffed17afdefb80000000000000159cbf382380000000000000191b80283e <|
  consChunk 288 0x800000000000000d47c2fcda7ffffffffffffffab555406d800000000000000f6e4e09f4 <|
  consChunk 288 0x7ffffffffffffffb2c2710c880000000000000081b855e5e7ffffffffffffff53642f39b <|
  consChunk 288 0x8000000000000005926bc7a08000000000000001a802cc097ffffffffffffff999a2a204 <|
  consChunk 288 0x8000000000000002e8364e0f7ffffffffffffffbd1075cfd8000000000000000bc37f473 <|
  consChunk 288 0x7fffffffffffffffd52d370a7ffffffffffffffc7d29cb8b80000000000000021b8ead19 <|
  consChunk 288 0x80000000000000025744388d7fffffffffffffffbba401408000000000000003293f8d8d <|
  consChunk 288 0x80000000246a091c4a48089980000000223b40c27d554996800000000000000022a5bff6 <|
  consChunk 288 0x80000000105695d82dc4db2c80000000160cf3732d4e0eb6800000001f8e906a3abdf93b <|
  consChunk 288 0x8000000000fad1ab076874e38000000008543cd6e0f6c539800000000c81229b18abcf6a <|
  consChunk 288 0x80000000024cb8407653dc0580000000041256e77c41ec1280000000062b5fd52d0130d6 <|
  consChunk 288 0x8000000000189194555d3d9d80000000016eeaf78961cf288000000000d0c638ca724e66 <|
  consChunk 288 0x80000000009cc25d17a61405800000000004e38e60a96428800000000116236df838d887 <|
  consChunk 288 0x80000000006e8456e7f4b6e8800000000027c524d172cf6280000000004bcd8638f4d497 <|
  consChunk 288 0x800000000000b74507d0c0b580000000005988842a4d50cd8000000000004f5a1632faab <|
  consChunk 288 0x800000000000000000726dde8000000000003b35789b98778000000000311a7485335971 <|
  0x8000000000013ca5f172b599800000000000c3bb1bc14c89800000000000000000383e1e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3998` pass. -/
theorem node3998_first : firstCheck 3998 node3998 = true := by
  cega

/-- The fields `13` to `24` of the node `3998` pass. -/
theorem node3998_second : fieldsCheck 13 12 3998 node3998 = true := by
  cega

/-- The stored value of the node `3999`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3999 : ℕ :=
  consChunk 288 0x7fffffffffffffe5248a15bd7fffffffffffffe32a1a22cc800000000000001bf539eb12 <|
  consChunk 288 0x7fffffffffffffef1655168780000000000000135430601980000000000000167385a0cc <|
  consChunk 288 0x800000000000000be26c3e2f7ffffffffffffffb43e5f63c800000000000000dce454414 <|
  consChunk 288 0x7ffffffffffffffbad4a443e8000000000000007423d66f67ffffffffffffff657ea6662 <|
  consChunk 288 0x8000000000000004fd6755b180000000000000017a4000767ffffffffffffffa44b9c63c <|
  consChunk 288 0x80000000000000029b6881857ffffffffffffffc41b1d8bc8000000000000000a9df5200 <|
  consChunk 288 0x7fffffffffffffffd84bb86f7ffffffffffffffcdad5a4b48000000000000001e1a71bcd <|
  consChunk 288 0x800000000000000217d0349d7fffffffffffffffc195a6528000000000000002d4043c9c <|
  consChunk 288 0x800000002095f793d7458f6c800000001ea1329da374d9c880000000000000001fef7cb0 <|
  consChunk 288 0x800000000ea1b05190b78c368000000013bdc64b03198d94800000001c3ea1e9d7f68d96 <|
  consChunk 288 0x8000000000e0d27e1f5e4d1b800000000776eaeb622d27e8800000000b33bbbcaf066fec <|
  consChunk 288 0x80000000021053d088c36a518000000003a7071bd5bb83c180000000058815a3d3acf59d <|
  consChunk 288 0x800000000015e4455f7584b18000000001497528cbb093a48000000000bb6f517b921f7b <|
  consChunk 288 0x80000000008c8517973453ea80000000000472eb22961cea8000000000f9b763374a6500 <|
  consChunk 288 0x800000000063444c0f10e98e8000000000237c20d69eaffb8000000000443b4738570d8d <|
  consChunk 288 0x800000000000a6d3939c36ee8000000000503af08f13582080000000000048ae76931562 <|
  consChunk 288 0x800000000000000000663256800000000000345d6eb2b8ae80000000002bf1e17d19661d <|
  0x800000000001339e9ca9e5d8800000000000b8ba65ed742e8000000000000000003849f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3999` pass. -/
theorem node3999_first : firstCheck 3999 node3999 = true := by
  cega

/-- The fields `13` to `24` of the node `3999` pass. -/
theorem node3999_second : fieldsCheck 13 12 3999 node3999 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
