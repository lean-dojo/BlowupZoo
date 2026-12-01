/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0438
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3600` to `3607` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3600` to `3607`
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

* `node3600` to `node3607`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3600_first`, `_second` to `node3607_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3600`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3600 : ℕ :=
  consChunk 288 0x800000000000050ecd8b43b980000000000005e2cc88899c7ffffffffffffa17fd54f3aa <|
  consChunk 288 0x8000000000000218dcf106dc7ffffffffffffd41fac4b2547ffffffffffffc482323f0a4 <|
  consChunk 288 0x7ffffffffffffea18540513d800000000000008a8873f0527ffffffffffffe692dcc40b3 <|
  consChunk 288 0x800000000000006b4d8b22f47fffffffffffff33ffa3f970800000000000011a0f25f5e5 <|
  consChunk 288 0x7fffffffffffff833800319c7fffffffffffff8d4afe7a32800000000000008d7009942e <|
  consChunk 288 0x7fffffffffffffd2baac1dee8000000000000072979f1af8800000000000001c731048e5 <|
  consChunk 288 0x7ffffffffffffff922ae661f80000000000000501715b4a37fffffffffffffbb1ff70f3b <|
  consChunk 288 0x7fffffffffffffbe432c00b77ffffffffffffffb279ab9487fffffffffffffaaac2818be <|
  consChunk 288 0x80000006503cfe63c63d0d628000000679c3abd273117b5d8000000000000009b310174a <|
  consChunk 288 0x800000013c5cf085bed8c0558000000254427722a98181e3800000047ec3b5ecb2afc3b4 <|
  consChunk 288 0x800000000c23741542ddc59c800000006ba2dd3fb4156b5d80000000b8618b469fea4333 <|
  consChunk 288 0x800000001b14a4735edd6448800000003471dff0d4dc97f28000000050ea8ee0aba299ea <|
  consChunk 288 0x800000000941466b610c9800800000000cdca05aa72bd7d680000000079aacc321044102 <|
  consChunk 288 0x800000000867edd60d6b382b8000000000c1731d8f46aebc800000000a351c59129d3ac1 <|
  consChunk 288 0x80000000043759c28c87c6798000000002f308116fcba3f980000000016931745357882f <|
  consChunk 288 0x8000000000110b1ce84b81818000000004f2fd6550a84fed8000000000322bbcb147d0d3 <|
  consChunk 288 0x80000000000000005bd08a2f80000000001a5d0f8fb361648000000002f03a1d5b1d5a9f <|
  0x80000000000c7094a10ec39a80000000000c7209cadf678680000000000000000370a0c1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3600` pass. -/
theorem node3600_first : firstCheck 3600 node3600 = true := by
  cega

/-- The fields `13` to `24` of the node `3600` pass. -/
theorem node3600_second : fieldsCheck 13 12 3600 node3600 = true := by
  cega

/-- The stored value of the node `3601`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3601 : ℕ :=
  consChunk 288 0x8000000000000503d265eb6580000000000005d43eaeffe27ffffffffffffa2768d35454 <|
  consChunk 288 0x80000000000002156aa7ce9c7ffffffffffffd46467482857ffffffffffffc4ee15027d1 <|
  consChunk 288 0x7ffffffffffffea4b098af62800000000000008956a761137ffffffffffffe6c5c05bb03 <|
  consChunk 288 0x800000000000006ad90c25947fffffffffffff35563a06938000000000000117b8c16fd9 <|
  consChunk 288 0x7fffffffffffff83e730eaab7fffffffffffff8e3c49501a800000000000008cc1439425 <|
  consChunk 288 0x7fffffffffffffd3643822008000000000000071da8550be800000000000001c7e44b766 <|
  consChunk 288 0x7ffffffffffffff939d5f6fb800000000000004f1f1bd2017fffffffffffffbb8d8fd42c <|
  consChunk 288 0x7fffffffffffffbe9c2252f77ffffffffffffffb71a6a2d57fffffffffffffab8a40dfe3 <|
  consChunk 288 0x80000006507fd0c0ebd2ca768000000679371936388de590800000000000000958f9cf21 <|
  consChunk 288 0x800000013d9ffa9a7c5e593f800000025607ea05268acfdd8000000480547c41b82d11ab <|
  consChunk 288 0x800000000c236ef72a3a2e64800000006bb5bba17a15d22080000000b8f5ede38e012d75 <|
  consChunk 288 0x800000001b368912be03ef8180000000348474581594f3fe8000000050dc939e87ac6a1b <|
  consChunk 288 0x800000000943b280768e8003800000000cf331dbf7acdf4c8000000007a8c40d6f52df2c <|
  consChunk 288 0x80000000086c74b6a86453e28000000000c37a8b2ebcd45f800000000a3e7483a492b4e8 <|
  consChunk 288 0x80000000043099e253183eb58000000002f6b96dc1363be5800000000164474ef46dd23e <|
  consChunk 288 0x80000000001118f9dc264a4f8000000004f3877e5e0e363280000000003223f21e0246ab <|
  consChunk 288 0x80000000000000005a69e82b800000000018e7360cc7a6e88000000002f56c0e96bc4f66 <|
  0x80000000000c6de60079c20680000000000c6f54d82a310b80000000000000000365723a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3601` pass. -/
theorem node3601_first : firstCheck 3601 node3601 = true := by
  cega

/-- The fields `13` to `24` of the node `3601` pass. -/
theorem node3601_second : fieldsCheck 13 12 3601 node3601 = true := by
  cega

/-- The stored value of the node `3602`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3602 : ℕ :=
  consChunk 288 0x80000000000004f8ce4de92a80000000000005c5ad5595b87ffffffffffffa36d57f36fc <|
  consChunk 288 0x8000000000000211f3f734507ffffffffffffd4a9c3163b27ffffffffffffc55ab4c55d8 <|
  consChunk 288 0x7ffffffffffffea7dc15f55d80000000000000882561bcda7ffffffffffffe6f89eeee2c <|
  consChunk 288 0x800000000000006a60bd3c7f7fffffffffffff36b2a2827280000000000001155df45aae <|
  consChunk 288 0x7fffffffffffff8495ba762b7fffffffffffff8f2f1d11b6800000000000008c0fa94b2c <|
  consChunk 288 0x7fffffffffffffd40aadf65180000000000000711ef3a9e3800000000000001c86bc4b7c <|
  consChunk 288 0x7ffffffffffffff94ec55b6d800000000000004e27e7096f7fffffffffffffbbfa6fa75b <|
  consChunk 288 0x7fffffffffffffbef9adaa3e7ffffffffffffffbb85778d27fffffffffffffac6b685d01 <|
  consChunk 288 0x8000000650bae71ecccabb028000000678a3d7a18a86e8db8000000000000009003cf12d <|
  consChunk 288 0x800000013ee30cfcd95966d38000000257ca85e33626e2268000000481de78be135366b8 <|
  consChunk 288 0x800000000c2372bf14de81e3800000006bc93760eb4a106680000000b98b6691bf29f759 <|
  consChunk 288 0x800000001b57f67e8aeb85e7800000003495d09a03bd924d8000000050cdf573f9a6e5f8 <|
  consChunk 288 0x800000000945fbf93b6608c0800000000d0a17f244e1a2918000000007b6dbc284c94adc <|
  consChunk 288 0x80000000087130c08cca71118000000000c574b14b099ea1800000000a4841045266eed8 <|
  consChunk 288 0x800000000429ac11963bbe138000000002fa7f54c17d95fa80000000015f7a6db931a1b8 <|
  consChunk 288 0x80000000001133ef3583ea078000000004f3b3938a899afa8000000000321af770c7e3e0 <|
  consChunk 288 0x8000000000000000590ade268000000000177daf983c73908000000002fa8d8f66e33dd5 <|
  0x80000000000c6b302c2361f380000000000c6c98bf3f067f8000000000000000035a5831

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3602` pass. -/
theorem node3602_first : firstCheck 3602 node3602 = true := by
  cega

/-- The fields `13` to `24` of the node `3602` pass. -/
theorem node3602_second : fieldsCheck 13 12 3602 node3602 = true := by
  cega

/-- The stored value of the node `3603`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3603 : ℕ :=
  consChunk 288 0x80000000000004edc1f8bae680000000000005b71932f4267ffffffffffffa4642a7421f <|
  consChunk 288 0x800000000000020e793908fd7ffffffffffffd4efb804c157ffffffffffffc5c807b80bf <|
  consChunk 288 0x7ffffffffffffeab07542b558000000000000086f4bfe7b37ffffffffffffe72b73a9929 <|
  consChunk 288 0x8000000000000069e4bbd81c7fffffffffffff3814984a048000000000000112ff2942c5 <|
  consChunk 288 0x7fffffffffffff85439e41107fffffffffffff90236c92c0800000000000008b5b48988e <|
  consChunk 288 0x7fffffffffffffd4adf05ec9800000000000007064f5911e800000000000001c8c7bb8a9 <|
  consChunk 288 0x7ffffffffffffff961a0632d800000000000004d31bfceee7fffffffffffffbc669402eb <|
  consChunk 288 0x7fffffffffffffbf5bc4666b7ffffffffffffffbfbc018ab7fffffffffffffad4f5b9b79 <|
  consChunk 288 0x8000000650ee5931f74f8fc7800000067809ffff665430328000000000000008a8ed73f8 <|
  consChunk 288 0x800000014026291d8f72ff9a80000002598a4cddb58a55c6800000048361b87ccfc4ec8e <|
  consChunk 288 0x800000000c2380adaa80d190800000006bdd58e37cce60fa80000000ba21faf122202668 <|
  consChunk 288 0x800000001b78e8bffb5b1d508000000034a5f71dab826f268000000050bebe8c3de4fa41 <|
  consChunk 288 0x80000000094822d191cc1735800000000d21509e80cbaf9e8000000007c4f228d6cbf343 <|
  consChunk 288 0x80000000087623dbe1e7abba8000000000c760c07b2a8e86800000000a528291584f5c90 <|
  consChunk 288 0x80000000042294c37746e0638000000002fe59ee04ff160380000000015acc40b1e70571 <|
  consChunk 288 0x8000000000115b22aefacb098000000004f3816c71201c4680000000003210ba03c4420f <|
  consChunk 288 0x800000000000000057b3486a800000000016215aee592f8b8000000002ff9b71b084dc00 <|
  0x80000000000c68733a55488580000000000c69d5972d053e8000000000000000034f5289

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3603` pass. -/
theorem node3603_first : firstCheck 3603 node3603 = true := by
  cega

/-- The fields `13` to `24` of the node `3603` pass. -/
theorem node3603_second : fieldsCheck 13 12 3603 node3603 = true := by
  cega

/-- The stored value of the node `3604`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3604 : ℕ :=
  consChunk 288 0x80000000000004e2ae31508280000000000005a88314cfa07ffffffffffffa55af844ed3 <|
  consChunk 288 0x800000000000020afad56e4d7ffffffffffffd5363d617377ffffffffffffc63602e736e <|
  consChunk 288 0x7ffffffffffffeae31e604538000000000000085c4e29aa87ffffffffffffe75e39027f7 <|
  consChunk 288 0x8000000000000069652a285c7fffffffffffff397bcedc7780000000000001109cd2e4d9 <|
  consChunk 288 0x7fffffffffffff85f0d8f9ae7fffffffffffff9119294f4e800000000000008aa435e603 <|
  consChunk 288 0x7fffffffffffffd54de15c12800000000000006fac9912e5800000000000001c8f876d7b <|
  consChunk 288 0x7ffffffffffffff9728b4136800000000000004c3cf00c667fffffffffffffbcd1f8dac2 <|
  consChunk 288 0x7fffffffffffffbfc257e7367ffffffffffffffc3bf5a2457fffffffffffffae35d41422 <|
  consChunk 288 0x80000006511a0fcf66cede098000000677697ced0013094b8000000000000008531cc06c <|
  consChunk 288 0x800000014169423c514b50b5800000025b472afcdbb664858000000484de23c72076b6ca <|
  consChunk 288 0x800000000c23992b480540a9800000006bf22189c998c6d180000000bab9a681c919dc64 <|
  consChunk 288 0x800000001b995973efc560208000000034b4e6370cff944f8000000050aef3347a984da5 <|
  consChunk 288 0x80000000094a2714db10c9a1800000000d38d85c97107fdf8000000007d304b4c9d64d9e <|
  consChunk 288 0x80000000087b4f6c3a6134658000000000c93e04fd6cdf10800000000a5d38ccfd11750b <|
  consChunk 288 0x80000000041b57fc64eeab638000000003024963e7252d148000000001563dd57d60d824 <|
  consChunk 288 0x8000000000118dbb471567898000000004f2f0babd6fd3d28000000000320536d06e411b <|
  consChunk 288 0x8000000000000000566303dc800000000014d3099d577c4380000000030492635e6accf9 <|
  0x80000000000c65af09b8a65680000000000c670b3e0fa712800000000000000003446128

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3604` pass. -/
theorem node3604_first : firstCheck 3604 node3604 = true := by
  cega

/-- The fields `13` to `24` of the node `3604` pass. -/
theorem node3604_second : fieldsCheck 13 12 3604 node3604 = true := by
  cega

/-- The stored value of the node `3605`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3605 : ℕ :=
  consChunk 288 0x80000000000004d793b4bf368000000000000599ebbabe237ffffffffffffa651b5cdca9 <|
  consChunk 288 0x8000000000000207792a830f7ffffffffffffd57d4b270c77ffffffffffffc6a49c21c6e <|
  consChunk 288 0x7ffffffffffffeb15b674cb9800000000000008495e738777ffffffffffffe790ea04501 <|
  consChunk 288 0x8000000000000068e2279fd57fffffffffffff3ae7fe95b4800000000000010e375c832f <|
  consChunk 288 0x7fffffffffffff869d6b604f7fffffffffffff921044edb38000000000000089ea81ff96 <|
  consChunk 288 0x7fffffffffffffd5ea67c670800000000000006ef5e8d8d3800000000000001c8fe5f759 <|
  consChunk 288 0x7ffffffffffffff981a8b052800000000000004b49bcea337fffffffffffffbd3c9a6f04 <|
  consChunk 288 0x7fffffffffffffc02d57e5587ffffffffffffffc790d538a7fffffffffffffaf1e8c7f4f <|
  consChunk 288 0x80000006513dcaa5b7a1de068000000676c210aeb3d76a628000000000000007fedb6046 <|
  consChunk 288 0x8000000142ac3e80608c91d1800000025d00f8309a6fd06e800000048653822155e34229 <|
  consChunk 288 0x800000000c23bbda8989524f800000006c078c4cb5c5efc380000000bb525b698b1429a2 <|
  consChunk 288 0x800000001bb9400321dd96dd8000000034c2988e33551dbf80000000509e92705d2fbbee <|
  consChunk 288 0x80000000094c08dc48cf5c58800000000d50aa3c56d1d7268000000007e11017750c192b <|
  consChunk 288 0x800000000880b4570b3de1368000000000cb0be86c5bea9d800000000a686256a044c266 <|
  consChunk 288 0x800000000413f95d5911d0f78000000003064de2ba9ea1ba800000000151cfe31438fe51 <|
  consChunk 288 0x800000000011cae04f1fe54a8000000004f20123901d7c7c800000000031f879413724bc <|
  consChunk 288 0x80000000000000005519edf7800000000013937d1ec5eee98000000003096ef359f109fb <|
  0x80000000000c62e3630f8f4880000000000c64397c8ef6c98000000000000000033983f2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3605` pass. -/
theorem node3605_first : firstCheck 3605 node3605 = true := by
  cega

/-- The fields `13` to `24` of the node `3605` pass. -/
theorem node3605_second : fieldsCheck 13 12 3605 node3605 = true := by
  cega

/-- The stored value of the node `3606`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3606 : ℕ :=
  consChunk 288 0x80000000000004cc73120e17800000000000058b53b43b7f7ffffffffffffa7485a57921 <|
  consChunk 288 0x8000000000000203f476619b7ffffffffffffd5c4db841387ffffffffffffc713cbb3195 <|
  consChunk 288 0x7ffffffffffffeb4838d7a23800000000000008367e1594b7ffffffffffffe7c38376427 <|
  consChunk 288 0x80000000000000685bca48157fffffffffffff3c58ef9db5800000000000010bcf1bdd9c <|
  consChunk 288 0x7fffffffffffff874962263f7fffffffffffff9308b2bada80000000000000892e310614 <|
  consChunk 288 0x7fffffffffffffd683743971800000000000006e40e6b424800000000000001c8da20453 <|
  consChunk 288 0x7ffffffffffffff98f186b6e800000000000004a58613f6e7fffffffffffffbda677145f <|
  consChunk 288 0x7fffffffffffffc09cb593067ffffffffffffffcb31ab8c17fffffffffffffb0094541f5 <|
  consChunk 288 0x8000000651592f239909540a800000067613642038b2808d8000000000000007ac3a68ba <|
  consChunk 288 0x8000000143eefaf91d04fa41800000025eb77ed01325c3598000000487c185ad2f5c89fe <|
  consChunk 288 0x800000000c23e7d6399c5547800000006c1d8fc25fb9b74480000000bbec0548df922702 <|
  consChunk 288 0x800000001bd8925cb9a45f268000000034cf06650514d56d80000000508d97bddcc51262 <|
  consChunk 288 0x80000000094dc84b022cac5a800000000d68c0450f2602628000000007ef1077aec374b9 <|
  consChunk 288 0x8000000008865322842aa62e8000000000ccc9ee2432daec800000000a73fd0fed63449f <|
  consChunk 288 0x80000000040c7c46e4fabedc80000000030a6796f9225c8e80000000014d82e3ee17cf4a <|
  consChunk 288 0x80000000001211b7c313958a8000000004f0b25852de04ea800000000031ea98c18ded39 <|
  consChunk 288 0x800000000000000053d7e4c88000000000126362e046167680000000030e2d9cc915d3a8 <|
  0x80000000000c600ff655e4aa80000000000c6160028d07168000000000000000032f4294

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3606` pass. -/
theorem node3606_first : firstCheck 3606 node3606 = true := by
  cega

/-- The fields `13` to `24` of the node `3606` pass. -/
theorem node3606_second : fieldsCheck 13 12 3606 node3606 = true := by
  cega

/-- The stored value of the node `3607`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3607 : ℕ :=
  consChunk 288 0x80000000000004c14c940de8800000000000057cbb4931047ffffffffffffa83ee171caa <|
  consChunk 288 0x80000000000002006cc82d0f7ffffffffffffd60cebe593e7ffffffffffffc7838d92354 <|
  consChunk 288 0x7ffffffffffffeb7aa32ccea80000000000000823ad670fc7ffffffffffffe7f604a496b <|
  consChunk 288 0x8000000000000067d21a55187fffffffffffff3dce81354f80000000000001096447ceaf <|
  consChunk 288 0x7fffffffffffff87f4db274a7fffffffffffff940268ce5780000000000000886f346e26 <|
  consChunk 288 0x7fffffffffffffd7190440d3800000000000006d8d87e6a5800000000000001c88cb93fd <|
  consChunk 288 0x7ffffffffffffff99af648b480000000000000496909d8fe7fffffffffffffbe0f908e42 <|
  consChunk 288 0x7fffffffffffffc11065d8be7ffffffffffffffcea2e8f737fffffffffffffb0f5c78774 <|
  consChunk 288 0x80000006516bdd50c86d57e580000006755d1b6239e85d0080000000000000075b4c5460 <|
  consChunk 288 0x80000001453151ac2c84e57880000002606a8533be7baffb800000048927db6cb5bfcae3 <|
  consChunk 288 0x800000000c241c0d342c6121800000006c34211af7e919ab80000000bc868d83ce07a4b5 <|
  consChunk 288 0x800000001bf7460bd5e896338000000034da27753fc276e880000000507bfda5825db851 <|
  consChunk 288 0x80000000094f6589052be0f6800000000d81140f0dff58348000000007fd01c985866d54 <|
  consChunk 288 0x80000000088c2c2623af854b8000000000ce77ab27ed90e3800000000a8006878a589916 <|
  consChunk 288 0x800000000404e40b8866ed5480000000030e96aad1ba52e28000000001495738ae887145 <|
  consChunk 288 0x8000000000126164a5f0fb3e8000000004ef04398a3eed12800000000031dbb57b57da7e <|
  consChunk 288 0x8000000000000000529cc6e480000000001143501d014436800000000312cad6c6ab0464 <|
  0x80000000000c5d346f35c8c780000000000c5e7e7b9a6bbf800000000000000003301617

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3607` pass. -/
theorem node3607_first : firstCheck 3607 node3607 = true := by
  cega

/-- The fields `13` to `24` of the node `3607` pass. -/
theorem node3607_second : fieldsCheck 13 12 3607 node3607 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
