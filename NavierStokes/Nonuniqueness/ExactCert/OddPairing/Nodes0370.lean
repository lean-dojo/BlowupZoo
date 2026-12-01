/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0358
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2960` to `2967` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2960` to `2967`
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

* `node2960` to `node2967`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2960_first`, `_second` to `node2967_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2960`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2960 : ℕ :=
  consChunk 288 0x8000000000000b91c76c56a38000000000000894b6f3d5877ffffffffffff241bd5a447f <|
  consChunk 288 0x80000000000001e73cc173107ffffffffffff8e319402de27ffffffffffffdf368714088 <|
  consChunk 288 0x7ffffffffffffd95984c299b7ffffffffffffef983d66cd57ffffffffffffbf3bc9d7a59 <|
  consChunk 288 0x7ffffffffffffda74bb48c717ffffffffffffcc3dbb6a61180000000000000ff0fbcc382 <|
  consChunk 288 0x7ffffffffffffe03aeac062d800000000000000783c475e9800000000000014424edef8e <|
  consChunk 288 0x7fffffffffffffb480b0a0e17fffffffffffffe45f8b49028000000000000188c7a84664 <|
  consChunk 288 0x7ffffffffffffe6609a63caa800000000000019d0462b7ca8000000000000034ef42bced <|
  consChunk 288 0x7fffffffffffff03d9474a3b80000000000000e3c9ffbd9c8000000000000032a5dee4ef <|
  consChunk 288 0x8000000035729eeb1c3c7a7b800000001795cb8699f4b877800000000000005d6e5d9f0d <|
  consChunk 288 0x8000000007618885cec511fc8000000008a5166e7c313eaa8000000014037b6adeeeea81 <|
  consChunk 288 0x80000000004faff9126b7caa8000000002ad9b5cf9eee8bf8000000003865caea8525de9 <|
  consChunk 288 0x80000000009e1b312281743c8000000000f25430b626f447800000000168dda23acc0cf3 <|
  consChunk 288 0x80000000001d3988e73920b880000000006e469b1266cde38000000000195b07c44bd799 <|
  consChunk 288 0x80000000002aaa804140bf0e80000000000e48f41885c655800000000037813775f42507 <|
  consChunk 288 0x80000000001653ff319ffaef80000000000de619ad4a0a9a8000000000108b22d50380c2 <|
  consChunk 288 0x80000000000723d71fc521f38000000000186e1d45d7bfb28000000000100438d329fe3f <|
  consChunk 288 0x80000000000002936c8cea5080000000000683bdd6ce430c80000000000afbfab8b65f34 <|
  0x800000000002ea7e2149e638800000000003003662be4254800000000000000114cf1c37

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2960` pass. -/
theorem node2960_first : firstCheck 2960 node2960 = true := by
  cega

/-- The fields `13` to `24` of the node `2960` pass. -/
theorem node2960_second : fieldsCheck 13 12 2960 node2960 = true := by
  cega

/-- The stored value of the node `2961`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2961 : ℕ :=
  consChunk 288 0x8000000000000c532f59c51a80000000000009a01eee3ea77ffffffffffff17abf3f1e81 <|
  consChunk 288 0x800000000000022fd463f3497ffffffffffff86ff5e476be7ffffffffffffd8e436d4351 <|
  consChunk 288 0x7ffffffffffffd5e6526e3617fffffffffffff0923745c4f7ffffffffffffbb5d89423af <|
  consChunk 288 0x7ffffffffffffda0759efc537ffffffffffffc92e8b580e98000000000000119113b414a <|
  consChunk 288 0x7ffffffffffffde13e46fb917ffffffffffffffe36af37cf8000000000000153a003e1a1 <|
  consChunk 288 0x7fffffffffffffb464d8ed277fffffffffffffece36edac2800000000000019451685b2c <|
  consChunk 288 0x7ffffffffffffe562d3baa7980000000000001b6c939e9e98000000000000031aa7f6ae0 <|
  consChunk 288 0x7ffffffffffffef459c9a17b80000000000000e82973e3de800000000000002fa7956690 <|
  consChunk 288 0x80000000370a245e77da81f480000000183aef06da13bc3f800000000000005dc54833de <|
  consChunk 288 0x80000000079fc3c0263bc4cd8000000008e2197498505eb68000000014aaefb41c7069af <|
  consChunk 288 0x800000000051529fe7f9b38c8000000002c38fc16e5d76c88000000003a023ff1959f537 <|
  consChunk 288 0x8000000000a3cb021830c1278000000000f988710e8a8d26800000000174155618210a09 <|
  consChunk 288 0x80000000001e008543a99962800000000071843e714e5cf88000000000199c46b90c93dc <|
  consChunk 288 0x80000000002bccbf584cf53580000000000eb86e69c069ea800000000039afd3541ec22c <|
  consChunk 288 0x8000000000175eacc11a1b5a80000000000e3860f1685795800000000010f1839c12a4b9 <|
  consChunk 288 0x80000000000753e76fc1b334800000000019063cf5517eb0800000000010aada60ee7f2a <|
  consChunk 288 0x80000000000002a9e8a2331d800000000006a842f4a538c680000000000b724b5edd2ae4 <|
  0x800000000002f7b4e7ff610f8000000000030f392b56b32180000000000000011a45bd34

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2961` pass. -/
theorem node2961_first : firstCheck 2961 node2961 = true := by
  cega

/-- The fields `13` to `24` of the node `2961` pass. -/
theorem node2961_second : fieldsCheck 13 12 2961 node2961 = true := by
  cega

/-- The stored value of the node `2962`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2962 : ℕ :=
  consChunk 288 0x8000000000000d1de569ea168000000000000aba44c084697ffffffffffff0aa646ad6b0 <|
  consChunk 288 0x800000000000027c931fd5797ffffffffffff7f75d93d3137ffffffffffffd23441a30c4 <|
  consChunk 288 0x7ffffffffffffd24407266457fffffffffffff1a07d198037ffffffffffffb7523178f64 <|
  consChunk 288 0x7ffffffffffffd99e2bad9167ffffffffffffc5fa712b7da800000000000013466c379e3 <|
  consChunk 288 0x7ffffffffffffdbd17953fee7ffffffffffffff44cae1f858000000000000163a9d7e255 <|
  consChunk 288 0x7fffffffffffffb46ef348497ffffffffffffff5ff1c507e80000000000001a01c81c04a <|
  consChunk 288 0x7ffffffffffffe45cd80c69d80000000000001d1c9961c56800000000000002e221b2d41 <|
  consChunk 288 0x7ffffffffffffee4247d5d7880000000000000ec7a2ebb3f800000000000002c68908788 <|
  consChunk 288 0x8000000038b2e9247925db578000000018e707843d6c036a800000000000005df15b3db7 <|
  consChunk 288 0x8000000007e09b6e32699744800000000921991251f5f69880000000155962da15be77c5 <|
  consChunk 288 0x80000000005307affb62bc798000000002da65732afa1ee48000000003bb00b4ee5331f2 <|
  consChunk 288 0x8000000000a9bcd7915eb68880000000010103a11806f33780000000017fc9ee173691bc <|
  consChunk 288 0x80000000001ecf8c99ec83f3800000000074deb3b0e4dae8800000000019dc583467cf28 <|
  consChunk 288 0x80000000002cf99b2a3c53f880000000000f2b072d089ca280000000003bfb34f36e91e3 <|
  consChunk 288 0x80000000001878080e31236980000000000e8d81f0ec0fea8000000000115a82a4078646 <|
  consChunk 288 0x80000000000784a67f75bc41800000000019a3107d51eef780000000001157c0cc0983f5 <|
  consChunk 288 0x80000000000002c14c663931800000000006cd1992825a3a80000000000beeb9247ee823 <|
  0x800000000003053da9246e1d8000000000031e9f95dfe7b780000000000000011fe11230

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2962` pass. -/
theorem node2962_first : firstCheck 2962 node2962 = true := by
  cega

/-- The fields `13` to `24` of the node `2962` pass. -/
theorem node2962_second : fieldsCheck 13 12 2962 node2962 = true := by
  cega

/-- The stored value of the node `2963`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2963 : ℕ :=
  consChunk 288 0x8000000000000df2547a2d008000000000000be3e0571c7b7fffffffffffefd04319d1f1 <|
  consChunk 288 0x80000000000002cdaf69f6187ffffffffffff77912ed91267ffffffffffffcb21ea0baae <|
  consChunk 288 0x7ffffffffffffce704afc05c7fffffffffffff2c44961b517ffffffffffffb317e3d3997 <|
  consChunk 288 0x7ffffffffffffd939c8c9c687ffffffffffffc29fbf6255580000000000001511f709162 <|
  consChunk 288 0x7ffffffffffffd9725c2de9d7fffffffffffffe9bd203bc5800000000000017445ee44b2 <|
  consChunk 288 0x7fffffffffffffb4a2e9ee9d7fffffffffffffffbb54978c80000000000001ac280ea835 <|
  consChunk 288 0x7ffffffffffffe34e833302480000000000001ee13a2887d800000000000002a51fb07fd <|
  consChunk 288 0x7ffffffffffffed331f9499180000000000000f0b7aff4c68000000000000028e498cd69 <|
  consChunk 288 0x800000003a6dce55853ced5980000000199a7180d1c71b62800000000000005ded93b281 <|
  consChunk 288 0x8000000008242fcc3f1f532b800000000963b52829e6c7be80000000160f2a8580368d48 <|
  consChunk 288 0x800000000054d05377f32bb38000000002f226d43a4852798000000003d700f25a715f62 <|
  consChunk 288 0x8000000000aff3f489bb4d21800000000108c9002771bcb080000000018c01c7e7856a83 <|
  consChunk 288 0x80000000001fa70b1988cfb3800000000078571f007f78bb80000000001a1b1dd372e76e <|
  consChunk 288 0x80000000002e31967ffc599680000000000fa0cca60329ee80000000003e64eb4e11d753 <|
  consChunk 288 0x800000000019a0db65c7573980000000000ee59fd853490d800000000011c63308dec377 <|
  consChunk 288 0x800000000007b60a8125873880000000001a44c99d14b4a48000000000120b1b5b9b59af <|
  consChunk 288 0x80000000000002d9a2aa852e800000000006f239c175b38880000000000c71941f04f268 <|
  0x800000000003131a809de1178000000000032e6c69e77bff800000000000000125a250ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2963` pass. -/
theorem node2963_first : firstCheck 2963 node2963 = true := by
  cega

/-- The fields `13` to `24` of the node `2963` pass. -/
theorem node2963_second : fieldsCheck 13 12 2963 node2963 = true := by
  cega

/-- The stored value of the node `2964`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2964 : ℕ :=
  consChunk 288 0x8000000000000ed0eaa951898000000000000d1db0b283ad7fffffffffffeeebee8c1ff4 <|
  consChunk 288 0x8000000000000323619013577ffffffffffff6f4d71b9ea47ffffffffffffc3a847fa321 <|
  consChunk 288 0x7ffffffffffffca68b45365b7fffffffffffff3fee4664707ffffffffffffaeacbd81d88 <|
  consChunk 288 0x7ffffffffffffd8dad29d7157ffffffffffffbf1cbe7d5ab800000000000016f4a52d7f5 <|
  consChunk 288 0x7ffffffffffffd6f53682fea7fffffffffffffde7eea1403800000000000018577466715 <|
  consChunk 288 0x7fffffffffffffb50542c8ad800000000000000a21234a5f80000000000001b872fa88ca <|
  consChunk 288 0x7ffffffffffffe237b255c54800000000000020bb5dc6226800000000000002635beb10d <|
  consChunk 288 0x7ffffffffffffec17aa7601c80000000000000f4dcd0793a80000000000000251754fda9 <|
  consChunk 288 0x800000003c3bc4f291adc1a3800000001a559021acc87caa800000000000005db497e2f8 <|
  consChunk 288 0x80000000086aa3a2bb0312648000000009a8908a5697b04f8000000016cca26fd34e40c6 <|
  consChunk 288 0x800000000056add6b181447f80000000030adf4407ff4a6a8000000003f43444ce3cd69b <|
  consChunk 288 0x8000000000b673e4311b3a97800000000110dc37dc0c7d29800000000198c3e9f1d18488 <|
  consChunk 288 0x8000000000208772b9866d2980000000007beecd0a859d2880000000001a5882587eda08 <|
  consChunk 288 0x80000000002f7544805e7aa280000000001019cbd1decf47800000000040eea8516dd21d <|
  consChunk 288 0x80000000001ada00978c621d80000000000f40df815bb6e580000000001234af22607b65 <|
  consChunk 288 0x800000000007e807aedfc24780000000001aeba144a3bfcb800000000012c518d48d97fb <|
  consChunk 288 0x80000000000002f2f6d31f35800000000007179a4a99a90380000000000cfb3167df77e7 <|
  0x800000000003214d6a8b3dbd8000000000033ea2588aeb4280000000000000012b8abbb2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2964` pass. -/
theorem node2964_first : firstCheck 2964 node2964 = true := by
  cega

/-- The fields `13` to `24` of the node `2964` pass. -/
theorem node2964_second : fieldsCheck 13 12 2964 node2964 = true := by
  cega

/-- The stored value of the node `2965`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2965 : ℕ :=
  consChunk 288 0x8000000000000fba19588a438000000000000e687c1efe067fffffffffffedfcf7165998 <|
  consChunk 288 0x800000000000037de3cb765a7ffffffffffff66a69dbf5717ffffffffffffbbc246f64aa <|
  consChunk 288 0x7ffffffffffffc62ac76f2357fffffffffffff551a4808947ffffffffffffaa0ed823446 <|
  consChunk 288 0x7ffffffffffffd881f4819917ffffffffffffbb6fad34edd800000000000018ef66b5e5b <|
  consChunk 288 0x7ffffffffffffd458a878a757fffffffffffffd2886f39648000000000000197404f172a <|
  consChunk 288 0x7fffffffffffffb59b298155800000000000001539e03eca80000000000001c4fbfa11c9 <|
  consChunk 288 0x7ffffffffffffe1184473280800000000000022abf13a3378000000000000021c8ba862d <|
  consChunk 288 0x7ffffffffffffeaef6c3b2a180000000000000f8e3b3a6168000000000000020fc4a6a8a <|
  consChunk 288 0x800000003e1dce77bde8a072800000001b18cd4dc25c5c0b800000000000005d40adf7d6 <|
  consChunk 288 0x8000000008b41c46b6890b058000000009f050fe262ce0e08000000017922c6702769ca9 <|
  consChunk 288 0x800000000058a1a7e6dd63278000000003249b1cceff0e39800000000412ab9df483b0b7 <|
  consChunk 288 0x8000000000bd40776466b869800000000119415985423c598000000001a617fe4119d1ad <|
  consChunk 288 0x800000000021713bae0c994680000000007fa7318cf70ae580000000001a9478f0ebeb22 <|
  consChunk 288 0x800000000030c54856ba18e880000000001096108e7a17da8000000000439a400f9baf6b <|
  consChunk 288 0x80000000001c2460cc37709580000000000f9f67a0daeddc800000000012a618034dfc89 <|
  consChunk 288 0x8000000000081a902f179b8380000000001b97d75a4bcce280000000001385e76610eeed <|
  consChunk 288 0x800000000000030d54deed2b8000000000073d30935e012e80000000000d8beb2a2cea7d <|
  0x8000000000032fd866dc911e8000000000034f441b8569738000000000000001319ba123

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2965` pass. -/
theorem node2965_first : firstCheck 2965 node2965 = true := by
  cega

/-- The fields `13` to `24` of the node `2965` pass. -/
theorem node2965_second : fieldsCheck 13 12 2965 node2965 = true := by
  cega

/-- The stored value of the node `2966`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2966 : ℕ :=
  consChunk 288 0x80000000000010ae555c2add8000000000000fc5109ce3657fffffffffffed02ea07f46a <|
  consChunk 288 0x80000000000003dd727c7df07ffffffffffff5d989619f497ffffffffffffb36aa184242 <|
  consChunk 288 0x7ffffffffffffc1b3f3d40857fffffffffffff6bdef51e467ffffffffffffa53c484a2f4 <|
  consChunk 288 0x7ffffffffffffd82fe5b98427ffffffffffffb796bf18c7f80000000000001b032c37f92 <|
  consChunk 288 0x7ffffffffffffd19b478a5db7fffffffffffffc5cf8d041680000000000001a9a2edaf33 <|
  consChunk 288 0x7fffffffffffffb66a6d1b2580000000000000210f3b13e580000000000001d1c17a370b <|
  consChunk 288 0x7ffffffffffffdff01b67d00800000000000024b3e776fbe800000000000001d05f2d99f <|
  consChunk 288 0x7ffffffffffffe9b9e59d70780000000000000fcc5bf5d5e800000000000001c8ed5c751 <|
  consChunk 288 0x800000004014fcdeb5de05ac800000001be499985f528bd6800000000000005c8bac4126 <|
  consChunk 288 0x800000000900c17267cf2b75800000000a3b1eff84db3e468000000018603005380012c6 <|
  consChunk 288 0x80000000005aad548b929b2180000000033f679acb0b74af800000000432792ef63957f4 <|
  consChunk 288 0x8000000000c45dbcb91f8a18800000000121fccf9b0f5d7e8000000001b4063edae88a4c <|
  consChunk 288 0x80000000002264e50a3ad2a280000000008381e0ba95bbc880000000001acefa8d6f8e3a <|
  consChunk 288 0x80000000003222533c4c2b2880000000001115a5e111ac9f80000000004669a582c8f83c <|
  consChunk 288 0x80000000001d80f35eca0ed980000000001001610d3522f88000000000131a93be0b3c54 <|
  consChunk 288 0x8000000000084d941cb3a0d080000000001c49b1ae97b8d78000000000144db4a7f96b06 <|
  consChunk 288 0x8000000000000328c970848580000000000762f0a5e262c280000000000e242073adf227 <|
  0x8000000000033ebd9b8dd3a480000000000360549b1c1720800000000000000137d65d89

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2966` pass. -/
theorem node2966_first : firstCheck 2966 node2966 = true := by
  cega

/-- The fields `13` to `24` of the node `2966` pass. -/
theorem node2966_second : fieldsCheck 13 12 2966 node2966 = true := by
  cega

/-- The stored value of the node `2967`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2967 : ℕ :=
  consChunk 288 0x80000000000011ae1754b4638000000000001134446dc4b97fffffffffffebfd516d7770 <|
  consChunk 288 0x80000000000004424c883e647ffffffffffff541f213a5227ffffffffffffaa9bda3aeaf <|
  consChunk 288 0x7ffffffffffffbd018fd79597fffffffffffff8453be06917ffffffffffffa0331a5201e <|
  consChunk 288 0x7ffffffffffffd7e56c377297ffffffffffffb39019cecc380000000000001d30e9af360 <|
  consChunk 288 0x7ffffffffffffcebb9c477c97fffffffffffffb8499670c380000000000001bca09414c9 <|
  consChunk 288 0x7fffffffffffffb779733cde800000000000002dab4fbad280000000000001dec187383e <|
  consChunk 288 0x7ffffffffffffdebf1d63d97800000000000026d43abb00b8000000000000017e818ce4d <|
  consChunk 288 0x7ffffffffffffe876941f6bf80000000000001007b99e4148000000000000017ca1cf0e6 <|
  consChunk 288 0x800000004222723ccb4ec83b800000001cb96c108c09e085800000000000005b8ee49f23 <|
  consChunk 288 0x800000000950bd037a8c9c45800000000a892560fb62ee5f8000000019371a398eb93f1b <|
  consChunk 288 0x80000000005cd285068321c680000000035b52b40155910f800000000453b0307da6d5c2 <|
  consChunk 288 0x8000000000cbcff548136d9980000000012b1346e2c259198000000001c29758e02a6b66 <|
  consChunk 288 0x80000000002362f585a0164b8000000000878084ed6a5e9980000000001b0801e363fbf9 <|
  consChunk 288 0x8000000000338d216d867073800000000011989648d5ce6a8000000000495ee5d3509b1c <|
  consChunk 288 0x80000000001ef0bc0da4845380000000001066f717895c49800000000013924ad001592c <|
  consChunk 288 0x8000000000088101adfe00b680000000001d017a63adbfeb8000000000151cada08f1ded <|
  consChunk 288 0x800000000000034561d7723580000000000788cd5cf565c280000000000ec434d8f9472f <|
  0x8000000000034f16d3763fa380000000000371d6c0b7418b80000000000000013e3c5b07

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2967` pass. -/
theorem node2967_first : firstCheck 2967 node2967 = true := by
  cega

/-- The fields `13` to `24` of the node `2967` pass. -/
theorem node2967_second : fieldsCheck 13 12 2967 node2967 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
