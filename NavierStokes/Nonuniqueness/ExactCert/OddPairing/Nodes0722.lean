/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0710
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5776` to `5783` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5776` to `5783`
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

* `node5776` to `node5783`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5776_first`, `_second` to `node5783_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5776`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5776 : ℕ :=
  consChunk 288 0x800000000000000000a57faf8000000000000000022c4e6f7ffffffffffffffff88d8adf <|
  consChunk 288 0x8000000000000000005b5c977fffffffffffffffff640c6a7fffffffffffffffff546b0f <|
  consChunk 288 0x7fffffffffffffffffd0dae68000000000000000004f7f057fffffffffffffffffb32635 <|
  consChunk 288 0x8000000000000000001b5f187fffffffffffffffffe90c1380000000000000000039115d <|
  consChunk 288 0x7fffffffffffffffffeca6377fffffffffffffffffe8202280000000000000000019da52 <|
  consChunk 288 0x7ffffffffffffffffffc1a5680000000000000000019db1680000000000000000002df03 <|
  consChunk 288 0x7ffffffffffffffffff91bc08000000000000000000dbea97ffffffffffffffffff27110 <|
  consChunk 288 0x7ffffffffffffffffff511987ffffffffffffffffffaf0f97fffffffffffffffffefc2f3 <|
  consChunk 288 0x8000000000004943087084c580000000000d985499083a8b80000000000000000000cc62 <|
  consChunk 288 0x800000000000008fbc625da5800000000000015b339e19de800000000000045227e9d12e <|
  consChunk 288 0x8000000000000134de768b278000000000000000c8e919ef800000000000002b5c64d596 <|
  consChunk 288 0x8000000000000005ab61358480000000000000093c722d0e800000000000001c51c247a6 <|
  consChunk 288 0x800000000000000003721c378000000000000000c238e1de8000000000000000a2e6d73f <|
  consChunk 288 0x800000000000000032254384800000000000000039a989c180000000000000006c7cd5f5 <|
  consChunk 288 0x800000000000000004aac4648000000000000000c0548b3180000000000000000bb1e7ab <|
  consChunk 288 0x8000000000000000359792e1800000000000000017f47f5d8000000000000000edadfb16 <|
  consChunk 288 0x8000000000000000004dfbb580000000000000002387a66a800000000000000040182752 <|
  0x8000000000004a68b0616f868000000000000af602c674d78000000000000000067012b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5776` pass. -/
theorem node5776_first : firstCheck 5776 node5776 = true := by
  cega

/-- The fields `13` to `24` of the node `5776` pass. -/
theorem node5776_second : fieldsCheck 13 12 5776 node5776 = true := by
  cega

/-- The stored value of the node `5777`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5777 : ℕ :=
  consChunk 288 0x8000000000000000009ac48980000000000000000217942c7ffffffffffffffff8c3390a <|
  consChunk 288 0x80000000000000000053da947fffffffffffffffff6d76137fffffffffffffffff5ead40 <|
  consChunk 288 0x7fffffffffffffffffd662fa8000000000000000004bddb27fffffffffffffffffb9b26c <|
  consChunk 288 0x80000000000000000018c03c7fffffffffffffffffecb66480000000000000000033cce9 <|
  consChunk 288 0x7fffffffffffffffffef63f17fffffffffffffffffe89f37800000000000000000168e79 <|
  consChunk 288 0x7ffffffffffffffffffde85f80000000000000000017f82680000000000000000003d478 <|
  consChunk 288 0x7ffffffffffffffffff85ec58000000000000000000bdb137ffffffffffffffffff2b2b4 <|
  consChunk 288 0x7ffffffffffffffffff5be787ffffffffffffffffffa27007ffffffffffffffffff101bc <|
  consChunk 288 0x8000000000004898d3365a6280000000000d78e01c8635e5800000000000000000018861 <|
  consChunk 288 0x800000000000008e965e90f6800000000000015824af555580000000000004487d0a3ca3 <|
  consChunk 288 0x80000000000001321ac779c28000000000000000dab3b89c800000000000002b0e4af5e4 <|
  consChunk 288 0x8000000000000005a606028380000000000000093522594b800000000000001c1f3d6ad0 <|
  consChunk 288 0x8000000000000000037b45848000000000000000c6a3896e8000000000000000a4cb1f83 <|
  consChunk 288 0x800000000000000033470a86800000000000000039e3d8c480000000000000006fcbe6ec <|
  consChunk 288 0x800000000000000006b700338000000000000000bea5004480000000000000000df0a070 <|
  consChunk 288 0x800000000000000035c28e9880000000000000001890741c8000000000000000ec0e7fcc <|
  consChunk 288 0x8000000000000000004c0817800000000000000023a421a380000000000000003fc03e5f <|
  0x8000000000004a3ae610efd58000000000000ae83f390160800000000000000006635db9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5777` pass. -/
theorem node5777_first : firstCheck 5777 node5777 = true := by
  cega

/-- The fields `13` to `24` of the node `5777` pass. -/
theorem node5777_second : fieldsCheck 13 12 5777 node5777 = true := by
  cega

/-- The stored value of the node `5778`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5778 : ℕ :=
  consChunk 288 0x80000000000000000095119d8000000000000000020830417ffffffffffffffff8f32e14 <|
  consChunk 288 0x800000000000000000504ed37fffffffffffffffff72a87f7fffffffffffffffff646418 <|
  consChunk 288 0x7fffffffffffffffffd8a22380000000000000000049814c7fffffffffffffffffbcbbd0 <|
  consChunk 288 0x8000000000000000001799f37fffffffffffffffffee0b8e800000000000000000317067 <|
  consChunk 288 0x7ffffffffffffffffff06d847fffffffffffffffffe92e88800000000000000000154282 <|
  consChunk 288 0x7ffffffffffffffffffe6df880000000000000000017069a80000000000000000004035c <|
  consChunk 288 0x7ffffffffffffffffff850618000000000000000000b22267ffffffffffffffffff302a0 <|
  consChunk 288 0x7ffffffffffffffffff61d1a7ffffffffffffffffffa0cf17ffffffffffffffffff19dc0 <|
  consChunk 288 0x80000000000047f028bb6f6a80000000000d599351af366b80000000000000000001b3db <|
  consChunk 288 0x800000000000008d438953b380000000000001550d4d6927800000000000043e779d752b <|
  consChunk 288 0x800000000000012f50ce166a8000000000000000da74e246800000000000002aaf173ff6 <|
  consChunk 288 0x80000000000000059b25926e80000000000000091f7a2747800000000000001be2bee798 <|
  consChunk 288 0x800000000000000003625e998000000000000000c563eee48000000000000000a3856d5b <|
  consChunk 288 0x800000000000000032b7be37800000000000000039b6d45180000000000000006f9b724a <|
  consChunk 288 0x800000000000000006e998288000000000000000bcc67b8b80000000000000000e4988a5 <|
  consChunk 288 0x80000000000000003568a1408000000000000000183762008000000000000000ea45af33 <|
  consChunk 288 0x8000000000000000004a1f388000000000000000236a7db280000000000000003f0c42c7 <|
  0x8000000000004a0cf0f360648000000000000ada7888404880000000000000000656ba6d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5778` pass. -/
theorem node5778_first : firstCheck 5778 node5778 = true := by
  cega

/-- The fields `13` to `24` of the node `5778` pass. -/
theorem node5778_second : fieldsCheck 13 12 5778 node5778 = true := by
  cega

/-- The stored value of the node `5779`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5779 : ℕ :=
  consChunk 288 0x800000000000000000948d1c800000000000000001fe4a567ffffffffffffffff91d4981 <|
  consChunk 288 0x80000000000000000050d7dd7fffffffffffffffff7383887fffffffffffffffff656c5f <|
  consChunk 288 0x7fffffffffffffffffd77f3f80000000000000000048738a7fffffffffffffffffbc2727 <|
  consChunk 288 0x80000000000000000017f7297fffffffffffffffffecf98c800000000000000000321273 <|
  consChunk 288 0x7fffffffffffffffffefb5bb7fffffffffffffffffe9cebf80000000000000000016061d <|
  consChunk 288 0x7ffffffffffffffffffda12a800000000000000000170da48000000000000000000365f2 <|
  consChunk 288 0x7ffffffffffffffffff8f5b58000000000000000000b9d097ffffffffffffffffff36152 <|
  consChunk 288 0x7ffffffffffffffffff62b137ffffffffffffffffffaa8137ffffffffffffffffff19211 <|
  consChunk 288 0x8000000000004748fd69dfbf80000000000d3a72f95f7553800000000000000000014a66 <|
  consChunk 288 0x800000000000008bc7cfcf6a8000000000000151eb5b8bc080000000000004342668a3f4 <|
  consChunk 288 0x800000000000012c82086f7b8000000000000000c77d44f9800000000000002a3d610d21 <|
  consChunk 288 0x800000000000000589aeddff8000000000000008fb07f78a800000000000001b9a65e44c <|
  consChunk 288 0x800000000000000003343e1b8000000000000000bdf36ca480000000000000009ed30f73 <|
  consChunk 288 0x8000000000000000308a6101800000000000000038ea9d8f80000000000000006b73a3df <|
  consChunk 288 0x800000000000000005157cc58000000000000000bacc2b4680000000000000000c5c5f29 <|
  consChunk 288 0x800000000000000034649dd680000000000000001705a9b68000000000000000e8221056 <|
  consChunk 288 0x8000000000000000004840e4800000000000000022c16a0480000000000000003e17bc4e <|
  0x80000000000049def1c4ee948000000000000accb83df8a08000000000000000064a2337

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5779` pass. -/
theorem node5779_first : firstCheck 5779 node5779 = true := by
  cega

/-- The fields `13` to `24` of the node `5779` pass. -/
theorem node5779_second : fieldsCheck 13 12 5779 node5779 = true := by
  cega

/-- The stored value of the node `5780`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5780 : ℕ :=
  consChunk 288 0x8000000000000000009842a2800000000000000001f8e9ce7ffffffffffffffff9427818 <|
  consChunk 288 0x80000000000000000054b4847fffffffffffffffff70d34a7fffffffffffffffff62a18d <|
  consChunk 288 0x7fffffffffffffffffd39b6b8000000000000000004877f57fffffffffffffffffb89fa4 <|
  consChunk 288 0x800000000000000000198fa47fffffffffffffffffe9f2f680000000000000000035253b <|
  consChunk 288 0x7fffffffffffffffffed902e7fffffffffffffffffea7c2880000000000000000018776a <|
  consChunk 288 0x7ffffffffffffffffffbc13480000000000000000017df598000000000000000000222d4 <|
  consChunk 288 0x7ffffffffffffffffffa2cc48000000000000000000d12937ffffffffffffffffff3cbab <|
  consChunk 288 0x7ffffffffffffffffff5f7217ffffffffffffffffffbd6437ffffffffffffffffff0fd9b <|
  consChunk 288 0x80000000000046a34ad39dcb80000000000d1b848c05750b8000000000000000000067e3 <|
  consChunk 288 0x800000000000008a42b8ac2d800000000000014ed687b84a8000000000000429c86dfa41 <|
  consChunk 288 0x8000000000000129b359b8a58000000000000000b12085e88000000000000029cbbd23bf <|
  consChunk 288 0x800000000000000576e971f48000000000000008d2425aae800000000000001b5127daa4 <|
  consChunk 288 0x8000000000000000030ec12c8000000000000000b4a91e1b80000000000000009914da18 <|
  consChunk 288 0x80000000000000002e19dccc800000000000000037dcae96800000000000000066532a72 <|
  consChunk 288 0x800000000000000002b8c66c8000000000000000b8e06935800000000000000009a13abf <|
  consChunk 288 0x800000000000000033100d8e800000000000000015c4672b8000000000000000e5ddbc85 <|
  consChunk 288 0x800000000000000000466ce8800000000000000021e4138580000000000000003d3ce41a <|
  0x80000000000049b15ed71f5f8000000000000abf206a11478000000000000000063d844e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5780` pass. -/
theorem node5780_first : firstCheck 5780 node5780 = true := by
  cega

/-- The fields `13` to `24` of the node `5780` pass. -/
theorem node5780_second : fieldsCheck 13 12 5780 node5780 = true := by
  cega

/-- The stored value of the node `5781`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5781 : ℕ :=
  consChunk 288 0x8000000000000000009e5f20800000000000000001f632837ffffffffffffffff9647ade <|
  consChunk 288 0x8000000000000000005a73437fffffffffffffffff6c1e207fffffffffffffffff5da7fa <|
  consChunk 288 0x7fffffffffffffffffce2a80800000000000000000491ab47fffffffffffffffffb36cea <|
  consChunk 288 0x8000000000000000001bd9b77fffffffffffffffffe5d2e6800000000000000000399947 <|
  consChunk 288 0x7fffffffffffffffffea9cbf7fffffffffffffffffeb2f9e8000000000000000001bdaf9 <|
  consChunk 288 0x7ffffffffffffffffff947038000000000000000001923f7800000000000000000008379 <|
  consChunk 288 0x7ffffffffffffffffffbb4c48000000000000000000f15577ffffffffffffffffff43bbd <|
  consChunk 288 0x7ffffffffffffffffff59d8e7ffffffffffffffffffd56577ffffffffffffffffff01b93 <|
  consChunk 288 0x80000000000045fef375eead80000000000cfccce40981907fffffffffffffffffff41a5 <|
  consChunk 288 0x8000000000000088d8ced1ed800000000000014be75b1ed1800000000000041fa4d8c910 <|
  consChunk 288 0x8000000000000126eacfaf2c8000000000000000a9d5836480000000000000296f9f1deb <|
  consChunk 288 0x800000000000000569b97a0f8000000000000008b280898f800000000000001b1495a78b <|
  consChunk 288 0x8000000000000000030855b68000000000000000af40e3ce8000000000000000956d9e17 <|
  consChunk 288 0x80000000000000002cf190358000000000000000372bdd6e80000000000000006422483e <|
  consChunk 288 0x800000000000000001c1fbde8000000000000000b722e123800000000000000008358542 <|
  consChunk 288 0x800000000000000031fea22d800000000000000015465de48000000000000000e3e359af <|
  consChunk 288 0x80000000000000000044a3128000000000000000213453fa80000000000000003cc7b708 <|
  0x8000000000004983f48153ea8000000000000ab19d64100380000000000000000630e924

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5781` pass. -/
theorem node5781_first : firstCheck 5781 node5781 = true := by
  cega

/-- The fields `13` to `24` of the node `5781` pass. -/
theorem node5781_second : fieldsCheck 13 12 5781 node5781 = true := by
  cega

/-- The stored value of the node `5782`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5782 : ℕ :=
  consChunk 288 0x800000000000000000a49b75800000000000000001f3d1437ffffffffffffffff985818e <|
  consChunk 288 0x80000000000000000060469c7fffffffffffffffff674b8a7fffffffffffffffff588ced <|
  consChunk 288 0x7fffffffffffffffffc8acc580000000000000000049caf57fffffffffffffffffae283f <|
  consChunk 288 0x8000000000000000001e29b17fffffffffffffffffe1aaef8000000000000000003e1b7a <|
  consChunk 288 0x7fffffffffffffffffe7a3187fffffffffffffffffebe0358000000000000000001f46a2 <|
  consChunk 288 0x7ffffffffffffffffff6c9958000000000000000001a6dea7ffffffffffffffffffee374 <|
  consChunk 288 0x7ffffffffffffffffffd3cec800000000000000000111c9e7ffffffffffffffffff4aa22 <|
  consChunk 288 0x7ffffffffffffffffff541bc7ffffffffffffffffffed7037fffffffffffffffffef35f0 <|
  consChunk 288 0x800000000000455ba9ca1fa880000000000cde4f0a9580b17ffffffffffffffffffe1a42 <|
  consChunk 288 0x800000000000008799c9f0da80000000000001491bfa57558000000000000415df2897fe <|
  consChunk 288 0x80000000000001242ce6adfe8000000000000000b7ace97e80000000000000292d596543 <|
  consChunk 288 0x80000000000000056475d74b8000000000000008a1bcc42d800000000000001ae8265386 <|
  consChunk 288 0x8000000000000000031db9358000000000000000b04345ad800000000000000095466eb4 <|
  consChunk 288 0x80000000000000002d8f4ee98000000000000000372c2a888000000000000000665f35e7 <|
  consChunk 288 0x800000000000000002f882768000000000000000b58fbc9c800000000000000009216f07 <|
  consChunk 288 0x8000000000000000318b8b05800000000000000015bd915b8000000000000000e266f21e <|
  consChunk 288 0x80000000000000000042e332800000000000000020edfc7180000000000000003cb36d2b <|
  0x80000000000049564bbc72118000000000000aa411917aad8000000000000000062462f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5782` pass. -/
theorem node5782_first : firstCheck 5782 node5782 = true := by
  cega

/-- The fields `13` to `24` of the node `5782` pass. -/
theorem node5782_second : fieldsCheck 13 12 5782 node5782 = true := by
  cega

/-- The stored value of the node `5783`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5783 : ℕ :=
  consChunk 288 0x800000000000000000a8bd75800000000000000001ef7f577ffffffffffffffff9a7afa3 <|
  consChunk 288 0x800000000000000000646b397fffffffffffffffff6438537fffffffffffffffff555266 <|
  consChunk 288 0x7fffffffffffffffffc499e680000000000000000049fafa7fffffffffffffffffaa61f1 <|
  consChunk 288 0x8000000000000000001fd7df7fffffffffffffffffde868c80000000000000000041601c <|
  consChunk 288 0x7fffffffffffffffffe566767fffffffffffffffffec853080000000000000000021d551 <|
  consChunk 288 0x7ffffffffffffffffff4dc8b8000000000000000001b520e7ffffffffffffffffffd9c28 <|
  consChunk 288 0x7ffffffffffffffffffe765c80000000000000000012a2ac7ffffffffffffffffff50fa3 <|
  consChunk 288 0x7ffffffffffffffffff5064d8000000000000000000008d57fffffffffffffffffee950e <|
  consChunk 288 0x80000000000044b8f971c3f780000000000cc00b7fb958c07ffffffffffffffffffd32d6 <|
  consChunk 288 0x800000000000008677d7b41d8000000000000146528a2edc800000000000040c688b8905 <|
  consChunk 288 0x80000000000001217b1095a98000000000000000ceff3ffc8000000000000028f237ecf0 <|
  consChunk 288 0x800000000000000562803b5c80000000000000089a696591800000000000001ac0d5f10a <|
  consChunk 288 0x80000000000000000334e1ee8000000000000000b51126c98000000000000000973f89b0 <|
  consChunk 288 0x80000000000000002f034b2d8000000000000000379816ab80000000000000006ac81cd4 <|
  consChunk 288 0x8000000000000000055861b88000000000000000b403f75980000000000000000b823d39 <|
  consChunk 288 0x80000000000000003195d2ba800000000000000016953f198000000000000000e12b1d40 <|
  consChunk 288 0x800000000000000000412d1a800000000000000020f9b78b80000000000000003ca9f21a <|
  0x800000000000492857e9d4418000000000000a967977b02980000000000000000617f3b5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5783` pass. -/
theorem node5783_first : firstCheck 5783 node5783 = true := by
  cega

/-- The fields `13` to `24` of the node `5783` pass. -/
theorem node5783_second : fieldsCheck 13 12 5783 node5783 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
