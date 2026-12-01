/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0529
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4328` to `4335` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4328` to `4335`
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

* `node4328` to `node4335`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4328_first`, `_second` to `node4335_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4328`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4328 : ℕ :=
  consChunk 288 0x80000000000001ec316f4a7280000000000001f6c4cfe3677ffffffffffffe2ed30dd2d6 <|
  consChunk 288 0x80000000000001213cba4b8a7ffffffffffffe9de2a723897ffffffffffffe5b2480326f <|
  consChunk 288 0x7fffffffffffff5dac71404a8000000000000045956e316a7fffffffffffff2a7dd1fb6a <|
  consChunk 288 0x80000000000000332361253e7fffffffffffffa9e17ba39e8000000000000077ed11d7a3 <|
  consChunk 288 0x7fffffffffffffbd28a7856d7fffffffffffffd6287a2dbb8000000000000043e1663de1 <|
  consChunk 288 0x7fffffffffffffe85d234587800000000000003fffdba942800000000000000d395ed4ba <|
  consChunk 288 0x7ffffffffffffff8301c1adf8000000000000026fd49aa8f7fffffffffffffd51ad52389 <|
  consChunk 288 0x7fffffffffffffe723f3731f7ffffffffffffffc2f31c5037fffffffffffffdb1a7842c8 <|
  consChunk 288 0x8000000731a79f9e17b81d5c80000007aca24b06bc78db068000000000000002b3d94117 <|
  consChunk 288 0x8000000178fe3fa12b153d84800000029eb524d473d4258780000004fa4b8cab710bb65b <|
  consChunk 288 0x800000000e25291356f19518800000007f30c891ecd056bc80000000e4e90c8a9af8bb58 <|
  consChunk 288 0x800000001d9f2f7cb762d267800000003483f713698748f6800000005596a96cdb520c50 <|
  consChunk 288 0x800000000a44a5a395bf7a83800000001167655e93dd1e898000000008b8ee7cd8ba5998 <|
  consChunk 288 0x800000000ab0ec3fbf3fce6c800000000070f226f1e7e53a800000000e4512e27a2ce396 <|
  consChunk 288 0x800000000407c41d9c2b825e8000000003b12fd5e69a86b48000000001ba256e49e8859d <|
  consChunk 288 0x8000000000155520b00f92f480000000044d168054a82a8280000000002de0efa6b03baa <|
  consChunk 288 0x8000000000000000246bb7fc80000000000cc996b5d3d9778000000002c13660382e90a7 <|
  0x800000000008346c87cc6962800000000008346c40436c6e800000000000000002be1090

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4328` pass. -/
theorem node4328_first : firstCheck 4328 node4328 = true := by
  cega

/-- The fields `13` to `24` of the node `4328` pass. -/
theorem node4328_second : fieldsCheck 13 12 4328 node4328 = true := by
  cega

/-- The stored value of the node `4329`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4329 : ℕ :=
  consChunk 288 0x80000000000001f859a2693580000000000002056fbdf8977ffffffffffffe1fb89c012d <|
  consChunk 288 0x80000000000001260587ec657ffffffffffffe97900d89f97ffffffffffffe52768b5a7d <|
  consChunk 288 0x7fffffffffffff5abb78294e8000000000000046c20cfe8d7fffffffffffff26fa57f32e <|
  consChunk 288 0x80000000000000342448927b7fffffffffffffa804a637fd800000000000007a528a50de <|
  consChunk 288 0x7fffffffffffffbbebee65e47fffffffffffffd5044ec67880000000000000454f6e41ec <|
  consChunk 288 0x7fffffffffffffe7fa446bc8800000000000004102f3732d800000000000000d6a53df54 <|
  consChunk 288 0x7ffffffffffffff81956f9e780000000000000278fab68577fffffffffffffd4944660dd <|
  consChunk 288 0x7fffffffffffffe69159a5527ffffffffffffffc22537a257fffffffffffffda7f54a800 <|
  consChunk 288 0x800000072e845380967c401680000007aae3dcf23de6ff5c8000000000000002c0344d81 <|
  consChunk 288 0x80000001771909e015ed1b21800000029bd0e94302c83a4f80000004f6758836d18a29c5 <|
  consChunk 288 0x800000000e18ac95b2816c9d800000007eb35991604583f480000000e3cf2459dea91db7 <|
  consChunk 288 0x800000001d8bb1c58085e70480000000346527b4e6d71d6d80000000555cd7fb10b044dc <|
  consChunk 288 0x800000000a3b5ff26afa68cc8000000011559edf905f33598000000008b15c0b77cc8226 <|
  consChunk 288 0x800000000a9cbb98d482d6ab80000000006ff67b401eaad2800000000e306a1519c2605c <|
  consChunk 288 0x8000000004034718de0fb5958000000003aa0e01057d40da8000000001b75b6b1d530be8 <|
  consChunk 288 0x80000000001542bd75398f4780000000044c74853591291d80000000002dbdfd00a1c8ba <|
  consChunk 288 0x80000000000000002487168180000000000cb24a3fb74cad8000000002c1e3ed6fbf0bb1 <|
  0x8000000000083531e790b58c8000000000083532eda0cb36800000000000000002c0d5c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4329` pass. -/
theorem node4329_first : firstCheck 4329 node4329 = true := by
  cega

/-- The fields `13` to `24` of the node `4329` pass. -/
theorem node4329_second : fieldsCheck 13 12 4329 node4329 = true := by
  cega

/-- The stored value of the node `4330`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4330 : ℕ :=
  consChunk 288 0x8000000000000204714eec6b80000000000002140e8ee4b07ffffffffffffe10a5d5f318 <|
  consChunk 288 0x800000000000012ac44eade77ffffffffffffe914b9fcefd7ffffffffffffe49d9461af9 <|
  consChunk 288 0x7fffffffffffff57cd7c16d98000000000000047ed1867747fffffffffffff237c766873 <|
  consChunk 288 0x8000000000000035230674337fffffffffffffa62a753556800000000000007cb596bd67 <|
  consChunk 288 0x7fffffffffffffbab2c3a18b7fffffffffffffd3e1c70dca8000000000000046ba376a13 <|
  consChunk 288 0x7fffffffffffffe7982c8e03800000000000004202df8939800000000000000d9a8e6767 <|
  consChunk 288 0x7ffffffffffffff802e9e81f800000000000002821740fb77fffffffffffffd40f654cd0 <|
  consChunk 288 0x7fffffffffffffe5fe2415e57ffffffffffffffc158af91b7fffffffffffffd9e3afb06c <|
  consChunk 288 0x800000072b5449cb4c2143aa80000007a91801c52ab65c708000000000000002ccd07186 <|
  consChunk 288 0x80000001753495baba5ed8c48000000298eb1ca30653eeda80000004f298316de1b453ec <|
  consChunk 288 0x800000000e0c3f326c2e894f800000007e36923d04a91a5080000000e2b668dfaf6b8ba8 <|
  consChunk 288 0x800000001d77e52e2d52630f8000000034460efcca3d12308000000055230f72d8ffdea2 <|
  consChunk 288 0x800000000a320c340bc763fb800000001143993f9043f7688000000008a9af6e8343f489 <|
  consChunk 288 0x800000000a88aa8ff57c3b6c80000000006efb1d4b6f7b33800000000e1ba36e2a796bcd <|
  consChunk 288 0x8000000003fef771dae0b0558000000003a308279a5878388000000001b4a003befc4b54 <|
  consChunk 288 0x8000000000152e8cfa79662080000000044bd8b2dae6570080000000002d9dfa40587b46 <|
  consChunk 288 0x800000000000000024a327f080000000000c9be6dc3a21c68000000002c28c7480f6ee49 <|
  0x80000000000835ee342ada7280000000000835f0893fec63800000000000000002c39593

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4330` pass. -/
theorem node4330_first : firstCheck 4330 node4330 = true := by
  cega

/-- The fields `13` to `24` of the node `4330` pass. -/
theorem node4330_second : fieldsCheck 13 12 4330 node4330 = true := by
  cega

/-- The stored value of the node `4331`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4331 : ℕ :=
  consChunk 288 0x80000000000002107878e8628000000000000222a13a99307ffffffffffffe019ac40034 <|
  consChunk 288 0x800000000000012f7951b72e7ffffffffffffe8b1529f9f87ffffffffffffe414c94e434 <|
  consChunk 288 0x7fffffffffffff54e251b69d800000000000004916a528417fffffffffffff2003f02949 <|
  consChunk 288 0x80000000000000361fa4247c7fffffffffffffa452dc4e1b800000000000007f164db6ea <|
  consChunk 288 0x7fffffffffffffb97d0c00697fffffffffffffd2c0ea3877800000000000004821d417c5 <|
  consChunk 288 0x7fffffffffffffe736bd4b7c8000000000000042ffb9e7db800000000000000dc9ff3dfc <|
  consChunk 288 0x7ffffffffffffff7ecd858008000000000000028b2c4e96f7fffffffffffffd38c25f973 <|
  consChunk 288 0x7fffffffffffffe56a5afec67ffffffffffffffc08d80c987fffffffffffffd94779a578 <|
  consChunk 288 0x80000007281848508dce4dea80000007a73f6b54d5aca9bc8000000000000002d9aff512 <|
  consChunk 288 0x8000000173512fb113244821800000029604366e490632ac80000004eeb43a6f80b46862 <|
  consChunk 288 0x800000000dffe382c2587920800000007dba8ab5256d050d80000000e19f08c35cec3cba <|
  consChunk 288 0x800000001d63d1e2f84a92c0800000003426b86ed80425b28000000054e95f6369467e42 <|
  consChunk 288 0x800000000a28ab0b836af5198000000011315ba65c0433c68000000008a1ebc4f8c6d6fc <|
  consChunk 288 0x800000000a74bd58424ba77e80000000006dffdd87e25826800000000e06c661371f4905 <|
  consChunk 288 0x8000000003fad57c2bde31ea80000000039c1e643a5e50578000000001b1f559079a4a97 <|
  consChunk 288 0x800000000015185c8e2a32e580000000044b423f4512f94280000000002d80b0c97f365b <|
  consChunk 288 0x800000000000000024bff2c980000000000c86a519a9eaf98000000002c331010b6337ac <|
  0x80000000000836a1b614e7f180000000000836a55b98046a800000000000000002c64ff2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4331` pass. -/
theorem node4331_first : firstCheck 4331 node4331 = true := by
  cega

/-- The fields `13` to `24` of the node `4331` pass. -/
theorem node4331_second : fieldsCheck 13 12 4331 node4331 = true := by
  cega

/-- The stored value of the node `4332`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4332 : ℕ :=
  consChunk 288 0x800000000000021c6f0828ab8000000000000231279ae09f7ffffffffffffdf2978ba6f3 <|
  consChunk 288 0x800000000000013424c0e74b7ffffffffffffe84ec8d21f67ffffffffffffe38d07409b6 <|
  consChunk 288 0x7fffffffffffff51f9dd2c43800000000000004a3ec20cdf7fffffffffffff1c9098d0eb <|
  consChunk 288 0x80000000000000371a254b287fffffffffffffa27dd8e3c8800000000000008174b8d58e <|
  consChunk 288 0x7fffffffffffffb84ab2a2ce7fffffffffffffd1a1c0b4948000000000000049864f3bc0 <|
  consChunk 288 0x7fffffffffffffe6d5dcc25a8000000000000043f9980b0c800000000000000df898fc91 <|
  consChunk 288 0x7ffffffffffffff7d723eada800000000000002943b9aa5e7fffffffffffffd30a7de121 <|
  consChunk 288 0x7fffffffffffffe4d609f0cf7ffffffffffffffbfc387ac07fffffffffffffd8aaa7af9b <|
  consChunk 288 0x8000000724d0cc83dd7c98e880000007a55a86926ae41b628000000000000002e6d6679e <|
  consChunk 288 0x80000001716f098d304781a980000002931c868ad8d2a9d980000004eaca18e2c1166a6a <|
  consChunk 288 0x800000000df39ae475ee25a7800000007d3f503147253a0f80000000e08920651784f4a6 <|
  consChunk 288 0x800000001d4f7c99e77273e98000000034072a385f68494c8000000054afcfa52bc349b4 <|
  consChunk 288 0x800000000a1f3d182ab9912e80000000111eeab4d0cdc59380000000089a12e9686c361c <|
  consChunk 288 0x800000000a60f704adb611eb80000000006d04b434d3fd4a800000000df1d83c8f040299 <|
  consChunk 288 0x8000000003f6e0c9ba78823080000000039550c405898eb68000000001af5ce9f90a9075 <|
  consChunk 288 0x800000000015000374409b2980000000044ab0298aeb878e80000000002d65e419d2f846 <|
  consChunk 288 0x800000000000000024dd7da580000000000c72c83ddc42858000000002c3d281a3734b5d <|
  0x800000000008374c7df1734080000000000837517548beb9800000000000000002c904c7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4332` pass. -/
theorem node4332_first : firstCheck 4332 node4332 = true := by
  cega

/-- The fields `13` to `24` of the node `4332` pass. -/
theorem node4332_second : fieldsCheck 13 12 4332 node4332 = true := by
  cega

/-- The stored value of the node `4333`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4333 : ℕ :=
  consChunk 288 0x800000000000022854af2565800000000000023fa150e9307ffffffffffffde39c88fb46 <|
  consChunk 288 0x8000000000000138c6a7f3b27ffffffffffffe7ed1d23f357ffffffffffffe30650d211b <|
  consChunk 288 0x7fffffffffffff4f141ea63b800000000000004b6573074e7fffffffffffff192262f2a4 <|
  consChunk 288 0x80000000000000381282dfd77fffffffffffffa0ab7a36a68000000000000083d0ca2107 <|
  consChunk 288 0x7fffffffffffffb71baefcdd7fffffffffffffd084556ac3800000000000004ae7a58c84 <|
  consChunk 288 0x7fffffffffffffe6757940d58000000000000044f086ac72800000000000000e265173bf <|
  consChunk 288 0x7ffffffffffffff7c1cb76b98000000000000029d46443877fffffffffffffd28a656afe <|
  consChunk 288 0x7fffffffffffffe441423a4f7ffffffffffffffbefa6dba57fffffffffffffd80d373209 <|
  consChunk 288 0x80000007217df742a909030e80000007a36968d03c7467c08000000000000002f4498f74 <|
  consChunk 288 0x800000016f8e324795c019f5800000029034296ae3cbc58d80000004e6d9f45a48dbf103 <|
  consChunk 288 0x800000000de7651e0e5a0923800000007cc4e1d08fe34a9680000000df74b46639e7aea3 <|
  consChunk 288 0x800000001d3ae58e571d8e828000000033e763a2553858078000000054765e233debc7dd <|
  consChunk 288 0x800000000a15c2e633d556ef80000000110c47c8dcdcda2280000000089225110dfb39cd <|
  consChunk 288 0x800000000a4d593984f9c80180000000006c09c4a5052f8f800000000ddcdb94b3748741 <|
  consChunk 288 0x8000000003f3180a1a15bec080000000038e9f36f65a26618000000001acd7764a3d35d0 <|
  consChunk 288 0x800000000014e5682d80845380000000044a211f19a35a8180000000002d4d5465df99ce <|
  consChunk 288 0x800000000000000024fbcf3780000000000c60a176ad51478000000002c471b39406a5bb <|
  0x80000000000837ee5326557e80000000000837f49db4f0d9800000000000000002cbb3fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4333` pass. -/
theorem node4333_first : firstCheck 4333 node4333 = true := by
  cega

/-- The fields `13` to `24` of the node `4333` pass. -/
theorem node4333_second : fieldsCheck 13 12 4333 node4333 = true := by
  cega

/-- The stored value of the node `4334`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4334 : ℕ :=
  consChunk 288 0x800000000000023428ddc66f800000000000024e0db73e847ffffffffffffdd4aa5c231a <|
  consChunk 288 0x800000000000013d5ee590b37ffffffffffffe78c5340dfe7ffffffffffffe280ac245d6 <|
  consChunk 288 0x7fffffffffffff4c3138e543800000000000004c8aaea2397fffffffffffff15b9677dfd <|
  consChunk 288 0x800000000000003908a89bed7fffffffffffff9edbe599c880000000000000862a569efb <|
  consChunk 288 0x7fffffffffffffb5f007ece07fffffffffffffcf68b6742e800000000000004c45c20c12 <|
  consChunk 288 0x7fffffffffffffe6158b26748000000000000045e48783c7800000000000000e532259c2 <|
  consChunk 288 0x7ffffffffffffff7acca96ff800000000000002a64cab45f7fffffffffffffd20bd8c93f <|
  consChunk 288 0x7fffffffffffffe3ac1c2ee07ffffffffffffffbe31a123a7fffffffffffffd76f2f93bb <|
  consChunk 288 0x800000071e1f8cf7062958c680000007a16bd04a187b3dd080000000000000030211d496 <|
  consChunk 288 0x800000016dae958790607ac6800000028d4b077083d229eb80000004e2e3a5dbc388b27c <|
  consChunk 288 0x800000000ddb405c89d6d3f3800000007c4b3081887ede9980000000de61b1630d1d107e <|
  consChunk 288 0x800000001d260879d0772a3c8000000033c75d0887dc477e80000000543cfed462ddf7ef <|
  consChunk 288 0x800000000a0c3ce345d24c5b8000000010f970fc4d1a955980000000088a20c83be9b48f <|
  consChunk 288 0x800000000a39e42b7c676a8380000000006b0f57e97b43d3800000000dc7d04b130ee453 <|
  consChunk 288 0x8000000003ef7916a0f0ad798000000003880986105cfe218000000001aa6508937186d2 <|
  consChunk 288 0x800000000014c8840ad0ccaf80000000044993771fa9cb9b80000000002d36c1cd40c7f9 <|
  consChunk 288 0x8000000000000000251aee4c80000000000c5090656380208000000002c50f1a13c9b07e <|
  0x8000000000083886d5222989800000000008388e74482033800000000000000002ce5d7b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4334` pass. -/
theorem node4334_first : firstCheck 4334 node4334 = true := by
  cega

/-- The fields `13` to `24` of the node `4334` pass. -/
theorem node4334_second : fieldsCheck 13 12 4334 node4334 = true := by
  cega

/-- The stored value of the node `4335`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4335 : ℕ :=
  consChunk 288 0x800000000000023feac2dc2f800000000000025c6be346837ffffffffffffdc5c1e7eb62 <|
  consChunk 288 0x8000000000000141ed2c93797ffffffffffffe72c71dd82b7ffffffffffffe1fc22cc94b <|
  consChunk 288 0x7fffffffffffff4951704865800000000000004dae5e5ec47fffffffffffff1255e4be4a <|
  consChunk 288 0x8000000000000039fc756c847fffffffffffff9d0f55be1a800000000000008881173137 <|
  consChunk 288 0x7fffffffffffffb4c7d3400c7fffffffffffffce4ef51d21800000000000004da07ea099 <|
  consChunk 288 0x7fffffffffffffe5b6148e258000000000000046d591863b800000000000000e7f0913a4 <|
  consChunk 288 0x7ffffffffffffff79819dfea800000000000002af4e7577e7fffffffffffffd18ed800c5 <|
  consChunk 288 0x7fffffffffffffe316b705a27ffffffffffffffbd685868f7fffffffffffffd6d0a21138 <|
  consChunk 288 0x800000071ab509f16492d93e800000079f6137bb514704ea8000000000000003103a0dde <|
  consChunk 288 0x800000016bd002c8933f63df800000028a60dfa0aa8ef67980000004dee6c88a0359d5f4 <|
  consChunk 288 0x800000000dcf298a3c3e52d7800000007bd221ff0d0182fb80000000dd4ff0df48052dbb <|
  consChunk 288 0x800000001d10dd8c26ee5d238000000033a70957fca3c26d8000000054039de2541a307a <|
  consChunk 288 0x800000000a02ab59980d6c518000000010e661de1cdb79de800000000882034cf383bfcf <|
  consChunk 288 0x800000000a2696eb19e244e080000000006a15d0114c1016800000000db2b42cddac8fed <|
  consChunk 288 0x8000000003ec0127a0188dd78000000003818f5189c4e0fd8000000001a80524c2538934 <|
  consChunk 288 0x800000000014a964254204c98000000004490545102f534980000000002d21ef5aceadc6 <|
  consChunk 288 0x8000000000000000253ae1ca80000000000c4300b93f97ee8000000002c5ab02a0288436 <|
  0x80000000000839158fd0164a800000000008391e84ea4f63800000000000000002d1012a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4335` pass. -/
theorem node4335_first : firstCheck 4335 node4335 = true := by
  cega

/-- The fields `13` to `24` of the node `4335` pass. -/
theorem node4335_second : fieldsCheck 13 12 4335 node4335 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
