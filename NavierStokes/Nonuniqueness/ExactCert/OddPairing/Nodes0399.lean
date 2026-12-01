/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0387
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3192` to `3199` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3192` to `3199`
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

* `node3192` to `node3199`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3192_first`, `_second` to `node3199_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3192`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3192 : ℕ :=
  consChunk 288 0x800000000002a54078a9364d800000000003bab03bec5ca77ffffffffffdd55139e24c32 <|
  consChunk 288 0x800000000001329b2ccf83b57ffffffffffe920e03d380967ffffffffffe61a8e4dd51a3 <|
  consChunk 288 0x7fffffffffff404a9dfd628d8000000000005fe7c6a483057fffffffffff412a86da1f80 <|
  consChunk 288 0x800000000000441b922589597fffffffffffa7fa441b331580000000000083366b52b747 <|
  consChunk 288 0x7fffffffffffca47316187fc7fffffffffffc590728577ff80000000000052f7462836df <|
  consChunk 288 0x7fffffffffffe44d8bfd2106800000000000406a2a4d405a8000000000000408da5cb70d <|
  consChunk 288 0x7ffffffffffff921d629fd35800000000000281d38bd1b6e7fffffffffffd57ea16f0727 <|
  consChunk 288 0x7fffffffffffd7682f7c53297ffffffffffff749a6c5ac2c7fffffffffffdba6b140d5b1 <|
  consChunk 288 0x8000001f7a8201d702734de08000000cc97c6249e4e8a25a800000000000020ed392d1cb <|
  consChunk 288 0x8000000468ce561a4229ef4c800000055cded43ca1ade37b8000000e4571f77e55a8039c <|
  consChunk 288 0x8000000048e928aac3fadc3580000001364a08bb1ab9304180000002e0758a4407921b6a <|
  consChunk 288 0x80000000456360d7ea3128bd800000008c9d834bc732e7f28000000124515e9fb40b17b1 <|
  consChunk 288 0x800000001a557395c45a08618000000038f07e01539cf4de800000001f6ae0c03742146c <|
  consChunk 288 0x8000000022d945974aec832480000000004acf6159f29bd18000000018cf8525d6626a0a <|
  consChunk 288 0x800000000d5d0d9982ab19ed800000000d7168a9b112de3c8000000005c0298edd7f5843 <|
  consChunk 288 0x8000000000c496eb17f53486800000000c2627ccf252c6e5800000000090e3815a163336 <|
  consChunk 288 0x80000000000008a30e24397f80000000000d3803979ce319800000000bc6711d01f6ad30 <|
  0x80000000002d87b24b3a455080000000002df973770d536c80000000000000026e02c405

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3192` pass. -/
theorem node3192_first : firstCheck 3192 node3192 = true := by
  cega

/-- The fields `13` to `24` of the node `3192` pass. -/
theorem node3192_second : fieldsCheck 13 12 3192 node3192 = true := by
  cega

/-- The stored value of the node `3193`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3193 : ℕ :=
  consChunk 288 0x8000000000027eecd09d53508000000000037f1c1c05f4fa7ffffffffffdf8ea248686dc <|
  consChunk 288 0x80000000000121bcf29b01787ffffffffffea868496abec17ffffffffffe79aac40fdf5c <|
  consChunk 288 0x7fffffffffff4b5325591ac48000000000005a2bc2c591507fffffffffff4d01774925f2 <|
  consChunk 288 0x8000000000004064e4912b1e7fffffffffffade453c958fc8000000000007beb10ddbd3b <|
  consChunk 288 0x7fffffffffffcd98b479e49e7fffffffffffc8e20d4e16178000000000004e95589b79d7 <|
  consChunk 288 0x7fffffffffffe5f46d0613268000000000003c58044c7c8a80000000000003d294266b86 <|
  consChunk 288 0x7ffffffffffff9b64fdbcd1280000000000026241d06e23a7fffffffffffd7b3065ebcc8 <|
  consChunk 288 0x7fffffffffffd9594c27e9f27ffffffffffff7963dff392e7fffffffffffde4188eb0227 <|
  consChunk 288 0x8000001ded6578d6f8ba06388000000c3266b95f4e1673ac80000000000001fa8d2dc80a <|
  consChunk 288 0x8000000430aad9a4af00f724800000051ddca3c5eafee3108000000da25a98d6ac0a4b74 <|
  consChunk 288 0x800000004560e620ffbedbff800000012685935f91ac34bd80000002c17eec7edd1faaca <|
  consChunk 288 0x800000004167db5b4b9f70b78000000086d71517538730ea8000000116d09183c4598530 <|
  consChunk 288 0x80000000192193a45af75c758000000036d2e8d21558cfae800000001df710571b4015a9 <|
  consChunk 288 0x80000000210d44373fd1bbda800000000048c393ce8e3252800000001792f46abb07c616 <|
  consChunk 288 0x800000000cef04c302c22903800000000cea7538fb9fbded8000000005706e39a1b9079c <|
  consChunk 288 0x8000000000c48f8c6cc9ae8d800000000b6752a09cb278b8800000000086c989da1648d0 <|
  consChunk 288 0x800000000000086e5f700dd980000000000db1c58e8c6c27800000000b5df3e2c5641666 <|
  0x80000000002c86cb38a7c50f80000000002cf283b29b90a28000000000000002671ea748

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3193` pass. -/
theorem node3193_first : firstCheck 3193 node3193 = true := by
  cega

/-- The fields `13` to `24` of the node `3193` pass. -/
theorem node3193_second : fieldsCheck 13 12 3193 node3193 = true := by
  cega

/-- The stored value of the node `3194`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3194 : ℕ :=
  consChunk 288 0x8000000000025a546f6e85c380000000000346759eeb3d757ffffffffffe1aa96b0f5ecd <|
  consChunk 288 0x800000000001119c7b94cc267ffffffffffebdaf266f5cc67ffffffffffe909056d6ae93 <|
  consChunk 288 0x7fffffffffff55dc6d87af6f80000000000054b3867de2847fffffffffff584222a4eb97 <|
  consChunk 288 0x8000000000003cd4e31f53b47fffffffffffb37f944db50180000000000074f4fab39adc <|
  consChunk 288 0x7fffffffffffd0bcd75ab5cf7fffffffffffcc0d57b929c78000000000004a617e6be047 <|
  consChunk 288 0x7fffffffffffe78a4639af40800000000000387774f2a5fc800000000000039de28407bb <|
  consChunk 288 0x7ffffffffffffa44033b0f22800000000000243fcd699a077fffffffffffd9cf212c6549 <|
  consChunk 288 0x7fffffffffffdb3a063590eb7ffffffffffff7e143c22bc27fffffffffffe0b7abfa36b9 <|
  consChunk 288 0x8000001c718984482c9fd2a48000000ba271bafd520e0cfa80000000000001e98185814d <|
  consChunk 288 0x80000003fae9addb9adc906280000004e1598a5de813b90b8000000d057b105034e6b576 <|
  consChunk 288 0x8000000041fb9abb2a11e7188000000117779c3929ed0c1980000002a3a40c17b8b7eb17 <|
  consChunk 288 0x800000003d9ee66f8cbde2ee800000008149edd75a909bf18000000109d12b37bf3ef21b <|
  consChunk 288 0x8000000017f96b94477050fa8000000034c4dc1095a2c3a9800000001c8ec50eef0ee33d <|
  consChunk 288 0x800000001f549be66e71ad82800000000046b55cb63e5a48800000001667203d0fbfbc14 <|
  consChunk 288 0x800000000c83f48aa32615fc800000000c68501bbb324e8980000000052339ccab20bf66 <|
  consChunk 288 0x8000000000c46d8946501925800000000ab2f6dabc926b6080000000007d2e7bdbfb66bb <|
  consChunk 288 0x800000000000083ad6d5e9ab80000000000e3d0a0d779989800000000af730680250b6c7 <|
  0x80000000002b88209055b41c80000000002bedf7dcb76f1380000000000000026025aee7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3194` pass. -/
theorem node3194_first : firstCheck 3194 node3194 = true := by
  cega

/-- The fields `13` to `24` of the node `3194` pass. -/
theorem node3194_second : fieldsCheck 13 12 3194 node3194 = true := by
  cega

/-- The stored value of the node `3195`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3195 : ℕ :=
  consChunk 288 0x800000000002376a117a7b3980000000000310a3ddda22e17ffffffffffe3aa0975d3826 <|
  consChunk 288 0x80000000000102344cc57ede7ffffffffffed1eb7c7590127ffffffffffea66269567582 <|
  consChunk 288 0x7fffffffffff5fea234ef53a8000000000004f7d1de556b47fffffffffff62f1b0a880fe <|
  consChunk 288 0x800000000000396ac861ed547fffffffffffb8cec5c0e6338000000000006e516383e144 <|
  consChunk 288 0x7fffffffffffd3b574aeba1a7fffffffffffcf136c7d2446800000000000465a78d4f35a <|
  consChunk 288 0x7fffffffffffe90f51a94ea980000000000034c70cc937d6800000000000036abc808a73 <|
  consChunk 288 0x7ffffffffffffacb0948dd29800000000000226f8a042ed77fffffffffffdbd3a21274ce <|
  consChunk 288 0x7fffffffffffdd0a8d8e30217ffffffffffff82ad16dc8f57fffffffffffe30a699dd258 <|
  consChunk 288 0x8000001b0678446d297895148000000b19635f8b8c293de280000000000001db73a8b616 <|
  consChunk 288 0x80000003c77b317a23124b2580000004a746bf4d59093ad68000000c6eb0b4ca93265aa8 <|
  consChunk 288 0x800000003eb8aa635df6d7b780000001091aac402439b3b78000000286df84bd8fa00898 <|
  consChunk 288 0x800000003a06e968ce6f7fe0800000007bf4862a9d1c766c80000000fd50ccb67cbb46cc <|
  consChunk 288 0x8000000016dcc1cd349bcf1e8000000032c625dc11dbaca6800000001b3207adc5a967c6 <|
  consChunk 288 0x800000001daeebbc4a28ddfb800000000044a51f674c4c0080000000154b5040037bb7b3 <|
  consChunk 288 0x800000000c1bbf8bfd2c94c0800000000beae198737c5cd58000000004d899b52739033b <|
  consChunk 288 0x8000000000c42de2fd7d5f5e800000000a08b630ebbaf0d080000000007413ede4fbbd3d <|
  consChunk 288 0x80000000000008086be9009480000000000ed879012473e7800000000a923a8c596f1ba9 <|
  0x80000000002a8be02a67d4d580000000002aebfd4552be6e800000000000000259196de9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3195` pass. -/
theorem node3195_first : firstCheck 3195 node3195 = true := by
  cega

/-- The fields `13` to `24` of the node `3195` pass. -/
theorem node3195_second : fieldsCheck 13 12 3195 node3195 = true := by
  cega

/-- The stored value of the node `3196`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3196 : ℕ :=
  consChunk 288 0x800000000002162062f7a228800000000002dd8e0321479e7ffffffffffe58e0ff6b80c2 <|
  consChunk 288 0x800000000000f37ee1ec77ee7ffffffffffee5262b223c837ffffffffffebb29cd4112b9 <|
  consChunk 288 0x7fffffffffff697ff9740b3e8000000000004a86901576517fffffffffff6d1542696f69 <|
  consChunk 288 0x8000000000003625c57e16067fffffffffffbdd4a514dca780000000000067fd889916ec <|
  consChunk 288 0x7fffffffffffd6845f8069807fffffffffffd1f569190b20800000000000427f086325d5 <|
  consChunk 288 0x7fffffffffffea83cf3ce480800000000000314557d9872c80000000000003391a589f7d <|
  consChunk 288 0x7ffffffffffffb4b7ced787080000000000020b298cc72e57fffffffffffddc13b27d51b <|
  consChunk 288 0x7fffffffffffdecb158298077ffffffffffff872fd80ec247fffffffffffe53b11efc8d4 <|
  consChunk 288 0x80000019abb962b03d2896dc8000000a97014c835ad6311e80000000000001d026b2ed4f <|
  consChunk 288 0x80000003964f65d6f5a5ed46800000046f950043255745118000000bddd79dc3f10d3064 <|
  consChunk 288 0x800000003b976d8b26bd8c5780000000fb693dfb21a6d417800000026b2bae4374851599 <|
  consChunk 288 0x80000000369e463bf4f653208000000076d55186a57a3ed080000000f14cf5511437a424 <|
  consChunk 288 0x8000000015cb597f013c48e18000000030d691c1c4c1543b8000000019e0d962644dc87c <|
  consChunk 288 0x800000001c1bcbf0f09e87018000000000429363bf3c00b480000000143ecf17f7ae273e <|
  consChunk 288 0x800000000bb64a45ff46d44e800000000b7210c0e57c96c080000000049098ddbb292972 <|
  consChunk 288 0x8000000000c3cdcdb937317f80000000096830a4d66a606980000000006b7b0c9ec64e1f <|
  consChunk 288 0x80000000000007d716c41ce680000000000f82eeecf7e37f800000000a2f253f95d9ea20 <|
  0x8000000000299234dcb83b96800000000029ecbe4545a2f9800000000000000251fb7072

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3196` pass. -/
theorem node3196_first : firstCheck 3196 node3196 = true := by
  cega

/-- The fields `13` to `24` of the node `3196` pass. -/
theorem node3196_second : fieldsCheck 13 12 3196 node3196 = true := by
  cega

/-- The stored value of the node `3197`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3197 : ℕ :=
  consChunk 288 0x800000000001f66a0d52d3b5800000000002ad1b5d28370e7ffffffffffe757bba0f33e9 <|
  consChunk 288 0x800000000000e576b3ca30f07ffffffffffef768081de9387ffffffffffeceef51397deb <|
  consChunk 288 0x7fffffffffff72a1a460834980000000000045cde1879d0a7fffffffffff76b1edc7b79c <|
  consChunk 288 0x80000000000033050403e4927fffffffffffc293e971f22d80000000000061f6acc2acce <|
  consChunk 288 0x7fffffffffffd92b61b35f0d7fffffffffffd4b46cc4f05c8000000000003ecdee81f1da <|
  consChunk 288 0x7fffffffffffebe803cdbb3d8000000000002df0df6d82498000000000000308f50e2678 <|
  consChunk 288 0x7ffffffffffffbc57b2165278000000000001f08460a295b7fffffffffffdf989fafb986 <|
  consChunk 288 0x7fffffffffffe07bd47eea597ffffffffffff8b9dbefc2587fffffffffffe74af4889b2d <|
  consChunk 288 0x8000001860d29ffaa075aa388000000a1b110ed103c55a0480000000000001c75dfd575a <|
  consChunk 288 0x80000003675601f4bce85489800000043a34a4bdfd6ed68a8000000b52cad546b7637822 <|
  consChunk 288 0x80000000389732715a58c6d980000000ee5dc2bb8f58ac7d800000025082a4f90e4174b6 <|
  consChunk 288 0x8000000033635b4715293d3e8000000071eabf7eada5f28980000000e5c30697b1a5f663 <|
  consChunk 288 0x8000000014c4f30d2917b63b800000002ef5e8d918910b6a80000000189b3421062e64a8 <|
  consChunk 288 0x800000001a9acea7ae436bdb80000000004080d41895ed12800000001340ead41c4263b4 <|
  consChunk 288 0x800000000b537b04e58f893e800000000afdc39d984f59d380000000044b3fb3e14e1d82 <|
  consChunk 288 0x8000000000c34ab60cbdd1788000000008d105170d5ed63c8000000000636497a6067929 <|
  consChunk 288 0x80000000000007a6d0003a838000000000103b7be20b99bd8000000009ce02673c26988d <|
  0x8000000000289b45fc12e084800000000028f06184712a1b80000000000000024acd3ad4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3197` pass. -/
theorem node3197_first : firstCheck 3197 node3197 = true := by
  cega

/-- The fields `13` to `24` of the node `3197` pass. -/
theorem node3197_second : fieldsCheck 13 12 3197 node3197 = true := by
  cega

/-- The stored value of the node `3198`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3198 : ℕ :=
  consChunk 288 0x800000000001d839c29266268000000000027f336f049a2a7ffffffffffe908195cac41c <|
  consChunk 288 0x800000000000d8163d46151e7fffffffffff08b9d86f39007ffffffffffee1bbb9a062bf <|
  consChunk 288 0x7fffffffffff7b52d6ac222e8000000000004151160db91e7fffffffffff7fccb9d75760 <|
  consChunk 288 0x8000000000003007a764cca47fffffffffffc70f4231a5248000000000005c3a1a874837 <|
  consChunk 288 0x7fffffffffffdbac3aee33f07fffffffffffd751977624da8000000000003b45ee99eb1d <|
  consChunk 288 0x7fffffffffffed3c38809a868000000000002ac82b876e5580000000000002da46275d96 <|
  consChunk 288 0x7ffffffffffffc3922f15c228000000000001d6fe4901b817fffffffffffe15a83769db8 <|
  consChunk 288 0x7fffffffffffe21d03ce87427ffffffffffff8ff7e5c40997fffffffffffe93b5f4ad292 <|
  consChunk 288 0x8000001725485aaf81b94ef880000009a55850103cde021a80000000000001c0dd60bc35 <|
  consChunk 288 0x800000033a7e8462d1cc7f12800000040715b08f006ce9778000000acd6486dcebefa956 <|
  consChunk 288 0x8000000035b73e581bf641bb80000000e1f2a783cc4c534b8000000236de51a6764314be <|
  consChunk 288 0x80000000305484fcb9a85a98800000006d333cf52d2e8c6580000000dab0481a7e83b288 <|
  consChunk 288 0x8000000013c94c74b1c72484800000002d23f1e3492266158000000017610b013fc8edc6 <|
  consChunk 288 0x80000000192b80b2aaa6f11580000000003e6e3ad608e4cf800000001250f54907c63add <|
  consChunk 288 0x800000000af339caf0f25086800000000a8ddf56f83c5eb880000000040894322bbd6488 <|
  consChunk 288 0x8000000000c2a24606802117800000000842d1cfd6c9770e80000000005bd0dec2a4ca79 <|
  consChunk 288 0x800000000000077790ab80a680000000001101620ce459dc80000000096ee2c67aaac1b6 <|
  0x800000000027a737b884fad6800000000027f70ab26f231c800000000000000243904a65

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3198` pass. -/
theorem node3198_first : firstCheck 3198 node3198 = true := by
  cega

/-- The fields `13` to `24` of the node `3198` pass. -/
theorem node3198_second : fieldsCheck 13 12 3198 node3198 = true := by
  cega

/-- The stored value of the node `3199`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3199 : ℕ :=
  consChunk 288 0x800000000001bb8246a7d38e80000000000253bdfe9d13717ffffffffffeaa0311cdfb7b <|
  consChunk 288 0x800000000000cb57ff5c5d857fffffffffff19244b4dd3bf7ffffffffffef397bad8f858 <|
  consChunk 288 0x7fffffffffff83973e9ccf758000000000003d0e325d0d877fffffffffff886a9c4ff8c3 <|
  consChunk 288 0x8000000000002d2ccdfeb0c97fffffffffffcb495582427180000000000056c52592cf61 <|
  consChunk 288 0x7fffffffffffde089ffbb6a57fffffffffffd9ce08f6336f80000000000037e5ceb50659 <|
  consChunk 288 0x7fffffffffffee80ba67ec0280000000000027c9c40b5a5d80000000000002ad079e929f <|
  consChunk 288 0x7ffffffffffffca6955a02658000000000001be8cdaf14427fffffffffffe3079a3b79eb <|
  consChunk 288 0x7fffffffffffe3aedf71a4147ffffffffffff943f42ab5aa7fffffffffffeb0d9d697c5a <|
  consChunk 288 0x80000015f89e0cf7e10fae4880000009359d069d3b673ee880000000000001bc6988f5dc <|
  consChunk 288 0x800000030fb8441af1f3376580000003d627e5cea461549e8000000a4d7e2bf894e129d6 <|
  consChunk 288 0x8000000032f6ceae0687c94680000000d62259b5fe581172800000021e38715e27331c03 <|
  consChunk 288 0x800000002d701f746ac0be5a8000000068ad3551ab42ba0a80000000d011eb109a1d28d5 <|
  consChunk 288 0x8000000012d821ac49512411800000002b607177a7ac7e9b8000000016324a9fb41202f3 <|
  consChunk 288 0x8000000017cd6a500d14870380000000003c5c7f884d466780000000116e4461aac79e32 <|
  consChunk 288 0x800000000a95703bcad13e25800000000a22485bf0fc975c8000000003c899ef90e43301 <|
  consChunk 288 0x8000000000c1d2695b65986c8000000007bd34fe0cbb25ff800000000054bfbfb19a2f32 <|
  consChunk 288 0x800000000000074952409d55800000000011d413ca89fd66800000000911d5e9aa2b5cb0 <|
  0x800000000026b62bb9529c3380000000002700daf711d95a80000000000000023c461570

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3199` pass. -/
theorem node3199_first : firstCheck 3199 node3199 = true := by
  cega

/-- The fields `13` to `24` of the node `3199` pass. -/
theorem node3199_second : fieldsCheck 13 12 3199 node3199 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
