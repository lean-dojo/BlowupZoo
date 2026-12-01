/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0939
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7608` to `7615` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7608` to `7615`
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

* `node7608` to `node7615`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7608_first`, `_second` to `node7615_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7608`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7608 : ℕ :=
  consChunk 288 0x800000000000000ad3b6044b800000000000004205c802ad7fffffffffffff7533ff1ffb <|
  consChunk 288 0x80000000000000146685d13d7ffffffffffffffe38560ace800000000000000d731ab2ad <|
  consChunk 288 0x8000000000000000c88f8fb88000000000000002fe34dab07fffffffffffffefad10c3d6 <|
  consChunk 288 0x8000000000000000f33a7ef8800000000000000276e575a07ffffffffffffff56d166797 <|
  consChunk 288 0x7ffffffffffffff76bb998e18000000000000000bd2de8ca8000000000000009d89ed1e7 <|
  consChunk 288 0x8000000000000000fbdfdfca8000000000000001a6413a1e7ffffffffffffff86c49948b <|
  consChunk 288 0x7ffffffffffffff793c4cdaa7ffffffffffffffa5347e8838000000000000000651d6584 <|
  consChunk 288 0x7ffffffffffffffda6aa21827ffffffffffffffd9725b190800000000000000207349fb3 <|
  consChunk 288 0x80000005f13ccc7097475101800000066c3a0e378934f7f97ffffffffffffffc5d941891 <|
  consChunk 288 0x800000012cb8b0d1859add20800000022c9cbb3112d4238a800000042ffc3f4d5d2baa05 <|
  consChunk 288 0x800000000bf01f81f66db2ae8000000069991b9fa6c5c17480000000b3ddb1e3c8c96a0a <|
  consChunk 288 0x80000000182c3c9bbace2a99800000002fce511987b56f69800000004d569f919bc45a97 <|
  consChunk 288 0x80000000084f2fa519afbc19800000000c21198432837c918000000006e5cc647cbac4be <|
  consChunk 288 0x8000000008dd2cc68063b17a8000000000a2e59e8cb1367d800000000a9ab3b2e3ec2d7a <|
  consChunk 288 0x8000000003fef1e8a067c7898000000002c3aa8ed220282b8000000001982eeca8ac9b54 <|
  consChunk 288 0x800000000014b5257bf7cb2a8000000003ff60e726acab9b80000000001d421c7fd24a4c <|
  consChunk 288 0x800000000000000068288a6380000000002da8131f500cf1800000000298ddcee5fbe89f <|
  0x80000000000a38942fc6ee7480000000000a37dce7d570da800000000000000003a7c300

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7608` pass. -/
theorem node7608_first : firstCheck 7608 node7608 = true := by
  cega

/-- The fields `13` to `24` of the node `7608` pass. -/
theorem node7608_second : fieldsCheck 13 12 7608 node7608 = true := by
  cega

/-- The stored value of the node `7609`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7609 : ℕ :=
  consChunk 288 0x8000000000000012da0fab15800000000000004a603846767fffffffffffff6e317eba63 <|
  consChunk 288 0x800000000000001765c4cc937ffffffffffffffa00548b3d80000000000000074dee213c <|
  consChunk 288 0x7ffffffffffffffe513070be8000000000000003ef801edb7fffffffffffffed304f9bac <|
  consChunk 288 0x8000000000000001653768e6800000000000000165ef4f2a7ffffffffffffff752fcb751 <|
  consChunk 288 0x7ffffffffffffff6ac723c9c7ffffffffffffffffcb72be7800000000000000a6de7d6a4 <|
  consChunk 288 0x80000000000000005f9df2aa80000000000000027b7ddd587ffffffffffffff888da7b01 <|
  consChunk 288 0x7ffffffffffffff7981991907ffffffffffffffb08cbabc6800000000000000009d5e06a <|
  consChunk 288 0x7ffffffffffffffd6f12211d7ffffffffffffffd4da43ddb80000000000000019db4a943 <|
  consChunk 288 0x80000005f2c3d3bc095cb9a7800000066c7524bd8945f2ea7ffffffffffffffcb6d58d0d <|
  consChunk 288 0x800000012e1e8a7f69053195800000022eaa7f9eca7e5574800000043256dff34ef45229 <|
  consChunk 288 0x800000000bf4ff3c8c505c058000000069d16345f12784b780000000b493cc0f55049441 <|
  consChunk 288 0x80000000184c49875f907bf8800000002ff16122ae6fbdc3800000004d6c88da5e28b146 <|
  consChunk 288 0x800000000852f18c70f92d15800000000c313fb381d378c28000000006f114a0a4a83cfc <|
  consChunk 288 0x8000000008e65a857107cc0e8000000000a528d37bea2c7c800000000aa29c88e57ed855 <|
  consChunk 288 0x8000000003ff2cea4aedf5b88000000002c9426078818ca6800000000194d77e19b7d7cd <|
  consChunk 288 0x800000000013f213459641db800000000401c4256a4be77a80000000001d45df9076fec2 <|
  consChunk 288 0x8000000000000000667fd5ed80000000002c4dcb34f57b6d80000000029a9b13351877e7 <|
  0x80000000000a3a84f1b1579780000000000a39cfb9ea5f1a8000000000000000039bc4f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7609` pass. -/
theorem node7609_first : firstCheck 7609 node7609 = true := by
  cega

/-- The fields `13` to `24` of the node `7609` pass. -/
theorem node7609_second : fieldsCheck 13 12 7609 node7609 = true := by
  cega

/-- The stored value of the node `7610`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7610 : ℕ :=
  consChunk 288 0x800000000000001abb859b3d80000000000000528dce9ce97fffffffffffff675a590c6d <|
  consChunk 288 0x800000000000001a591462e47ffffffffffffff5d648b28680000000000000013fc31cfc <|
  consChunk 288 0x7ffffffffffffffbe552ad888000000000000004dc1763607fffffffffffffeac0260ed3 <|
  consChunk 288 0x8000000000000001d682a5c4800000000000000056c57b0e7ffffffffffffff933222b82 <|
  consChunk 288 0x7ffffffffffffff5f2bb5da67fffffffffffffff3f0a91cb800000000000000b006d7fbc <|
  consChunk 288 0x7fffffffffffffffc742723c80000000000000034c65d6b47ffffffffffffff8a6d6f4a8 <|
  consChunk 288 0x7ffffffffffffff79f09bf397ffffffffffffffbbd4fd1bd7fffffffffffffffafef9c37 <|
  consChunk 288 0x7ffffffffffffffd3896f38a7ffffffffffffffd07fd33ab800000000000000133e05eee <|
  consChunk 288 0x80000005f43e160b2a28ce91800000066ca2aedc7365212c7ffffffffffffffd0f16cd3b <|
  consChunk 288 0x800000012f83d12043d7e5268000000230b4ff94b9bf07108000000434a927575c426f50 <|
  consChunk 288 0x800000000bf9dd638ea5328c800000006a09d7f6383b3e2380000000b54a3f00207e4d22 <|
  consChunk 288 0x80000000186c1983b632821080000000301395c6a77fb311800000004d81d29906392994 <|
  consChunk 288 0x800000000856918ef556c6f2800000000c418e0f58f9b7cd8000000006fc6023c2a1ba4b <|
  consChunk 288 0x8000000008ef9aaca2f9d9898000000000a76808d22b1a9b800000000aaab2d6d62d050e <|
  consChunk 288 0x8000000003ff387d82f6a3d68000000002cef2ede6fe18b78000000001918989b466c220 <|
  consChunk 288 0x800000000013405b4b7db14e800000000404060e772804da80000000001d4a8a81c7f011 <|
  consChunk 288 0x800000000000000064dfee4b80000000002aedc77b7205aa80000000029c5aa4a1afe835 <|
  0x80000000000a3c5e38e0c89980000000000a3bab06620f968000000000000000038fdda5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7610` pass. -/
theorem node7610_first : firstCheck 7610 node7610 = true := by
  cega

/-- The fields `13` to `24` of the node `7610` pass. -/
theorem node7610_second : fieldsCheck 13 12 7610 node7610 = true := by
  cega

/-- The stored value of the node `7611`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7611 : ℕ :=
  consChunk 288 0x8000000000000022782e316d800000000000005a8ec929307fffffffffffff60ae3dcaf6 <|
  consChunk 288 0x800000000000001d4089c0ee7ffffffffffffff1ba384d347ffffffffffffffb48a2e6f6 <|
  consChunk 288 0x7ffffffffffffff984f152e18000000000000005c403d3777fffffffffffffe85c757a2f <|
  consChunk 288 0x800000000000000247227d1f7fffffffffffffff496f56d17ffffffffffffffb0d71b68f <|
  consChunk 288 0x7ffffffffffffff53e730aab7ffffffffffffffe842b8471800000000000000b904ed2fd <|
  consChunk 288 0x7fffffffffffffff32d4edda800000000000000418fa557d7ffffffffffffff8c62f304f <|
  consChunk 288 0x7ffffffffffffff7a87cf41e7ffffffffffffffc70ae36a17fffffffffffffff5768654b <|
  consChunk 288 0x7ffffffffffffffd031e9f6b7ffffffffffffffcc6343ee78000000000000000c9c2ad5d <|
  consChunk 288 0x80000005f5ab57ea980dde72800000066cc2802916cb810d7ffffffffffffffd662e63ff <|
  consChunk 288 0x8000000130e869ef09a1af7c8000000232bc11e2a2f1e7368000000436f2db813fbec827 <|
  consChunk 288 0x800000000bfeb95fb8e5abad800000006a4272ae25f6bc7980000000b600fb201a6a6877 <|
  consChunk 288 0x80000000188ba721b0ba9e0b800000003034ea31e18eb4f7800000004d967a87e584aaaa <|
  consChunk 288 0x80000000085a0f633abccd01800000000c52022c9ebc6842800000000707ad260a2c8d9e <|
  consChunk 288 0x8000000008f8ed1c544696718000000000a9a2b14045226f800000000ab2f4f4d1e95ecd <|
  consChunk 288 0x8000000003ff1613e657930e8000000002d4bc355a9ffb2580000000018e461f3aefcd72 <|
  consChunk 288 0x8000000000129fe6847345088000000004062551eb58dfb180000000001d4fa3718e8171 <|
  consChunk 288 0x80000000000000006348aa9a8000000000298955e67700a680000000029e1b88091de2b3 <|
  0x80000000000a3e200ac07cf980000000000a3d6ed2ccc9d6800000000000000003840cee

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7611` pass. -/
theorem node7611_first : firstCheck 7611 node7611 = true := by
  cega

/-- The fields `13` to `24` of the node `7611` pass. -/
theorem node7611_second : fieldsCheck 13 12 7611 node7611 = true := by
  cega

/-- The stored value of the node `7612`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7612 : ℕ :=
  consChunk 288 0x800000000000002a0fea732d8000000000000062632d0f797fffffffffffff5a2d137505 <|
  consChunk 288 0x80000000000000201c15832b7fffffffffffffedac51ab3b7ffffffffffffff568c453c1 <|
  consChunk 288 0x7ffffffffffffff730216e808000000000000006a7443f867fffffffffffffe6053d6571 <|
  consChunk 288 0x8000000000000002b711f57f7ffffffffffffffe3e065c847ffffffffffffffce1c034c8 <|
  consChunk 288 0x7ffffffffffffff48f83c2eb7ffffffffffffffdcc2035ea800000000000000c1d9b7ddf <|
  consChunk 288 0x7ffffffffffffffea2630db28000000000000004e13452907ffffffffffffff8e6d5b9fc <|
  consChunk 288 0x7ffffffffffffff7b45892f07ffffffffffffffd22b8a4457fffffffffffffff00419dea <|
  consChunk 288 0x7ffffffffffffffcce95f23c7ffffffffffffffc8848da4080000000000000005f6f10a8 <|
  consChunk 288 0x80000005f70b417aff19d654800000066cd4520a41c290cb7ffffffffffffffdbbf64831 <|
  consChunk 288 0x80000001324c30795d1039b78000000234bf7d75d64c289c800000043933a971504cb7b8 <|
  consChunk 288 0x800000000c03920f25050a1b800000006a7b281b2a0b884b80000000b6b7ea9eb513acb7 <|
  consChunk 288 0x8000000018aaeb8dc4840ad280000000305556e240d58dad800000004daa7a803d35ab25 <|
  consChunk 288 0x80000000085d6aace9bf7066800000000c6299055872dbed800000000712f978def6ff4f <|
  consChunk 288 0x80000000090251547b9ab6888000000000abd848b00aa0ed800000000abb60c9d62d1d71 <|
  consChunk 288 0x8000000003fec6dd391da5c48000000002da9e1e48a025ec80000000018b0e119fcc0bcc <|
  consChunk 288 0x800000000012109247c7c006800000000408206e9de3a1d480000000001d54b5fb9c14ae <|
  consChunk 288 0x800000000000000061b9e2a280000000002821d1eea712e080000000029fdc92b646748c <|
  0x80000000000a3fca74b933b580000000000a3f1b2cb7f1848000000000000000037852ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7612` pass. -/
theorem node7612_first : firstCheck 7612 node7612 = true := by
  cega

/-- The fields `13` to `24` of the node `7612` pass. -/
theorem node7612_second : fieldsCheck 13 12 7612 node7612 = true := by
  cega

/-- The stored value of the node `7613`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7613 : ℕ :=
  consChunk 288 0x80000000000000318272fdd3800000000000006a0ad486d37fffffffffffff53d6e9be86 <|
  consChunk 288 0x8000000000000022eb8b6ab47fffffffffffffe9ace29e257fffffffffffffefa0811de8 <|
  consChunk 288 0x7ffffffffffffff4e70ced8c800000000000000785cf32607fffffffffffffe3ba9562f6 <|
  consChunk 288 0x8000000000000003264294b27ffffffffffffffd34b317ec7ffffffffffffffeafd08834 <|
  consChunk 288 0x7ffffffffffffff3e5e256637ffffffffffffffd16f063d6800000000000000ca856316d <|
  consChunk 288 0x7ffffffffffffffe15ffb4018000000000000005a506919e7ffffffffffffff908bfade9 <|
  consChunk 288 0x7ffffffffffffff7c27f6d7d7ffffffffffffffdd33a6dd97ffffffffffffffeaa7eced9 <|
  consChunk 288 0x7ffffffffffffffc9aeef2557ffffffffffffffc4e3620197ffffffffffffffff4ffb64c <|
  consChunk 288 0x80000005f85d6cdcfd6e595c800000066cd7d0d71a3d8c927ffffffffffffffe104c17ad <|
  consChunk 288 0x8000000133aefc0f8e3d83648000000236bf0194bfb942ce800000043b6b31a61d6cf9f7 <|
  consChunk 288 0x800000000c086612bd333d72800000006ab3eb29a3db482580000000b76ef541cd87d712 <|
  consChunk 288 0x8000000018c9df46e3cd2775800000003074d30264351bb3800000004dbdca817c2478d9 <|
  consChunk 288 0x800000000860a303be269cdd800000000c734f5ee59b085180000000071e42c118683419 <|
  consChunk 288 0x80000000090bc6ab073b0c738000000000ae084eef49dcf9800000000ac3f423e83b0871 <|
  consChunk 288 0x8000000003fe4bf29cd8add88000000002e0987ffd084986800000000187e21352037a87 <|
  consChunk 288 0x800000000011922ca364cff6800000000409f5d0e78d294a80000000001d5951c965f3f9 <|
  consChunk 288 0x800000000000000060336ecf800000000026b89ef0d2fbe68000000002a19c777458b2f6 <|
  0x80000000000a415d8233b4a280000000000a40b01fb08d1c8000000000000000036caebe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7613` pass. -/
theorem node7613_first : firstCheck 7613 node7613 = true := by
  cega

/-- The fields `13` to `24` of the node `7613` pass. -/
theorem node7613_second : fieldsCheck 13 12 7613 node7613 = true := by
  cega

/-- The stored value of the node `7614`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7614 : ℕ :=
  consChunk 288 0x8000000000000038cf6e4a0e80000000000000718586bb947fffffffffffff4dabe2a769 <|
  consChunk 288 0x8000000000000025aeb089437fffffffffffffe5bc4853917fffffffffffffe9f0432ea6 <|
  consChunk 288 0x7ffffffffffffff2a9e88cf580000000000000085f96efb07fffffffffffffe17ca1743c <|
  consChunk 288 0x800000000000000394a021bb7ffffffffffffffc2da6d31d8000000000000000775be35c <|
  consChunk 288 0x7ffffffffffffff3418963187ffffffffffffffc64a3bcf6800000000000000d3079ba16 <|
  consChunk 288 0x7ffffffffffffffd8dc095d4800000000000000664613d757ffffffffffffff92be43cff <|
  consChunk 288 0x7ffffffffffffff7d2d1f2917ffffffffffffffe81fbb2337ffffffffffffffe5623c535 <|
  consChunk 288 0x7ffffffffffffffc681e74617ffffffffffffffc17f331ec7fffffffffffffff8a925fe0 <|
  consChunk 288 0x80000005f9a177c461c7306e800000066cccabe48ce1422d7ffffffffffffffe6310d666 <|
  consChunk 288 0x800000013510a626a92c249d8000000238ba5fd1a7b83a39800000043d991770f8ace4f3 <|
  consChunk 288 0x800000000c0d3428dc86bd88800000006aecaff47c341c7980000000b82604beba7801d4 <|
  consChunk 288 0x8000000018e87afdea7221b6800000003093561900ce532a800000004dd063225a0ae592 <|
  consChunk 288 0x800000000863b7fdce46134d800000000c84223ab7518b4480000000072986ba917252ea <|
  consChunk 288 0x8000000009154c88c2292a3a8000000000b03241373b87b3800000000accad13d6641e36 <|
  consChunk 288 0x8000000003fda68c229626668000000002e6ab2b43963dcf800000000184c2d5167f3dc5 <|
  consChunk 288 0x80000000001124701505fc2180000000040ba3fa75bdc14480000000001d5d0a00bc1a90 <|
  consChunk 288 0x80000000000000005eb528348000000000254f208c639fba8000000002a359d83ca9247c <|
  0x80000000000a42d94004c3ac80000000000a422db8af3a91800000000000000003612101

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7614` pass. -/
theorem node7614_first : firstCheck 7614 node7614 = true := by
  cega

/-- The fields `13` to `24` of the node `7614` pass. -/
theorem node7614_second : fieldsCheck 13 12 7614 node7614 = true := by
  cega

/-- The stored value of the node `7615`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7615 : ℕ :=
  consChunk 288 0x800000000000003ff68b65378000000000000078d31448ad7fffffffffffff47ac174154 <|
  consChunk 288 0x8000000000000028654cca467fffffffffffffe1dadb93fb7fffffffffffffe4586df4d3 <|
  consChunk 288 0x7ffffffffffffff078e70ffc8000000000000009348e7b6f7fffffffffffffdf4b837e36 <|
  consChunk 288 0x8000000000000004021596377ffffffffffffffb29135bbb8000000000000002381c7380 <|
  consChunk 288 0x7ffffffffffffff2a2736f687ffffffffffffffbb54041e1800000000000000db5ffb4dd <|
  consChunk 288 0x7ffffffffffffffd09bad30180000000000000071f3653d27ffffffffffffff9503b9fec <|
  consChunk 288 0x7ffffffffffffff7e52ed8bf7fffffffffffffff2ec591807ffffffffffffffe0332a68f <|
  consChunk 288 0x7ffffffffffffffc36195d377ffffffffffffffbe57421607fffffffffffffff2044b11c <|
  consChunk 288 0x80000005fad7145fab778cf1800000066cb2a502f3725d1c7ffffffffffffffeb4284300 <|
  consChunk 288 0x800000013671104a177fe94b800000023ab1658bbe7c820a800000043fbd0fc3ec1d4cf3 <|
  consChunk 288 0x800000000c11fb813ffb90f8800000006b256e70816e5a1f80000000b8dd08a933fbcfba <|
  consChunk 288 0x800000001906b86dc177823e8000000030b0d9ae93b732e8800000004de23fe2967a10e4 <|
  consChunk 288 0x800000000866a93ae801b0e7800000000c950f396eec184c800000000734c376a4d629b5 <|
  consChunk 288 0x80000000091ee29f770def358000000000b255940804d7a9800000000ad58a38adbb2f49 <|
  consChunk 288 0x8000000003fcd83451fa53c38000000002ecd5f504eef5c6800000000181b1203726b5be <|
  consChunk 288 0x800000000010c6ffe3fe51eb80000000040d29ab3c124b0b80000000001d5f75df8993f1 <|
  consChunk 288 0x80000000000000005d3ee889800000000023e6b2631af8148000000002a51358cee51381 <|
  0x80000000000a443dc042a53780000000000a439409edb4e180000000000000000355a952

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7615` pass. -/
theorem node7615_first : firstCheck 7615 node7615 = true := by
  cega

/-- The fields `13` to `24` of the node `7615` pass. -/
theorem node7615_second : fieldsCheck 13 12 7615 node7615 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
