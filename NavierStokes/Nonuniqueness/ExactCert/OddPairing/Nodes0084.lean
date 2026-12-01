/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0072
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `672` to `679` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `672` to `679`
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

* `node0672` to `node0679`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0672_first`, `_second` to `node0679_first`, `_second`: the two tests of a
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

/-- The stored value of the node `672`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0672 : ℕ :=
  consChunk 288 0x800000000000020556b48e3580000000000003450eced53f800000000000030aaabc610e <|
  consChunk 288 0x80000000000001af0a26cb1b7fffffffffffff8a9e8623bb80000000000001b8097504a2 <|
  consChunk 288 0x800000000000007f8b852d987fffffffffffff9b7c81f783800000000000008133909a86 <|
  consChunk 288 0x7fffffffffffffd9c85034257ffffffffffffff7bc9f019f800000000000013b86475130 <|
  consChunk 288 0x7fffffffffffff7d7fde8be27fffffffffffffe9f6bcc92e7fffffffffffff379ba239dc <|
  consChunk 288 0x7fffffffffffff8b7ddf2b0180000000000000432cc20ed27fffffffffffffc2e545cc6f <|
  consChunk 288 0x7fffffffffffff8fb83c89177fffffffffffff762d9d5d087ffffffffffffff228c8bce0 <|
  consChunk 288 0x7fffffffffffffb4f142fa0c800000000000004b9a28d8d17ffffffffffffffa5d25d51b <|
  consChunk 288 0x80000000007c7cb8f11e151c8000000003acd4a11cd662e47fffffffffffff9671c055bc <|
  consChunk 288 0x800000000006cf079c4d546f8000000000e7c653bcd5bb0d800000000091620a3381c28f <|
  consChunk 288 0x800000000010e406e7da1f2680000000001b7d8c5e82a70080000000006700ed165ae210 <|
  consChunk 288 0x800000000006b21c18af718780000000003e729943caf7ad80000000001847a0b012d3c1 <|
  consChunk 288 0x800000000001464685af4e8c80000000002766f5599187a68000000000033f7c5531dc03 <|
  consChunk 288 0x80000000000d8f15c3c0c970800000000004f724be146a0f800000000017393b990989a5 <|
  consChunk 288 0x800000000015c0476fc9b87f800000000006653e22d445d580000000000acc453f28dbe6 <|
  consChunk 288 0x80000000000632ada4c3f6938000000000073d80bc57193780000000000a2870f8fe4bcf <|
  consChunk 288 0x800000000000002c0939dd3b80000000000a223f5eee8c3f8000000000067ba997a3eb6c <|
  0x800000000000a29d216a58278000000000008f183eb98dc080000000000000003686ba5d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `672` pass. -/
theorem node0672_first : firstCheck 672 node0672 = true := by
  cega

/-- The fields `13` to `24` of the node `672` pass. -/
theorem node0672_second : fieldsCheck 13 12 672 node0672 = true := by
  cega

/-- The stored value of the node `673`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0673 : ℕ :=
  consChunk 288 0x8000000000000207a16ce3b68000000000000355da6df769800000000000030d00d88393 <|
  consChunk 288 0x80000000000001b1ddd599d57fffffffffffff82373e229080000000000001bc64b38e77 <|
  consChunk 288 0x800000000000007a405323157fffffffffffff9a1637cdf080000000000000870a581eaf <|
  consChunk 288 0x7fffffffffffffd6de8533777ffffffffffffffdea3923ea80000000000001409214c228 <|
  consChunk 288 0x7fffffffffffff766cdd57c87fffffffffffffea0e33122a7fffffffffffff3905c91ba9 <|
  consChunk 288 0x7fffffffffffff8fceffa01d80000000000000421f0c9c057fffffffffffffc0bc5786eb <|
  consChunk 288 0x7fffffffffffff911732f83b7fffffffffffff72074da5be7ffffffffffffff10edfee69 <|
  consChunk 288 0x7fffffffffffffb575e57da28000000000000050d72091ef7ffffffffffffff54cba432e <|
  consChunk 288 0x80000000007e66dd926fec7f8000000003ac5c24984eebae7fffffffffffff985f1d4dd4 <|
  consChunk 288 0x8000000000072613d37631d48000000000e930c923d220d280000000008f1d013f813dcd <|
  consChunk 288 0x8000000000110ff44624b90b80000000001ce53cbdeef3be800000000065ee0a52dd29f8 <|
  consChunk 288 0x800000000006f92a42cde73d80000000003f0f039e004654800000000016f415fa6a6953 <|
  consChunk 288 0x8000000000014536577080fd8000000000264d3c0ea97b8f80000000000381f787889e92 <|
  consChunk 288 0x80000000000da562f62706828000000000050dc03fd812d980000000001849ebfa357966 <|
  consChunk 288 0x8000000000164ae6f58475918000000000066d0a1f8851c1800000000009d45f1be65b02 <|
  consChunk 288 0x800000000006aac19b027bd580000000000769df58798300800000000009c08aa631be15 <|
  consChunk 288 0x800000000000002d07709918800000000009a5b95bd3378a8000000000067c4a6ae45561 <|
  0x800000000000a3004b7272498000000000008f1a985d0b81800000000000000037137984

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `673` pass. -/
theorem node0673_first : firstCheck 673 node0673 = true := by
  cega

/-- The fields `13` to `24` of the node `673` pass. -/
theorem node0673_second : fieldsCheck 13 12 673 node0673 = true := by
  cega

/-- The stored value of the node `674`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0674 : ℕ :=
  consChunk 288 0x8000000000000209e86a66a98000000000000366f9c0ba29800000000000030f3e80a510 <|
  consChunk 288 0x80000000000001b49c9791247fffffffffffff79a6d0bdcb80000000000001c0b98a2d7d <|
  consChunk 288 0x8000000000000074c396cebd7fffffffffffff98b9b97b52800000000000008ce72b262f <|
  consChunk 288 0x7fffffffffffffd4016787a8800000000000000438bf86278000000000000145811c3f44 <|
  consChunk 288 0x7fffffffffffff6f56202a437fffffffffffffea26c1e19b7fffffffffffff3aacad8b96 <|
  consChunk 288 0x7fffffffffffff9454988a328000000000000040e8f227a57fffffffffffffbea832778d <|
  consChunk 288 0x7fffffffffffff92a2dcd9fe7fffffffffffff6e0fc4dd517fffffffffffffefef9a521a <|
  consChunk 288 0x7fffffffffffffb6367323ce800000000000005608c242dc7ffffffffffffff01d0a6244 <|
  consChunk 288 0x800000000080533da87c08068000000003abed968712bf0c7fffffffffffff9a893bbad3 <|
  consChunk 288 0x8000000000078b1c150613ad8000000000ea9559d967a32180000000008cd837f0eed884 <|
  consChunk 288 0x80000000001139d821bb0bb880000000001e53011c0b40a5800000000064ce8d682ef4bc <|
  consChunk 288 0x8000000000074f6938ca66e680000000003f9970485a205d800000000015aa08d038dbc8 <|
  consChunk 288 0x800000000001444c2e1f6cd2800000000025292b19df125e800000000003c5f6651bbc94 <|
  consChunk 288 0x80000000000dbb0be6bf92ee80000000000523711f1ad3db8000000000195ed9d72aa108 <|
  consChunk 288 0x800000000016c9c80fdc3ae0800000000006751affce210c800000000008e4d590135d5f <|
  consChunk 288 0x80000000000725cb4217506e8000000000079e187e61702980000000000955cd334ce783 <|
  consChunk 288 0x800000000000002e0c1bf0c580000000000925fc2eae2afc8000000000067a47371c2e52 <|
  0x800000000000a363c4c1139a8000000000008f1dd7e6ab3e800000000000000037a0c0c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `674` pass. -/
theorem node0674_first : firstCheck 674 node0674 = true := by
  cega

/-- The fields `13` to `24` of the node `674` pass. -/
theorem node0674_second : fieldsCheck 13 12 674 node0674 = true := by
  cega

/-- The stored value of the node `675`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0675 : ℕ :=
  consChunk 288 0x800000000000020c2c73058780000000000003786f96382b800000000000031161b39fe4 <|
  consChunk 288 0x80000000000001b7468c58f57fffffffffffff70ec1daaf380000000000001c5069c7692 <|
  consChunk 288 0x800000000000006f1487bf917fffffffffffff9767c141b78000000000000092c8a964d9 <|
  consChunk 288 0x7fffffffffffffd1326efc3b800000000000000aa6e6aa62800000000000014a527599c0 <|
  consChunk 288 0x7fffffffffffff683d87d7047fffffffffffffea4038d87d7fffffffffffff3c9169c921 <|
  consChunk 288 0x7fffffffffffff990d90cfa0800000000000003f8a34c3fb7fffffffffffffbca9cb0888 <|
  consChunk 288 0x7fffffffffffff945b5e4d347fffffffffffff6a4a0f1e2e7fffffffffffffeecaf645f9 <|
  consChunk 288 0x7fffffffffffffb7339c193f800000000000005b2c6dd1f07fffffffffffffead0199ad3 <|
  consChunk 288 0x8000000000824227dcd86cc78000000003ab88297c7d1cca7fffffffffffff9cf013f8dd <|
  consChunk 288 0x800000000007fe1edfdbd30f8000000000ebf38ff643cb2980000000008a9428965ec55b <|
  consChunk 288 0x800000000011619eb99bd88e80000000001fc6460ad1dc71800000000063a2f93427d9c2 <|
  consChunk 288 0x800000000007b4da8880fb0980000000004011a16fe42fbc8000000000146a06603d2ca7 <|
  consChunk 288 0x80000000000143892423eb6b800000000023fb9fff7985a28000000000040b230e943f8a <|
  consChunk 288 0x80000000000dd05aa25796888000000000053805f8b1746580000000001a771128b616b8 <|
  consChunk 288 0x8000000000173c064e8a8acc8000000000067d721be46fa7800000000007fe9cb4ed1aa8 <|
  consChunk 288 0x800000000007a2ddff223dff800000000007da288c738bf9800000000008e8c26293aa1f <|
  consChunk 288 0x800000000000002f176b33dd800000000008a3e9837c05a9800000000006760fcb9f4338 <|
  0x800000000000a3c78db264b98000000000008f21d3d166bd8000000000000000382e887d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `675` pass. -/
theorem node0675_first : firstCheck 675 node0675 = true := by
  cega

/-- The fields `13` to `24` of the node `675` pass. -/
theorem node0675_second : fieldsCheck 13 12 675 node0675 = true := by
  cega

/-- The stored value of the node `676`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0676 : ℕ :=
  consChunk 288 0x800000000000020e6ed363d2800000000000038a3f4d13e0800000000000031367ddf418 <|
  consChunk 288 0x80000000000001b9dc3bf3e07fffffffffffff6805957ae580000000000001c94a139b8d <|
  consChunk 288 0x8000000000000069320d09ae7fffffffffffff96212d54198000000000000098ad1018b9 <|
  consChunk 288 0x7fffffffffffffce733ecf2980000000000000113317adbc800000000000014f05844358 <|
  consChunk 288 0x7fffffffffffff6124d48a0f7fffffffffffffea5a66d72a7fffffffffffff3eb53e42b2 <|
  consChunk 288 0x7fffffffffffff9df8940322800000000000003e02be59b77fffffffffffffbac1fd52fa <|
  consChunk 288 0x7fffffffffffff9640d8d24b7fffffffffffff66b95021937fffffffffffffeda0f3d98a <|
  consChunk 288 0x7fffffffffffffb86de573dd80000000000000603f8ea42f7fffffffffffffe567f677a7 <|
  consChunk 288 0x800000000084343e833f53048000000003ab2a3a783b566a7fffffffffffff9f936d9d4e <|
  consChunk 288 0x8000000000087f24c4202b978000000000ed4a919046f468800000000088519e36967d16 <|
  consChunk 288 0x800000000011873032c452758000000000213e57ed17bf5d8000000000626c0b2f6ed38d <|
  consChunk 288 0x8000000000082970c58842b28000000000407783e27eba2c80000000001334868a2a54c2 <|
  consChunk 288 0x80000000000142ee0ec59670800000000022c57330b0988b8000000000045122aa43c14a <|
  consChunk 288 0x80000000000de59ec35f78a98000000000054b53beddd14480000000001b919f3a4d40ca <|
  consChunk 288 0x800000000017a0c9a2d5cc06800000000006861054827e03800000000007229e7c65f53e <|
  consChunk 288 0x800000000008210d454959e38000000000081dfadfd74a4c80000000000879f441a5c3c4 <|
  consChunk 288 0x8000000000000030298f30bf80000000000820686ef63afc800000000006701f6bac66f0 <|
  0x800000000000a42ba76cbeec8000000000008f2650862a7d800000000000000038bcc8b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `676` pass. -/
theorem node0676_first : firstCheck 676 node0676 = true := by
  cega

/-- The fields `13` to `24` of the node `676` pass. -/
theorem node0676_second : fieldsCheck 13 12 676 node0676 = true := by
  cega

/-- The stored value of the node `677`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0677 : ℕ :=
  consChunk 288 0x8000000000000210b11f87b2800000000000039c6c926ded80000000000003154e15b4e4 <|
  consChunk 288 0x80000000000001bc5e64afbb7fffffffffffff5ef16e3a3280000000000001cd81d80c03 <|
  consChunk 288 0x80000000000000631ae6a7d67fffffffffffff94e6f0531a800000000000009e92666166 <|
  consChunk 288 0x7fffffffffffffcbc592a53e8000000000000017db8ce1e2800000000000015399d2a5aa <|
  consChunk 288 0x7fffffffffffff5a0dba799c7fffffffffffffea75196ade7fffffffffffff41197791a7 <|
  consChunk 288 0x7fffffffffffffa314226f4c800000000000003c52956cb37fffffffffffffb8f1963df4 <|
  consChunk 288 0x7fffffffffffff98536273a57fffffffffffff6360b2f30b7fffffffffffffec719475a6 <|
  consChunk 288 0x7fffffffffffffb9e5ac49a680000000000000653f9467c77fffffffffffffdfe6c1e0ff <|
  consChunk 288 0x8000000000862a5693da63b58000000003aad1b5f008e9a77fffffffffffffa272e59e84 <|
  consChunk 288 0x8000000000090e4134afe9b88000000000ee994c33955774800000000086118b540604f8 <|
  consChunk 288 0x800000000011aa72e1ae2560800000000022ba6cc6ff26448000000000612aa12033074a <|
  consChunk 288 0x800000000008ad0e1ce50294800000000040cb2166ac9e8680000000001209f7352c0cdf <|
  consChunk 288 0x800000000001427b67b9bdbd800000000021877f4a5d95f280000000000497973ed5dfec <|
  consChunk 288 0x80000000000dfb2c5468d03f8000000000055d352c0822cc80000000001cad9123632f92 <|
  consChunk 288 0x800000000017f74ac86e5fb08000000000068ef5c0971ece80000000000651b63c4242f8 <|
  consChunk 288 0x8000000000089f6d7f28b700800000000008696a3ce255a880000000000809edcea5e9fe <|
  consChunk 288 0x800000000000003142ba41608000000000079c627d947f9080000000000668fb2cd3c43a <|
  0x800000000000a49013f0fc978000000000008f2b0bbeaa868000000000000000394b7916

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `677` pass. -/
theorem node0677_first : firstCheck 677 node0677 = true := by
  cega

/-- The fields `13` to `24` of the node `677` pass. -/
theorem node0677_second : fieldsCheck 13 12 677 node0677 = true := by
  cega

/-- The stored value of the node `678`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0678 : ℕ :=
  consChunk 288 0x8000000000000212f4e2f0b180000000000003aefb11a6ee800000000000031711679b2f <|
  consChunk 288 0x80000000000001becdbc5d6a7fffffffffffff55ade5b9ce80000000000001d1abd9199d <|
  consChunk 288 0x800000000000005ccde1b0677fffffffffffff93b9fd9f1b80000000000000a476b4cfc6 <|
  consChunk 288 0x7fffffffffffffc92b266ead800000000000001e9e76204080000000000001580ee436de <|
  consChunk 288 0x7fffffffffffff52f9fc1aea7fffffffffffffea901bf92a7fffffffffffff43bf4e1c4f <|
  consChunk 288 0x7fffffffffffffa85ea56b94800000000000003a79cebbe47fffffffffffffb7395f5efc <|
  consChunk 288 0x7fffffffffffff9a92fa91c27fffffffffffff604355f1bb7fffffffffffffeb3cda44b4 <|
  consChunk 288 0x7fffffffffffffbb9b29b385800000000000006a29e98e7c7fffffffffffffda4eb865ea <|
  consChunk 288 0x800000000088254b286055228000000003aa7c94e95f1cd37fffffffffffffa58df659da <|
  consChunk 288 0x800000000009ab8f80c9cbe58000000000efdeace0f7a43c800000000083d4d8dd38c286 <|
  consChunk 288 0x800000000011cb4e25950a0980000000002439b33ee9d4d980000000005fdf98b9fb5f2f <|
  consChunk 288 0x8000000000093f8475046c908000000000410c8eee1e97fd800000000010eac7fc657132 <|
  consChunk 288 0x8000000000014231434eb33180000000002042a92688fff6800000000004de22b6da6b3a <|
  consChunk 288 0x80000000000e115a4deadf458000000000056d89c4f769e080000000001dc9f09994276b <|
  consChunk 288 0x8000000000183ed89b82d5e2800000000006982182cf6ac38000000000058cacaac12d55 <|
  consChunk 288 0x8000000000091d145cc8b0f3800000000008bc41184e4b67800000000007993b96743f3d <|
  consChunk 288 0x80000000000000326320588880000000000718c0b715ef43800000000006613027bcc74e <|
  0x800000000000a4f4d5fff1e58000000000008f2fcc656154800000000000000039da90d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `678` pass. -/
theorem node0678_first : firstCheck 678 node0678 = true := by
  cega

/-- The fields `13` to `24` of the node `678` pass. -/
theorem node0678_second : fieldsCheck 13 12 678 node0678 = true := by
  cega

/-- The stored value of the node `679`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0679 : ℕ :=
  consChunk 288 0x80000000000002153b509c1a80000000000003c1ee259e3c8000000000000318af254248 <|
  consChunk 288 0x80000000000001c12ab1d63a7fffffffffffff4c3983cb1880000000000001d5c653c313 <|
  consChunk 288 0x80000000000000564a0c99ad7fffffffffffff929b35935a80000000000000aa583ca6ab <|
  consChunk 288 0x7fffffffffffffc6a59e2b5980000000000000257a1d4d34800000000000015c6407e609 <|
  consChunk 288 0x7fffffffffffff4beb8450367fffffffffffffeaab36d79d7fffffffffffff46a7c5fad4 <|
  consChunk 288 0x7fffffffffffffadd683bc478000000000000038787ecf847fffffffffffffb59a2b0b7d <|
  consChunk 288 0x7fffffffffffff9cff7e91267fffffffffffff5d6436f9707fffffffffffffea02c77cb7 <|
  consChunk 288 0x7fffffffffffffbd8e76a3fd800000000000006efbe9bb0e7fffffffffffffd4a23b8df2 <|
  consChunk 288 0x80000000008a25cf2cb2ba8d8000000003aa29567732352b7fffffffffffffa8e3ffa740 <|
  consChunk 288 0x80000000000a572c7ee611728000000000f119d82293fb0a8000000000819c38217e4ebc <|
  consChunk 288 0x800000000011e9ad32dfc594800000000025bb638d96d73580000000005e8bb066a33f51 <|
  consChunk 288 0x800000000009e0972495d2e98000000000413bdab3c9407680000000000fd7736dc89aa5 <|
  consChunk 288 0x800000000001420f54cb4e3e80000000001ef7e6aef84e8e800000000005246a72130fad <|
  consChunk 288 0x80000000000e2880f1d08d8e8000000000057c34b1884e3080000000001ee5c00cdd5682 <|
  consChunk 288 0x80000000001876dd660751bb800000000006a191d08a1abd800000000004d4350612082a <|
  consChunk 288 0x8000000000099918d3878f1d8000000000091639b10adfed800000000007286bf30a52fb <|
  consChunk 288 0x80000000000000338af70f7b8000000000069668e77b4eeb80000000000659519f277db3 <|
  0x800000000000a559f0d6f2828000000000008f346f5c64d580000000000000003a6a06c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `679` pass. -/
theorem node0679_first : firstCheck 679 node0679 = true := by
  cega

/-- The fields `13` to `24` of the node `679` pass. -/
theorem node0679_second : fieldsCheck 13 12 679 node0679 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
