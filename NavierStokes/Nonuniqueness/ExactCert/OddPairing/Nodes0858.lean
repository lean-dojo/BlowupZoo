/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0846
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6864` to `6871` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6864` to `6871`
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

* `node6864` to `node6871`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6864_first`, `_second` to `node6871_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6864`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6864 : ℕ :=
  consChunk 288 0x7ffffffffffffe16e34784887ffffffffffffb948f7fdc5780000000000000d6690fec73 <|
  consChunk 288 0x7ffffffffffffeb2c2aebe38800000000000011577fcd6a980000000000002025c030eee <|
  consChunk 288 0x80000000000000bd7e2e5e497fffffffffffff6905135afb8000000000000092aa5b3ac4 <|
  consChunk 288 0x7fffffffffffffaf66c1ca968000000000000069f37a54907fffffffffffff9362baf82b <|
  consChunk 288 0x8000000000000056786105f5800000000000003860f1038f7fffffffffffffdacfcba4e6 <|
  consChunk 288 0x800000000000000087739f007fffffffffffffca6da9651980000000000000072b74cf7b <|
  consChunk 288 0x8000000000000008f9faa66e7fffffffffffffc898a4c0148000000000000023da58cfb9 <|
  consChunk 288 0x80000000000000253592f3ae800000000000000c671b5acf800000000000001efb1f0f2d <|
  consChunk 288 0x800000000779518d0f4bccce8000000000e8988bd98a25808000000000000007fe5da89a <|
  consChunk 288 0x8000000000b2e29c115b08d980000000015eb5b62d615aa98000000001f230e39b4b74da <|
  consChunk 288 0x80000000001209ac7f130dc980000000003fb9638d60e3d480000000008cd3c53b6413c8 <|
  consChunk 288 0x8000000000119256efd8f828800000000019996e221f15478000000000327a7e412b22be <|
  consChunk 288 0x8000000000046bdd740ed9078000000000095515298640ec800000000004abfd41642e19 <|
  consChunk 288 0x80000000000534a4d76b5bb68000000000007e8b05afe9b2800000000007bf8d452e5d6c <|
  consChunk 288 0x800000000002aeace7b667c280000000000257c0b226717d800000000001791b97191d47 <|
  consChunk 288 0x800000000000348ba7b7c4e1800000000002df0980c93b7b8000000000003fa633314a3d <|
  consChunk 288 0x800000000000002355c972f18000000000004ad9265669608000000000016f5820297c92 <|
  0x80000000000147645ee0e611800000000000c6108924cc5880000000000000004443aa71

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6864` pass. -/
theorem node6864_first : firstCheck 6864 node6864 = true := by
  cega

/-- The fields `13` to `24` of the node `6864` pass. -/
theorem node6864_second : fieldsCheck 13 12 6864 node6864 = true := by
  cega

/-- The stored value of the node `6865`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6865 : ℕ :=
  consChunk 288 0x7ffffffffffffe1230aaded27ffffffffffffb8765b11d6b80000000000000d86cec62c2 <|
  consChunk 288 0x7ffffffffffffeaed7bb5b03800000000000011817697f4380000000000002087d5e220e <|
  consChunk 288 0x80000000000000bf885fd5d47fffffffffffff66ddce47208000000000000093f7a7a81f <|
  consChunk 288 0x7fffffffffffffade3add709800000000000006ac555385e7fffffffffffff921deaa1d3 <|
  consChunk 288 0x80000000000000574ab765d480000000000000391e9b134d7fffffffffffffda9611bea2 <|
  consChunk 288 0x8000000000000000652dedd77fffffffffffffc9ac6414c980000000000000078f3d130d <|
  consChunk 288 0x8000000000000008dea67d557fffffffffffffc8121498b380000000000000244a89217c <|
  consChunk 288 0x80000000000000258be30ada800000000000000cb7daa9be800000000000001f655a0582 <|
  consChunk 288 0x80000000079290079da667938000000000ed20bc23d9e17380000000000000082c6f3611 <|
  consChunk 288 0x8000000000b599362cd283a3800000000163269bdfab63018000000001f99803d5f85f9b <|
  consChunk 288 0x800000000012404b1e0d46a8800000000040bd39bddfa8e480000000008e9376438a14df <|
  consChunk 288 0x800000000011c52b5545045280000000001a017fb9bc58dd8000000000331a6769a02f65 <|
  consChunk 288 0x8000000000047b8a374f473680000000000980fb79ce98b7800000000004c07249ce2f98 <|
  consChunk 288 0x8000000000054a79e4fd7e1f80000000000082166ab7efc1800000000007d129eaeab973 <|
  consChunk 288 0x800000000002b3a3300d9dcd8000000000025ffb2d34c7ee800000000001810e2125ce49 <|
  consChunk 288 0x8000000000003647fee9d191800000000002ebfd62a5c4dd800000000000410c9a360c01 <|
  consChunk 288 0x80000000000000241785d1ea8000000000004d230f177a6d800000000001724af691cb7a <|
  0x80000000000148b871fb0da4800000000000c7c6020cf9b58000000000000000447987fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6865` pass. -/
theorem node6865_first : firstCheck 6865 node6865 = true := by
  cega

/-- The fields `13` to `24` of the node `6865` pass. -/
theorem node6865_second : fieldsCheck 13 12 6865 node6865 = true := by
  cega

/-- The stored value of the node `6866`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6866 : ℕ :=
  consChunk 288 0x7ffffffffffffe0d7c961f337ffffffffffffb7a20dd5d3a80000000000000da6e04cb29 <|
  consChunk 288 0x7ffffffffffffeaae332aad8800000000000011ab78e4c2a800000000000020eadf07975 <|
  consChunk 288 0x80000000000000c1965d76697fffffffffffff64aeb452628000000000000095450dc233 <|
  consChunk 288 0x7fffffffffffffac584c07ff800000000000006b9616eae77fffffffffffff90d5a262f1 <|
  consChunk 288 0x80000000000000581d8cdc718000000000000039de67aa217fffffffffffffda5cdbcf10 <|
  consChunk 288 0x8000000000000000422ee8247fffffffffffffc8e842acab8000000000000007f6b13d9b <|
  consChunk 288 0x8000000000000008c0b363247fffffffffffffc78b6c60cb8000000000000024bbf55c4c <|
  consChunk 288 0x8000000000000025e1f60909800000000000000d0a93f675800000000000001fd13e968a <|
  consChunk 288 0x8000000007ac34b8562d08048000000000f1c63a64dfb83480000000000000085bea5a01 <|
  consChunk 288 0x8000000000b85ec2ea494d06800000000167a9b4b87b70c080000000020126064fc8c278 <|
  consChunk 288 0x80000000001277a91b9e1d88800000000041c717ec79e3138000000000905a8d3b32acd5 <|
  consChunk 288 0x800000000011f8ecfd378c9e80000000001a6c1026057695800000000033bd2dff96cac7 <|
  consChunk 288 0x8000000000048b75312ce8d3800000000009ae053cf4a1a4800000000004d55cd8e57996 <|
  consChunk 288 0x80000000000560cbde9c1df480000000000085bade249529800000000007e30863c87db0 <|
  consChunk 288 0x800000000002b8a8fd63e7a58000000000026853941197b18000000000018937650fbd4a <|
  consChunk 288 0x8000000000003812466c2e0d800000000002f93c0987c11880000000000042813c877d79 <|
  consChunk 288 0x8000000000000024ddfcb71b8000000000004f7e10fdddf280000000000175439a4574d8 <|
  0x8000000000014a0efeef0cdd800000000000c980aa4a0a76800000000000000044afc7b9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6866` pass. -/
theorem node6866_first : firstCheck 6866 node6866 = true := by
  cega

/-- The fields `13` to `24` of the node `6866` pass. -/
theorem node6866_second : fieldsCheck 13 12 6866 node6866 = true := by
  cega

/-- The stored value of the node `6867`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6867 : ℕ :=
  consChunk 288 0x7ffffffffffffe08c84407b27ffffffffffffb6cc20ca3a780000000000000dc6b246f0c <|
  consChunk 288 0x7ffffffffffffea6e59eacbb800000000000011d578ad1588000000000000214ed1b0ea9 <|
  consChunk 288 0x80000000000000c3a7aa6c8b7fffffffffffff6277d77056800000000000009691ea4386 <|
  consChunk 288 0x7fffffffffffffaac4a269c2800000000000006c6552aaf07fffffffffffff8f8a480f5a <|
  consChunk 288 0x8000000000000058f0983893800000000000003aa0592abd7fffffffffffffda247add7f <|
  consChunk 288 0x80000000000000001e48f2517fffffffffffffc8215e638a800000000000000861d49eb3 <|
  consChunk 288 0x8000000000000008a01a117b7fffffffffffffc704e2b12980000000000000252ea1b798 <|
  consChunk 288 0x800000000000002637b46246800000000000000d5f6c9a9880000000000000203ebd54b0 <|
  consChunk 288 0x8000000007c63f9c18ea6cbf8000000000f6891f8cf903b980000000000000088cc817e4 <|
  consChunk 288 0x8000000000bb330a70815cd180000000016c3e83a2940ef4800000000208daaf97d1c3a8 <|
  consChunk 288 0x800000000012afbd8e53e989800000000042d6d8185936aa80000000009228b7a50bfc6e <|
  consChunk 288 0x8000000000122d89c9d04d2280000000001ad9064932d8cf80000000003462a591bb4afa <|
  consChunk 288 0x8000000000049b9fe29011d3800000000009dc299694bdd1800000000004eab7c43c7c24 <|
  consChunk 288 0x80000000000577976b6878ee8000000000008979fe7d10c5800000000007f51ed5d10022 <|
  consChunk 288 0x800000000002bdba3b8686d480000000000270cab11f3438800000000001919532ce6f70 <|
  consChunk 288 0x80000000000039eb6c2b47ba80000000000306c415d6c29f800000000000440571fe5fa1 <|
  consChunk 288 0x8000000000000025a94fb86c80000000000051ead19eb5fc80000000000178415a02802f <|
  0x8000000000014b68a4746933800000000000cb415aab35a6800000000000000044e6284e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6867` pass. -/
theorem node6867_first : firstCheck 6867 node6867 = true := by
  cega

/-- The fields `13` to `24` of the node `6867` pass. -/
theorem node6867_second : fieldsCheck 13 12 6867 node6867 = true := by
  cega

/-- The stored value of the node `6868`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6868 : ℕ :=
  consChunk 288 0x7ffffffffffffe041544ce637ffffffffffffb5f4aa449ea80000000000000de62c7e11f <|
  consChunk 288 0x7ffffffffffffea2dfca9676800000000000011ff6382cb5800000000000021b39f39d59 <|
  consChunk 288 0x80000000000000c5bb935e487fffffffffffff60395e7a008000000000000097dd606706 <|
  consChunk 288 0x7fffffffffffffa928cc690c800000000000006d3272fe1c7fffffffffffff8e3c6f9a5c <|
  consChunk 288 0x8000000000000059c372b7a1800000000000003b647376eb7fffffffffffffd9ed5fd8b5 <|
  consChunk 288 0x7ffffffffffffffff93a38ea7fffffffffffffc757df29878000000000000008d09f4ebf <|
  consChunk 288 0x80000000000000087cdcbba47fffffffffffffc67ec24c5a8000000000000025a2942fa4 <|
  consChunk 288 0x80000000000000268d019a65800000000000000db695bfca8000000000000020adbcbad3 <|
  consChunk 288 0x8000000007e0afb6ad61583c8000000000fb6952ec1ca7fb8000000000000008bef81788 <|
  consChunk 288 0x8000000000be1594f5117c27800000000170e42959c8b7cc800000000210b546b62dd654 <|
  consChunk 288 0x800000000012e87a2bafdc7d800000000043ec3360fe0799800000000093fd6c95dcc636 <|
  consChunk 288 0x80000000001262e471382e5f80000000001b4837822952158000000000350a86713d8cd5 <|
  consChunk 288 0x800000000004ac0c0862ce8680000000000a0b58b2dc57f4800000000005007aa2511573 <|
  consChunk 288 0x8000000000058ed6a0f266b48000000000008d55bc8ff5c9800000000008075e0d9acb02 <|
  consChunk 288 0x800000000002c2d0c5b12e5b8000000000027961738e34218000000000019a23d2d6c0f0 <|
  consChunk 288 0x8000000000003bd49a1ec1d68000000000031492e3649da9800000000000459add15ff3c <|
  consChunk 288 0x800000000000002679a178f0800000000000546a1059b0bb8000000000017b4323dae055 <|
  0x8000000000014cc522d4f9a4800000000000cd07c45ea5c88000000000000000451ccda6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6868` pass. -/
theorem node6868_first : firstCheck 6868 node6868 = true := by
  cega

/-- The fields `13` to `24` of the node `6868` pass. -/
theorem node6868_second : fieldsCheck 13 12 6868 node6868 = true := by
  cega

/-- The stored value of the node `6869`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6869 : ℕ :=
  consChunk 288 0x7ffffffffffffdff654ff3f87ffffffffffffb51bc37d66b80000000000000e053495d59 <|
  consChunk 288 0x7ffffffffffffe9ed29e11768000000000000122924fb8038000000000000221936e9954 <|
  consChunk 288 0x80000000000000c7d14cff757fffffffffffff5df37a032b8000000000000099267aaab4 <|
  consChunk 288 0x7fffffffffffffa784ed2afa800000000000006dfccf5d767fffffffffffff8cecbff131 <|
  consChunk 288 0x800000000000005a95a7d81e800000000000003c2abb2dd07fffffffffffffd9b808c444 <|
  consChunk 288 0x7fffffffffffffffd2b8df9b7fffffffffffffc68bf2efd58000000000000009430566a8 <|
  consChunk 288 0x80000000000000085700abae7fffffffffffffc5f95f46e1800000000000002617d3eb3b <|
  consChunk 288 0x8000000000000026e1befdc3800000000000000e1045cf2c80000000000000211e1f2006 <|
  consChunk 288 0x8000000007fb83ba03b1944f80000000010066b794dca88e8000000000000008f26601f5 <|
  consChunk 288 0x8000000000c105d6292365a980000000017599a5863bcfe6800000000218b4ecd4700f79 <|
  consChunk 288 0x80000000001321ceb7b85f9380000000004506d7f36a4833800000000095d810d72b16e1 <|
  consChunk 288 0x80000000001298dc0251922980000000001bb97332aa4ce4800000000035b47fc64a3d55 <|
  consChunk 288 0x800000000004bcbb7ab698f180000000000a3b806289b7a0800000000005169bdd9b5015 <|
  consChunk 288 0x800000000005a682afdcb721800000000000915025b4c5ce80000000000819b50dd4ddc5 <|
  consChunk 288 0x800000000002c7e5c95f59398000000000028218da7914ad800000000001a2df066c64ca <|
  consChunk 288 0x8000000000003dcf1472554280000000000322a55d9b7d7e80000000000047433e8ba3bd <|
  consChunk 288 0x80000000000000274f15b24e80000000000056fc9a4d9f9b8000000000017e47cb3df561 <|
  0x8000000000014e24d88517bf800000000000ced482094e88800000000000000045538cd4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6869` pass. -/
theorem node6869_first : firstCheck 6869 node6869 = true := by
  cega

/-- The fields `13` to `24` of the node `6869` pass. -/
theorem node6869_second : fieldsCheck 13 12 6869 node6869 = true := by
  cega

/-- The stored value of the node `6870`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6870 : ℕ :=
  consChunk 288 0x7ffffffffffffdfaba0ef4677ffffffffffffb441851e03a80000000000000e23b137798 <|
  consChunk 288 0x7ffffffffffffe9abef2861d80000000000001252a97f2638000000000000227f88feca6 <|
  consChunk 288 0x80000000000000c9e817aff27fffffffffffff5ba65713de800000000000009a6c50bd0f <|
  consChunk 288 0x7fffffffffffffa5d91fd86f800000000000006ec3c5bbb07fffffffffffff8b9bd398ef <|
  consChunk 288 0x800000000000005b66c7f80c800000000000003cf334aea47fffffffffffffd984eafcc0 <|
  consChunk 288 0x7fffffffffffffffaa8111997fffffffffffffc5bdc38d5d8000000000000009b8ff6142 <|
  consChunk 288 0x80000000000000082e86e0157fffffffffffffc5750a51ed80000000000000268e685b44 <|
  consChunk 288 0x800000000000002735ceaf55800000000000000e6cb0c81b80000000000000218fc9a4e1 <|
  consChunk 288 0x800000000816bac49837f4f3800000000105815cae540f06800000000000000926ffda95 <|
  consChunk 288 0x8000000000c4035e5714f09e80000000017a5e204fb2d2ad800000000220d8fff62bc550 <|
  consChunk 288 0x8000000000135bace7b861778000000000462681ee64310b800000000097b81fa6a1493a <|
  consChunk 288 0x800000000012cf5454eba95e80000000001c2c8fd8f3b4ef800000000036604bf2d0de6c <|
  consChunk 288 0x800000000004cdb00729130680000000000a6c915c1dd8968000000000052d13136a79cd <|
  consChunk 288 0x800000000005be95ccc11d2c800000000000956b29c044e28000000000082c150cb2d9f7 <|
  consChunk 288 0x800000000002ccf3525fec088000000000028af1dd2e02bf800000000001abc32da3162c <|
  consChunk 288 0x8000000000003fdc12c8a3ea80000000000330f8f2142326800000000000490044c4f7cf <|
  consChunk 288 0x800000000000002829d13e7c80000000000059a33bb4a142800000000001814e55be813f <|
  0x8000000000014f8764c0ff81800000000000d0a71b301d728000000000000000458a97c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6870` pass. -/
theorem node6870_first : firstCheck 6870 node6870 = true := by
  cega

/-- The fields `13` to `24` of the node `6870` pass. -/
theorem node6870_second : fieldsCheck 13 12 6870 node6870 = true := by
  cega

/-- The stored value of the node `6871`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6871 : ℕ :=
  consChunk 288 0x7ffffffffffffdf614ec62937ffffffffffffb366040f8ca80000000000000e418cf19f6 <|
  consChunk 288 0x7ffffffffffffe96a56bb0478000000000000127be0de978800000000000022e6897f1e9 <|
  consChunk 288 0x80000000000000cbff6072df7fffffffffffff595212a0a6800000000000009bae2a62e3 <|
  consChunk 288 0x7fffffffffffffa425693e79800000000000006f86d262a37fffffffffffff8a4a1bd5cf <|
  consChunk 288 0x800000000000005c3679b9ba800000000000003dbde314a87fffffffffffffd9545f4345 <|
  consChunk 288 0x7fffffffffffffff8061eca27fffffffffffffc4ed6d6dc2800000000000000a3291d9b0 <|
  consChunk 288 0x80000000000000080365401a7fffffffffffffc4f204e85f8000000000000027065842e6 <|
  consChunk 288 0x80000000000000278916609d800000000000000ecc0123b6800000000000002202aa9d3a <|
  consChunk 288 0x800000000832550df0444a1a80000000010ab9a652fb978f80000000000000095cbbf65c <|
  consChunk 288 0x8000000000c70e06996c296a80000000017f312c8425af7e8000000002292173791b1b10 <|
  consChunk 288 0x800000000013960be136e0b68000000000474b11defadfc78000000000999d4f4316c7d5 <|
  consChunk 288 0x800000000013063d919d6abf80000000001ca176e8afcffa8000000000370dc2dab7f74d <|
  consChunk 288 0x800000000004deeb4ec6e48e80000000000a9e83ffa5caa380000000000543db3b92205a <|
  consChunk 288 0x800000000005d70cebf8d67f80000000000099a8694261bc8000000000083e7501fb32d2 <|
  consChunk 288 0x800000000002d1f5aa645fb980000000000293ed55dc6f01800000000001b4ce535cb07f <|
  consChunk 288 0x80000000000041fc9ce2ae3b8000000000033f8c6d612d3e8000000000004ad3618718f7 <|
  consChunk 288 0x800000000000002909fa21db8000000000005c5eb1b7b6a280000000000184563e0f9a8c <|
  0x80000000000150ed190d80a1800000000000d2800a26adf9800000000000000045c1cefd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6871` pass. -/
theorem node6871_first : firstCheck 6871 node6871 = true := by
  cega

/-- The fields `13` to `24` of the node `6871` pass. -/
theorem node6871_second : fieldsCheck 13 12 6871 node6871 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
