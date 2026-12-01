/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0562
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4592` to `4599` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4592` to `4599`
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

* `node4592` to `node4599`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4592_first`, `_second` to `node4599_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4592`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4592 : ℕ :=
  consChunk 288 0x7ffffffffffffa8c4f6bb03d7ffffffffffff7ec2133800d80000000000008157120e096 <|
  consChunk 288 0x7ffffffffffffdb40e593ead80000000000001d8ee48fb8c800000000000028e5b76d006 <|
  consChunk 288 0x80000000000000f61b58cb0b7fffffffffffff72b83132ff80000000000001e4fe15137a <|
  consChunk 288 0x7fffffffffffff85687e156080000000000000d954e018ea7fffffffffffff50b768738d <|
  consChunk 288 0x800000000000004b1fc3d0578000000000000072bc7ad8717fffffffffffff4e21a7ed53 <|
  consChunk 288 0x8000000000000012e78481b57fffffffffffffc6a52ad15380000000000000015cdecd92 <|
  consChunk 288 0x800000000000000e71a4b5837fffffffffffff925b492391800000000000006a63de129b <|
  consChunk 288 0x7ffffffffffffffd60432b0f7ffffffffffffff38b386766800000000000005cea9f7539 <|
  consChunk 288 0x80000002db28aad22586fa2780000002f1d3630efa53502b7ffffffffffffffd14e0ae42 <|
  consChunk 288 0x800000007eb6707bb4308a8f80000000fad13046a41f8f1e8000000209dd7e47fc350914 <|
  consChunk 288 0x80000000064d017afad87895800000003e5e7397c3b2959b800000005b49782fca6f9034 <|
  consChunk 288 0x800000000ac81fae9a6a74a2800000001282b2aa8d56a73380000000239b19d878c4a106 <|
  consChunk 288 0x8000000003b0a84bc507dbdf800000000763b9e3fb3909fe8000000003fdf6e683598db4 <|
  consChunk 288 0x80000000036187ecba282719800000000032558010511faf8000000005325151b233322a <|
  consChunk 288 0x8000000001f17099086d2dad8000000001ede72a52a11e7e800000000095cd02af0c3ece <|
  consChunk 288 0x800000000014fb9ca60761bb800000000294246147160edc80000000002b0bae2514bda5 <|
  consChunk 288 0x80000000000000065d8a5db580000000000b87a828350de58000000000edf29d98e5bc53 <|
  0x80000000000907d1502a05498000000000090f20717821538000000000000000137c0b96

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4592` pass. -/
theorem node4592_first : firstCheck 4592 node4592 = true := by
  cega

/-- The fields `13` to `24` of the node `4592` pass. -/
theorem node4592_second : fieldsCheck 13 12 4592 node4592 = true := by
  cega

/-- The stored value of the node `4593`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4593 : ℕ :=
  consChunk 288 0x7ffffffffffffa7df9e11e6f7ffffffffffff7ccaaf23a68800000000000083c39661d8f <|
  consChunk 288 0x7ffffffffffffdab11ead4b780000000000001dffc4893eb8000000000000293a2b802a4 <|
  consChunk 288 0x80000000000000f762d89f267fffffffffffff71b4723b2280000000000001e946ee8bea <|
  consChunk 288 0x7fffffffffffff843c6fb2c980000000000000dd6f9b82de7fffffffffffff4d2bababaa <|
  consChunk 288 0x800000000000004a8b15e2e7800000000000007421467b4e7fffffffffffff4d4e95c232 <|
  consChunk 288 0x8000000000000014378549137fffffffffffffc53126ad0880000000000000015d8976e7 <|
  consChunk 288 0x800000000000000e5d7fb1517fffffffffffff8feace4ebc800000000000006c0ecf02e9 <|
  consChunk 288 0x7ffffffffffffffd0936522e7ffffffffffffff4178bf400800000000000005c477f77b8 <|
  consChunk 288 0x80000002db38880229155ca180000002ef0cef3b2db2e5ed7ffffffffffffffc911ef78a <|
  consChunk 288 0x800000007eca6aa7b268a24f80000000fb0e9789ba411451800000020ae4d2160509636e <|
  consChunk 288 0x80000000064db131e2730143800000003e7f85d0d5771e07800000005b842f10b3f6d880 <|
  consChunk 288 0x800000000ad45c58b2b463a88000000012880a71ddcd9d8d8000000023950eee932f8747 <|
  consChunk 288 0x8000000003b262dc8ae7b33a8000000007640d9ffedf8488800000000403a5dc73c359f1 <|
  consChunk 288 0x800000000361650858c1ad96800000000032a32f29c427f280000000052f0a33bd250100 <|
  consChunk 288 0x8000000001f673e81b3fc8fd8000000001eebab093ac3cb38000000000960d63cebabb3c <|
  consChunk 288 0x8000000000152403e4e62171800000000293cd71d3867ab880000000002a9463e549965b <|
  consChunk 288 0x80000000000000067c6c2e7080000000000b83dcc4a522738000000000ecb3b4dac37e7b <|
  0x80000000000911146d3028d98000000000091879382153d7800000000000000013b0ebaf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4593` pass. -/
theorem node4593_first : firstCheck 4593 node4593 = true := by
  cega

/-- The fields `13` to `24` of the node `4593` pass. -/
theorem node4593_second : fieldsCheck 13 12 4593 node4593 = true := by
  cega

/-- The stored value of the node `4594`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4594 : ℕ :=
  consChunk 288 0x7ffffffffffffa6fe691de2f7ffffffffffff7ad460f98618000000000000863138efc5a <|
  consChunk 288 0x7ffffffffffffda226613d0480000000000001e6f5e828698000000000000298b585afc6 <|
  consChunk 288 0x80000000000000f897d77ff67fffffffffffff70bb6b1eff80000000000001ed6f68cba4 <|
  consChunk 288 0x7fffffffffffff831e8abeba80000000000000e1834fb9617fffffffffffff499cb3fcaf <|
  consChunk 288 0x8000000000000049f02fd407800000000000007581b2955e7fffffffffffff4c8f6bf3c2 <|
  consChunk 288 0x8000000000000015911973737fffffffffffffc3b6508264800000000000000165540e35 <|
  consChunk 288 0x800000000000000e4ea16a5a7fffffffffffff8d838e1978800000000000006db7ed5df2 <|
  consChunk 288 0x7ffffffffffffffcbcb58f5d7ffffffffffffff4a78918d5800000000000005b8fbd5b97 <|
  consChunk 288 0x80000002db57ff529d93b70780000002ec52c71714a2a0737ffffffffffffffc13ca2fcc <|
  consChunk 288 0x800000007ee02bdfb2a293a980000000fb4dd28ede31cdab800000020bf341425c4538bf <|
  consChunk 288 0x80000000064e65b4edb6e86f800000003ea0f405512c5602800000005bc09b7793832dc4 <|
  consChunk 288 0x800000000ae0db1753b6064680000000128debe59d6341bd80000000238f46628525a182 <|
  consChunk 288 0x8000000003b42e12fb4f48828000000007643dda857c3ece8000000004094b69932f2c69 <|
  consChunk 288 0x8000000003615d7fe808b215800000000032eca02ccaea3f80000000052bce9795e9d600 <|
  consChunk 288 0x8000000001fb89f37643884b8000000001ef94791b6843c680000000009661edf1f033f9 <|
  consChunk 288 0x80000000001551ae41cf6893800000000293598489b0dbf780000000002a20d6d2468af2 <|
  consChunk 288 0x80000000000000069bea507c80000000000b7ec3a2d4b99c8000000000eb79c0273d805d <|
  0x8000000000091a62be66d34180000000000921dd743e33fc800000000000000013e64301

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4594` pass. -/
theorem node4594_first : firstCheck 4594 node4594 = true := by
  cega

/-- The fields `13` to `24` of the node `4594` pass. -/
theorem node4594_second : fieldsCheck 13 12 4594 node4594 = true := by
  cega

/-- The stored value of the node `4595`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4595 : ℕ :=
  consChunk 288 0x7ffffffffffffa6216c3ee517ffffffffffff78df35ec6bc8000000000000889fef80763 <|
  consChunk 288 0x7ffffffffffffd994c3df70080000000000001eddace7c57800000000000029d93217afc <|
  consChunk 288 0x80000000000000f9ba568b437fffffffffffff6fcd38b6c780000000000001f176fb30ab <|
  consChunk 288 0x7fffffffffffff820f23fb1480000000000000e58f861d297fffffffffffff460a868490 <|
  consChunk 288 0x80000000000000494f72247c8000000000000076dd98b4df7fffffffffffff4be4427f25 <|
  consChunk 288 0x8000000000000016f419e5df7fffffffffffffc23493219580000000000000017481c2c7 <|
  consChunk 288 0x800000000000000e451b7b817fffffffffffff8b26436d26800000000000006f5f20c966 <|
  consChunk 288 0x7ffffffffffffffc7b5969587ffffffffffffff53ac2a3f0800000000000005ac370ea25 <|
  consChunk 288 0x80000002db87496a69b8682a80000002e9a5358d515383527ffffffffffffffb9d338c48 <|
  consChunk 288 0x800000007ef7bcfda40810e880000000fb8ee500978743c9800000020d08d439c93f6771 <|
  consChunk 288 0x80000000064f1f6999ec56a4800000003ec2c11edeb8c909800000005bfec4e0d2b9bd7e <|
  consChunk 288 0x800000000aed9bcc163dde938000000012945adb74400c17800000002389c3e40419020f <|
  consChunk 288 0x8000000003b609c2a8f837018000000007644c36636ef48480000000040ee70f482529e0 <|
  consChunk 288 0x800000000361725cf960a94e800000000033318edc71af778000000005289fc645f168a3 <|
  consChunk 288 0x800000000200b0b588a0ff8b8000000001f07492f5e1ce4c800000000096cb8e7309b0c0 <|
  consChunk 288 0x80000000001584cc7f02c0e9800000000292c96c5b63bb97800000000029b127e5292b6d <|
  consChunk 288 0x8000000000000006bc0825b080000000000b77fef1f2a5e38000000000ea44cc72b43bcd <|
  0x80000000000923bc4b947c298000000000092b4d2e1807b68000000000000000141c125b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4595` pass. -/
theorem node4595_first : firstCheck 4595 node4595 = true := by
  cega

/-- The fields `13` to `24` of the node `4595` pass. -/
theorem node4595_second : fieldsCheck 13 12 4595 node4595 = true := by
  cega

/-- The stored value of the node `4596`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4596 : ℕ :=
  consChunk 288 0x7ffffffffffffa548b96a8f17ffffffffffff76eb38a707080000000000008b0fb216d6f <|
  consChunk 288 0x7ffffffffffffd9083e1771080000000000001f4aac51a7c80000000000002a23af06997 <|
  consChunk 288 0x80000000000000faca75b6347fffffffffffff6ee9ecdcf380000000000001f55d3bf761 <|
  consChunk 288 0x7fffffffffffff810e81304e80000000000000e993dca87d7fffffffffffff42750eef13 <|
  consChunk 288 0x8000000000000048a94f45fb800000000000007834cf72ad7fffffffffffff4b4d1bb436 <|
  consChunk 288 0x8000000000000018606845c77fffffffffffffc0abd4061180000000000000018b5dee07 <|
  consChunk 288 0x800000000000000e40f39ee97fffffffffffff88d39ee7898000000000000071044db6b3 <|
  consChunk 288 0x7ffffffffffffffc45b8ef527ffffffffffffff5d0bf9f388000000000000059e2bcf898 <|
  consChunk 288 0x80000002dbc6a892b7960ef680000002e7048c0c6b4109867ffffffffffffffb2daeecd5 <|
  consChunk 288 0x800000007f112a841089d07a80000000fbd1d88cf89b56e0800000020e259cfe8eee2651 <|
  consChunk 288 0x80000000064fdeebf7763c51800000003ee4f1eb2af29809800000005c3eb574777a326d <|
  consChunk 288 0x800000000afa9ec525843c0580000000129b5be9e843dd778000000023848c586a2ba543 <|
  consChunk 288 0x8000000003b7f5c985a2d2258000000007643aad6542f1518000000004147885607d22db <|
  consChunk 288 0x800000000361a4cc50e4617880000000003371b33a55f0278000000005257f38dfafd6d8 <|
  consChunk 288 0x800000000205e63466514b418000000001f15b183705c9438000000000974b3ae056d1c0 <|
  consChunk 288 0x800000000015bd80d5e972628000000002921e28f79413c5800000000029457ef1b0dc61 <|
  consChunk 288 0x8000000000000006dcc9251a80000000000b6f32fc6ec0738000000000e914f4bbf5f818 <|
  0x8000000000092d211e4060bc80000000000934c86fb7c2ba800000000000000014525a8b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4596` pass. -/
theorem node4596_first : firstCheck 4596 node4596 = true := by
  cega

/-- The fields `13` to `24` of the node `4596` pass. -/
theorem node4596_second : fieldsCheck 13 12 4596 node4596 = true := by
  cega

/-- The stored value of the node `4597`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4597 : ℕ :=
  consChunk 288 0x7ffffffffffffa47460b6b737ffffffffffff74f871be48c80000000000008d807a66ddb <|
  consChunk 288 0x7ffffffffffffd87cd93e1ba80000000000001fb65afabaa80000000000002a6ac72a62a <|
  consChunk 288 0x80000000000000fbc86b887a7fffffffffffff6e1191cb7180000000000001f921d805c8 <|
  consChunk 288 0x7fffffffffffff801cdd4ecc80000000000000ed8fff93de7fffffffffffff3edc272634 <|
  consChunk 288 0x8000000000000047fe46ebb98000000000000079872bba367fffffffffffff4ac9e9dcc3 <|
  consChunk 288 0x8000000000000019d5eac6e47fffffffffffffbf1bf555858000000000000001aa38dc26 <|
  consChunk 288 0x800000000000000e4226a24c7fffffffffffff868c49b6cf8000000000000072a7568995 <|
  consChunk 288 0x7ffffffffffffffc1c698a277ffffffffffffff668fe31738000000000000058edce75a8 <|
  consChunk 288 0x80000002dc165b320ca6166d80000002e47114610f26975e7ffffffffffffffac590628a <|
  consChunk 288 0x800000007f2c81af9e54240180000000fc16b8b20d571dca800000020f49ae8440b092bd <|
  consChunk 288 0x800000000650a4dc1a4bb1bc800000003f078b30cd19c929800000005c8077357c484a69 <|
  consChunk 288 0x800000000b07e4313aca06668000000012a2f3b9d955191680000000237fa4c8bf4e3dfe <|
  consChunk 288 0x8000000003b9f20cb8a28d4d8000000007640b2f420cdaa8800000000419ff8a61bf4f30 <|
  consChunk 288 0x800000000361f60476a59667800000000033acc274c008878000000005226e6a5156f95d <|
  consChunk 288 0x80000000020b286414b012348000000001f2482ba53717dd800000000097e1e83ac7774b <|
  consChunk 288 0x800000000015fbdb9d03d9d480000000029158d314acec6c800000000028de0b24929b0a <|
  consChunk 288 0x8000000000000006fe30db8f80000000000b6407bd53935d8000000000e7ea5e997a191b <|
  0x800000000009369141da20e68000000000093e4f450d88eb800000000000000014891c5e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4597` pass. -/
theorem node4597_first : firstCheck 4597 node4597 = true := by
  cega

/-- The fields `13` to `24` of the node `4597` pass. -/
theorem node4597_second : fieldsCheck 13 12 4597 node4597 = true := by
  cega

/-- The stored value of the node `4598`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4598 : ℕ :=
  consChunk 288 0x7ffffffffffffa3a47156c0a7ffffffffffff7306e89453980000000000008ff242e60cf <|
  consChunk 288 0x7ffffffffffffd7f2993bb5f80000000000002020b7d160a80000000000002aae734c569 <|
  consChunk 288 0x80000000000000fcb477a0fd7fffffffffffff6d442f518e80000000000001fcc48548a7 <|
  consChunk 288 0x7fffffffffffff7f3a6f087480000000000000f1839f2b3a7fffffffffffff3b3fa39d0f <|
  consChunk 288 0x80000000000000474ede88ce800000000000007ad482680b7fffffffffffff4a5a981922 <|
  consChunk 288 0x800000000000001b5485c1397fffffffffffffbd84d945368000000000000001d163252c <|
  consChunk 288 0x800000000000000e48acad8f7fffffffffffff8450ea57a48000000000000074481d2a10 <|
  consChunk 288 0x7ffffffffffffffbfffe86ab7ffffffffffffff702f7d8058000000000000057e4da8947 <|
  consChunk 288 0x80000002dc768f297d30d00d80000002e1eb044835bd57897ffffffffffffffa6528ad01 <|
  consChunk 288 0x800000007f49cd6a4c084f1080000000fc5d8e391f4ff5c980000002107513e7516d9aa9 <|
  consChunk 288 0x80000000065171ac43b5dcf1800000003f2a8fce045ec074800000005cc4113b878feeb1 <|
  consChunk 288 0x800000000b156b97c91788db8000000012ab2654697fd5cf80000000237b11506005d616 <|
  consChunk 288 0x8000000003bbfe73748be233800000000763bf484f95420680000000041f7bb40f6b1b86 <|
  consChunk 288 0x800000000362672a8215658a800000000033e2714fd4232e80000000051f6eaa41d20646 <|
  consChunk 288 0x80000000021075093820bde88000000001f33bf4939413f780000000009890809aaaaf12 <|
  consChunk 288 0x8000000000163fd9a55100bf8000000002907a88162d7fdb8000000000287b02c6eccaa2 <|
  consChunk 288 0x80000000000000072042ec4380000000000b562b3be582978000000000e6c53574488bbb <|
  0x800000000009400cc368a93480000000000947e1bb9f7cc0800000000000000014c0589f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4598` pass. -/
theorem node4598_first : firstCheck 4598 node4598 = true := by
  cega

/-- The fields `13` to `24` of the node `4598` pass. -/
theorem node4598_second : fieldsCheck 13 12 4598 node4598 = true := by
  cega

/-- The stored value of the node `4599`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4599 : ℕ :=
  consChunk 288 0x7ffffffffffffa2d8fad3fae7ffffffffffff7116a4793f28000000000000926505aacca <|
  consChunk 288 0x7ffffffffffffd769827527680000000000002089c15aa2880000000000002aeeabdc912 <|
  consChunk 288 0x80000000000000fd8ed2f7e97fffffffffffff6c81d0bec5800000000000020044f2a03e <|
  consChunk 288 0x7fffffffffffff7e67706e2680000000000000f56e640ea17fffffffffffff379f618371 <|
  consChunk 288 0x80000000000000469b989bb4800000000000007c1ca9e61f7fffffffffffff49ff147f78 <|
  consChunk 288 0x800000000000001cdc14750c7fffffffffffffbbe666295f8000000000000002012898a7 <|
  consChunk 288 0x800000000000000e547de9d17fffffffffffff82222a1d988000000000000075e684a899 <|
  consChunk 288 0x7ffffffffffffffbf10864cb7ffffffffffffff79e2615e58000000000000056c81c2e3c <|
  consChunk 288 0x80000002dce758c774a1dd1180000002df727562281db63f7ffffffffffffffa0cc1675d <|
  consChunk 288 0x800000007f6913c71d5f1a9080000000fca65b5713be4d648000000211a7c95fa68c50bb <|
  consChunk 288 0x800000000652457a4fbf0021800000003f4dff47a02d7a6c800000005d09858ee9fb6048 <|
  consChunk 288 0x800000000b233372b83b278f8000000012b3f6930ddff11f800000002376d445b1540b69 <|
  consChunk 288 0x8000000003be1ae0f0f9898180000000076357e2ccbf5e4c800000000424ec4a657ce660 <|
  consChunk 288 0x800000000362f93ad2753e5e80000000003412778214001580000000051c80fa45902589 <|
  consChunk 288 0x800000000215c9a308d401368000000001f43699d272631280000000009957d9200d3e33 <|
  consChunk 288 0x800000000016896494953ef380000000028f845916ef77888000000000281ca2698129f7 <|
  consChunk 288 0x80000000000000074303116280000000000b45543d3200748000000000e5a5a5b0867c81 <|
  0x8000000000094993b0e89870800000000009517fe1e807e4800000000000000014f81019

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4599` pass. -/
theorem node4599_first : firstCheck 4599 node4599 = true := by
  cega

/-- The fields `13` to `24` of the node `4599` pass. -/
theorem node4599_second : fieldsCheck 13 12 4599 node4599 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
