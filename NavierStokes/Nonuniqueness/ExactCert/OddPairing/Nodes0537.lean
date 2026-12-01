/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0525
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4296` to `4303` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4296` to `4303`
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

* `node4296` to `node4303`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4296_first`, `_second` to `node4303_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4296`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4296 : ℕ :=
  consChunk 288 0x8000000000000051c15dcbb580000000000000169a8f6295800000000000001466bc0d6b <|
  consChunk 288 0x800000000000007654dd9e4e7fffffffffffff7ff6c1f7967fffffffffffff8a5e3c1f53 <|
  consChunk 288 0x7fffffffffffffbfe7612db0800000000000001d4d59d5eb7fffffffffffffa4ddaa884b <|
  consChunk 288 0x8000000000000010740187bc7fffffffffffffe7dcb17666800000000000002935c08780 <|
  consChunk 288 0x7fffffffffffffead29c5d977ffffffffffffffcc1703f2f8000000000000011c1e9858d <|
  consChunk 288 0x7ffffffffffffff6fb566a3880000000000000194e28ca52800000000000000610144620 <|
  consChunk 288 0x7ffffffffffffffbafe74867800000000000001250c545287fffffffffffffe99d9ceef0 <|
  consChunk 288 0x7ffffffffffffff6fd86822f7ffffffffffffffe3eccddb07fffffffffffffedf5973ff4 <|
  consChunk 288 0x80000007774b6ec840a63eec80000007c52a0816f7e29b1680000000000000011a40d11e <|
  consChunk 288 0x80000001b560ed73acba69ba80000002f4c4c7328bbd0c1280000005614f3880493d60c5 <|
  consChunk 288 0x800000000fd3ad66c4e7c62a800000009019d2be282f27068000000109cf2b561b103aaf <|
  consChunk 288 0x800000001f5e51a3477b4df68000000037c82f1c0aa57547800000005cf554626238a16f <|
  consChunk 288 0x800000000b4796155c57f8ab8000000012feaebf73421dbc80000000096e26d9f76ab37f <|
  consChunk 288 0x800000000d42b2d53154a35e8000000000944737e79af54680000000105dd52c52ec5c9b <|
  consChunk 288 0x8000000004f0760116bdaa1a8000000004d157781264ec0c800000000211bf850af0b251 <|
  consChunk 288 0x80000000001a409ea2f4e459800000000499474cd6e4bd7f80000000003a318b7e5aff95 <|
  consChunk 288 0x800000000000000021f00bd480000000000f7d41e05209ff80000000029e9e457b12983b <|
  0x8000000000080714216c5b1e80000000000806ed5750959380000000000000000291b15b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4296` pass. -/
theorem node4296_first : firstCheck 4296 node4296 = true := by
  cega

/-- The fields `13` to `24` of the node `4296` pass. -/
theorem node4296_second : fieldsCheck 13 12 4296 node4296 = true := by
  cega

/-- The stored value of the node `4297`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4297 : ℕ :=
  consChunk 288 0x800000000000005ed9b937078000000000000025883547348000000000000005887a68b7 <|
  consChunk 288 0x800000000000007c19dc41d97fffffffffffff785f40e1927fffffffffffff8068600d28 <|
  consChunk 288 0x7fffffffffffffbcc330e4e1800000000000001ea02110f37fffffffffffffa0cc2d6343 <|
  consChunk 288 0x80000000000000118ec30f1e7fffffffffffffe5f019800d800000000000002ba8570988 <|
  consChunk 288 0x7fffffffffffffe9454af3b47ffffffffffffffb8660e8e08000000000000013605a7149 <|
  consChunk 288 0x7ffffffffffffff6739d8984800000000000001aadc83e8e80000000000000064f74b5a3 <|
  consChunk 288 0x7ffffffffffffffb9082909880000000000000130fa8dc3f7fffffffffffffe8dd2066b1 <|
  consChunk 288 0x7ffffffffffffff69405ed207ffffffffffffffe2b4eb4cc7fffffffffffffed5b1b493c <|
  consChunk 288 0x80000007761825fb7806cba880000007c55d7e0caae43d9a800000000000000129df3ac4 <|
  consChunk 288 0x80000001b3899398cba5631480000002f256001ab9550be8800000055ec1d70f6e25ea0c <|
  consChunk 288 0x800000000fc52441b7b8eaef800000008f88b5c5f223ee8080000001089edf0e77466570 <|
  consChunk 288 0x800000001f550a5839aec9768000000037b1231d360b125f800000005cb75e5e498ccc9d <|
  consChunk 288 0x800000000b40e44b002868828000000012f6c9c5bbad921480000000096a29ab68013c8f <|
  consChunk 288 0x800000000d2f3ca0b6cdd04b800000000092edb0c4f7b8c8800000001051b8f0c41e48f4 <|
  consChunk 288 0x8000000004e73dda031556b28000000004c69ee8386d751580000000020fd59254e36ff4 <|
  consChunk 288 0x800000000019d7a76d05326d80000000049412bd4825077c8000000000399b9bbb7327f2 <|
  consChunk 288 0x800000000000000021ffe78680000000000f55824bef11db80000000029fb656bce7bbe1 <|
  0x800000000008091be21c593c80000000000808f6325193bb800000000000000002927eb8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4297` pass. -/
theorem node4297_first : firstCheck 4297 node4297 = true := by
  cega

/-- The fields `13` to `24` of the node `4297` pass. -/
theorem node4297_second : fieldsCheck 13 12 4297 node4297 = true := by
  cega

/-- The stored value of the node `4298`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4298 : ℕ :=
  consChunk 288 0x800000000000006bf2c172b780000000000000347ca2a0ee7ffffffffffffff6a001e262 <|
  consChunk 288 0x8000000000000081d912eade7fffffffffffff70cdf6d4047fffffffffffff7676b3867d <|
  consChunk 288 0x7fffffffffffffb99fd01d5f800000000000001ff1f6d52a7fffffffffffff9cbe3a1201 <|
  consChunk 288 0x8000000000000012a9e983b67fffffffffffffe4024a67cc800000000000002e1bd6746b <|
  consChunk 288 0x7fffffffffffffe7b91c12bd7ffffffffffffffa4b2ebe5b8000000000000014ff0d5a0a <|
  consChunk 288 0x7ffffffffffffff5ed1879f1800000000000001c0b24e14c80000000000000068e7e5ed9 <|
  consChunk 288 0x7ffffffffffffffb7130b25e8000000000000013cc76c4ea7fffffffffffffe81e79cd9c <|
  consChunk 288 0x7ffffffffffffff6296346ad7ffffffffffffffe17d667a97fffffffffffffecc18dc803 <|
  consChunk 288 0x8000000774d252dbc49d485c80000007c57ef9fcd3a558e880000000000000013950140d <|
  consChunk 288 0x80000001b1b04b8218832a4980000002efe12773a3b962a1800000055c26f78abe59d048 <|
  consChunk 288 0x800000000fb6a8eda106ba2b800000008ef80667acdd1d2a80000001076e8a072842a7be <|
  consChunk 288 0x800000001f4b712f2402c78f800000003799e3eb09a5d0c1800000005c79929d87c2df7b <|
  consChunk 288 0x800000000b3a1655cae36a328000000012ee8c629361838a8000000009660e3ea4bc6d7c <|
  consChunk 288 0x800000000d1b981ce447f21b8000000000919c09333822758000000010453b8cd78cdae1 <|
  consChunk 288 0x8000000004de0f4e71ef3b928000000004bc002a9f3e204280000000020dd12a5f2c4843 <|
  consChunk 288 0x800000000019744aba38cbf680000000048f19210efd80cb800000000039073319017117 <|
  consChunk 288 0x8000000000000000220fdd0e80000000000f319092812d2a8000000002a0d995a4f19c06 <|
  0x8000000000080b186ca728828000000000080af3d8f976f280000000000000000293443d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4298` pass. -/
theorem node4298_first : firstCheck 4298 node4298 = true := by
  cega

/-- The fields `13` to `24` of the node `4298` pass. -/
theorem node4298_second : fieldsCheck 13 12 4298 node4298 = true := by
  cega

/-- The stored value of the node `4299`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4299 : ℕ :=
  consChunk 288 0x80000000000000790b804ee5800000000000004376d39f877fffffffffffffe7ae47acfd <|
  consChunk 288 0x8000000000000087920db2d67fffffffffffff69437f52787fffffffffffff6c89fddaab <|
  consChunk 288 0x7fffffffffffffb67d805a01800000000000002142c119d57fffffffffffff98b42078b4 <|
  consChunk 288 0x8000000000000013c54bb9927fffffffffffffe21380e9948000000000000030900010ae <|
  consChunk 288 0x7fffffffffffffe62e481a5a7ffffffffffffff90fece86a80000000000000169dc499c0 <|
  consChunk 288 0x7ffffffffffffff567de3766800000000000001d661a56868000000000000006cd38e24e <|
  consChunk 288 0x7ffffffffffffffb51f0330c8000000000000014872251ed7fffffffffffffe761b146ac <|
  consChunk 288 0x7ffffffffffffff5bd9b31187ffffffffffffffe046477257fffffffffffffec28ea3929 <|
  consChunk 288 0x800000077379c30c6ce7fde280000007c58e46f46b968ac480000000000000014894f143 <|
  consChunk 288 0x80000001afd505bc7ef1c8b080000002ed6629f3b8423ab980000005597e7783b845c708 <|
  consChunk 288 0x800000000fa839c5375cb7b7800000008e67b7975590eb1880000001063e1cf2aa542816 <|
  consChunk 288 0x800000001f4181991b5c39dc80000000378269905bd0d1fe800000005c3be59cac8a6c47 <|
  consChunk 288 0x800000000b332c791e8b69d68000000012e5f385d12f741a800000000961d30400ea9d50 <|
  consChunk 288 0x800000000d07c611986bf48b80000000009051f0dc7e5fae8000000010385b2c3fe90c0e <|
  consChunk 288 0x8000000004d4ebf2b7684fe48000000004b17b5af93e054680000000020bb246dbe0bd15 <|
  consChunk 288 0x80000000001916981afebe6980000000048a5933f5c3342a800000000038747fbd1acf59 <|
  consChunk 288 0x8000000000000000221fefd680000000000f1126b80afa258000000002a206084fe1545e <|
  0x8000000000080d09bdb66fa48000000000080ce647e663688000000000000000029401d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4299` pass. -/
theorem node4299_first : firstCheck 4299 node4299 = true := by
  cega

/-- The fields `13` to `24` of the node `4299` pass. -/
theorem node4299_second : fieldsCheck 13 12 4299 node4299 = true := by
  cega

/-- The stored value of the node `4300`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4300 : ℕ :=
  consChunk 288 0x80000000000000862338e83f8000000000000052760077567fffffffffffffd8b4075cf0 <|
  consChunk 288 0x800000000000008d44804e417fffffffffffff61c049e5057fffffffffffff62a2d4ec17 <|
  consChunk 288 0x7fffffffffffffb35c662b4d800000000000002292714a277fffffffffffff94ae0f67ba <|
  consChunk 288 0x8000000000000014e0cbfe3f7fffffffffffffe023e725d1800000000000003304ad26cb <|
  consChunk 288 0x7fffffffffffffe4a4f8f6db7ffffffffffffff7d4abdd5680000000000000183c526bf9 <|
  consChunk 288 0x7ffffffffffffff4e3fc475b800000000000001ebe8eb4de80000000000000070ba81be3 <|
  consChunk 288 0x7ffffffffffffffb32c2406980000000000000153fa95cda7fffffffffffffe6a6cb74ad <|
  consChunk 288 0x7ffffffffffffff550a5d91e7ffffffffffffffdf0fc36757fffffffffffffeb912474a3 <|
  consChunk 288 0x80000007720eaa579440bb0080000007c58b8fc933ff7cb0800000000000000157ad62e0 <|
  consChunk 288 0x80000001adf7dbbede82a04580000002eae52f542b1e16508000000556c88c2321f463ce <|
  consChunk 288 0x800000000f99d7065b426b78800000008dd7cd256101c84e80000001050da4f7cb0148aa <|
  consChunk 288 0x800000001f373b6e2c1f69e880000000376ab3435e62cdf7800000005bfe571a4176d70a <|
  consChunk 288 0x800000000b2c2710ad46b2428000000012dcff6d7453634880000000095d7803c09d8242 <|
  consChunk 288 0x800000000cf3c906b9d340a480000000008f0eddaaa2426480000000102b190eca81a19b <|
  consChunk 288 0x8000000004cbd6864ef9f3ad8000000004a710b03395254280000000020979d53ddda785 <|
  consChunk 288 0x800000000018bea3ef69e26a800000000485d229fb2238c0800000000037e3bd92bd97cf <|
  consChunk 288 0x80000000000000002230235e80000000000ef3fefbb6720b8000000002a339f999de6f4a <|
  0x8000000000080ef00f3482878000000000080ecdb8ffda9480000000000000000294b764

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4300` pass. -/
theorem node4300_first : firstCheck 4300 node4300 = true := by
  cega

/-- The fields `13` to `24` of the node `4300` pass. -/
theorem node4300_second : fieldsCheck 13 12 4300 node4300 = true := by
  cega

/-- The stored value of the node `4301`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4301 : ℕ :=
  consChunk 288 0x80000000000000933971e045800000000000006179a825bb7fffffffffffffc9b1b89557 <|
  consChunk 288 0x8000000000000092f04d003a7fffffffffffff5a44925d4f7fffffffffffff58c1946f20 <|
  consChunk 288 0x7fffffffffffffb03c83f66b8000000000000023e1064b917fffffffffffff90ac0ec220 <|
  consChunk 288 0x8000000000000015fc5a397e7fffffffffffffde33912aee800000000000003579d36a75 <|
  consChunk 288 0x7fffffffffffffe31d4797d77ffffffffffffff69978ed448000000000000019da9bd2ce <|
  consChunk 288 0x7ffffffffffffff4617525958000000000000020147443f0800000000000000749cb78e0 <|
  consChunk 288 0x7ffffffffffffffb13ab25008000000000000015f615fbba7fffffffffffffe5edc8eb3c <|
  consChunk 288 0x7ffffffffffffff4e27603287ffffffffffffffddda451957fffffffffffffeafa275c4c <|
  consChunk 288 0x8000000770919cf47d2961ba80000007c5775975e479b75880000000000000016696841a <|
  consChunk 288 0x80000001ac190dfae238b98b80000002e85e9776f60bffa1800000055405bda5c544a1d5 <|
  consChunk 288 0x800000000f8b82b713c1ba4d800000008d485ad3bf31766f8000000103dd4a46a23c558c <|
  consChunk 288 0x800000001f2ca2b304d991ce800000003752c6fbaae06bef800000005bc0f16c15d72244 <|
  consChunk 288 0x800000000b25069aef5c33008000000012d3b3805d4a4f00800000000958fecbbcb763d6 <|
  consChunk 288 0x800000000cdfa52e0d78785280000000008dd2191a417e6d80000000101d79614a1689d5 <|
  consChunk 288 0x8000000004c2d2d859de5a1780000000049cc085a3d8582080000000020729a8fad0a0b4 <|
  consChunk 288 0x8000000000186c824cb8743180000000048183a8e973b23b80000000003755354eac9a82 <|
  consChunk 288 0x800000000000000022407b4480000000000ed9cfff0e41778000000002a473fc77f5792a <|
  0x80000000000810cbcd516dcb80000000000810aa987378e48000000000000000029564d5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4301` pass. -/
theorem node4301_first : firstCheck 4301 node4301 = true := by
  cega

/-- The fields `13` to `24` of the node `4301` pass. -/
theorem node4301_second : fieldsCheck 13 12 4301 node4301 = true := by
  cega

/-- The stored value of the node `4302`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4302 : ℕ :=
  consChunk 288 0x80000000000000a04df0bd508000000000000070818b92f77fffffffffffffbaa793bdc0 <|
  consChunk 288 0x8000000000000098958174957fffffffffffff52d06455617fffffffffffff4ee661dd36 <|
  consChunk 288 0x7fffffffffffffad1dbc53bf80000000000000252e8b8e527fffffffffffff8cae022626 <|
  consChunk 288 0x800000000000001717f2fff67fffffffffffffdc427e7c6c8000000000000037ef82fcb2 <|
  consChunk 288 0x7fffffffffffffe1973d086a7ffffffffffffff55e5e7e1a800000000000001b78975645 <|
  consChunk 288 0x7ffffffffffffff3e040f60d800000000000002167c8b4398000000000000007879e3d61 <|
  consChunk 288 0x7ffffffffffffffaf4b2109c8000000000000016aa7db1857fffffffffffffe536a67330 <|
  consChunk 288 0x7ffffffffffffff472f981a17ffffffffffffffdca668a517fffffffffffffea63d5852a <|
  consChunk 288 0x800000076f0374c2ef8a161c80000007c55269c6772447c48000000000000001754b2dba <|
  consChunk 288 0x80000001aa38f96624b2d88780000002e5d2eb4948d84dfe800000055136d0ba1233275f <|
  consChunk 288 0x800000000f7d4026cf4fda4f800000008cb97fed991b45a98000000102ad48c1350f3e0e <|
  consChunk 288 0x800000001f21be761f3bde8080000000373aaf90841450ba800000005b83c6852f16b573 <|
  consChunk 288 0x800000000b1dcbbb88e7dacd8000000012ca1578eb2265da8000000009546a07dde0271f <|
  consChunk 288 0x800000000ccb5ff16eee86fd80000000008c9ad6e7e3a3e480000000100f8275fb5a44b2 <|
  consChunk 288 0x8000000004b9e56dfcd8160d8000000004928b5ac140e2c8800000000204c43e4a78420e <|
  consChunk 288 0x80000000001820400370383480000000047d6da314401150800000000036c93831f46d8d <|
  consChunk 288 0x80000000000000002250fb3a80000000000ec249aed2c2558000000002a5b2e297166379 <|
  0x800000000008129d7e69c2d4800000000008127d6c9b2c9c800000000000000002960a10

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4302` pass. -/
theorem node4302_first : firstCheck 4302 node4302 = true := by
  cega

/-- The fields `13` to `24` of the node `4302` pass. -/
theorem node4302_second : fieldsCheck 13 12 4302 node4302 = true := by
  cega

/-- The stored value of the node `4303`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4303 : ℕ :=
  consChunk 288 0x80000000000000ad60a77379800000000000007f8d9a1f617fffffffffffffab95a4bb83 <|
  consChunk 288 0x800000000000009e344a2f857fffffffffffff4b63a925ae7fffffffffffff45113c4047 <|
  consChunk 288 0x7fffffffffffffa9ffdb81a780000000000000267b155c377fffffffffffff88b3b38441 <|
  consChunk 288 0x8000000000000018339bccf37fffffffffffffda50a0410c800000000000003a65de7445 <|
  consChunk 288 0x7fffffffffffffe012d6ea277ffffffffffffff42364ea89800000000000001d1647e63b <|
  consChunk 288 0x7ffffffffffffff3605054d28000000000000022b891fc578000000000000007c518a8e6 <|
  consChunk 288 0x7ffffffffffffffad5e0409980000000000000175cfe44d97fffffffffffffe4815e1465 <|
  consChunk 288 0x7ffffffffffffff4021afce17ffffffffffffffdb74eb9907fffffffffffffe9ce0bb99e <|
  consChunk 288 0x800000076d65276cd5ea2bbe80000007c51d9ff23726d354800000000000000183c4c25f <|
  consChunk 288 0x80000001a85806d5b147985680000002e342c4c33b6bea89800000054e5ca2c800b3270e <|
  consChunk 288 0x800000000f6f13288ef82502800000008c2b606107854edd80000001017de460537547d3 <|
  consChunk 288 0x800000001f16970341d8a07f80000000372279c944557bbf800000005b46eb573fab2678 <|
  consChunk 288 0x800000000b167735288957298000000012c02c0d8a17f9b680000000094fbcdba38082a4 <|
  consChunk 288 0x800000000cb6ff3f02ce6efd80000000008b684ff29d63738000000010013b885a53d1e5 <|
  consChunk 288 0x8000000004b112ff34b83ef180000000048871c98eb08dd88000000002024c5b2a593837 <|
  consChunk 288 0x800000000017d9dbbd01cd8f800000000479901c52f2848f800000000036401999c4997f <|
  consChunk 288 0x80000000000000002261a70d80000000000ead14067f3bfb8000000002a6f5a8ba617435 <|
  0x8000000000081465a858e45a8000000000081446bb50324280000000000000000296a6fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4303` pass. -/
theorem node4303_first : firstCheck 4303 node4303 = true := by
  cega

/-- The fields `13` to `24` of the node `4303` pass. -/
theorem node4303_second : fieldsCheck 13 12 4303 node4303 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
