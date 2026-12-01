/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0560
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4576` to `4583` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4576` to `4583`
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

* `node4576` to `node4583`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4576_first`, `_second` to `node4583_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4576`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4576 : ℕ :=
  consChunk 288 0x7ffffffffffffb90478580d17ffffffffffff9e97e7b220c80000000000005b509c8d1a7 <|
  consChunk 288 0x7ffffffffffffe4aba27d4a6800000000000015eda68615f8000000000000220e497b756 <|
  consChunk 288 0x80000000000000d84f312d0f7fffffffffffff88154978758000000000000191677db772 <|
  consChunk 288 0x7fffffffffffff9e63a51bff8000000000000095a8945a3a7fffffffffffff875303b4b8 <|
  consChunk 288 0x800000000000005045fb544e800000000000005a81cd55a07fffffffffffff65216e35d3 <|
  consChunk 288 0x80000000000000036f81628d7fffffffffffffda8d809c23800000000000000466729dff <|
  consChunk 288 0x8000000000000011f18a0d727fffffffffffffbbe20accde800000000000004efbf4f4ee <|
  consChunk 288 0x80000000000000066febda017fffffffffffffedb34af28e800000000000005c4718e971 <|
  consChunk 288 0x80000002e28a7e574f9a3b898000000324ab37d890c71af98000000000000007a9c4b948 <|
  consChunk 288 0x800000007e785342f009052780000000f8265005997ed3cb80000001fd92ac1b4f371acf <|
  consChunk 288 0x8000000006466d703646ea27800000003c9251822eed195b800000005898142cd5f7d0d8 <|
  consChunk 288 0x800000000a2f148ac574e3a18000000012744edc24746f0e8000000024243fc58f317c81 <|
  consChunk 288 0x80000000039e6f3e3fa12af880000000074d49e57185e4b78000000003a2a536cc551444 <|
  consChunk 288 0x8000000003708bea83e000b480000000002c3552d58409c880000000056b7b0393833bf6 <|
  consChunk 288 0x8000000001b2008b240968858000000001e3ee3be908fdf5800000000099ee48f7a623b3 <|
  consChunk 288 0x800000000014586b0825f42f80000000028a1cc89568138e800000000034484b4ff87583 <|
  consChunk 288 0x8000000000000004b8d21e3380000000000c5a953ee9bcc18000000001047ee23d3b83b1 <|
  0x80000000000879841e7d39b58000000000087f8be94a2fc18000000000000000106ac2ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4576` pass. -/
theorem node4576_first : firstCheck 4576 node4576 = true := by
  cega

/-- The fields `13` to `24` of the node `4576` pass. -/
theorem node4576_second : fieldsCheck 13 12 4576 node4576 = true := by
  cega

/-- The stored value of the node `4577`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4577 : ℕ :=
  consChunk 288 0x7ffffffffffffb7e8c7fd3047ffffffffffff9c97b1d7eea80000000000005da4741ef43 <|
  consChunk 288 0x7ffffffffffffe4103c3e10a8000000000000166ed3661d98000000000000228fd4842d4 <|
  consChunk 288 0x80000000000000daac99cfd57fffffffffffff867d05a1b080000000000001975df379fd <|
  consChunk 288 0x7fffffffffffff9c8a4340a78000000000000099edfd954b7fffffffffffff840802f8e5 <|
  consChunk 288 0x800000000000005039784af7800000000000005c1b78fbfe7fffffffffffff632fcc13b1 <|
  consChunk 288 0x8000000000000004183b3d087fffffffffffffd9788b78db800000000000000414d42fff <|
  consChunk 288 0x8000000000000011a166ffdd7fffffffffffffb9419c77248000000000000050b8e0078e <|
  consChunk 288 0x8000000000000005c4f7db127fffffffffffffeddcc7ca2b800000000000005ce5258af8 <|
  consChunk 288 0x80000002e19ffd759a0b77338000000321266801ba4058d28000000000000006ef22536f <|
  consChunk 288 0x800000007e6e1181d2ff63fc80000000f83f508ecefbcb4f80000001fe1a22f333915027 <|
  consChunk 288 0x8000000006468e51364e15c0800000003caac0f7925c1a0a8000000058b53cac805c4548 <|
  consChunk 288 0x800000000a361501af9faa838000000012719018b84ced79800000002419768e35fba742 <|
  consChunk 288 0x80000000039f09451ccb3e7580000000074f97cbc88f86de8000000003a83030e68ca789 <|
  consChunk 288 0x80000000036f00d552118eed80000000002c9b183e2cf9b5800000000567c6b42e4f4b0f <|
  consChunk 288 0x8000000001b4cfaa2a9733dc8000000001e4631940b5979880000000009959ad9daddf0e <|
  consChunk 288 0x80000000001456b55ffbb2f680000000028b8c01e5d4d6bf8000000000339b2aa13c9da7 <|
  consChunk 288 0x8000000000000004cf7f096580000000000c35bd96ae8be4800000000102f7695e3f9660 <|
  0x800000000008820b53847bf58000000000088832b7591c1e800000000000000010989f36

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4577` pass. -/
theorem node4577_first : firstCheck 4577 node4577 = true := by
  cega

/-- The fields `13` to `24` of the node `4577` pass. -/
theorem node4577_second : fieldsCheck 13 12 4577 node4577 = true := by
  cega

/-- The stored value of the node `4578`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4578 : ℕ :=
  consChunk 288 0x7ffffffffffffb6cfdaa98b57ffffffffffff9a978d5cb5d80000000000005ffa357955d <|
  consChunk 288 0x7ffffffffffffe3754c50eb1800000000000016ef3026a298000000000000230ef1963e0 <|
  consChunk 288 0x80000000000000dcf972632a7fffffffffffff84ecd96a58800000000000019d3e16e682 <|
  consChunk 288 0x7fffffffffffff9ab8fbbf00800000000000009e340716c07fffffffffffff80b8c78165 <|
  consChunk 288 0x8000000000000050228cd287800000000000005db2cd3ac47fffffffffffff614e2a37c3 <|
  consChunk 288 0x8000000000000004cb4b7fcf7fffffffffffffd85ec104c28000000000000003c66c7855 <|
  consChunk 288 0x8000000000000011537223ed7fffffffffffffb69f3471208000000000000052755eebfe <|
  consChunk 288 0x80000000000000051a9891e07fffffffffffffee0e181d8f800000000000005d70854f84 <|
  consChunk 288 0x80000002e0c4635e8bb66d88800000031dac56b5b30d4e6a800000000000000634e465ae <|
  consChunk 288 0x800000007e65a13759afd08980000000f85abbaed85b359480000001fea9d4a644a35317 <|
  consChunk 288 0x800000000646b8b92b389b14800000003cc3c6e990e434bc8000000058d4318c7fe4adf5 <|
  consChunk 288 0x800000000a3d6e1be9c2f9ae80000000126f41b304f9b3d180000000240ef23abed3f2b2 <|
  consChunk 288 0x80000000039fb628bcfa4249800000000751c6b26c81cdf68000000003adc545d4333db7 <|
  consChunk 288 0x80000000036d872d4616abf580000000002d01e50cf363c1800000000564119aa394672e <|
  consChunk 288 0x8000000001b7ca27b569cfe58000000001e4dd51a1eda550800000000098cc85d62b88bc <|
  consChunk 288 0x800000000014549248d6c62c80000000028ce28b3a58d70b800000000032f1cae9681793 <|
  consChunk 288 0x8000000000000004e69bd03a80000000000c156fb385425380000000010172bd36810c34 <|
  0x8000000000088aaadf4f879880000000000890e458ff1f59800000000000000010c6e58d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4578` pass. -/
theorem node4578_first : firstCheck 4578 node4578 = true := by
  cega

/-- The fields `13` to `24` of the node `4578` pass. -/
theorem node4578_second : fieldsCheck 13 12 4578 node4578 = true := by
  cega

/-- The stored value of the node `4579`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4579 : ℕ :=
  consChunk 288 0x7ffffffffffffb5b9c92e2f97ffffffffffff98978e56af980000000000006251d0d4405 <|
  consChunk 288 0x7ffffffffffffe2dadea667e8000000000000176eb2a013a8000000000000238b905a101 <|
  consChunk 288 0x80000000000000df356bc6957fffffffffffff8364fec9a780000000000001a3071e7e53 <|
  consChunk 288 0x7fffffffffffff98f042ca9280000000000000a27a25fcd67fffffffffffff7d657c49a2 <|
  consChunk 288 0x800000000000005001547681800000000000005f47b0ae457fffffffffffff5f7cf33bfe <|
  consChunk 288 0x800000000000000588b3dc6f7fffffffffffffd74000b7a980000000000000037b6c074d <|
  consChunk 288 0x800000000000001107f86d217fffffffffffffb3fb7f710180000000000000543161b801 <|
  consChunk 288 0x800000000000000471688db37fffffffffffffee4729ba75800000000000005de8e80389 <|
  consChunk 288 0x80000002dff7aab3b0541157800000031a3d11ea11bb9eb380000000000000057b6b53ba <|
  consChunk 288 0x800000007e5efaaa7861747780000000f8787c3814588d5780000001ff419e4abdefb102 <|
  consChunk 288 0x800000000646ebf5ec25a923800000003cdd5c16560754698000000058f4ecdeefd43039 <|
  consChunk 288 0x800000000a451e30dd94448480000000126d63c198f6de2b800000002404b000d51c00b2 <|
  consChunk 288 0x8000000003a075b6077c1786800000000753d534e9c2adef8000000003b362db84e46167 <|
  consChunk 288 0x80000000036c1f2ca12d5eb880000000002d6973e800a2828000000005605c20579212a2 <|
  consChunk 288 0x8000000001baef4038c53c638000000001e55ce49c213eee800000000098475f79e076c7 <|
  consChunk 288 0x8000000000145268f2df0da880000000028e1f1e6dd536398000000000324c10d0dba808 <|
  consChunk 288 0x8000000000000004fe2ac3a480000000000bf97bc84d02058000000000fff12746434539 <|
  0x80000000000893550c824f2580000000000899a0d55dd500800000000000000010f596c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4579` pass. -/
theorem node4579_first : firstCheck 4579 node4579 = true := by
  cega

/-- The fields `13` to `24` of the node `4579` pass. -/
theorem node4579_second : fieldsCheck 13 12 4579 node4579 = true := by
  cega

/-- The stored value of the node `4580`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4580 : ℕ :=
  consChunk 288 0x7ffffffffffffb4a6abf86f77ffffffffffff9697c88773d800000000000064ab36c91d4 <|
  consChunk 288 0x7ffffffffffffe240fea0a4e800000000000017ed5136db180000000000002405a0e9cd2 <|
  consChunk 288 0x80000000000000e1604274117fffffffffffff81e5abce9680000000000001a8b84a9da4 <|
  consChunk 288 0x7fffffffffffff973086ac3180000000000000a6bfd5de647fffffffffffff7a0e43478f <|
  consChunk 288 0x800000000000004fd5f3ad168000000000000060da06f4267fffffffffffff5dbc87e16e <|
  consChunk 288 0x800000000000000650782f337fffffffffffffd61c29131680000000000000033409179b <|
  consChunk 288 0x8000000000000010bf408cd07fffffffffffffb157299ea18000000000000055ecd52876 <|
  consChunk 288 0x8000000000000003ca0329857fffffffffffffee87e09a55800000000000005e4e032d4f <|
  consChunk 288 0x80000002df39ee49ece004878000000316d8c8faf40a28028000000000000004c31b0356 <|
  consChunk 288 0x800000007e5a1d87af8cca5880000000f89887fa6e02868d80000001ffe1727c69423acc <|
  consChunk 288 0x80000000064727dbc7919741800000003cf77e13348839708000000059176f747eea2302 <|
  consChunk 288 0x800000000a4d24c6e3e467b980000000126bf80e0e4d733d8000000023fab0068af9f9d0 <|
  consChunk 288 0x8000000003a147c03437b960800000000755c2fa43a791d28000000003b907c9be1f9803 <|
  consChunk 288 0x80000000036ac9523c34bc7980000000002dd17de6c40c9380000000055ca738cef31f1f <|
  consChunk 288 0x8000000001be3e4fb9a1a91a8000000001e5e1d796de9ddf800000000097cae31b58dbb9 <|
  consChunk 288 0x80000000001450ac79e4412180000000028f40c285c3ea98800000000031a9dbf34e1083 <|
  consChunk 288 0x8000000000000005162e428180000000000be1aad9b3d7cc8000000000fe72f4564b74e0 <|
  0x8000000000089c09e078e39f800000000008a268325a861680000000000000001124b3ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4580` pass. -/
theorem node4580_first : firstCheck 4580 node4580 = true := by
  cega

/-- The fields `13` to `24` of the node `4580` pass. -/
theorem node4580_second : fieldsCheck 13 12 4580 node4580 = true := by
  cega

/-- The stored value of the node `4581`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4581 : ℕ :=
  consChunk 288 0x7ffffffffffffb3969a529297ffffffffffff94984e9d1188000000000000670658fef64 <|
  consChunk 288 0x7ffffffffffffe1a7b6724a68000000000000186b03829148000000000000247d147f7d3 <|
  consChunk 288 0x80000000000000e379c74f037fffffffffffff806f0f785380000000000001ae50eea716 <|
  consChunk 288 0x7fffffffffffff957a2b936580000000000000ab049f4f107fffffffffffff76b32da4ae <|
  consChunk 288 0x800000000000004fa09c8a03800000000000006269b00d3d7fffffffffffff5c0d398556 <|
  consChunk 288 0x800000000000000722a22db47fffffffffffffd4f31555dc8000000000000002f08201cb <|
  consChunk 288 0x8000000000000010798889557fffffffffffffaeb2db32d38000000000000057a7a1e11a <|
  consChunk 288 0x80000000000000032504b53a7fffffffffffffeed014962a800000000000005e9f93b696 <|
  consChunk 288 0x80000002de8b65a9f23a2ed080000003137fc75f8111605980000000000000040c5c6c8b <|
  consChunk 288 0x800000007e5710c307c85f4780000000f8badfdf2d6a42148000000200895888c93e008c <|
  consChunk 288 0x8000000006476cbbda66dbe2800000003d122ef7d36559f580000000593bc06ef3fd2983 <|
  consChunk 288 0x800000000a55827b0c7d9a9280000000126b0201e3eee6208000000023f0f534dc515ab0 <|
  consChunk 288 0x8000000003a22c256081091680000000075790998bd42dfd8000000003beb3558f7d7b62 <|
  consChunk 288 0x8000000003698661c69f793c80000000002e39b6f7be0ea3800000000558f455d83cdc2a <|
  consChunk 288 0x8000000001c1b6cea4dc12878000000001e66c39165d55f380000000009757d311a77d97 <|
  consChunk 288 0x8000000000144fd82280dc5c80000000029046cb7c1a8c1c8000000000310b0ae04e9f2d <|
  consChunk 288 0x80000000000000052ea8b9f980000000000bcdbcc1cf0b368000000000fcf876b9a0c138 <|
  0x800000000008a4c961b90001800000000008ab3a77043248800000000000000011543d1d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4581` pass. -/
theorem node4581_first : firstCheck 4581 node4581 = true := by
  cega

/-- The fields `13` to `24` of the node `4581` pass. -/
theorem node4581_second : fieldsCheck 13 12 4581 node4581 = true := by
  cega

/-- The stored value of the node `4582`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4582 : ℕ :=
  consChunk 288 0x7ffffffffffffb289a9e44a37ffffffffffff929931a788f800000000000069632a9f49b <|
  consChunk 288 0x7ffffffffffffe10f0ec1713800000000000018e7c2b2f88800000000000024f1dde55ea <|
  consChunk 288 0x80000000000000e581e444e57fffffffffffff7f0150125080000000000001b3d0761109 <|
  consChunk 288 0x7fffffffffffff93cd89a2a080000000000000af481b23537fffffffffffff735437dd10 <|
  consChunk 288 0x800000000000004f619109c98000000000000063f6887ae27fffffffffffff5a6f47753f <|
  consChunk 288 0x8000000000000007ff42e8c67fffffffffffffd3c49c21118000000000000002b11dfbee <|
  consChunk 288 0x80000000000000103704ec4e7fffffffffffffac0f36b2c9800000000000005961ac8659 <|
  consChunk 288 0x8000000000000002830ac54d7fffffffffffffef1f90a65a800000000000005edd5f28ab <|
  consChunk 288 0x80000002ddec5b5627909ae580000003103269487e1f46a58000000000000003579df746 <|
  consChunk 288 0x800000007e55e0ea2ff19bb280000000f8df8da48154802f800000020139671d91fb998d <|
  consChunk 288 0x800000000647bb3ff9d5c15b800000003d2d7411834e0ad0800000005961eb7322b44427 <|
  consChunk 288 0x800000000a5e38a806b72f8780000000126a863b9d9542828000000023e78476548305a9 <|
  consChunk 288 0x8000000003a322d06accd4e78000000007593f4ed5711fbb8000000003c46514c728008c <|
  consChunk 288 0x80000000036857565220bef680000000002ea1cb3615020e8000000005554540e684bc22 <|
  consChunk 288 0x8000000001c55840e76b0ed08000000001e6fc21f44b1824800000000096ef07409ed818 <|
  consChunk 288 0x800000000014506a2f7b5e8580000000029130cf4ee42ab28000000000306f7f5889ac0d <|
  consChunk 288 0x8000000000000005479ca5e080000000000bbd6682ba21c98000000000fb820539a76ca9 <|
  0x800000000008ad939823abaf800000000008b417abc523e68000000000000000118433e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4582` pass. -/
theorem node4582_first : firstCheck 4582 node4582 = true := by
  cega

/-- The fields `13` to `24` of the node `4582` pass. -/
theorem node4582_second : fieldsCheck 13 12 4582 node4582 = true := by
  cega

/-- The stored value of the node `4583`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4583 : ℕ :=
  consChunk 288 0x7ffffffffffffb17fee94f1f7ffffffffffff909a80e6c3080000000000006bc1a0741d9 <|
  consChunk 288 0x7ffffffffffffe0770ea7748800000000000019638997aab80000000000002563f18a762 <|
  consChunk 288 0x80000000000000e7789b7dc77fffffffffffff7d9c8b86af80000000000001b93663f7f9 <|
  consChunk 288 0x7fffffffffffff922aedbd2c80000000000000b389f193ef7fffffffffffff6ff14ad4d8 <|
  consChunk 288 0x800000000000004f192251a98000000000000065806a11677fffffffffffff58e2dfd908 <|
  consChunk 288 0x8000000000000008e671b1547fffffffffffffd2908f710c8000000000000002762bea51 <|
  consChunk 288 0x800000000000000ff7e1b9177fffffffffffffa96cd936f7800000000000005b1ad6abc1 <|
  consChunk 288 0x8000000000000001e4b4818a7fffffffffffffef7613e6a2800000000000005f07342ff6 <|
  consChunk 288 0x80000002dd5d1f02db041c2b800000030cf10cb09c96ee3c8000000000000002a5527a6f <|
  consChunk 288 0x800000007e569d48f5f555dd80000000f9069fbf7a6b3dc28000000201f1bbaf3da604f0 <|
  consChunk 288 0x800000000648143463781e99800000003d4953ea72203ae4800000005989fde20f5c1d36 <|
  consChunk 288 0x800000000a6748dfd62e150180000000126a89e426d8fb428000000023de638e9b6b6d20 <|
  consChunk 288 0x8000000003a42bb7b7d12a2280000000075ad091a9d48f458000000003ca1cbff6b2620e <|
  consChunk 288 0x8000000003673d4a4af73a6c80000000002f095de05b3c538000000005519be2b8dcf0e6 <|
  consChunk 288 0x8000000001c9221ae67c25bd8000000001e791b441d16a1e80000000009691664db545ea <|
  consChunk 288 0x80000000001452de4ffdbcb9800000000291fe92fff675ed80000000002fd721e86bb339 <|
  consChunk 288 0x8000000000000005610c911580000000000bb05186c0977a8000000000fa0ff70da7fac6 <|
  0x800000000008b6688df6298a800000000008bcffdb63d01b800000000000000011b498d9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4583` pass. -/
theorem node4583_first : firstCheck 4583 node4583 = true := by
  cega

/-- The fields `13` to `24` of the node `4583` pass. -/
theorem node4583_second : fieldsCheck 13 12 4583 node4583 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
