/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0594
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4848` to `4855` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4848` to `4855`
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

* `node4848` to `node4855`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4848_first`, `_second` to `node4855_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4848`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4848 : ℕ :=
  consChunk 288 0x7ffffffffffe88f77fda44347ffffffffffce9313d19fb218000000000025e68b8fda472 <|
  consChunk 288 0x7fffffffffff69e8d97a969880000000000113e46998e06d80000000000101cb82ae4bf9 <|
  consChunk 288 0x8000000000006f658aa0ef947fffffffffffca23ee9129bc8000000000009f12c34e7e15 <|
  consChunk 288 0x7fffffffffffe7a138f15810800000000000566f6b026f737fffffffffffb4f5c1c3aafb <|
  consChunk 288 0x800000000000303643c8634f80000000000021715b9dfd0b7fffffffffffdb371e20f466 <|
  consChunk 288 0x8000000000000e1f26dae53a7fffffffffffd256d53e8a6b7ffffffffffffdfa92ac2d9e <|
  consChunk 288 0x80000000000007703ac1b0a77fffffffffffee06383ee20780000000000014de47635fae <|
  consChunk 288 0x8000000000000d02acadd0be7ffffffffffffe956051f75880000000000024343ef16aed <|
  consChunk 288 0x8000000f26172a3342b4c06c80000007ef2816731d8a50807ffffffffffff9c1816b22ae <|
  consChunk 288 0x80000001fef06d73b33b7d46800000024eef4abf1f0fe3ff8000000588a3b60af2e52c89 <|
  consChunk 288 0x800000001a1fb58927794def80000000a04ddf8e41da4bd08000000111fbc2c5bb5077c9 <|
  consChunk 288 0x8000000025d1b0366e340b31800000003b24d80f965de59980000000705afa9d76d7c760 <|
  consChunk 288 0x800000000ac77fd80363ac6c8000000014abb8f65a87497e800000000ab9c14c2910bfe9 <|
  consChunk 288 0x800000000ef2e77e57d24b9280000000001d0fa7d419ba99800000000d2e895e75b7524d <|
  consChunk 288 0x8000000004c94a1ebf9f07848000000005c519e5dce4edfd80000000022cc3c9222442a4 <|
  consChunk 288 0x80000000003434d964579dfb8000000006ab93e85204a0b98000000000556977b46c9694 <|
  consChunk 288 0x8000000000000a76a088616980000000002bcd8f5f89d7eb80000000044052747731ab01 <|
  0x800000000025a3723627f599800000000024c6bad7f265f48000000000000002be1d6b2e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4848` pass. -/
theorem node4848_first : firstCheck 4848 node4848 = true := by
  cega

/-- The fields `13` to `24` of the node `4848` pass. -/
theorem node4848_second : fieldsCheck 13 12 4848 node4848 = true := by
  cega

/-- The stored value of the node `4849`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4849 : ℕ :=
  consChunk 288 0x7ffffffffffe84aa93416fd77ffffffffffce312f99e8d968000000000026370745dd164 <|
  consChunk 288 0x7fffffffffff68382be04af0800000000001164d1c89bf0980000000000104b07d2a1c01 <|
  consChunk 288 0x800000000000701da54770a47fffffffffffca0303b173d2800000000000a1069ab53d06 <|
  consChunk 288 0x7fffffffffffe7d3849af1d78000000000005721e62380547fffffffffffb3aa06cb91b7 <|
  consChunk 288 0x800000000000311caef1196880000000000021bd501455217fffffffffffdabe971ff548 <|
  consChunk 288 0x8000000000000ddd90914c837fffffffffffd228735de1d57ffffffffffffdf7d09755a0 <|
  consChunk 288 0x800000000000074259604c197fffffffffffed8aafbd6a54800000000000152a9f65faa0 <|
  consChunk 288 0x8000000000000d0211cd3f627ffffffffffffec89fe2c0cf8000000000002487215de2e0 <|
  consChunk 288 0x8000000f41f3d0453b8c87f880000007f1aa4b55fbf982d47ffffffffffff98ec6496952 <|
  consChunk 288 0x80000002045850e44d47504a8000000258127f21d6c4401780000005a17f1e4baaefc21d <|
  consChunk 288 0x800000001a86a19f857c794e80000000a2278e0e535af1fd8000000117181b1209e05dc6 <|
  consChunk 288 0x8000000026037b7d728f2316800000003c38bc5bbfba87df8000000071f0168e376c2ace <|
  consChunk 288 0x800000000af5cd44940bcf5c80000000150a1b5496ea09b9800000000b03c93a8c8963e1 <|
  consChunk 288 0x800000000f1c23c8997f096880000000001cbcaed9a259a7800000000d5cff0d8676847e <|
  consChunk 288 0x8000000004dd9419bd918d938000000005e0841ec830f731800000000233b6769d4a7627 <|
  consChunk 288 0x800000000034af45bf8be5398000000006ba7cf461c389908000000000531a6b989d906b <|
  consChunk 288 0x8000000000000ab78c7b2a7980000000002bda303e0ddb12800000000457383867d2750e <|
  0x800000000025bd796513b6de800000000024d8d8a0446a918000000000000002c3f340cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4849` pass. -/
theorem node4849_first : firstCheck 4849 node4849 = true := by
  cega

/-- The fields `13` to `24` of the node `4849` pass. -/
theorem node4849_second : fieldsCheck 13 12 4849 node4849 = true := by
  cega

/-- The stored value of the node `4850`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4850 : ℕ :=
  consChunk 288 0x7ffffffffffe801b71c448307ffffffffffcdcae312fee44800000000002689118726098 <|
  consChunk 288 0x7fffffffffff6668217f823380000000000118d425ac232580000000000107bbf30320a9 <|
  consChunk 288 0x80000000000070e7659fc3d77fffffffffffc9da6270706b800000000000a309af7f6485 <|
  consChunk 288 0x7fffffffffffe8006bdccef380000000000057d718b6cd5b7fffffffffffb24f363187fd <|
  consChunk 288 0x800000000000320619843723800000000000220e4686920e7fffffffffffda38838a214d <|
  consChunk 288 0x8000000000000d9e2a15bd9c7fffffffffffd1f6b24605997ffffffffffffdf208325d82 <|
  consChunk 288 0x80000000000007156fe3dde67fffffffffffed05f8d7d442800000000000157ad96cb216 <|
  consChunk 288 0x8000000000000d0904993e087fffffffffffff00be25ce3e80000000000024d84c0188ad <|
  consChunk 288 0x8000000f62c69717e457fd3880000007f5517992ae1da4ac7ffffffffffff95faee0bca2 <|
  consChunk 288 0x800000020a80ddc4a255cec4800000026227b9aced145cea80000005bcd213b93e3ace61 <|
  consChunk 288 0x800000001afc8dcaa8ee081e80000000a433b476f35968a1800000011cb282309ee92b2e <|
  consChunk 288 0x80000000263ed07056b0a704800000003d63b132abe6ddd48000000073b9b3d43ae68f71 <|
  consChunk 288 0x800000000b291213032de45a80000000157148802a77f85a800000000b55f2613bd3e207 <|
  consChunk 288 0x800000000f4c0b38b249daab80000000001c6ef4accd2957800000000d8e8def77d1ba23 <|
  consChunk 288 0x8000000004f391e0fa0ee1cf8000000005fe421345efae7180000000023c52eb6d3cf2a0 <|
  consChunk 288 0x8000000000353506f34d03ce8000000006cb004210ba7166800000000050f8403ec4b041 <|
  consChunk 288 0x8000000000000afa18dd3fdf80000000002bd02910fb73ac8000000004700057e1f51bb4 <|
  0x800000000025d50df0649ed9800000000024e8585209cd588000000000000002c99eecab

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4850` pass. -/
theorem node4850_first : firstCheck 4850 node4850 = true := by
  cega

/-- The fields `13` to `24` of the node `4850` pass. -/
theorem node4850_second : fieldsCheck 13 12 4850 node4850 = true := by
  cega

/-- The stored value of the node `4851`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4851 : ℕ :=
  consChunk 288 0x7ffffffffffe7b4032fb65087ffffffffffcd5f2ce3d95128000000000026dd407433690 <|
  consChunk 288 0x7fffffffffff64745eeb1c8f8000000000011b7f833ea9e58000000000010af4305fff28 <|
  consChunk 288 0x80000000000071c5cc417a777fffffffffffc9a85ddab0b9800000000000a51f1405afa1 <|
  consChunk 288 0x7fffffffffffe826c3449c4d80000000000058909da7780c7fffffffffffb0e38b09c03f <|
  consChunk 288 0x80000000000032f323848fda8000000000002265232d3c707fffffffffffd9a3b77f55e2 <|
  consChunk 288 0x8000000000000d61ac9c42087fffffffffffd1c05a5e706e7ffffffffffffde92341f105 <|
  consChunk 288 0x80000000000006e9d93378f57fffffffffffec77b886517480000000000015cf7f7cc2f6 <|
  consChunk 288 0x8000000000000d18313fe9c17fffffffffffff3da435ec048000000000002528678db98a <|
  consChunk 288 0x8000000f892007820bc4294c80000007fa55e18d0168cfb47ffffffffffff9345f231a0f <|
  consChunk 288 0x80000002117d010a149354a6800000026d43148ef8aa9dcc80000005dacbc19f4da1f6b9 <|
  consChunk 288 0x800000001b82be82bb84ed2f80000000a677c8106cae3b528000000122d3b0a5dfdd2d79 <|
  consChunk 288 0x8000000026853539bcb24030800000003ea7703cbdfbd4948000000075bbd6b1bdeba405 <|
  consChunk 288 0x800000000b61b08359e389868000000015e1b27e06400aa0800000000bb0ab8dd1472bfb <|
  consChunk 288 0x800000000f834d67274ffb3380000000001c263c22e01b85800000000dc39cffa4b37e99 <|
  consChunk 288 0x80000000050b581d72ae4f9180000000061e7b28bdca917e800000000246ad3ba45668a7 <|
  consChunk 288 0x800000000035c84b4de4db6d8000000006dd766cf46aae6080000000004f0608af352902 <|
  consChunk 288 0x8000000000000b3e56aeabeb80000000002bae803d64b3ab80000000048ab14c3141a69f <|
  0x800000000025ea14011cc8f2800000000024f51dcf2e5e0d8000000000000002cf1e6fb4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4851` pass. -/
theorem node4851_first : firstCheck 4851 node4851 = true := by
  cega

/-- The fields `13` to `24` of the node `4851` pass. -/
theorem node4851_second : fieldsCheck 13 12 4851 node4851 = true := by
  cega

/-- The stored value of the node `4852`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4852 : ℕ :=
  consChunk 288 0x7ffffffffffe760e5a7ef6647ffffffffffccecf9fea0fd2800000000002734366a114d1 <|
  consChunk 288 0x7fffffffffff62584d54206a8000000000011e5594bc9bf58000000000010e5fe28c50ad <|
  consChunk 288 0x80000000000072bc011678227fffffffffffc96b3198e47b800000000000a74a109f6821 <|
  consChunk 288 0x7fffffffffffe84554a62bf880000000000059502ded3f467fffffffffffaf6525dbe83a <|
  consChunk 288 0x80000000000033e47ea5536080000000000022c2d821f6bd7fffffffffffd8fefe659d1b <|
  consChunk 288 0x8000000000000d28d4b294057fffffffffffd184215318207ffffffffffffddd0c97de37 <|
  consChunk 288 0x80000000000006bff22d556e7fffffffffffebdf930da1908000000000001629244b12e9 <|
  consChunk 288 0x8000000000000d3043b0d1d27fffffffffffff7f38c9d9e380000000000025782f765b14 <|
  consChunk 288 0x8000000fb5970ac72c6242688000000800f346f8cc4d7eec7ffffffffffff90cf44f5cc3 <|
  consChunk 288 0x800000021960641688acefa18000000279795c0daad874fc80000005fb9cb8c0a1850179 <|
  consChunk 288 0x800000001c1a8011e1c50d7280000000a8f98239f8ab7fad8000000129849a69b35f8896 <|
  consChunk 288 0x8000000026d843bce380d0b4800000004005c63ce3b406df8000000077fa9ca4d0b49238 <|
  consChunk 288 0x800000000ba00d4fc687774380000000165bcdc022c1bafc800000000c1461f3ba4c26d4 <|
  consChunk 288 0x800000000fc29e5911ecc8e380000000001be25f1d37eb62800000000dfc9c6c7d9da0fd <|
  consChunk 288 0x800000000524fcea767da5eb80000000064157b6afed665b800000000252d7c66f510af1 <|
  consChunk 288 0x8000000000366b446bf8f1408000000006f23e1f0e742f7e80000000004d467f6e833291 <|
  consChunk 288 0x8000000000000b8457fb473080000000002b74a8b3d7ddce8000000004a750748b069640 <|
  0x800000000025fc6f9c4bd40b800000000024ff0c5388dc918000000000000002d4710ee1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4852` pass. -/
theorem node4852_first : firstCheck 4852 node4852 = true := by
  cega

/-- The fields `13` to `24` of the node `4852` pass. -/
theorem node4852_second : fieldsCheck 13 12 4852 node4852 = true := by
  cega

/-- The stored value of the node `4853`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4853 : ℕ :=
  consChunk 288 0x7ffffffffffe707ad8a63cd57ffffffffffcc732596dc71780000000000278ea23aebab5 <|
  consChunk 288 0x7fffffffffff600f1b42e3d9800000000001215d1ae3b03c8000000000011206174b2715 <|
  consChunk 288 0x80000000000073cd52cbce417fffffffffffc921022934cb800000000000a98e23c93c0f <|
  consChunk 288 0x7fffffffffffe85adfc748988000000000005a17a0a44d817fffffffffffadd20ca51761 <|
  consChunk 288 0x80000000000034daeedc9bec8000000000002328653f21f97fffffffffffd8491b40654a <|
  consChunk 288 0x8000000000000cf4618608907fffffffffffd140aa6818987ffffffffffffdcdb013d5c7 <|
  consChunk 288 0x800000000000069819551a3e7fffffffffffeb3d2bbd410e8000000000001688632afe12 <|
  consChunk 288 0x8000000000000d51e708e9267fffffffffffffc56089aaaa80000000000025c87216e7c6 <|
  consChunk 288 0x8000000fe8c8b17e58999b10800000080968ef045382a4ac7ffffffffffff8e9848ead9e <|
  consChunk 288 0x80000002223f64112795fc588000000286e002dc31c2c159800000061f76d17ab8d176b6 <|
  consChunk 288 0x800000001cc525a3fcd9110180000000abbede9a6325beab8000000130ce692108d4f88d <|
  consChunk 288 0x800000002739a8fd71eaec5080000000418092735c41b0e7800000007a7a39ee08994bf0 <|
  consChunk 288 0x800000000be48f5cf5e94afb8000000016e011050326d07b800000000c81809fe77cbdde <|
  consChunk 288 0x80000000100ab5e0bdf0e34e80000000001ba34e00afe618800000000e3a05ca9064074e <|
  consChunk 288 0x80000000054097e6c2acb42a80000000066700e4679ff54f800000000260e31ff1ef25d1 <|
  consChunk 288 0x800000000037201f66cbfacb800000000709bbceb757ca3580000000004bbc03e03a3a32 <|
  consChunk 288 0x8000000000000bcc2fe5fd6c80000000002b22898eb570288000000004c5e2216579e1e8 <|
  0x8000000000260c040560400180000000002506070887e29e8000000000000002d993c548

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4853` pass. -/
theorem node4853_first : firstCheck 4853 node4853 = true := by
  cega

/-- The fields `13` to `24` of the node `4853` pass. -/
theorem node4853_second : fieldsCheck 13 12 4853 node4853 = true := by
  cega

/-- The stored value of the node `4854`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4854 : ℕ :=
  consChunk 288 0x7ffffffffffe6a7a0aca2c7e7ffffffffffcbf079191834d8000000000027ed3f6e8b9c7 <|
  consChunk 288 0x7fffffffffff5d93bc9805cb800000000001249d385c585180000000000115ee3cd88ace <|
  consChunk 288 0x80000000000074fd36ec85d27fffffffffffc8c7dce951d6800000000000abef03042604 <|
  consChunk 288 0x7fffffffffffe8661ab7aaab8000000000005ae8eba035f17fffffffffffac282a2a3f71 <|
  consChunk 288 0x80000000000035d74b5d05af8000000000002396d7e466577fffffffffffd780c8840a2d <|
  consChunk 288 0x8000000000000cc5147bfae47fffffffffffd0f486abe99e7ffffffffffffdbafada5d1a <|
  consChunk 288 0x8000000000000672ae4c0b557fffffffffffea902451184780000000000016eddfec79c7 <|
  consChunk 288 0x8000000000000d7dc518d96b800000000000000ffe3b03b8800000000000261a10e24df0 <|
  consChunk 288 0x800000102357ec3f769a9bbc8000000813f99a0098cd63a67ffffffffffff8ca1ec86cfc <|
  consChunk 288 0x800000022c2f06fb997251a080000002958d138cb6fe25f280000006468d074ce2b54d7e <|
  consChunk 288 0x800000001d840828e0ccc0d480000000aece188cf41eb7718000000138ba74b56c09a5ff <|
  consChunk 288 0x8000000027ab245edf98b564800000004319c59332e54be9800000007d3ef66c7b56d866 <|
  consChunk 288 0x800000000c2f9f61f0be94eb80000000176ef50eea946934800000000cf86fcd8c91b6f7 <|
  consChunk 288 0x80000000105c4ee8e3a9a11a80000000001b690efb0e4254800000000e7c5c341783b89e <|
  consChunk 288 0x80000000055e423c2c9dcd1c80000000068fa08359994b29800000000270ddf7ec89a533 <|
  consChunk 288 0x800000000037e8ffebcda082800000000724596bae2eac3180000000004a68987598edbc <|
  consChunk 288 0x8000000000000c15f2b3cb4f80000000002ab882f1bf14538000000004e6699e492c0cf2 <|
  0x80000000002618b43cd73fae80000000002509f0be9fad628000000000000002de959880

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4854` pass. -/
theorem node4854_first : firstCheck 4854 node4854 = true := by
  cega

/-- The fields `13` to `24` of the node `4854` pass. -/
theorem node4854_second : fieldsCheck 13 12 4854 node4854 = true := by
  cega

/-- The stored value of the node `4855`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4855 : ℕ :=
  consChunk 288 0x7ffffffffffe63ffbb791be57ffffffffffcb63ac296fb47800000000002850d682d0ab9 <|
  consChunk 288 0x7fffffffffff5ae0ea16f8fd800000000001281d72b4cac58000000000011a202255ad68 <|
  consChunk 288 0x800000000000764f4a6ebda77fffffffffffc85db80f8a1a800000000000ae709c367e06 <|
  consChunk 288 0x7fffffffffffe865b1f01c168000000000005bc6245297fd7fffffffffffaa654cc65bb7 <|
  consChunk 288 0x80000000000036da7fda47d5800000000000240f4a9e78107fffffffffffd6a4b780acea <|
  consChunk 288 0x8000000000000c9bb10b39037fffffffffffd09e3519d3717ffffffffffffda4dbb3e1fc <|
  consChunk 288 0x8000000000000650111e28cc7fffffffffffe9d81c06f956800000000000175a46a93b30 <|
  consChunk 288 0x8000000000000db486033763800000000000005ef2cf8e49800000000000266e00902da9 <|
  consChunk 288 0x8000001065ed34890b3782688000000820eb773cbac9340e7ffffffffffff8aecaab10dd <|
  consChunk 288 0x800000023744ee2a094ddd0380000002a5971eec80580f178000000671134d4f5ae515e6 <|
  consChunk 288 0x800000001e58850149022bb280000000b22da7ac6d7983f28000000141523a33f327d579 <|
  consChunk 288 0x80000000282e86aa6d9e44b58000000044d36046b0f57a5d80000000804d29b5afb5019c <|
  consChunk 288 0x800000000c81a787a86a5cf6800000001808f431bbecf20f800000000d799419d01e2140 <|
  consChunk 288 0x8000000010b826a6fc0da0c580000000001b33bd5b90e91b800000000ec42c50792cc07c <|
  consChunk 288 0x80000000057e169ea00887cf8000000006bb60e6721c5501800000000282d4fb34ea31d6 <|
  consChunk 288 0x800000000038c7fde2b6e39180000000074285f92485c1018000000000494de2aa689c28 <|
  consChunk 288 0x8000000000000c61b5d65d3080000000002a376fd91ab128800000000508e93aa11c37a3 <|
  0x8000000000262262c9c37dc68000000000250aabe41302438000000000000002e36b95d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4855` pass. -/
theorem node4855_first : firstCheck 4855 node4855 = true := by
  cega

/-- The fields `13` to `24` of the node `4855` pass. -/
theorem node4855_second : fieldsCheck 13 12 4855 node4855 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
