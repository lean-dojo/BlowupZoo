/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0564
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4608` to `4615` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4608` to `4615`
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

* `node4608` to `node4615`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4608_first`, `_second` to `node4615_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4608`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4608 : ℕ :=
  consChunk 288 0x7ffffffffffff9c888dfb46f7ffffffffffff5fe4b4f24d28000000000000a892f65a3ef <|
  consChunk 288 0x7ffffffffffffd2d20b57dba800000000000023fb4610ae380000000000002c8d3b258ac <|
  consChunk 288 0x8000000000000102174c49e97fffffffffffff67b517c98380000000000002195f9bd380 <|
  consChunk 288 0x7fffffffffffff79ee72a4658000000000000116c23d8aee7fffffffffffff166b784fc5 <|
  consChunk 288 0x800000000000003fdc59c7278000000000000086a6efaec97fffffffffffff4a504c60c2 <|
  consChunk 288 0x800000000000002bfbf56bc87fffffffffffffac0a696d6f800000000000000551433afa <|
  consChunk 288 0x800000000000000fafaa1b517fffffffffffff713285b8668000000000000083ffacbed3 <|
  consChunk 288 0x7ffffffffffffffe1c8f8a037ffffffffffffffcfb949dee800000000000004975d71b0d <|
  consChunk 288 0x80000002e3b2d60eeae2f13a80000002cb84e9320b86d4bd7ffffffffffffff873baac12 <|
  consChunk 288 0x8000000080d6b2364478183180000000ff82384f9d6fc8eb800000021d9d3743a44aca6e <|
  consChunk 288 0x80000000065a7e64457bec2680000000409a29bf15dfb30f800000005fc7583a972307ea <|
  consChunk 288 0x800000000ba800d11153a85480000000131ec4b366df8bc680000000235e6c0846817968 <|
  consChunk 288 0x8000000003d3c3db7bdb205f80000000075aa4ea68b75e02800000000452e83ae4b3d19b <|
  consChunk 288 0x80000000036e353a4bcd15bc800000000034a6c9278348a98000000005057803a5a0dacc <|
  consChunk 288 0x8000000002452a2dedccc30e8000000001fe459e8af73a178000000000a50701e8ad4a35 <|
  consChunk 288 0x800000000019f2ee5123ad278000000002833cf2174bfd0f800000000025cad5a1003eab <|
  consChunk 288 0x80000000000000089cf4a53e80000000000a1064ba0787df8000000000dca078d7c5a107 <|
  0x800000000009a85f15a173e2800000000009b10aa6ef61aa80000000000000001703ab55

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4608` pass. -/
theorem node4608_first : firstCheck 4608 node4608 = true := by
  cega

/-- The fields `13` to `24` of the node `4608` pass. -/
theorem node4608_second : fieldsCheck 13 12 4608 node4608 = true := by
  cega

/-- The stored value of the node `4609`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4609 : ℕ :=
  consChunk 288 0x7ffffffffffff9bee6eee4f77ffffffffffff5e039f451988000000000000ab0d23440b5 <|
  consChunk 288 0x7ffffffffffffd256b4e97fe800000000000024558fa259c80000000000002ca81e58ac7 <|
  consChunk 288 0x80000000000001023c70bc827fffffffffffff6769977d1d800000000000021b66906bbd <|
  consChunk 288 0x7fffffffffffff79ca4afbcc800000000000011a337355397fffffffffffff12af1c14e3 <|
  consChunk 288 0x800000000000003f15b513b78000000000000087b415e71b7fffffffffffff4abfb1199b <|
  consChunk 288 0x800000000000002dc8f713387fffffffffffffaa23aa31f68000000000000005e0a9446e <|
  consChunk 288 0x800000000000000ff0e845df7fffffffffffff6fac04124a800000000000008581f425a2 <|
  consChunk 288 0x7ffffffffffffffeaf5bd2d67ffffffffffffffd8910b0ae8000000000000047a2821efc <|
  consChunk 288 0x80000002e4c30e97690bee2780000002c98f6068fbcf97637ffffffffffffff872b4acd1 <|
  consChunk 288 0x80000000810825b12de637c680000000ffdaabbbd7e8873f800000021f0fd69c24145ea1 <|
  consChunk 288 0x80000000065b7363e00a69f88000000040c00182dcbc67b680000000601d36ce4057210d <|
  consChunk 288 0x800000000bb7790e75a43c1380000000132dabc8158be46f80000000235d1a762d69e3a9 <|
  consChunk 288 0x8000000003d671de533606708000000007591fdf3abd161b8000000004579829e37fb412 <|
  consChunk 288 0x8000000003702a619d30a1f7800000000034964802d6ec228000000005034c1df7b2f9f1 <|
  consChunk 288 0x80000000024a263c9d4586058000000001ff87656df0a4418000000000a6de012c1d59c6 <|
  consChunk 288 0x80000000001a659a227ebdac8000000002818ae0900346f1800000000025aad478aebb8c <|
  consChunk 288 0x8000000000000008c7642c6e800000000009dc6f1800d7b98000000000dbc39c8678ddeb <|
  0x800000000009b715fb3a1a1b800000000009bfda68620a51800000000000000017405cdb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4609` pass. -/
theorem node4609_first : firstCheck 4609 node4609 = true := by
  cega

/-- The fields `13` to `24` of the node `4609` pass. -/
theorem node4609_second : fieldsCheck 13 12 4609 node4609 = true := by
  cega

/-- The stored value of the node `4610`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4610 : ℕ :=
  consChunk 288 0x7ffffffffffff9b59a90962c7ffffffffffff5c243a4e5ab8000000000000ad87e325881 <|
  consChunk 288 0x7ffffffffffffd1dceb22389800000000000024ae44ed25e80000000000002cbf0889fe6 <|
  consChunk 288 0x80000000000001024fa818497fffffffffffff672a8b7014800000000000021d44d573f7 <|
  consChunk 288 0x7fffffffffffff79b96415c7800000000000011d9582a2d27fffffffffffff0ef07c029a <|
  consChunk 288 0x800000000000003e4f61371e8000000000000088ba8e78a47fffffffffffff4b4337e420 <|
  consChunk 288 0x800000000000002f9abf63647fffffffffffffa835e13b6a80000000000000067aa64de0 <|
  consChunk 288 0x8000000000000010370b13707fffffffffffff6e3a345d82800000000000008700f3506a <|
  consChunk 288 0x7fffffffffffffff54aab9bb7ffffffffffffffe12548baf8000000000000045bf05940d <|
  consChunk 288 0x80000002e5e373a051413d3d80000002c7a78502010ad2377ffffffffffffff87ad1cc39 <|
  consChunk 288 0x80000000813b6acf1ddebae98000000100347fb49aab218f80000002208868b230b3f293 <|
  consChunk 288 0x80000000065c6b112e024a088000000040e6079d644b9fd8800000006074ae5b10a70d29 <|
  consChunk 288 0x800000000bc70fb81931fa8480000000133d3667f69c51fd80000000235c17c69f7d6714 <|
  consChunk 288 0x8000000003d92cdb228ae03380000000075784252d3a6a1480000000045c30b01db647a5 <|
  consChunk 288 0x80000000037246adcec362118000000000347f0e5f2f5aa980000000050137597db7551e <|
  consChunk 288 0x80000000024f0b36fd1cad6d800000000200d07bd413841d8000000000a8d1ad1584e2fa <|
  consChunk 288 0x80000000001ada38001fae9580000000027fcca533b385bb80000000002592ca9682ecbc <|
  consChunk 288 0x8000000000000008f2b17582800000000009a54d5735df118000000000daefa627367883 <|
  0x800000000009c5d6d83e3ec8800000000009ceb468d22aa08000000000000000177d91c1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4610` pass. -/
theorem node4610_first : firstCheck 4610 node4610 = true := by
  cega

/-- The fields `13` to `24` of the node `4610` pass. -/
theorem node4610_second : fieldsCheck 13 12 4610 node4610 = true := by
  cega

/-- The stored value of the node `4611`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4611 : ℕ :=
  consChunk 288 0x7ffffffffffff9aca4769d7d7ffffffffffff5a46847d5908000000000000b00336e5520 <|
  consChunk 288 0x7ffffffffffffd164af47ad380000000000002505686dd4280000000000002cd1f5f2723 <|
  consChunk 288 0x8000000000000102515e25cc7fffffffffffff66f7e57f8c800000000000021efa43b673 <|
  consChunk 288 0x7fffffffffffff79bbe39f5f8000000000000120e82260c27fffffffffffff0b2f621fc3 <|
  consChunk 288 0x800000000000003d89fa4cf58000000000000089ba2d43e57fffffffffffff4bda8fcffa <|
  consChunk 288 0x800000000000003171003cdd7fffffffffffffa64108c5dc80000000000000071f8029fb <|
  consChunk 288 0x800000000000001081d38d837fffffffffffff6cdd9facb480000000000000887c8e0588 <|
  consChunk 288 0x80000000000000000cd7d9337ffffffffffffffe96bfc5178000000000000043cbe8df1d <|
  consChunk 288 0x80000002e7142e72647ecc6180000002c5cd875b85d81d017ffffffffffffff88c222a27 <|
  consChunk 288 0x8000000081708bf3fe90640880000001008fbc30b7b6eab7800000022206f4abbac75c7d <|
  consChunk 288 0x80000000065d65eb770aebf080000000410c3f00487a9b818000000060cdc4be9458d021 <|
  consChunk 288 0x800000000bd6c3d9a02fcc6180000000134d680f28d4164380000000235b68486bcd44db <|
  consChunk 288 0x8000000003dbf4a06d830a3c800000000755d3c6e25f7802800000000460b1c18e086546 <|
  consChunk 288 0x8000000003748b121d80a8eb800000000034611687c258e58000000004ff3b01fd3a9d16 <|
  consChunk 288 0x800000000253d7141260bb838000000002022101a1af8fc78000000000aae22e2b99da62 <|
  consChunk 288 0x80000000001b50333692ae7080000000027e03be3d488f128000000000258309dc2e2058 <|
  consChunk 288 0x80000000000000091ee1850d8000000000096b3235439c818000000000da254f91acafde <|
  0x800000000009d4a1a712053d800000000009dd98a32880b4800000000000000017bb4ab3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4611` pass. -/
theorem node4611_first : firstCheck 4611 node4611 = true := by
  cega

/-- The fields `13` to `24` of the node `4611` pass. -/
theorem node4611_second : fieldsCheck 13 12 4611 node4611 = true := by
  cega

/-- The stored value of the node `4612`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4612 : ℕ :=
  consChunk 288 0x7ffffffffffff9a4055aa2067ffffffffffff586a7c2a9ff8000000000000b27f1f0e001 <|
  consChunk 288 0x7ffffffffffffd0ee0328e858000000000000255afc2b14580000000000002ce0e251815 <|
  consChunk 288 0x800000000000010241f747277fffffffffffff66d19a2dcd800000000000022086ab7b75 <|
  consChunk 288 0x7fffffffffffff79d1f36a5c80000000000001242b022c927fffffffffffff076ba1b8d2 <|
  consChunk 288 0x800000000000003cc617cbcc800000000000008ab2c73d497fffffffffffff4c856a743e <|
  consChunk 288 0x80000000000000334b62d63c7fffffffffffffa4451fcbe38000000000000007cf77865b <|
  consChunk 288 0x8000000000000010d1019eac7fffffffffffff6b96cf6a578000000000000089f4a92ec8 <|
  consChunk 288 0x8000000000000000d838db307fffffffffffffff15b49fe58000000000000041c9b78c4b <|
  consChunk 288 0x80000002e85553be229fb32280000002c4017fb9b2a107967ffffffffffffff8a6ada94f <|
  consChunk 288 0x8000000081a79010a7b06cb08000000100ec64ed5bd9a20480000002238b7705ba6b1995 <|
  consChunk 288 0x80000000065e6438485aea30800000004132a837e9d34ee38000000061287beda52aabd4 <|
  consChunk 288 0x800000000be693aa70a6c31980000000135e43493f86b94980000000235b0f247a59a9c8 <|
  consChunk 288 0x8000000003dec8fb2361480880000000075410567fb6b39e8000000004651b1f04399287 <|
  consChunk 288 0x800000000376f85c2082f9aa8000000000343c5eae6deee98000000004fd583cc9abb6c8 <|
  consChunk 288 0x80000000025887ad683c04768000000002037916d003ebeb8000000000ad0f8c388d93db <|
  consChunk 288 0x80000000001bc6eb3a71be9380000000027c31976411dc678000000000257be248ca8516 <|
  consChunk 288 0x80000000000000094bf980638000000000092e5babd13eea8000000000d9655e32c2a9b2 <|
  0x800000000009e376636adaed800000000009ec87139d1ca0800000000000000017f9885a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4612` pass. -/
theorem node4612_first : firstCheck 4612 node4612 = true := by
  cega

/-- The fields `13` to `24` of the node `4612` pass. -/
theorem node4612_second : fieldsCheck 13 12 4612 node4612 = true := by
  cega

/-- The stored value of the node `4613`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4613 : ℕ :=
  consChunk 288 0x7ffffffffffff99bbe16e4297ffffffffffff56902113b608000000000000b4fb9a504b6 <|
  consChunk 288 0x7ffffffffffffd078ea71081800000000000025af00569b980000000000002cebc784811 <|
  consChunk 288 0x800000000000010221bde55e7fffffffffffff66b7a7d2158000000000000221e9c15a15 <|
  consChunk 288 0x7fffffffffffff79fbca008280000000000001275dbc8a2f7fffffffffffff03a527e997 <|
  consChunk 288 0x800000000000003c04428742800000000000008ba433e0c37fffffffffffff4d4387b866 <|
  consChunk 288 0x8000000000000035297fb5c77fffffffffffffa2422f076c80000000000000088ac25749 <|
  consChunk 288 0x800000000000001124591ad17fffffffffffff6a6653de84800000000000008b692c2a25 <|
  consChunk 288 0x8000000000000001b71c737e7fffffffffffffff8e9d194c800000000000003fb8fe0c70 <|
  consChunk 288 0x80000002e9a6de383a24931e80000002c2436a677939f2257ffffffffffffff8ca6fe1f6 <|
  consChunk 288 0x8000000081e078d92b7fe7ec80000001014a76957410e9a8800000022515dcb68611749a <|
  consChunk 288 0x80000000065f65eaefe3640d800000004159407d9ab5d77f800000006184d08a30c588b8 <|
  consChunk 288 0x800000000bf67c4cd6d4933480000000136fc948429c982680000000235b0dcd9cc8bdb1 <|
  consChunk 288 0x8000000003e1a9b104e8921e8000000007523accfa96f09b8000000004696c3e3f5b7f65 <|
  consChunk 288 0x8000000003798f218531e79d80000000003410ebb78ad1398000000004fb8ff1d293e08b <|
  consChunk 288 0x80000000025d1ab18e6e0a79800000000204d8d6b55ad81d8000000000af59a42024a7f5 <|
  consChunk 288 0x80000000001c3db7255d460d80000000027a577ea06d5ab68000000000257da15f908c61 <|
  consChunk 288 0x800000000000000979feae87800000000008ef13b230a4ed8000000000d8b09d9ed128e4 <|
  0x800000000009f25509a52f74800000000009fb7fb70cf23f800000000000000018384b5c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4613` pass. -/
theorem node4613_first : firstCheck 4613 node4613 = true := by
  cega

/-- The fields `13` to `24` of the node `4613` pass. -/
theorem node4613_second : fieldsCheck 13 12 4613 node4613 = true := by
  cega

/-- The stored value of the node `4614`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4614 : ℕ :=
  consChunk 288 0x7ffffffffffff993cfb7a7c57ffffffffffff54b77569fc48000000000000b778a47a7f6 <|
  consChunk 288 0x7ffffffffffffd0056b91c27800000000000026017258f9280000000000002cf29c8963b <|
  consChunk 288 0x8000000000000101f0d5ab4a7fffffffffffff66aa1b7cab80000000000002232310fbbc <|
  consChunk 288 0x7fffffffffffff7a39b064e7800000000000012a7fcd65627ffffffffffffeffdc06dd7d <|
  consChunk 288 0x800000000000003b44edcfc8800000000000008c8e4e1d097fffffffffffff4e14bdd448 <|
  consChunk 288 0x80000000000000370ad94cd87fffffffffffffa0384c716d8000000000000009518824b3 <|
  consChunk 288 0x80000000000000117ba514c07fffffffffffff694cc89437800000000000008cda019767 <|
  consChunk 288 0x8000000000000002a9c99325800000000000000000ee58c6800000000000003d9a474be9 <|
  consChunk 288 0x80000002eb08aebb2cd936d280000002c09329bdf706f15e7ffffffffffffff8f7556693 <|
  consChunk 288 0x80000000821b421c7d2bd6bc8000000101a9e57350df36a58000000226a601a1180f2598 <|
  consChunk 288 0x8000000006606a9e25e297ca8000000041800183b71190418000000061e2b99a26aa722c <|
  consChunk 288 0x800000000c0679c83989c82f800000001381f9c21706e8b080000000235b63d0a2115b9f <|
  consChunk 288 0x8000000003e4967c541a99d5800000000750538c0f9b429580000000046da44478dece9f <|
  consChunk 288 0x80000000037c4fb7e4193916800000000033decbb52afa318000000004f9e2c297fbf97d <|
  consChunk 288 0x8000000002618da4c98a841e800000000206405430aea0d78000000000b1c0221b4bb3f1 <|
  consChunk 288 0x80000000001cb3e9cb1b4067800000000278769ee0783cf48000000000258891c4173ad0 <|
  consChunk 288 0x8000000000000009a8f67919800000000008adb01e7d46d78000000000d807db96505c6a <|
  0x80000000000a013d95fc205180000000000a0a828a315d41800000000000000018779458

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4614` pass. -/
theorem node4614_first : firstCheck 4614 node4614 = true := by
  cega

/-- The fields `13` to `24` of the node `4614` pass. -/
theorem node4614_second : fieldsCheck 13 12 4614 node4614 = true := by
  cega

/-- The stored value of the node `4615`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4615 : ℕ :=
  consChunk 288 0x7ffffffffffff98c3b80cdbc7ffffffffffff52e07e2e61b8000000000000b9f63628752 <|
  consChunk 288 0x7ffffffffffffcf93900af41800000000000026524c85c7980000000000002cf5552d19a <|
  consChunk 288 0x8000000000000101af37bac77fffffffffffff66a9125b18800000000000022431f91f69 <|
  consChunk 288 0x7fffffffffffff7a8c039231800000000000012d908f342d7ffffffffffffefc1078fb0a <|
  consChunk 288 0x800000000000003a88755f0f800000000000008d70f485367fffffffffffff4ef8fb8ef4 <|
  consChunk 288 0x8000000000000038eeda89d47fffffffffffff9e279c60f8800000000000000a23e1172d <|
  consChunk 288 0x8000000000000011d6b8b5f97fffffffffffff684ad57b8f800000000000008e47177405 <|
  consChunk 288 0x8000000000000003b07f055880000000000000006c29bc06800000000000003b6e1bb5de <|
  consChunk 288 0x80000002ec7a91d4179367b280000002bef08d8e6ce812e67ffffffffffffff92d3afcff <|
  consChunk 288 0x800000008257e25ce006d23780000001020a9dec013cf1f080000002283bb29f711951a9 <|
  consChunk 288 0x80000000066171a0c23e281b8000000041a6e202d7bea043800000006242296b3ff2c9c2 <|
  consChunk 288 0x800000000c16873f28a3348e800000001394d31b048139ce80000000235c0f0c49abb187 <|
  consChunk 288 0x8000000003e78f09bee995b280000000074e5a813222c7fe800000000471c21428bed5ae <|
  consChunk 288 0x80000000037f3a383ecac05f800000000033a6178f9776538000000004f851106bdd11cc <|
  consChunk 288 0x800000000265ddf0196cc247800000000207af978eb0850a8000000000b44281b80c728f <|
  consChunk 288 0x80000000001d28d5a013d56780000000027690014c4f4d568000000000259cfafde4a24a <|
  consChunk 288 0x8000000000000009d8e66d538000000000086a918aaf17808000000000d76be64064adeb <|
  0x80000000000a103003da86ab80000000000a198f88f105bb800000000000000018b763ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4615` pass. -/
theorem node4615_first : firstCheck 4615 node4615 = true := by
  cega

/-- The fields `13` to `24` of the node `4615` pass. -/
theorem node4615_second : fieldsCheck 13 12 4615 node4615 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
