/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0437
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3592` to `3599` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3592` to `3599`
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

* `node3592` to `node3599`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3592_first`, `_second` to `node3599_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3592`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3592 : ℕ :=
  consChunk 288 0x80000000000005655b06eecf8000000000000656b77192ed7ffffffffffff99cd304833b <|
  consChunk 288 0x8000000000000233dae588127ffffffffffffd2106e688b27ffffffffffffc13e3977ba6 <|
  consChunk 288 0x7ffffffffffffe88385450e880000000000000942b553e5a7ffffffffffffe4fa96c88a4 <|
  consChunk 288 0x800000000000006e6b87ab997fffffffffffff2a21c3b4c1800000000000012c12bd4391 <|
  consChunk 288 0x7fffffffffffff7d9390ad557fffffffffffff85fad2047380000000000000929109fdbb <|
  consChunk 288 0x7fffffffffffffcd0375a08f8000000000000078bdd5c919800000000000001bb056cdd4 <|
  consChunk 288 0x7ffffffffffffff80cb2685c8000000000000057db9b48947fffffffffffffb796813d34 <|
  consChunk 288 0x7fffffffffffffbc1a3c51897ffffffffffffff85c3e09b77fffffffffffffa43d96c9fc <|
  consChunk 288 0x800000064cecdef7d2610c28800000067d13a3e01914f9ba800000000000000ca4df9a88 <|
  consChunk 288 0x80000001323ee7a53d140aaf8000000245a5995de2100cd580000004713100806891a229 <|
  consChunk 288 0x800000000c23e55f71bd08fe800000006b1ae5fb05e4d74780000000b3de7bc243776195 <|
  consChunk 288 0x8000000019f58a875b744b868000000033ae89c16da5588880000000513c0d15a8497fb2 <|
  consChunk 288 0x8000000009291549c49bf5d5800000000c3429c699e048ff80000000072a6f1b8210f679 <|
  consChunk 288 0x80000000084a0ab76d8358d38000000000afc49bdea14a118000000009f9d9c65c1b6b0f <|
  consChunk 288 0x800000000464a93d03204c128000000002d84e1aacda355f800000000193ad7535730336 <|
  consChunk 288 0x800000000012d4ff58f94c6d8000000004e1aeea5791b17280000000003257bc41837ca8 <|
  consChunk 288 0x800000000000000068288a638000000000274c74e86a4a1a8000000002c5bb9c4ede2cad <|
  0x80000000000c84e293dbc83180000000000c868c5243588a800000000000000003cd0466

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3592` pass. -/
theorem node3592_first : firstCheck 3592 node3592 = true := by
  cega

/-- The fields `13` to `24` of the node `3592` pass. -/
theorem node3592_second : fieldsCheck 13 12 3592 node3592 = true := by
  cega

/-- The stored value of the node `3593`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3593 : ℕ :=
  consChunk 288 0x800000000000055aa6f85dfe800000000000064843d482c17ffffffffffff9ac3648a682 <|
  consChunk 288 0x80000000000002308665ea4c7ffffffffffffd2504dc34e87ffffffffffffc1a4399b31b <|
  consChunk 288 0x7ffffffffffffe8b61ab88cc8000000000000092f42d42ce7ffffffffffffe52de536f63 <|
  consChunk 288 0x800000000000006e13bb04067fffffffffffff2b4980d93b8000000000000129e32097ef <|
  consChunk 288 0x7fffffffffffff7e4ea9a3f77fffffffffffff86df143ca58000000000000091f2c9fe9d <|
  consChunk 288 0x7fffffffffffffcdc4d434618000000000000077f21bd61e800000000000001bd39e60e4 <|
  consChunk 288 0x7ffffffffffffff8393a5b9d8000000000000056e3e2e12d7fffffffffffffb80ad2cd81 <|
  consChunk 288 0x7fffffffffffffbc50ee1b727ffffffffffffff8c166074d7fffffffffffffa4fdb8aaa2 <|
  consChunk 288 0x800000064d76e092bf1bb9b3800000067cc62a77e09a64ee800000000000000c44fa10a6 <|
  consChunk 288 0x80000001338354c630a4828f8000000247846f57fd6d3c5b8000000472fe4fd982255eed <|
  consChunk 288 0x800000000c23dd2013c4c2d9800000006b2aca954a6d925380000000b46c0165bdba289f <|
  consChunk 288 0x800000001a1ad78adeb50f7a8000000033cb91c11e69ba7080000000513537e4a94c2731 <|
  consChunk 288 0x80000000092c92222ea34901800000000c47ffb42c7770148000000007385ce42720ad18 <|
  consChunk 288 0x80000000084d3dbfe12db72a8000000000b216d9a3e6ed428000000009ffcbbba0c5527f <|
  consChunk 288 0x80000000045ffe44632b6fdb8000000002db60ffcde70d5c80000000018e21c3b1bdb2ef <|
  consChunk 288 0x8000000000125de2e5ad6b9e8000000004e510f17082c0878000000000325186b3f7c3ad <|
  consChunk 288 0x8000000000000000667fd5ed8000000000259a7d1d5a88f08000000002cb07bb77388195 <|
  0x80000000000c8276e5ee4f4a80000000000c8419dea0806b800000000000000003c12dd0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3593` pass. -/
theorem node3593_first : firstCheck 3593 node3593 = true := by
  cega

/-- The fields `13` to `24` of the node `3593` pass. -/
theorem node3593_second : fieldsCheck 13 12 3593 node3593 = true := by
  cega

/-- The stored value of the node `3594`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3594 : ℕ :=
  consChunk 288 0x800000000000054feb0635838000000000000639ce1a2cda7ffffffffffff9bb9983ceeb <|
  consChunk 288 0x800000000000022d2f641e897ffffffffffffd290b8668017ffffffffffffc20ae8567f6 <|
  consChunk 288 0x7ffffffffffffe8e8ad97e468000000000000091bdff2e787ffffffffffffe56116be379 <|
  consChunk 288 0x800000000000006db8c5cede7fffffffffffff2c76bb9e9e8000000000000127aec64543 <|
  consChunk 288 0x7fffffffffffff7f075ff76d7fffffffffffff87c503406c8000000000000091536835d0 <|
  consChunk 288 0x7fffffffffffffce8334a54f80000000000000772890e73a800000000000001bf39e22b5 <|
  consChunk 288 0x7ffffffffffffff862d0c1da8000000000000055eba27c1e7fffffffffffffb87e2dc5b2 <|
  consChunk 288 0x7fffffffffffffbc8b7dfbf97ffffffffffffff9234951557fffffffffffffa5c1f76c48 <|
  consChunk 288 0x800000064df7e51b50b88467800000067c70a8ff5b483d7d800000000000000be53149c0 <|
  consChunk 288 0x8000000134c7aee593bc6eb88000000249603de8a20784b58000000474c41ad521e98543 <|
  consChunk 288 0x800000000c23d29ede06e46b800000006b3afe9615ef83ca80000000b4fa6469d47716b2 <|
  consChunk 288 0x800000001a3fcb47aaa7f8bf8000000033e75045aa3659af80000000512d673e129ba3a7 <|
  consChunk 288 0x80000000092fed3f76c4eeba800000000c5c34d359c9d42c80000000074656e9c68f161b <|
  consChunk 288 0x80000000085094c34cfe06868000000000b4626acbc87696800000000a06288143426e34 <|
  consChunk 288 0x80000000045b03d57e38e4ac8000000002de86f8dd50e323800000000188a3d0b6294528 <|
  consChunk 288 0x800000000011f99937dc87c48000000004e81da7a8c5b8df8000000000324c1a9c95a8d3 <|
  consChunk 288 0x800000000000000064dfee4b800000000023eb902cb92b5e8000000002d05ab19450c040 <|
  0x80000000000c8002c719ff9d80000000000c819f08eb5967800000000000000003b56ca4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3594` pass. -/
theorem node3594_first : firstCheck 3594 node3594 = true := by
  cega

/-- The fields `13` to `24` of the node `3594` pass. -/
theorem node3594_second : fieldsCheck 13 12 3594 node3594 = true := by
  cega

/-- The stored value of the node `3595`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3595 : ℕ :=
  consChunk 288 0x80000000000005452713d03d800000000000062b561c58657ffffffffffff9cafcd6f739 <|
  consChunk 288 0x8000000000000229d5a3e29f7ffffffffffffd2d1b0ee4077ffffffffffffc272473df1e <|
  consChunk 288 0x7ffffffffffffe91b3e56483800000000000009088bd5c657ffffffffffffe5942e41013 <|
  consChunk 288 0x800000000000006d5a8efbf57fffffffffffff2da9834274800000000000012575b83083 <|
  consChunk 288 0x7fffffffffffff7fbdea863f7fffffffffffff88ac9906798000000000000090b2a961b6 <|
  consChunk 288 0x7fffffffffffffcf3e8e3f8880000000000000766124c3b9800000000000001c1066a147 <|
  consChunk 288 0x7ffffffffffffff889897ce48000000000000054f30834347fffffffffffffb8f097be90 <|
  consChunk 288 0x7fffffffffffffbcca0b520a7ffffffffffffff981dc55ba7fffffffffffffa68a34ee2a <|
  consChunk 288 0x800000064e6fa752d6792e7d800000067c12defa81e6e3bc800000000000000b85b4a3c1 <|
  consChunk 288 0x80000001360bd8c9f0670851800000024b38d77f35c03273800000047682228d822cdfd0 <|
  consChunk 288 0x800000000c23c5465be8412e800000006b4b7b76c2e3b08b80000000b58994a31375b3b2 <|
  consChunk 288 0x800000001a645c2a51aaacaf800000003401bc91c0cec0bb80000000512497dfe18080df <|
  consChunk 288 0x8000000009332690bb45c7d2800000000c70c50091621ba18000000007545a09acb2535d <|
  consChunk 288 0x80000000085410fbb4c4bd408000000000b6a6a5c5eb1914800000000a0cef47385e8e7e <|
  consChunk 288 0x800000000455bc8fcaa82cca8000000002e1c047650295ab80000000018335164409a79b <|
  consChunk 288 0x800000000011a7ad9ae042668000000004ead289f3501aeb800000000032472a8a440565 <|
  consChunk 288 0x80000000000000006348aa9a8000000000224121c7e2c6438000000002d5b19980e68a5e <|
  0x80000000000c7d85f5d0673b80000000000c7f1b8f78da32800000000000000003a9c0c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3595` pass. -/
theorem node3595_first : firstCheck 3595 node3595 = true := by
  cega

/-- The fields `13` to `24` of the node `3595` pass. -/
theorem node3595_second : fieldsCheck 13 12 3595 node3595 = true := by
  cega

/-- The stored value of the node `3596`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3596 : ℕ :=
  consChunk 288 0x800000000000053a5ac7f621800000000000061cdb74eb787ffffffffffff9da60a004f5 <|
  consChunk 288 0x800000000000022678bff5b37ffffffffffffd3133ccf1767ffffffffffffc2da5b242cb <|
  consChunk 288 0x7ffffffffffffe94dcf63a78800000000000008f544ddb2a7ffffffffffffe5c730d3d53 <|
  consChunk 288 0x800000000000006cf8f208067fffffffffffff2ee1fa3a6d800000000000012337e61f30 <|
  consChunk 288 0x7fffffffffffff80728f7ae57fffffffffffff8995d260df80000000000000901042666f <|
  consChunk 288 0x7fffffffffffffcff6e3905080000000000000759bbba4bd800000000000001c2a0ced11 <|
  consChunk 288 0x7ffffffffffffff8ad76629f8000000000000053fa36a0bf7fffffffffffffb96219e12b <|
  consChunk 288 0x7fffffffffffffbd0cb891567ffffffffffffff9dd128f677fffffffffffffa75659a8d5 <|
  consChunk 288 0x800000064ede0741d22dc273800000067bacb127b839172b800000000000000b26b448bc <|
  consChunk 288 0x80000001374fbf53b834996c800000024d0e1ef28e29f17180000004783844b49586725f <|
  consChunk 288 0x800000000c23b5219987ad0b800000006b5c3fdddec58e9780000000b619891bb1192057 <|
  consChunk 288 0x800000001a888270d226a7df80000000341ad15c4ace8c6f80000000511acb2be376bb41 <|
  consChunk 288 0x8000000009363e0052675319800000000c85acf6b5b6030280000000076263a1c4f9a95b <|
  consChunk 288 0x800000000857b3eb03eeb4658000000000b8e2d82a2b5881800000000a141fdcba566fe4 <|
  consChunk 288 0x8000000004502b995d3c05fd8000000002e50d26f8c7f1aa80000000017dd73f3361d553 <|
  consChunk 288 0x80000000001167916f049c918000000004ed2d8306ec6012800000000032426ae43e729e <|
  consChunk 288 0x800000000000000061b9e2a28000000000209c9015d8c0f58000000002db098a99e61167 <|
  0x80000000000c7b0054c3c64480000000000c7c8f54defe6d8000000000000000039e2a10

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3596` pass. -/
theorem node3596_first : firstCheck 3596 node3596 = true := by
  cega

/-- The fields `13` to `24` of the node `3596` pass. -/
theorem node3596_second : fieldsCheck 13 12 3596 node3596 = true := by
  cega

/-- The stored value of the node `3597`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3597 : ℕ :=
  consChunk 288 0x800000000000052f85a91da6800000000000060e5d9b87bc7ffffffffffff9e9c55d85df <|
  consChunk 288 0x8000000000000223183de3477ffffffffffffd35562f9b797ffffffffffffc3432a936a4 <|
  consChunk 288 0x7ffffffffffffe9806439c87800000000000008e209051ca7ffffffffffffe5fa24af446 <|
  consChunk 288 0x800000000000006c93c53d677fffffffffffff30204c16d28000000000000120f532a6a1 <|
  consChunk 288 0x7fffffffffffff81259cd6aa7fffffffffffff8a80adf9d5800000000000008f6be0d770 <|
  consChunk 288 0x7fffffffffffffd0ac3d8e6b8000000000000074d83322a3800000000000001c40a854db <|
  consChunk 288 0x7ffffffffffffff8cea8e13c80000000000000530149dd267fffffffffffffb9d2bfa41e <|
  consChunk 288 0x7fffffffffffffbd53a8b20d7ffffffffffffffa34e060577fffffffffffffa826510e1d <|
  consChunk 288 0x800000064f43125872c404b5800000067b3e313d77db9ac4800000000000000ac85f91a2 <|
  consChunk 288 0x8000000138935c745ec547cf800000024ee00bee5415f6ef8000000479e6825c816141aa <|
  consChunk 288 0x800000000c23a308045317bb800000006b6d51078fe8057580000000b6aa4230293e53e9 <|
  consChunk 288 0x800000001aac38adc01a3f048000000034328dad3667aeac800000005110084ef362c172 <|
  consChunk 288 0x8000000009393371d520d11a800000000c9aea9a922cd8eb80000000077071bc398295e1 <|
  consChunk 288 0x80000000085b7f751aea7cd28000000000bb163ff2c01127800000000a1bbae5a5f5b27c <|
  consChunk 288 0x80000000044a54b34bc17ba38000000002e86dcc48f430ab8000000001788c32d24cf3c0 <|
  consChunk 288 0x800000000011389ddc45a3708000000004ef2cfbcb73c4d38000000000323d919ae6f355 <|
  consChunk 288 0x800000000000000060336ecf80000000001eff215fde55808000000002e05fa09ae6247d <|
  0x80000000000c7871ee329c2580000000000c79fa634053ec80000000000000000392a86e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3597` pass. -/
theorem node3597_first : firstCheck 3597 node3597 = true := by
  cega

/-- The fields `13` to `24` of the node `3597` pass. -/
theorem node3597_second : fieldsCheck 13 12 3597 node3597 = true := by
  cega

/-- The stored value of the node `3598`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3598 : ℕ :=
  consChunk 288 0x8000000000000524a74089b880000000000005ffdc0a76347ffffffffffff9f92b8b7a48 <|
  consChunk 288 0x800000000000021fb3a658887ffffffffffffd3982a2d32e7ffffffffffffc3acbbe9596 <|
  consChunk 288 0x7ffffffffffffe9b300342a4800000000000008ced65331d7ffffffffffffe62d0fe5c40 <|
  consChunk 288 0x800000000000006c2ae13e017fffffffffffff3164a140d4800000000000011ead82e0a0 <|
  consChunk 288 0x7fffffffffffff81d75f6e5f7fffffffffffff8b6d2ae913800000000000008ec53542ed <|
  consChunk 288 0x7fffffffffffffd15ea5d9df800000000000007416684947800000000000001c544fd53e <|
  consChunk 288 0x7ffffffffffffff8ed33d0b68000000000000052085da7637fffffffffffffba42950e89 <|
  consChunk 288 0x7fffffffffffffbd9efbed1e7ffffffffffffffa893d29617fffffffffffffa8fa04fa06 <|
  consChunk 288 0x800000064f9f019781d48cbb800000067ac79bc63453555c800000000000000a6ae336da <|
  consChunk 288 0x8000000139d6b742e48d57f18000000250aeaace839da5ae800000047b8cfeff95a09e35 <|
  consChunk 288 0x800000000c23909c1f7faed1800000006b7ebab8816868fa80000000b73bc99b610e2238 <|
  consChunk 288 0x800000001acf7bc968ac43f7800000003448f4d3c29f27dc8000000051045c26ddba8109 <|
  consChunk 288 0x80000000093c06c2a0d85b39800000000cb07cfeccf0f0d580000000077e8312dba16eec <|
  consChunk 288 0x80000000085f75e1a8abf09a8000000000bd40089391c735800000000a23c1dc913bccc6 <|
  consChunk 288 0x8000000004443c32d2f7df648000000002ebe26553f3bdb7800000000173560ec33eff78 <|
  consChunk 288 0x8000000000111a1781984baf8000000004f0cfdac4d4b243800000000032385739dbc602 <|
  consChunk 288 0x80000000000000005eb5283480000000001d6a042f40c25f8000000002e5b0fdd50fb251 <|
  0x80000000000c75daf4657f7c80000000000c775cecc9ceb6800000000000000003873bbe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3598` pass. -/
theorem node3598_first : firstCheck 3598 node3598 = true := by
  cega

/-- The fields `13` to `24` of the node `3598` pass. -/
theorem node3598_second : fieldsCheck 13 12 3598 node3598 = true := by
  cega

/-- The stored value of the node `3599`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3599 : ℕ :=
  consChunk 288 0x8000000000000519bf3ca80680000000000005f15662e1517ffffffffffffa089380cdc2 <|
  consChunk 288 0x800000000000021c4a9cbf1d7ffffffffffffd3db9754ba47ffffffffffffc417137e7ba <|
  consChunk 288 0x7ffffffffffffe9e5a572c50800000000000008bbab4b0ff7ffffffffffffe65ff724858 <|
  consChunk 288 0x800000000000006bbe2834db7fffffffffffff32af133ce6800000000000011c60cd7dd4 <|
  consChunk 288 0x7fffffffffffff82881a48137fffffffffffff8c5b47313b800000000000008e1bfd06e8 <|
  consChunk 288 0x7fffffffffffffd20e2150328000000000000073563d83d3800000000000001c6517c706 <|
  consChunk 288 0x7ffffffffffffff9092d097c80000000000000510f933dd07fffffffffffffbab1a4e196 <|
  consChunk 288 0x7fffffffffffffbdeecc79bb7ffffffffffffffada2529387fffffffffffffa9d15937c0 <|
  consChunk 288 0x800000064ff22e173fbfc639800000067a494c827fe4bc35800000000000000a0e67afbe <|
  consChunk 288 0x800000013b19e12061171ac780000002527a17e41b63c0cd800000047d2bf7ecae63c517 <|
  consChunk 288 0x800000000c23801d19ad53b5800000006b908dbbf0b1beca80000000b7ce306a6e6f3cba <|
  consChunk 288 0x800000001af24a7f458132bd80000000345e0d76907c38fc8000000050f7d7eada21b24f <|
  consChunk 288 0x80000000093eb7ccb835c9e3800000000cc6641e36e98d4980000000078c96e8ec4ad1d1 <|
  consChunk 288 0x80000000086399c530aab1978000000000bf5f4cdf1fdfde800000000a2c36e08f945fcf <|
  consChunk 288 0x80000000043de6e044d143298000000002ef6b1aa8d415a780000000016e37109bbc0728 <|
  consChunk 288 0x8000000000110b337cfc66718000000004f21572d36c6ce7800000000032327929b42ec5 <|
  consChunk 288 0x80000000000000005d3ee88980000000001bde5169b691b68000000002eafac7837c30a8 <|
  0x80000000000c733bbab0db5080000000000c74b744b480d38000000000000000037be3e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3599` pass. -/
theorem node3599_first : firstCheck 3599 node3599 = true := by
  cega

/-- The fields `13` to `24` of the node `3599` pass. -/
theorem node3599_second : fieldsCheck 13 12 3599 node3599 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
