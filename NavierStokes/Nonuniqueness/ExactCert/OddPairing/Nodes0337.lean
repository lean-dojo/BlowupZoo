/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0325
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2696` to `2703` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2696` to `2703`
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

* `node2696` to `node2703`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2696_first`, `_second` to `node2703_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2696`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2696 : ℕ :=
  consChunk 288 0x7fffffffffffffadd6ddc6477fffffffffffff639692a3238000000000000033b8c884d7 <|
  consChunk 288 0x7fffffffffffffd1e6fb2d84800000000000002f280d1dea800000000000004741a9093a <|
  consChunk 288 0x800000000000001b78e55a4a7fffffffffffffef62417dbf800000000000001aefff086b <|
  consChunk 288 0x7ffffffffffffff880b259f380000000000000109c0d33d57fffffffffffffee7c73dff8 <|
  consChunk 288 0x800000000000000bb01952a68000000000000007d0198b927ffffffffffffff6faf8723d <|
  consChunk 288 0x800000000000000280f188187ffffffffffffff82056b0937ffffffffffffffee951a0bb <|
  consChunk 288 0x8000000000000001cf81cc747ffffffffffffff8f955e44d80000000000000058b72841e <|
  consChunk 288 0x80000000000000050a23ad188000000000000000d3fc4e468000000000000005633acd40 <|
  consChunk 288 0x800000000109b13340bfba3280000000013836f6eb96e31b80000000000000000dee52b3 <|
  consChunk 288 0x800000000019701a846c3c5b800000000033824940cbc9b580000000004900837f10486b <|
  consChunk 288 0x800000000002ba8ef4bcb95f800000000008a26cabe88685800000000014fd234e4385cd <|
  consChunk 288 0x800000000002b3e167d859338000000000038eff918be4138000000000078a894a181953 <|
  consChunk 288 0x800000000000a564c3a69cf880000000000117017771dba48000000000008b17739492e4 <|
  consChunk 288 0x800000000000b4abf7f830b38000000000000531b6a1ef8a80000000000142703fa02f35 <|
  consChunk 288 0x800000000000719edcb2d06580000000000056daeb406c748000000000001d52f9e06618 <|
  consChunk 288 0x80000000000001fdd0fcdda08000000000005af990f5babd80000000000007573a07caa4 <|
  consChunk 288 0x80000000000000024da6f0c88000000000000090195bab508000000000003d58ec22019e <|
  0x800000000000c578d7d69d238000000000004728b5e235d880000000000000002c1eee77

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2696` pass. -/
theorem node2696_first : firstCheck 2696 node2696 = true := by
  cega

/-- The fields `13` to `24` of the node `2696` pass. -/
theorem node2696_second : fieldsCheck 13 12 2696 node2696 = true := by
  cega

/-- The stored value of the node `2697`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2697 : ℕ :=
  consChunk 288 0x7fffffffffffffaccdd181327fffffffffffff6186e8cc0b800000000000003462746177 <|
  consChunk 288 0x7fffffffffffffd14c25f2e0800000000000002fbf71ae51800000000000004830c447a5 <|
  consChunk 288 0x800000000000001bd4364e3c7fffffffffffffef2692d2bd800000000000001b444bd6de <|
  consChunk 288 0x7ffffffffffffff86622be2e8000000000000010d335f6197fffffffffffffee44c0d676 <|
  consChunk 288 0x800000000000000bd846c6b08000000000000007ea28119e7ffffffffffffff6e0686361 <|
  consChunk 288 0x80000000000000028703a1187ffffffffffffff8070252db7ffffffffffffffee64fc62a <|
  consChunk 288 0x8000000000000001d63813b67ffffffffffffff8e0b2a24480000000000000059d6ecedc <|
  consChunk 288 0x80000000000000051b90037e8000000000000000d71c9eb2800000000000000573e53208 <|
  consChunk 288 0x80000000010d010da305352f80000000013a8afc668fafce80000000000000000e9e3c82 <|
  consChunk 288 0x800000000019c0011ea8c16d80000000003425a0675e26ed800000000049e5d1de7bcb8f <|
  consChunk 288 0x800000000002c3818b088643800000000008bd538fa53d0c8000000000153f6e7338283c <|
  consChunk 288 0x800000000002bc4f3f0870ca8000000000039a049a647f4b800000000007a22113ce9082 <|
  consChunk 288 0x800000000000a77648c0088b8000000000011a66345da41a8000000000008cda97b9cac3 <|
  consChunk 288 0x800000000000b6e0c1cdde76800000000000054706964ba9800000000001466b6e87a7d8 <|
  consChunk 288 0x800000000000730a75428ca480000000000057ef48dbbb8e8000000000001db1ff17ccb0 <|
  consChunk 288 0x8000000000000205b87515df8000000000005c177e1abe388000000000000771dd88abbe <|
  consChunk 288 0x80000000000000025712069d80000000000000948b5ff3258000000000003e1dafc43d4a <|
  0x800000000000c5ed3529450a800000000000477acbc18dce80000000000000002c488b35

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2697` pass. -/
theorem node2697_first : firstCheck 2697 node2697 = true := by
  cega

/-- The fields `13` to `24` of the node `2697` pass. -/
theorem node2697_second : fieldsCheck 13 12 2697 node2697 = true := by
  cega

/-- The stored value of the node `2698`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2698 : ℕ :=
  consChunk 288 0x7fffffffffffffabc1bf16f37fffffffffffff5f7085292f80000000000000350e009a14 <|
  consChunk 288 0x7fffffffffffffd0af70564a8000000000000030587f2ac3800000000000004922d2cd7a <|
  consChunk 288 0x800000000000001c30940d707fffffffffffffeeea127a9b800000000000001b996d48d4 <|
  consChunk 288 0x7ffffffffffffff84b3e7d6880000000000000110afcabe97fffffffffffffee0c810e74 <|
  consChunk 288 0x800000000000000c00efe73c8000000000000008048da73d7ffffffffffffff6c5a8c7a6 <|
  consChunk 288 0x80000000000000028d0fb8b27ffffffffffffff7ed68aa407ffffffffffffffee3413aa8 <|
  consChunk 288 0x8000000000000001dd0e76be7ffffffffffffff8c7c189cb8000000000000005afa484d6 <|
  consChunk 288 0x80000000000000052d3769ee8000000000000000da507a51800000000000000584b88e90 <|
  consChunk 288 0x8000000001105aa184b2a0f180000000013ce3b296a78fd680000000000000000f4e9e11 <|
  consChunk 288 0x80000000001a10ab7ed9bb88800000000034caa6ba5e730b80000000004acd79b4bb5b66 <|
  consChunk 288 0x800000000002cc8d6ba03f00800000000008d87439950bf8800000000015825c2dc2b0a3 <|
  consChunk 288 0x800000000002c4cdcca6153f800000000003a51e2197a7aa800000000007b9ebf41c1d8d <|
  consChunk 288 0x800000000000a98e6330ba3c8000000000011dd09f7d3b9a8000000000008ea137eb8caf <|
  consChunk 288 0x800000000000b91a6dca2109800000000000055cf98e43468000000000014a6ea4a61ceb <|
  consChunk 288 0x8000000000007478dbd0dea48000000000005907123d64fe8000000000001e115758b718 <|
  consChunk 288 0x800000000000020de5b8cf3a8000000000005d37feda05ed800000000000078d20a4f033 <|
  consChunk 288 0x800000000000000260a64e668000000000000099287c5ab28000000000003ee48c199d0b <|
  0x800000000000c661e35497f180000000000047cd4960659880000000000000002c726add

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2698` pass. -/
theorem node2698_first : firstCheck 2698 node2698 = true := by
  cega

/-- The fields `13` to `24` of the node `2698` pass. -/
theorem node2698_second : fieldsCheck 13 12 2698 node2698 = true := by
  cega

/-- The stored value of the node `2699`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2699 : ℕ :=
  consChunk 288 0x7fffffffffffffaab241490d7fffffffffffff5d52f15a428000000000000035bbca06e3 <|
  consChunk 288 0x7fffffffffffffd0108a07a18000000000000030f387b6b3800000000000004a1832c933 <|
  consChunk 288 0x800000000000001c8e3fb49d7fffffffffffffeeaca65196800000000000001befa694bf <|
  consChunk 288 0x7ffffffffffffff82fe911b18000000000000011438f74e27fffffffffffffedd37d264b <|
  consChunk 288 0x800000000000000c2a36a40480000000000000081f49da917ffffffffffffff6aa942fd3 <|
  consChunk 288 0x8000000000000002932d85617ffffffffffffff7d37793627ffffffffffffffee0348614 <|
  consChunk 288 0x8000000000000001e3f88c7f7ffffffffffffff8ae6b6f828000000000000005c2130802 <|
  consChunk 288 0x80000000000000053f205cc88000000000000000dd8b23a3800000000000000595c0f823 <|
  consChunk 288 0x800000000113bf4f3f35405d80000000013f41ae2a462c148000000000000000100a5f4e <|
  consChunk 288 0x80000000001a626ed55aae0880000000003571dff0d187f880000000004bb82a0c362d78 <|
  consChunk 288 0x800000000002d5ba51fa9b50800000000008f3f83b11abb1800000000015c63544dc560d <|
  consChunk 288 0x800000000002cd6c61705d57800000000003b061fc2eeb90800000000007d20dfb46b100 <|
  consChunk 288 0x800000000000abace884bd0780000000000121491da8628e800000000000906f6cf1f0b5 <|
  consChunk 288 0x800000000000bb5c23e9a57f8000000000000573281db2748000000000014e816435d2a1 <|
  consChunk 288 0x80000000000075ed11b65a918000000000005a222cca4c278000000000001e72ba093f81 <|
  consChunk 288 0x80000000000002161d3730038000000000005e5c99b411f080000000000007a899ee00f1 <|
  consChunk 288 0x80000000000000026a648da4800000000000009de8e0fe278000000000003fae1be036c2 <|
  0x800000000000c6d6ebd940b1800000000000482036f503a580000000000000002c9c8976

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2699` pass. -/
theorem node2699_first : firstCheck 2699 node2699 = true := by
  cega

/-- The fields `13` to `24` of the node `2699` pass. -/
theorem node2699_second : fieldsCheck 13 12 2699 node2699 = true := by
  cega

/-- The stored value of the node `2700`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2700 : ℕ :=
  consChunk 288 0x7fffffffffffffa99ef930c17fffffffffffff5b2dbd0e1b80000000000000366c27369b <|
  consChunk 288 0x7fffffffffffffcf6f27a2ef800000000000003190d84e6e800000000000004b113cda1e <|
  consChunk 288 0x800000000000001ced764e717fffffffffffffee6e35ac38800000000000001c4736aa12 <|
  consChunk 288 0x7ffffffffffffff81407cfb880000000000000117d199d1c7fffffffffffffed9981439d <|
  consChunk 288 0x800000000000000c543ad59c80000000000000083a5c43c47ffffffffffffff68f0795b6 <|
  consChunk 288 0x80000000000000029973308e7ffffffffffffff7b91e0daa7ffffffffffffffedd37408e <|
  consChunk 288 0x8000000000000001eaeab7557ffffffffffffff8949a9d488000000000000005d4b9baa7 <|
  consChunk 288 0x80000000000000055150deb48000000000000000e0c0b3b38000000000000005a709c47f <|
  consChunk 288 0x80000000011730660d73ebdd800000000141a581c74e35a7800000000000000010dbc269 <|
  consChunk 288 0x80000000001ab59bf182be668000000000361bc8e684eb1580000000004ca689232718ff <|
  consChunk 288 0x800000000002df0f93c1dfe98000000000091006f70c6fed8000000000160b3e99282993 <|
  consChunk 288 0x800000000002d63978d042d9800000000003bbe4d2bf5a9f800000000007eaa942408ae8 <|
  consChunk 288 0x800000000000add1b1d0bba580000000000124d7a10ea21b8000000000009249120e406c <|
  consChunk 288 0x800000000000bda8e1da401980000000000005892fa27f4180000000000152aac4629514 <|
  consChunk 288 0x8000000000007769ec4143408000000000005b408024356c8000000000001ed7c6860c09 <|
  consChunk 288 0x800000000000021e262f485b8000000000005f86c18d31a480000000000007c3e576277d <|
  consChunk 288 0x8000000000000002744d8de480000000000000a2c4bdfd59800000000000407af0f093dc <|
  0x800000000000c74c4df6efac800000000000487396cf33f780000000000000002cc6e6bb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2700` pass. -/
theorem node2700_first : firstCheck 2700 node2700 = true := by
  cega

/-- The fields `13` to `24` of the node `2700` pass. -/
theorem node2700_second : fieldsCheck 13 12 2700 node2700 = true := by
  cega

/-- The stored value of the node `2701`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2701 : ℕ :=
  consChunk 288 0x7fffffffffffffa887a0ecdb7fffffffffffff590091571380000000000000371f56bfd6 <|
  consChunk 288 0x7fffffffffffffcecb11a405800000000000003230a918f2800000000000004c0e3309c9 <|
  consChunk 288 0x800000000000001d4e6458397fffffffffffffee2eadf786800000000000001ca04afa84 <|
  consChunk 288 0x7ffffffffffffff7f78762648000000000000011b7baaa3e7fffffffffffffed5e68004d <|
  consChunk 288 0x800000000000000c7f13b9ac800000000000000855c4dac47ffffffffffffff672e9ee98 <|
  consChunk 288 0x80000000000000029ff070ff7ffffffffffffff79e4fbfd17ffffffffffffffeda531e5c <|
  consChunk 288 0x8000000000000001f1dcc41a7ffffffffffffff87a3f44998000000000000005e79846fa <|
  consChunk 288 0x800000000000000563cd5aaf8000000000000000e3e8c15b8000000000000005b89b279c <|
  consChunk 288 0x80000000011aaee2376942fe8000000001440fa0cabef246800000000000000011ca31a7 <|
  consChunk 288 0x80000000001b0a6e3e293fac800000000036c8bda7ed6a9380000000004d9911ec3f8a20 <|
  consChunk 288 0x800000000002e8929d2ddd018000000000092cbd3f38d76580000000001651aaa0afc29d <|
  consChunk 288 0x800000000002df3fa0b2c0cf800000000003c7b5b52248d980000000000803d6a7f0213b <|
  consChunk 288 0x800000000000affca89713db8000000000012881f584f4b78000000000009430f22fafc5 <|
  consChunk 288 0x800000000000c002d817dacb800000000000059ec8ab800280000000000156efed97a145 <|
  consChunk 288 0x80000000000078f179ac40a38000000000005c61fdaf61478000000000001f41ab50548e <|
  consChunk 288 0x8000000000000225d78808dc80000000000060b786f74bef80000000000007debb427245 <|
  consChunk 288 0x80000000000000027e621cd780000000000000a7b6705a47800000000000414b75d9bd56 <|
  0x800000000000c7c21d9f539980000000000048c77813500880000000000000002cf17a7a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2701` pass. -/
theorem node2701_first : firstCheck 2701 node2701 = true := by
  cega

/-- The fields `13` to `24` of the node `2701` pass. -/
theorem node2701_second : fieldsCheck 13 12 2701 node2701 = true := by
  cega

/-- The stored value of the node `2702`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2702 : ℕ :=
  consChunk 288 0x7fffffffffffffa76c1910f97fffffffffffff56cb3ea3038000000000000037d572971d <|
  consChunk 288 0x7fffffffffffffce242f2f658000000000000032d3121568800000000000004d0f348377 <|
  consChunk 288 0x800000000000001db11cbd0b7fffffffffffffedee061040800000000000001cfaf5ea3c <|
  consChunk 288 0x7ffffffffffffff7da5fbc678000000000000011f37fde697fffffffffffffed2222526d <|
  consChunk 288 0x800000000000000caacb3c23800000000000000871843a2f7ffffffffffffff65631a912 <|
  consChunk 288 0x8000000000000002a6aafcee7ffffffffffffff7830783657ffffffffffffffed78bcbf5 <|
  consChunk 288 0x8000000000000001f8cbd3397ffffffffffffff85f52b4608000000000000005faaed876 <|
  consChunk 288 0x80000000000000057697dc438000000000000000e7004e788000000000000005ca7878a4 <|
  consChunk 288 0x80000000011e3b3caf82c8e48000000001468048a2f2d534800000000000000012d8a531 <|
  consChunk 288 0x80000000001b60ff3fce951780000000003778e6652af94480000000004e8ffaac95fddc <|
  consChunk 288 0x800000000002f245d484fa3b8000000000094a272bbf9b07800000000016998ec3464274 <|
  consChunk 288 0x800000000002e88335585a11800000000003d3dadcb6722b8000000000081da0804c8d74 <|
  consChunk 288 0x800000000000b22dd05ee95b8000000000012c4a8134f1e380000000000096282eef5727 <|
  consChunk 288 0x800000000000c26af262fcde80000000000005b3d7e0931f8000000000015b52fe3989df <|
  consChunk 288 0x8000000000007a849036208b8000000000005d86a62a5a5e8000000000001fb0e5516374 <|
  consChunk 288 0x800000000000022d2184860480000000000061ef5e5324b480000000000007f900058968 <|
  consChunk 288 0x800000000000000288a30c7a80000000000000acbc5341eb800000000000421fd7de38b3 <|
  0x800000000000c8386235298b800000000000491be28aa69380000000000000002d1c410e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2702` pass. -/
theorem node2702_first : firstCheck 2702 node2702 = true := by
  cega

/-- The fields `13` to `24` of the node `2702` pass. -/
theorem node2702_second : fieldsCheck 13 12 2702 node2702 = true := by
  cega

/-- The stored value of the node `2703`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2703 : ℕ :=
  consChunk 288 0x7fffffffffffffa64c6dd6a07fffffffffffff548dc2382c80000000000000388e6b3d6d <|
  consChunk 288 0x7fffffffffffffcd7a8a481180000000000000337806aaf8800000000000004e1438c7b3 <|
  consChunk 288 0x800000000000001e15954b097fffffffffffffedac3f922b800000000000001d572b0914 <|
  consChunk 288 0x7ffffffffffffff7bc959e7c80000000000000123061a3b77fffffffffffffece4baabad <|
  consChunk 288 0x800000000000000cd75c1af280000000000000088d9bc0887ffffffffffffff638e6dcc0 <|
  consChunk 288 0x8000000000000002ad9d1e9a7ffffffffffffff7674865de7ffffffffffffffed4de1455 <|
  consChunk 288 0x8000000000000001ffbb1ebe7ffffffffffffff843d89aa780000000000000060dfe3a3b <|
  consChunk 288 0x800000000000000589afcace8000000000000000ea0a8d008000000000000005dc9f80f1 <|
  consChunk 288 0x800000000121d556e2e5e214800000000148f775c815824280000000000000001404fc66 <|
  consChunk 288 0x80000000001bb94156a7b1be8000000000382c2f836ccee480000000004f8b2a56787b68 <|
  consChunk 288 0x800000000002fc28236a48ec800000000009683d86e990b2800000000016e2deef9d433e <|
  consChunk 288 0x800000000002f2016f7abac7800000000003e05051b1dc9c80000000000838005f3181f0 <|
  consChunk 288 0x800000000000b4654ae00a40800000000001302fbeaa505b800000000000982e02403290 <|
  consChunk 288 0x800000000000c4e0a5d3f89780000000000005c875412b778000000000015fd2955e5931 <|
  consChunk 288 0x8000000000007c229fcaa1a18000000000005eae8c2221ee800000000000202524a5eed5 <|
  consChunk 288 0x800000000000023411d9b1be800000000000632e078d451d8000000000000812cc18c7ac <|
  consChunk 288 0x80000000000000029311332c80000000000000b1d997557b80000000000042f7fe40b1d6 <|
  0x800000000000c8af13c4f60f8000000000004970ce824f1480000000000000002d474072

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2703` pass. -/
theorem node2703_first : firstCheck 2703 node2703 = true := by
  cega

/-- The fields `13` to `24` of the node `2703` pass. -/
theorem node2703_second : fieldsCheck 13 12 2703 node2703 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
