/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0461
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3784` to `3791` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3784` to `3791`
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

* `node3784` to `node3791`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3784_first`, `_second` to `node3791_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3784`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3784 : ℕ :=
  consChunk 288 0x7ffffffffffffd9120759c2d7ffffffffffffd1215ba08b98000000000000301efb1fb89 <|
  consChunk 288 0x7ffffffffffffefbb48350178000000000000151efa520ff80000000000001c40458dad7 <|
  consChunk 288 0x8000000000000092620f6ece7fffffffffffffc1e8baf43580000000000000bbc6b45c55 <|
  consChunk 288 0x7fffffffffffffd8078074ef800000000000004f8d012c3a7fffffffffffff93986cb11a <|
  consChunk 288 0x800000000000003a2c4cc031800000000000004465b2c4977fffffffffffffc348492d75 <|
  consChunk 288 0x8000000000000012c58cc2997fffffffffffffc8508486df7fffffffffffffeef899dd44 <|
  consChunk 288 0x8000000000000000d8ae5bfc7fffffffffffffde685db277800000000000001e46428eb2 <|
  consChunk 288 0x8000000000000017078173437ffffffffffffffbfc940269800000000000001f3a630e10 <|
  consChunk 288 0x80000004ddcff5e996f5668980000004c1f03fb229d3b65d8000000000000004bdcc42b4 <|
  consChunk 288 0x80000001a44e4ccba1499638800000027a484e52062d9b8380000003e94e7bcd2281620e <|
  consChunk 288 0x8000000011abef072ab5b4f080000000a108cc00c4377cf1800000011aba3e4426326e58 <|
  consChunk 288 0x80000000192d0a3315388e628000000034ce19557a8358fe80000000629dfc69fbeb44d4 <|
  consChunk 288 0x8000000007542ace9d2159e7800000000cea2a9ad6325fb78000000007812e6235e75ade <|
  consChunk 288 0x800000000aaa656eea7b8e6a8000000000c87e0980f125e1800000000b04335cfe094729 <|
  consChunk 288 0x8000000004986831692c7b8380000000061df99b9620983380000000012b75895219da2b <|
  consChunk 288 0x8000000000343660f9c03a8f800000000669379a6b61054f80000000007f5ed2dd368f84 <|
  consChunk 288 0x80000000000000001ea5b8dc800000000018704c6625c0248000000003ef14a3ef1c2bba <|
  0x800000000008c3d81a5010aa800000000008c3253627ece5800000000000000001e58145

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3784` pass. -/
theorem node3784_first : firstCheck 3784 node3784 = true := by
  cega

/-- The fields `13` to `24` of the node `3784` pass. -/
theorem node3784_second : fieldsCheck 13 12 3784 node3784 = true := by
  cega

/-- The stored value of the node `3785`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3785 : ℕ :=
  consChunk 288 0x7ffffffffffffd8af4ce13247ffffffffffffd0bb30f55c58000000000000307f66f0622 <|
  consChunk 288 0x7ffffffffffffef807e6c2f280000000000001565bef71ad80000000000001c940735f45 <|
  consChunk 288 0x80000000000000948b2ec4857fffffffffffffc0fe9f28fe80000000000000be8ebcf637 <|
  consChunk 288 0x7fffffffffffffd76e22106880000000000000509dbbcbb67fffffffffffff9204a5f667 <|
  consChunk 288 0x800000000000003ad7efdfd98000000000000044f2896fd87fffffffffffffc28ec2a4dc <|
  consChunk 288 0x8000000000000012cffd52067fffffffffffffc78a22c3ec7fffffffffffffeea03956cb <|
  consChunk 288 0x80000000000000012c2a0f817fffffffffffffde13f0fe0d800000000000001f03c9adf7 <|
  consChunk 288 0x80000000000000174f7885b07ffffffffffffffc2b238856800000000000001fadf93258 <|
  consChunk 288 0x80000004da6084701fae799480000004be732bfb20c12b9a8000000000000004b3a508dc <|
  consChunk 288 0x80000001a3bd3ae55261bfd58000000278f79bc8f321184580000003e6c6857dbb0d0163 <|
  consChunk 288 0x8000000011b3c455a94a359d80000000a13606396d9c9af0800000011aa55a6fa97467d0 <|
  consChunk 288 0x8000000019455c6b5fc8c7638000000035021eef4ad0180e8000000062e112d5506365d4 <|
  consChunk 288 0x80000000074f7227329d5202800000000cefb693212ae2a88000000007886a8d81b74013 <|
  consChunk 288 0x800000000a9e4c465fe5f7658000000000c98c244888dc93800000000afdf8ec83d21813 <|
  consChunk 288 0x80000000048b8dbf781391f280000000061a96fa65a5e3d7800000000127e1a186f067da <|
  consChunk 288 0x8000000000354efb7ded987780000000065ec970774e6a28800000000080ec1bf7a2f83f <|
  consChunk 288 0x80000000000000001e8f766e8000000000192686b1f492b98000000003ee1f804b073ed7 <|
  0x800000000008bc786d32e463800000000008bbc4ec7f4cdf800000000000000001e453d9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3785` pass. -/
theorem node3785_first : firstCheck 3785 node3785 = true := by
  cega

/-- The fields `13` to `24` of the node `3785` pass. -/
theorem node3785_second : fieldsCheck 13 12 3785 node3785 = true := by
  cega

/-- The stored value of the node `3786`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3786 : ℕ :=
  consChunk 288 0x7ffffffffffffd84deb199017ffffffffffffd0569f4dea3800000000000030de3381296 <|
  consChunk 288 0x7ffffffffffffef463167f6d800000000000015abd1f1b8f80000000000001ce6d048d16 <|
  consChunk 288 0x8000000000000096b11c44717fffffffffffffc01604fd3f80000000000000c151ddbdcc <|
  consChunk 288 0x7fffffffffffffd6d530e1fe8000000000000051ad409cf97fffffffffffff9072caeb4b <|
  consChunk 288 0x800000000000003b8276de7180000000000000457c971f6e7fffffffffffffc1d6026aed <|
  consChunk 288 0x8000000000000012da3403a77fffffffffffffc6c56f0b7f7fffffffffffffee49249501 <|
  consChunk 288 0x800000000000000180bb56fe7fffffffffffffddc0b3210d800000000000001fc0a07608 <|
  consChunk 288 0x8000000000000017967b8e897ffffffffffffffc5bb7bece800000000000002020944e22 <|
  consChunk 288 0x80000004d6ef3721a03b410d80000004baf480a778137aad8000000000000004a739e2a2 <|
  consChunk 288 0x80000001a329373641139d7b8000000277a448f23f75142e80000003e43c5299f7b33c48 <|
  consChunk 288 0x8000000011bb67d0300bfa5e80000000a16170e6e90ee6cd800000011a8da4bc74d56f63 <|
  consChunk 288 0x80000000195e2cba26623c8a800000003536517604ceb49c8000000063236aa9dcb31f23 <|
  consChunk 288 0x80000000074aae12ac8b5210800000000cf5d95ec9c506df80000000078fe81acb993a93 <|
  consChunk 288 0x800000000a9282bec520b2808000000000ca8e3069b0c0f7800000000af85156bf60ff13 <|
  consChunk 288 0x80000000047ed941abec6e478000000006172573437828ec8000000001247c9d11a7b6fb <|
  consChunk 288 0x8000000000366ed3308e45478000000006540c024872cced8000000000827c76a6a3407d <|
  consChunk 288 0x80000000000000001e78ed96800000000019dfd513f50ae38000000003ecb8d8dfbdec1a <|
  0x800000000008b51219cc02ae800000000008b45e01665c08800000000000000001e321c8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3786` pass. -/
theorem node3786_first : firstCheck 3786 node3786 = true := by
  cega

/-- The fields `13` to `24` of the node `3786` pass. -/
theorem node3786_second : fieldsCheck 13 12 3786 node3786 = true := by
  cega

/-- The stored value of the node `3787`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3787 : ℕ :=
  consChunk 288 0x7ffffffffffffd7ede10146f7ffffffffffffcff3a5471f28000000000000313b6261f24 <|
  consChunk 288 0x7ffffffffffffef0c60988e9800000000000015f133ca74380000000000001d38a16ee21 <|
  consChunk 288 0x8000000000000098d3e482d87fffffffffffffbf2ee858e980000000000000c41020b01e <|
  consChunk 288 0x7fffffffffffffd63ca261178000000000000052bb9e6e957fffffffffffff8ee2cd4505 <|
  consChunk 288 0x800000000000003c2bf4608f800000000000004603d83b237fffffffffffffc11df6aa76 <|
  consChunk 288 0x8000000000000012e4499a9c7fffffffffffffc6026097417fffffffffffffedf36b7a08 <|
  consChunk 288 0x8000000000000001d64df1c47fffffffffffffdd6e8c6e5b80000000000000207cbccc05 <|
  consChunk 288 0x8000000000000017dc9305807ffffffffffffffc8e401f6180000000000000209241fdaa <|
  consChunk 288 0x80000004d37c86b81f41b50080000004b774ac19ac7e0ac78000000000000004989010c2 <|
  consChunk 288 0x80000001a292808b916b5bb380000002764ea9fca72e159a80000003e1b0543f273b5ba7 <|
  consChunk 288 0x8000000011c2dbc588b5871580000000a18b2297dce80e50800000011a7348b406cc2aeb <|
  consChunk 288 0x8000000019777daec67765ff80000000356ab55537aaa92f8000000063650e81491656c6 <|
  consChunk 288 0x800000000745de5c14f03ce1800000000cfc958147bf44ca800000000797a81cb502bf8a <|
  consChunk 288 0x800000000a870c98f30b40448000000000cb8348d739d842800000000af33fee2e370343 <|
  consChunk 288 0x80000000047250b8af7d6c79800000000613a5b7f342313180000000012147b59d0779a6 <|
  consChunk 288 0x8000000000379603efb7aa04800000000649061744fb336c8000000000840f2aadc2a4fb <|
  consChunk 288 0x80000000000000001e621d9780000000001a9c779e35b0668000000003eae26b10c324d4 <|
  0x800000000008ada5b80d89f0800000000008acf10cc81c7e800000000000000001e1eb21

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3787` pass. -/
theorem node3787_first : firstCheck 3787 node3787 = true := by
  cega

/-- The fields `13` to `24` of the node `3787` pass. -/
theorem node3787_second : fieldsCheck 13 12 3787 node3787 = true := by
  cega

/-- The stored value of the node `3788`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3788 : ℕ :=
  consChunk 288 0x7ffffffffffffd78f3107c967ffffffffffffcf92451fd6d80000000000003196f1a23e9 <|
  consChunk 288 0x7ffffffffffffeed30dbfdd780000000000001635e273bdd80000000000001d89786106f <|
  consChunk 288 0x800000000000009af378600d7fffffffffffffbe494ff22f80000000000000c6c970a6f9 <|
  consChunk 288 0x7fffffffffffffd5a47729d68000000000000053c8d1db097fffffffffffff8d54b611d2 <|
  consChunk 288 0x800000000000003cd46daba380000000000000468846621c7fffffffffffffc0669cbe9f <|
  consChunk 288 0x8000000000000012ee4ec48a7fffffffffffffc540f81e317fffffffffffffed9f1ab841 <|
  consChunk 288 0x80000000000000022ccf3e637fffffffffffffdd1d6e3c1f8000000000000021381109d5 <|
  consChunk 288 0x800000000000001821c27d907ffffffffffffffcc2adce9a80000000000000210308b703 <|
  consChunk 288 0x80000004d008b9401f81f0ee80000004b3f3ece955471be9800000000000000487abd80d <|
  consChunk 288 0x80000001a1f93fb9bf796acb8000000274f6f4464293beb480000003df22ceda0011a4ea <|
  consChunk 288 0x8000000011ca2176f98ccf5c80000000a1b3286445364e4d800000011a5662388e9ebc31 <|
  consChunk 288 0x8000000019914fdea13986d580000000359f4b45682816dd8000000063a602b40749f834 <|
  consChunk 288 0x80000000074102de796ce31c800000000d03ec487071010280000000079faafe31411ed6 <|
  consChunk 288 0x800000000a7becbbec495d6e8000000000cc6adcdecbf845800000000aeec6cf88bf7e0c <|
  consChunk 288 0x800000000465f96fae4620eb8000000006101882f30ddd8980000000011e43da85a4f78e <|
  consChunk 288 0x800000000038c495e1b083b680000000063dbe393164a3b2800000000085a37fa89d0e42 <|
  consChunk 288 0x80000000000000001e4b05c380000000001b5ca315445b958000000003e89e1d0ff2428b <|
  0x800000000008a633a5bb6512800000000008a57e6c6150c4800000000000000001e0aff1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3788` pass. -/
theorem node3788_first : firstCheck 3788 node3788 = true := by
  cega

/-- The fields `13` to `24` of the node `3788` pass. -/
theorem node3788_second : fieldsCheck 13 12 3788 node3788 = true := by
  cega

/-- The stored value of the node `3789`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3789 : ℕ :=
  consChunk 288 0x7ffffffffffffd731e10a3f57ffffffffffffcf3284b1e5a800000000000031f0dbd8f29 <|
  consChunk 288 0x7ffffffffffffee9a3cf874e80000000000001679d945caa80000000000001dd94fe7b8f <|
  consChunk 288 0x800000000000009d0fac60287fffffffffffffbd654d87a980000000000000c97d98cbd4 <|
  consChunk 288 0x7fffffffffffffd50cbb69e28000000000000054d4c4ac5c7fffffffffffff8bc8a66aad <|
  consChunk 288 0x800000000000003d7bda2ff3800000000000004709d8ba1c7fffffffffffffbfb001c7d9 <|
  consChunk 288 0x8000000000000012f84b914d7fffffffffffffc4813fe7147fffffffffffffed4c3b574c <|
  consChunk 288 0x8000000000000002842eb79d7fffffffffffffdccd5337618000000000000021f28c5af1 <|
  consChunk 288 0x80000000000000186608d6057ffffffffffffffcf8f40f2b800000000000002172e7d507 <|
  consChunk 288 0x80000004cc93d1b543784b0380000004b07242a50635b7598000000000000004749028da <|
  consChunk 288 0x80000001a15d7f8e4b9ccfeb80000002739d33c08e8ef35580000003dc93cb75c451d66c <|
  consChunk 288 0x8000000011d1389ce512bfe480000000a1d981d0777231f6800000011a36f74a6ae7987f <|
  consChunk 288 0x8000000019aba0eaaabcc9738000000035d40e746311f61c8000000063e64266d939005a <|
  consChunk 288 0x80000000073c1b88d3442e67800000000d0bdd3cdae58a7b8000000007a7f02f4c12eed8 <|
  consChunk 288 0x800000000a7124f03449895c8000000000cd44c6f668f892800000000aeae6714776e88b <|
  consChunk 288 0x800000000459d7c9682c162a80000000060c7e9b09818e6980000000011b71a10e5a6c93 <|
  consChunk 288 0x800000000039fa83c90de3ab8000000006323a8c3f5d1f8480000000008738cc14eabb76 <|
  consChunk 288 0x80000000000000001e33a57a80000000001c20815550e2168000000003e5edee22e6c96a <|
  0x8000000000089ebbf5c250a58000000000089e0633177d20800000000000000001df7046

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3789` pass. -/
theorem node3789_first : firstCheck 3789 node3789 = true := by
  cega

/-- The fields `13` to `24` of the node `3789` pass. -/
theorem node3789_second : fieldsCheck 13 12 3789 node3789 = true := by
  cega

/-- The stored value of the node `3790`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3790 : ℕ :=
  consChunk 288 0x7ffffffffffffd6d5f990ac87ffffffffffffced46ca17fa8000000000000324918ee50a <|
  consChunk 288 0x7ffffffffffffee61f43a1e9800000000000016bd118b55c80000000000001e28207e4aa <|
  consChunk 288 0x800000000000009f283e24247fffffffffffffbc82fbb6d780000000000000cc2c4ae8cd <|
  consChunk 288 0x7fffffffffffffd47584d6438000000000000055df5146cb7fffffffffffff8a3ed2f83c <|
  consChunk 288 0x800000000000003e2226003880000000000000478884cf927fffffffffffffbefa3fe86f <|
  consChunk 288 0x80000000000000130240bd677fffffffffffffc3c349cfd57fffffffffffffecfad2f810 <|
  consChunk 288 0x8000000000000002dc5dea617fffffffffffffdc7e3daf878000000000000022ac1bc74f <|
  consChunk 288 0x8000000000000018a96192117ffffffffffffffd310815de8000000000000021e1d93d4e <|
  consChunk 288 0x80000004c91d8e46985185c480000004acef6c5bc81b943780000000000000045f3ec80d <|
  consChunk 288 0x80000001a0bf2b59123ec8018000000272414964ccd1b66680000003da031604faa25a19 <|
  consChunk 288 0x8000000011d81f42220738a080000000a1fe1fb02690513d800000011a14f6a13c37a94e <|
  consChunk 288 0x8000000019c66b23242c407c800000003608f3dd1fe9e139800000006425be9c3b15a3ab <|
  consChunk 288 0x800000000737285db325a40b800000000d1465ef5772418c8000000007b07605a0f33a4c <|
  consChunk 288 0x800000000a66b5d2c60b941f8000000000ce114da01a43a4800000000ae79d88aed1b384 <|
  consChunk 288 0x80000000044def382df01fd2800000000608d8d3fa0f6b99800000000118d144c6a479dd <|
  consChunk 288 0x80000000003b37c2ba26ab2380000000062680c207462846800000000088ce7f9cde57ca <|
  consChunk 288 0x80000000000000001e1bfc2980000000001ce8350cedd6c38000000003e2d3f06aba4d71 <|
  0x800000000008973e671464a280000000000896881fd5732e800000000000000001de2c2e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3790` pass. -/
theorem node3790_first : firstCheck 3790 node3790 = true := by
  cega

/-- The fields `13` to `24` of the node `3790` pass. -/
theorem node3790_second : fieldsCheck 13 12 3790 node3790 = true := by
  cega

/-- The stored value of the node `3791`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3791 : ℕ :=
  consChunk 288 0x7ffffffffffffd67b847690d7ffffffffffffce7806f108b8000000000000329f9f7b983 <|
  consChunk 288 0x7ffffffffffffee2a3a773c9800000000000016ff83803aa80000000000001e75e1760e9 <|
  consChunk 288 0x80000000000000a13cdecf757fffffffffffffbba279e92d80000000000000ced52b3312 <|
  consChunk 288 0x7fffffffffffffd3deee9d518000000000000056e84959d57fffffffffffff88b77b47b1 <|
  consChunk 288 0x800000000000003ec736ab298000000000000048043fd4fe7fffffffffffffbe4578c4d5 <|
  consChunk 288 0x80000000000000130c2a85467fffffffffffffc3072bb9b17fffffffffffffecaae4c876 <|
  consChunk 288 0x8000000000000003354fe8617fffffffffffffdc30343bdc800000000000002364abb1a0 <|
  consChunk 288 0x8000000000000018ebc70a057ffffffffffffffd6ae0497b80000000000000224fd4423a <|
  consChunk 288 0x80000004c5a575a6fe06c6cd80000004a96af54183f8ab63800000000000000447b8f036 <|
  consChunk 288 0x80000001a01e14681f4a28d78000000270e2f31746272aad80000003d770490a3c19ac87 <|
  consChunk 288 0x8000000011ded1fefe9a41d480000000a220e64f20cb6b168000000119f03b70172c121b <|
  consChunk 288 0x8000000019e1a5def18b83ae80000000363deaf78db801398000000064645f83d8184822 <|
  consChunk 288 0x800000000732296ec27fde05800000000d1d822e5eca8f568000000007b939d7a68a5715 <|
  consChunk 288 0x800000000a5c9f02650825c28000000000ced10dd56efa45800000000ae4e949bf65d4e2 <|
  consChunk 288 0x80000000044242617f1901f8800000000605280c218cae9580000000011662b72cbaf511 <|
  consChunk 288 0x80000000003c7c48e6bf6fb780000000061a9629626e6b1880000000008a6425e2cf6d20 <|
  consChunk 288 0x80000000000000001e04094a80000000001db3dfa681166c8000000003df524d3b3738e6 <|
  0x8000000000088fba6e26ffa58000000000088f03a709441c800000000000000001dce3b6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3791` pass. -/
theorem node3791_first : firstCheck 3791 node3791 = true := by
  cega

/-- The fields `13` to `24` of the node `3791` pass. -/
theorem node3791_second : fieldsCheck 13 12 3791 node3791 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
