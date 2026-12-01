/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0963
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7800` to `7807` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7800` to `7807`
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

* `node7800` to `node7807`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7800_first`, `_second` to `node7807_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7800`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7800 : ℕ :=
  consChunk 288 0x7fffffffffffffae57b6ad2b7fffffffffffffa58afe990c800000000000005e033f7cd3 <|
  consChunk 288 0x7ffffffffffffff408217ff3800000000000001e418513eb8000000000000035ec817520 <|
  consChunk 288 0x7ffffffffffffffe7a2a91a28000000000000000cd8eea588000000000000000ecb5699e <|
  consChunk 288 0x7ffffffffffffffbe60995ac8000000000000004b69b98e87ffffffffffffffef2f175af <|
  consChunk 288 0x80000000000000073e77cf277fffffffffffffffea036bb37ffffffffffffff8871c8a29 <|
  consChunk 288 0x80000000000000037e65b5227ffffffffffffffb55bb1e0b80000000000000027fffdd9c <|
  consChunk 288 0x80000000000000011e6ba0517ffffffffffffffe1f84c4c7800000000000000142707e65 <|
  consChunk 288 0x7ffffffffffffffea00a5db880000000000000024ae3662a7fffffffffffffff5d787104 <|
  consChunk 288 0x80000003122874d2d0c172c780000002ef80d16dab97788f7ffffffffffffffd3d74f9c2 <|
  consChunk 288 0x8000000132156a28a48e5e7280000001bd320d96e0de98ee800000029d125e24169cdb4a <|
  consChunk 288 0x800000000d5aadb5f31d5e808000000078bd32ad2ea48a9680000000d20a4b0f8af1d9cf <|
  consChunk 288 0x8000000013cb33cc90a26f7780000000286f3b70f0f36740800000004a4e07fe5e787045 <|
  consChunk 288 0x80000000035f8f617e1091e1800000000ab8370fcea57d3580000000062ffebe8d423324 <|
  consChunk 288 0x8000000007efa05c52cf287b800000000037815a6af239bf8000000008c5147d6e2ba83b <|
  consChunk 288 0x8000000003e95b4de21915a58000000004b8daed860fa606800000000130a49b89aeb6a4 <|
  consChunk 288 0x80000000004d6f61f1f5616f800000000571b78438c5df34800000000089bf33f3f46473 <|
  consChunk 288 0x80000000000000001ea5b8dc800000000031146befd4384a800000000329f6de7905e395 <|
  0x8000000000067eae74afd0e28000000000067e11170f60ba8000000000000000024d6e59

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7800` pass. -/
theorem node7800_first : firstCheck 7800 node7800 = true := by
  cega

/-- The fields `13` to `24` of the node `7800` pass. -/
theorem node7800_second : fieldsCheck 13 12 7800 node7800 = true := by
  cega

/-- The stored value of the node `7801`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7801 : ℕ :=
  consChunk 288 0x7fffffffffffffabeb975b7f7fffffffffffffa325b693768000000000000060367944f0 <|
  consChunk 288 0x7ffffffffffffff256fe2eb18000000000000020407f7da7800000000000003823a6b170 <|
  consChunk 288 0x7fffffffffffffff46c450dd80000000000000006704b5f6800000000000000221c8870f <|
  consChunk 288 0x7ffffffffffffffbc7fce6478000000000000004fc35d9707ffffffffffffffe7e316479 <|
  consChunk 288 0x800000000000000784e7133f80000000000000002f9233a07ffffffffffffff84b0a1d2b <|
  consChunk 288 0x8000000000000003adfd072a7ffffffffffffffb013a0bbc80000000000000027d45d725 <|
  consChunk 288 0x80000000000000011eb407177ffffffffffffffdca99fb2280000000000000017295abca <|
  consChunk 288 0x7ffffffffffffffec3ea8f51800000000000000246435e637fffffffffffffffa9045cbd <|
  consChunk 288 0x800000030a96abe044bbb07080000002e7f3cc43769577e17ffffffffffffffd37fe9c55 <|
  consChunk 288 0x800000013012dd04db0d1d6680000001b9b6a111792cca5c80000002972236a964d873bf <|
  consChunk 288 0x800000000d50b0cbc86e592e80000000784eda17909da2f080000000d0f6dcef1f007d83 <|
  consChunk 288 0x8000000013bd6504c278019a80000000285bc9e3a9dee76f800000004a2214a933ba60c5 <|
  consChunk 288 0x8000000003554b169ea486f3800000000aab76333093c98180000000062b21b2052351c5 <|
  consChunk 288 0x8000000007d95712900919fc800000000036d15b0808892e8000000008b3f0b9261b6b73 <|
  consChunk 288 0x8000000003deddc6bb16f90b8000000004aba8e80fea32bd80000000012ecba4948ab048 <|
  consChunk 288 0x80000000004d6449509ff86c80000000056888d7df32b9008000000000891e49c84c5fef <|
  consChunk 288 0x80000000000000001e8f766e80000000003194f0df1022b080000000032a4991aa8d1792 <|
  0x80000000000674d221518aa38000000000067434898cb6088000000000000000024b8142

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7801` pass. -/
theorem node7801_first : firstCheck 7801 node7801 = true := by
  cega

/-- The fields `13` to `24` of the node `7801` pass. -/
theorem node7801_second : fieldsCheck 13 12 7801 node7801 = true := by
  cega

/-- The stored value of the node `7802`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7802 : ℕ :=
  consChunk 288 0x7fffffffffffffa98869460a7fffffffffffffa0ca50dc9380000000000000625fe722cb <|
  consChunk 288 0x7ffffffffffffff0a787ba6680000000000000223b7a458d800000000000003a54596251 <|
  consChunk 288 0x8000000000000000143ee1ad80000000000000000048c24c800000000000000356fee39f <|
  consChunk 288 0x7ffffffffffffffbaa7c30818000000000000005416b13247ffffffffffffffe08edaabb <|
  consChunk 288 0x8000000000000007c994ef2e800000000000000074c8960f7ffffffffffffff810606c6d <|
  consChunk 288 0x8000000000000003dc9d05e27ffffffffffffffaae0e040980000000000000027a1fc93a <|
  consChunk 288 0x80000000000000011eaa5c447ffffffffffffffd762ad1118000000000000001a24179a7 <|
  consChunk 288 0x7ffffffffffffffee908ce7c800000000000000240dbe64a7ffffffffffffffff5243c0b <|
  consChunk 288 0x800000030303e19d06f5704e80000002e067cf32835b62377ffffffffffffffd336038ab <|
  consChunk 288 0x800000012e0b5a2e6648f85680000001b6365fa7c05eb2b980000002912e5c31a1f16fa6 <|
  consChunk 288 0x800000000d4668553b42cbc88000000077ddce664d33bd2480000000cfdf1913db8251ee <|
  consChunk 288 0x8000000013afa035d5c74d2d80000000284801ab3b16a8a28000000049f4cac60f58ed91 <|
  consChunk 288 0x80000000034b10a0146aea8b800000000a9ed67528c2f7188000000006264eea27c39534 <|
  consChunk 288 0x8000000007c31f5c98600d9d800000000036250fc3721f4d8000000008a2f1bea2097873 <|
  consChunk 288 0x8000000003d4533d8ff3829980000000049e5c3b5a6ae6dc80000000012d025d8a5a704a <|
  consChunk 288 0x80000000004d503a2d930d6b80000000055ef79a4d6f27b2800000000088775e964de4e8 <|
  consChunk 288 0x80000000000000001e78ed968000000000320d0433f4280080000000032a4ea0c406e85b <|
  0x8000000000066aed87d89d788000000000066a4fb73e48e7800000000000000002498ffa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7802` pass. -/
theorem node7802_first : firstCheck 7802 node7802 = true := by
  cega

/-- The fields `13` to `24` of the node `7802` pass. -/
theorem node7802_second : fieldsCheck 13 12 7802 node7802 = true := by
  cega

/-- The stored value of the node `7803`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7803 : ℕ :=
  consChunk 288 0x7fffffffffffffa72e2b31c27fffffffffffff9e78c46c4b80000000000000647f96ccb0 <|
  consChunk 288 0x7fffffffffffffeef9ca1b3480000000000000243268d27c800000000000003c7e91ed6c <|
  consChunk 288 0x8000000000000000e2a1955e7fffffffffffffff995ba47680000000000000048c53ef71 <|
  consChunk 288 0x7ffffffffffffffb8d7a41b28000000000000005864e88a87ffffffffffffffd9314dc73 <|
  consChunk 288 0x80000000000000080c88a8ce8000000000000000b9a49f207ffffffffffffff7d710151a <|
  consChunk 288 0x80000000000000040a411c3a7ffffffffffffffa5c3934338000000000000002768f36aa <|
  consChunk 288 0x80000000000000011e52e6bc7ffffffffffffffd22447c6e8000000000000001d171364f <|
  consChunk 288 0x7fffffffffffffff0f628d4680000000000000023ab08a98800000000000000041cb46f2 <|
  consChunk 288 0x80000002fb703a8587c808bf80000002d8dcfa27658c55307ffffffffffffffd2f9bc3a8 <|
  consChunk 288 0x800000012bfeebdebd29679480000001b2b15d9cd235f6ae800000028b36ef46aa341132 <|
  consChunk 288 0x800000000d3bd38c57ba2f3380000000776a0b4477f2532180000000cec300fa573c64de <|
  consChunk 288 0x8000000013a1e4e2f80e1939800000002833df8fca1f76e88000000049c6244fdd347045 <|
  consChunk 288 0x800000000340e01b69d07776800000000a92583a0804b0dd80000000062186a3c0af4cce <|
  consChunk 288 0x8000000007acfab135e419bd8000000000357c832425733b800000000892181f3a492838 <|
  consChunk 288 0x8000000003c9be6bea65cd0b800000000490f6259a38eae180000000012b49423779d913 <|
  consChunk 288 0x80000000004d3358071980e580000000055505f63fc5105a800000000087ca9683db79af <|
  consChunk 288 0x80000000000000001e621d978000000000327c4d8a11872780000000032a0473b4dc96d7 <|
  0x8000000000066100c86f8af08000000000066062c0541bef800000000000000002479a8f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7803` pass. -/
theorem node7803_first : firstCheck 7803 node7803 = true := by
  cega

/-- The fields `13` to `24` of the node `7803` pass. -/
theorem node7803_second : fieldsCheck 13 12 7803 node7803 = true := by
  cega

/-- The stored value of the node `7804`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7804 : ℕ :=
  consChunk 288 0x7fffffffffffffa4dd1a64067fffffffffffff9c3149f9aa80000000000000669556aa66 <|
  consChunk 288 0x7fffffffffffffed4dfc976b8000000000000026250ed8d3800000000000003ea213131c <|
  consChunk 288 0x8000000000000001b1d295e57fffffffffffffff324acfaf8000000000000005c19e3eb1 <|
  consChunk 288 0x7ffffffffffffffb70f6fa5b8000000000000005caddef657ffffffffffffffd1cb1880b <|
  consChunk 288 0x80000000000000084dba7f008000000000000000fe21844e7ffffffffffffff79f1b3024 <|
  consChunk 288 0x800000000000000436db58867ffffffffffffffa0bc81fad80000000000000027291c1b5 <|
  consChunk 288 0x80000000000000011db5020f7ffffffffffffffccefecb768000000000000002001ed9ea <|
  consChunk 288 0x7fffffffffffffff36ee79da800000000000000233c8b37180000000000000008ee3efdd <|
  consChunk 288 0x80000002f3dc0a3bd9cbc4ea80000002d153986666c6eded7ffffffffffffffd2cafdf3e <|
  consChunk 288 0x8000000129edb3ca940de0bd80000001af27ce20575dee6c80000002853c3ae51bcfa421 <|
  consChunk 288 0x800000000d30f2ed019915898000000076f39755b04bb5bd80000000cda2a7e097ae5fb2 <|
  consChunk 288 0x8000000013943412f3e64d7b80000000281f63caca75ede28000000049962219558dcbbf <|
  consChunk 288 0x800000000336b9dfaa14dae8800000000a85fcb8303f262a80000000061cc979a4064832 <|
  consChunk 288 0x800000000796eb572ce017b8800000000034d79e1c7189348000000008816533b322bd52 <|
  consChunk 288 0x8000000003bf22af555438a58000000004837826bc164e62800000000129a0e4f5821b8e <|
  consChunk 288 0x80000000004d0dee34b380c580000000054ab6d8f6c80863800000000087181a58826ba7 <|
  consChunk 288 0x80000000000000001e4b05c3800000000032e29d95ef870580000000032969e996885dce <|
  0x800000000006570c0c60ef31800000000006566dce1e3b4d80000000000000000245a110

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7804` pass. -/
theorem node7804_first : firstCheck 7804 node7804 = true := by
  cega

/-- The fields `13` to `24` of the node `7804` pass. -/
theorem node7804_second : fieldsCheck 13 12 7804 node7804 = true := by
  cega

/-- The stored value of the node `7805`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7805 : ℕ :=
  consChunk 288 0x7fffffffffffffa295ab7d367fffffffffffff99f45484248000000000000068a0bcf4e5 <|
  consChunk 288 0x7fffffffffffffeba47cb39e80000000000000281305e6718000000000000040be702089 <|
  consChunk 288 0x8000000000000002819acd727ffffffffffffffecb2f14818000000000000006f693dbc8 <|
  consChunk 288 0x7ffffffffffffffb54fdb33880000000000000060f040b1a7ffffffffffffffca5e6e3d2 <|
  consChunk 288 0x80000000000000088d15916880000000000000014237e0cd7ffffffffffffff76893236b <|
  consChunk 288 0x80000000000000046255b4de7ffffffffffffff9bcd05f0980000000000000026e21c72f <|
  consChunk 288 0x80000000000000011cdaa0487ffffffffffffffc7c7aca6d80000000000000022e4150b2 <|
  consChunk 288 0x7fffffffffffffff5f9d215480000000000000022c2f1ad98000000000000000dc50ddb6 <|
  consChunk 288 0x80000002ec47cd1597a0940b80000002c9cc1aafa24fc1437ffffffffffffffd2a984825 <|
  consChunk 288 0x8000000127d7e7e1b7d2084280000001ab99ff00f4bb50f8800000027f3eae9c43db80a7 <|
  consChunk 288 0x800000000d25c80630e06ced80000000767a829db6fcefec80000000cc7e304eaa192473 <|
  consChunk 288 0x8000000013868fd99d128ab580000000280a91434ca5b83a800000004964caa890967532 <|
  consChunk 288 0x80000000032c9e7a6aca83c7800000000a79c5a0b92014e3800000000618183530d1cfbc <|
  consChunk 288 0x800000000780f43e13f96a2b8000000000343625e45ba759800000000870dad07b5c5a29 <|
  consChunk 288 0x8000000003b483e3368ff0eb800000000475e3fcf66d9bbc80000000012809cfd1cf7f91 <|
  consChunk 288 0x80000000004ce0704976736b8000000005400ddce4e2c7b68000000000866015eb8e2656 <|
  consChunk 288 0x80000000000000001e33a57a8000000000333ff189bdf7868000000003287e52b8d75645 <|
  0x8000000000064d0f80e278778000000000064c710dd7b44f80000000000000000243a38b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7805` pass. -/
theorem node7805_first : firstCheck 7805 node7805 = true := by
  cega

/-- The fields `13` to `24` of the node `7805` pass. -/
theorem node7805_second : fieldsCheck 13 12 7805 node7805 = true := by
  cega

/-- The stored value of the node `7806`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7806 : ℕ :=
  consChunk 288 0x7fffffffffffffa0587708107fffffffffffff97c27cedac800000000000006aa13b4af8 <|
  consChunk 288 0x7fffffffffffffe9fdc0c0188000000000000029fbcc3eba8000000000000042d31da8c7 <|
  consChunk 288 0x800000000000000351b01dd87ffffffffffffffe6428a9aa80000000000000082ad5ab3c <|
  consChunk 288 0x7ffffffffffffffb39a117a98000000000000006529f6fcb7ffffffffffffffc2ee82647 <|
  consChunk 288 0x8000000000000008ca7ccc67800000000000000185de82ce7ffffffffffffff733930005 <|
  consChunk 288 0x80000000000000048c9543507ffffffffffffff96f6d46fb80000000000000026937c227 <|
  consChunk 288 0x80000000000000011bcf3b167ffffffffffffffc2adf50df80000000000000025bcd7335 <|
  consChunk 288 0x7fffffffffffffff895abf26800000000000000223f09945800000000000000129ef8ac0 <|
  consChunk 288 0x80000002e4b418cba3c04de580000002c247093473f514d87ffffffffffffffd294eceb6 <|
  consChunk 288 0x8000000125bdcab4634fb70f80000001a8084e9e4806b66a80000002793ed0be07ccb6dc <|
  consChunk 288 0x800000000d1a550fdc180b108000000075fee2e436312abd80000000cb55c6576d4658b7 <|
  consChunk 288 0x800000001378faa410708d5a8000000027f56c303cfaa40e80000000493227d42b57e033 <|
  consChunk 288 0x8000000003228ea0be5096be800000000a6db4ad8b674a65800000000613739461476582 <|
  consChunk 288 0x80000000076b18aeb99c574b80000000003397c1f7788e7c8000000008607add82636dd1 <|
  consChunk 288 0x8000000003a9e61b462cda338000000004683b941ce0150c80000000012684647a59cb84 <|
  consChunk 288 0x80000000004cab726160086d8000000005350f162643d05b800000000085a2b52f18cfd1 <|
  consChunk 288 0x80000000000000001e1bfc29800000000033946e70fd02db800000000327415b16621280 <|
  0x800000000006430b54d55080800000000006426cae66fe8380000000000000000241a20e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7806` pass. -/
theorem node7806_first : firstCheck 7806 node7806 = true := by
  cega

/-- The fields `13` to `24` of the node `7806` pass. -/
theorem node7806_second : fieldsCheck 13 12 7806 node7806 = true := by
  cega

/-- The stored value of the node `7807`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7807 : ℕ :=
  consChunk 288 0x7fffffffffffff9e261e0b517fffffffffffff959c652988800000000000006c963a6525 <|
  consChunk 288 0x7fffffffffffffe85a44fd40800000000000002bded9bd0b8000000000000044df89118e <|
  consChunk 288 0x800000000000000421c3a4a37ffffffffffffffdfd599f7880000000000000095dff5c07 <|
  consChunk 288 0x7ffffffffffffffb1ef561818000000000000006958be9c57ffffffffffffffbb7ec74d0 <|
  consChunk 288 0x800000000000000905d1c1d38000000000000001c90b9c5d7ffffffffffffff70037ae1a <|
  consChunk 288 0x8000000000000004b57e8ac17ffffffffffffff923bb34c5800000000000000263cc2937 <|
  consChunk 288 0x80000000000000011a9e6f517ffffffffffffffbda543816800000000000000288b775dc <|
  consChunk 288 0x7fffffffffffffffb411d39b80000000000000021b1a8b6d8000000000000001779bf5c6 <|
  consChunk 288 0x80000002dd2187a243cfb01480000002bac4f06d2b684c6a7ffffffffffffffd28cca40d <|
  consChunk 288 0x80000001239fa125c2cf7ecc80000001a4731e4c19bee7dd80000002733d2ba270927183 <|
  consChunk 288 0x800000000d0e9c5c3d9d672a800000007580cedb00e3690780000000ca2997cff4e11f37 <|
  consChunk 288 0x80000000136b766e040df49d8000000027dff86a3723a1f18000000048fe43a396d47c6d <|
  consChunk 288 0x8000000003188b174fa5638b800000000a61cb2e75b4420b80000000060edc11f2e8d69e <|
  consChunk 288 0x8000000007555be4f3123620800000000032fc09620e2c8180000000085046e9ccf87a9d <|
  consChunk 288 0x80000000039f4d4e9d50cc1380000000045a80eb376bdcdf80000000012510c371822c57 <|
  consChunk 288 0x80000000004c6f9b480b4cb3800000000529becb9bafedc7800000000084e020f1f80f2f <|
  consChunk 288 0x80000000000000001e04094a800000000033e0559faa543a800000000325b2e9fbf47a77 <|
  0x80000000000638ffb9fe70df8000000000063860e19650248000000000000000023f9ca7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7807` pass. -/
theorem node7807_first : firstCheck 7807 node7807 = true := by
  cega

/-- The fields `13` to `24` of the node `7807` pass. -/
theorem node7807_second : fieldsCheck 13 12 7807 node7807 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
