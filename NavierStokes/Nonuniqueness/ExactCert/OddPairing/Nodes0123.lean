/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0111
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `984` to `991` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `984` to `991`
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

* `node0984` to `node0991`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0984_first`, `_second` to `node0991_first`, `_second`: the two tests of a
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

/-- The stored value of the node `984`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0984 : ℕ :=
  consChunk 288 0x8000000000006015d52cf28180000000000154629b30a41c7ffffffffffe81fa5b47de99 <|
  consChunk 288 0x80000000000028f0762fdb287fffffffffffa0297f79bf6b7fffffffffffad86d802b0f0 <|
  consChunk 288 0x7fffffffffffe47b7a842ca4800000000000133ba4f390087fffffffffffc60dc662bfe2 <|
  consChunk 288 0x80000000000002661ea82d057fffffffffffeaa2dce4f4d580000000000021473d31366d <|
  consChunk 288 0x7fffffffffffeebc4a24c79a7ffffffffffff6680d8f215e800000000000127224321bb2 <|
  consChunk 288 0x7ffffffffffffd79f8993e0480000000000009629ff27b1180000000000005113823bbfd <|
  consChunk 288 0x7ffffffffffffa01d0b568d28000000000000ef419e71ded7ffffffffffffa09a0a4c972 <|
  consChunk 288 0x7ffffffffffff4506c7afcf67ffffffffffffef2131cd3197ffffffffffffc810b811c02 <|
  consChunk 288 0x800000000121f68af3b9bff2800000000190f0fb426926ca7ffffffffffffd578977e34b <|
  consChunk 288 0x80000000004a74df2e33b528800000000069e928289f1a6d8000000000919e6db423ecac <|
  consChunk 288 0x80000000002a14f03e717566800000000029b5a4ee7a1c2880000000002eba9edd76ea18 <|
  consChunk 288 0x80000000000d9b7ccdd8948b800000000001a2b8d766781f800000000005800cd020b1f9 <|
  consChunk 288 0x800000000003f9a45e7b0d4f80000000000928d7e7524bb480000000004fffdbc48d758c <|
  consChunk 288 0x80000000000710bd5cb497d98000000000175a247acdf3b6800000000004ff4d6e4f295b <|
  consChunk 288 0x80000000000a85c9a26d6d038000000000037ccac68ba8cf800000000003de1ea6b96c31 <|
  consChunk 288 0x8000000000167a1b35157fe68000000000073983047ccd9e80000000001b6c680ceba314 <|
  consChunk 288 0x800000000000272dac2deaad80000000000cd17abc66ef2b800000000006a4330e0a508c <|
  0x8000000000008ddb97f97c9f800000000003c7e21a9e26ce8000000000000006084a7897

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `984` pass. -/
theorem node0984_first : firstCheck 984 node0984 = true := by
  cega

/-- The fields `13` to `24` of the node `984` pass. -/
theorem node0984_second : fieldsCheck 13 12 984 node0984 = true := by
  cega

/-- The stored value of the node `985`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0985 : ℕ :=
  consChunk 288 0x8000000000005cf253c32e668000000000014b0e7a6699327ffffffffffe8d879ca03163 <|
  consChunk 288 0x80000000000027dbf9db94927fffffffffffa321e0bfb9277fffffffffffaf9c059ed518 <|
  consChunk 288 0x7fffffffffffe566efd58e5a80000000000012cf6bc59fa27fffffffffffc7c236119bad <|
  consChunk 288 0x80000000000002947dc438b37fffffffffffeba70d64be33800000000000208d1e734c11 <|
  consChunk 288 0x7fffffffffffef99a320e07c7ffffffffffff6a08070bb2b800000000000122adf3f8d1e <|
  consChunk 288 0x7ffffffffffffd465ce7a2eb800000000000094202768f6c80000000000004eb05ce03cd <|
  consChunk 288 0x7ffffffffffffa334ad2a2508000000000000e3bd5b01dc57ffffffffffffa27778b7205 <|
  consChunk 288 0x7ffffffffffff4c65d36a42c7fffffffffffff17f0fbb6d17ffffffffffffc713c266392 <|
  consChunk 288 0x800000000118d111e2385cd18000000001850c1638318a3d7ffffffffffffd886bd04aea <|
  consChunk 288 0x8000000000489448fadbfe22800000000066b27f9bf1a84780000000008cf01b7de925db <|
  consChunk 288 0x800000000028864e78e6af6f8000000000295663c60b362380000000002df0a24a7ff3c9 <|
  consChunk 288 0x80000000000c4ea6bd6dd33d800000000001d27d88a38f57800000000005b619b52a2067 <|
  consChunk 288 0x800000000003ce63cd7781918000000000098555c8c7a7db80000000004cf9606aba6786 <|
  consChunk 288 0x800000000006a3a58b9ae876800000000016cc061595708c800000000004381a0c1acbb7 <|
  consChunk 288 0x80000000000987c531bfd7818000000000034ebb2a0ea97e800000000003d493a247c18b <|
  consChunk 288 0x800000000016376c10a441d7800000000006bd02e5273eff80000000001a99ee5d6b963d <|
  consChunk 288 0x800000000000260c465ff92280000000000cda92ac3c915d80000000000648dac8f54dbb <|
  0x8000000000008bb9fb0c11ab800000000003b2bc7a3f46198000000000000005e4ed4ff8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `985` pass. -/
theorem node0985_first : firstCheck 985 node0985 = true := by
  cega

/-- The fields `13` to `24` of the node `985` pass. -/
theorem node0985_second : fieldsCheck 13 12 985 node0985 = true := by
  cega

/-- The stored value of the node `986`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0986 : ℕ :=
  consChunk 288 0x80000000000059da50079bfe80000000000141c05eef79e77ffffffffffe98f88e587cd3 <|
  consChunk 288 0x80000000000026c8b60ac0f27fffffffffffa612c75cc6e57fffffffffffb1b29a9d9241 <|
  consChunk 288 0x7fffffffffffe64cdd8305248000000000001260c120cf827fffffffffffc974a6f118b6 <|
  consChunk 288 0x80000000000002bf41b5ee827fffffffffffeca11aeb80a88000000000001fce28d240a2 <|
  consChunk 288 0x7ffffffffffff06e8e3d2f8d7ffffffffffff6d95340190380000000000011dda95b9dd1 <|
  consChunk 288 0x7ffffffffffffd18cfa418ca800000000000091fc937c95f80000000000004c3c2921be0 <|
  consChunk 288 0x7ffffffffffffa65c993a9798000000000000d88dc0d391b7ffffffffffffa45d718b65e <|
  consChunk 288 0x7ffffffffffff53b2c4e815e7fffffffffffff3a5382b5977ffffffffffffc62fec6a1a2 <|
  consChunk 288 0x80000000010faa00829d73bc8000000001791a92735ed8c77ffffffffffffdb7415e0e82 <|
  consChunk 288 0x800000000046a2eeb2bc80a4800000000063729cc55f2d3c8000000000883db3c34ce500 <|
  consChunk 288 0x800000000027036659975338800000000028e31a54f1c00180000000002d14b2b538e194 <|
  consChunk 288 0x80000000000b1d9f7a9760ec80000000000204b14069f8f3800000000005e724de0c244b <|
  consChunk 288 0x800000000003a36c83e3f3b1800000000009dfa09611ca9c800000000049f38d94981b08 <|
  consChunk 288 0x80000000000638987af89734800000000016374348fbc85280000000000385bf10f86522 <|
  consChunk 288 0x80000000000895fe91ad11cb800000000003216eeccfb858800000000003d20a027f54a9 <|
  consChunk 288 0x800000000015ea704da0e85d80000000000641d87ba462cb800000000019bf313650d110 <|
  consChunk 288 0x80000000000024ecb20e4c8780000000000cdca330a609de800000000005eb6e1e134bbd <|
  0x800000000000898b7d4ed7c98000000000039dabdd96a6fb8000000000000005c1d0809e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `986` pass. -/
theorem node0986_first : firstCheck 986 node0986 = true := by
  cega

/-- The fields `13` to `24` of the node `986` pass. -/
theorem node0986_second : fieldsCheck 13 12 986 node0986 = true := by
  cega

/-- The stored value of the node `987`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0987 : ℕ :=
  consChunk 288 0x80000000000056ce886ecc678000000000013879d75e632b7ffffffffffea44ac58e7287 <|
  consChunk 288 0x80000000000025b6804512e97fffffffffffa8fb59109e977fffffffffffb3ca6cd4c1ae <|
  consChunk 288 0x7fffffffffffe72d89525d2c80000000000011efc1dc41987fffffffffffcb2460cdb1c5 <|
  consChunk 288 0x80000000000002e62c366b647fffffffffffed913ad9338b8000000000001f0af8683a59 <|
  consChunk 288 0x7ffffffffffff13b1cd472bc7ffffffffffff71286298736800000000000118b0ba7e71e <|
  consChunk 288 0x7ffffffffffffcf11a018daf80000000000008fbe302d867800000000000049bbaedd273 <|
  consChunk 288 0x7ffffffffffffa98f8a785c88000000000000cdb65e77b9f7ffffffffffffa64c1d1a9a4 <|
  consChunk 288 0x7ffffffffffff5ae7ab34c437fffffffffffff596df7bf057ffffffffffffc568affbe38 <|
  consChunk 288 0x8000000001068a3c20da058f80000000016d276fd28461247ffffffffffffde3fa04b711 <|
  consChunk 288 0x800000000044a3bdfd5e6a298000000000602d8fde6ff95d8000000000838bae79420907 <|
  consChunk 288 0x8000000000258c75c7a7af128000000000285d24d71dec6e80000000002c28e57505ee2d <|
  consChunk 288 0x80000000000a07541505cd618000000000023847e05cc88d80000000000612f0a63511af <|
  consChunk 288 0x80000000000378ec43b49b3d80000000000a3695e2a80a6a800000000046f1ad9ab20add <|
  consChunk 288 0x800000000005d0167312aea58000000000159ccaa1bd1bb3800000000002e78b78dd2667 <|
  consChunk 288 0x800000000007b14f3e261295800000000002f5143bb1ec14800000000003d5bfcd89e4c1 <|
  consChunk 288 0x80000000001593d8d29b6c65800000000005c8e69ce0281b800000000018ddb6a0cb7c54 <|
  consChunk 288 0x80000000000023cf259fd63d80000000000cd7e2c3a2df888000000000058ce2de3e07cf <|
  0x80000000000087518628dc3680000000000388bb4f7b9e0780000000000000059f02adcc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `987` pass. -/
theorem node0987_first : firstCheck 987 node0987 = true := by
  cega

/-- The fields `13` to `24` of the node `987` pass. -/
theorem node0987_second : fieldsCheck 13 12 987 node0987 = true := by
  cega

/-- The stored value of the node `988`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0988 : ℕ :=
  consChunk 288 0x80000000000053cfb9179b4f8000000000012f3cfcf5b4877ffffffffffeaf7b984aebe1 <|
  consChunk 288 0x80000000000024a54b800f147fffffffffffabdab697b6b37fffffffffffb5e320214c95 <|
  consChunk 288 0x7fffffffffffe8092bad4365800000000000117c99d8c8087fffffffffffccd0aa11f93f <|
  consChunk 288 0x800000000000030912686dde7fffffffffffee77a6f851e38000000000001e4432239857 <|
  consChunk 288 0x7ffffffffffff1ff681dd1ac7ffffffffffff74c12ab0744800000000000113394f47fbc <|
  consChunk 288 0x7ffffffffffffccefc9f3fdb80000000000008d64a855e4d800000000000047336564bca <|
  consChunk 288 0x7ffffffffffffacc891146a18000000000000c33a01745747ffffffffffffa843529249c <|
  consChunk 288 0x7ffffffffffff61ff2815c027fffffffffffff7574c423887ffffffffffffc4c0aba07e2 <|
  consChunk 288 0x8000000000fd79bc06db84048000000001613d4d32faff207ffffffffffffe0e8bc7ea24 <|
  consChunk 288 0x80000000004299b19ecb7ec280000000005ce70ae4d0063f80000000007ede6fe455e3aa <|
  consChunk 288 0x80000000002421a30f01892e800000000027c606d0d30cda80000000002b2f3d6427e9e2 <|
  consChunk 288 0x8000000000090a916b5666218000000000026c5214db525880000000000639502e67e73b <|
  consChunk 288 0x8000000000034f0ccd54297f80000000000a8932700f7b9c800000000043f6cc5c33b1d9 <|
  consChunk 288 0x8000000000056a8fa3094cd0800000000014fd89376c43278000000000025caa7abe9404 <|
  consChunk 288 0x800000000006da5e18e76e35800000000002c9d411c7a10f800000000003dee9305ed364 <|
  consChunk 288 0x800000000015345f2c4f250980000000000552f823c277ec800000000017f6fd37db3998 <|
  consChunk 288 0x80000000000022b3e2c3961780000000000ccc94d00317688000000000052e215da2c71c <|
  0x800000000000850d9a90ca4280000000000373f085c7429080000000000000057c8d07a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `988` pass. -/
theorem node0988_first : firstCheck 988 node0988 = true := by
  cega

/-- The fields `13` to `24` of the node `988` pass. -/
theorem node0988_second : fieldsCheck 13 12 988 node0988 = true := by
  cega

/-- The stored value of the node `989`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0989 : ℕ :=
  consChunk 288 0x80000000000050de9a22692d800000000001260c603311827ffffffffffeba882aeae0e8 <|
  consChunk 288 0x800000000000239525a185b27fffffffffffaeaffe92aec17fffffffffffb7fc2c23d9f7 <|
  consChunk 288 0x7fffffffffffe8dff01b25f580000000000011078234d0217fffffffffffce78ca03b580 <|
  consChunk 288 0x8000000000000327dba8bf5b7fffffffffffef549c56ee528000000000001d7a81163a2e <|
  consChunk 288 0x7ffffffffffff2bb901061477ffffffffffff785ec45428d80000000000010d7d78ba29f <|
  consChunk 288 0x7ffffffffffffcb23116039680000000000008af05466b2d800000000000044a76ca5d76 <|
  consChunk 288 0x7ffffffffffffb00319c4e7d8000000000000b91ac146a3a7ffffffffffffaa429ff33e1 <|
  consChunk 288 0x7ffffffffffff68f471224d97fffffffffffff8e9cb8cbca7ffffffffffffc439afc80f2 <|
  consChunk 288 0x8000000000f47f831023e946800000000155665ad9241a8f7ffffffffffffe36f23fc9eb <|
  consChunk 288 0x80000000004087c8a403471c800000000059a25c3e05390a80000000007a3a4040f3eb95 <|
  consChunk 288 0x800000000022c2fe9475a0128000000000271f64e648c54e80000000002a29a4376853d0 <|
  consChunk 288 0x8000000000082609b52828b68000000000029fffb02da9648000000000065a2516ff5c2b <|
  consChunk 288 0x80000000000325f3b9ba60cd80000000000ad695484d577380000000004105b3d3de8b4e <|
  consChunk 288 0x8000000000050864012210058000000000145a6887e661fc800000000001e428fbac97a9 <|
  consChunk 288 0x80000000000611a0a71e591a8000000000029fd21fcb5df9800000000003ecb55c0af53c <|
  consChunk 288 0x800000000014ccc35c7b8d14800000000004e0beb0ef2c798000000000170c7853728882 <|
  consChunk 288 0x800000000000219b349bb4ad80000000000cbb07995e8a67800000000004d001a6af2bf9 <|
  0x80000000000082c13f5430958000000000035f54afae421780000000000000055a7e1c08

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `989` pass. -/
theorem node0989_first : firstCheck 989 node0989 = true := by
  cega

/-- The fields `13` to `24` of the node `989` pass. -/
theorem node0989_second : fieldsCheck 13 12 989 node0989 = true := by
  cega

/-- The stored value of the node `990`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0990 : ℕ :=
  consChunk 288 0x8000000000004dfbde32fec38000000000011ceaf364b27e7ffffffffffec56d7e1ed582 <|
  consChunk 288 0x80000000000022863497b1817fffffffffffb17a50672de87fffffffffffba14e2b38185 <|
  consChunk 288 0x7fffffffffffe9b1f5f7044b8000000000001090bf601f4b7fffffffffffd01c0af5cac4 <|
  consChunk 288 0x80000000000003428033741b7ffffffffffff0285a3600be8000000000001cae93c78169 <|
  consChunk 288 0x7ffffffffffff36fba51f9557ffffffffffff7c0013e4a758000000000001078670d1d05 <|
  consChunk 288 0x7ffffffffffffc9a6b7dfc18800000000000088622862fb88000000000000421b87848f2 <|
  consChunk 288 0x7ffffffffffffb33af39dcdf8000000000000af5a0b2b4f47ffffffffffffac4952c6f4f <|
  consChunk 288 0x7ffffffffffff6fc34f2d91b7fffffffffffffa51a6a0b947ffffffffffffc3d4ce13ead <|
  consChunk 288 0x8000000000eba1b24e51e6fc800000000149ac4263531db97ffffffffffffe5d2e10ada3 <|
  consChunk 288 0x80000000003e70f80e0f25eb8000000000566274f7ac97a1800000000075a33ac38ca981 <|
  consChunk 288 0x800000000021708531f7662d8000000000266afac2d39fcb80000000002919e9ba7bf7d1 <|
  consChunk 288 0x800000000007585a3c5390df800000000002d29feaa2ae8a800000000006755eec4f6763 <|
  consChunk 288 0x800000000002fdc267d3f23680000000000b1e01a55136d780000000003e20ea3b25c71b <|
  consChunk 288 0x800000000004a9e3a20d5842800000000013b44c7ea113b18000000000017cfad2aa1ccf <|
  consChunk 288 0x800000000005575cb00131a6800000000002772ccebe5c77800000000003fe5368db695e <|
  consChunk 288 0x8000000000145dc9e29f425f80000000000472d23c7b43978000000000161f8ca9e25e47 <|
  consChunk 288 0x80000000000020856dc27e2180000000000ca391de59ecb7800000000004734920cb2d39 <|
  0x800000000000806decdb0cf88000000000034aedbc436474800000000000000538dd59d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `990` pass. -/
theorem node0990_first : firstCheck 990 node0990 = true := by
  cega

/-- The fields `13` to `24` of the node `990` pass. -/
theorem node0990_second : fieldsCheck 13 12 990 node0990 = true := by
  cega

/-- The stored value of the node `991`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0991 : ℕ :=
  consChunk 288 0x8000000000004b2831076ce980000000000113dbf43813727ffffffffffed0287d41ffc7 <|
  consChunk 288 0x8000000000002178b32342167fffffffffffb438cf0fb8f97fffffffffffbc2c76b8cc4a <|
  consChunk 288 0x7fffffffffffea7f515ebf4880000000000010189f1b17137fffffffffffd1b9bc5b65ba <|
  consChunk 288 0x800000000000035907a3016e7ffffffffffff0f32117df808000000000001be119a18131 <|
  consChunk 288 0x7ffffffffffff41c113576dc7ffffffffffff7fa3b70951f8000000000001015d66ae41e <|
  consChunk 288 0x7ffffffffffffc875be61f10800000000000085bba0a99e580000000000003f9317ba7b0 <|
  consChunk 288 0x7ffffffffffffb66c545f0b68000000000000a5f8aeaf5177ffffffffffffae568157077 <|
  consChunk 288 0x7ffffffffffff76681c02d727fffffffffffffb9219ff8327ffffffffffffc3926a4fa12 <|
  consChunk 288 0x8000000000e2e5ad6e5eec1180000000013e1806cb7772df7ffffffffffffe8144622d26 <|
  consChunk 288 0x80000000003c5818eab14bad80000000005329f7770edbe08000000000711d36b5060c2b <|
  consChunk 288 0x8000000000202a23119d769d800000000025aa8e200fc0a380000000002801c7a8112d5f <|
  consChunk 288 0x800000000006a011691a8c3f800000000003039f9edef5238000000000068afc0a069067 <|
  consChunk 288 0x800000000002d695faf8c4b980000000000b5edf72fcb98a80000000003b4ab170418926 <|
  consChunk 288 0x8000000000044f4f683c07bc8000000000130c11a906de59800000000001260009f75e76 <|
  consChunk 288 0x800000000004abaa5dd0a8248000000000024ffd59c3aa7880000000000412f6ea1cdc08 <|
  consChunk 288 0x800000000013e839f44406a480000000000409b1585aaef1800000000015318d69f8961f <|
  consChunk 288 0x8000000000001f72e63b279280000000000c869063271e9080000000000418a8b77451db <|
  0x8000000000007e151f75d92380000000000336c2fb98145a800000000000000517b6d9da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `991` pass. -/
theorem node0991_first : firstCheck 991 node0991 = true := by
  cega

/-- The fields `13` to `24` of the node `991` pass. -/
theorem node0991_second : fieldsCheck 13 12 991 node0991 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
