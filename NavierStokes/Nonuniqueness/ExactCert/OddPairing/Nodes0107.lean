/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0095
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `856` to `863` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `856` to `863`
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

* `node0856` to `node0863`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0856_first`, `_second` to `node0863_first`, `_second`: the two tests of a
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

/-- The stored value of the node `856`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0856 : ℕ :=
  consChunk 288 0x8000000000003255109198a180000000000099f812cbb7387fffffffffff38f64fe07095 <|
  consChunk 288 0x80000000000028e5612024117fffffffffffe0ea7a97b4027fffffffffffd22f49ddf9b1 <|
  consChunk 288 0x7fffffffffffe3ed5e038bee8000000000000dd612664bb37ffffffffffffa15d6e43d40 <|
  consChunk 288 0x80000000000009fe613a81ad7ffffffffffff952b1167a99800000000000086da23ece5f <|
  consChunk 288 0x800000000000022e595c219a7ffffffffffffa523c6c6f0b8000000000000d85bbba43cc <|
  consChunk 288 0x7ffffffffffff85c245c025d80000000000009b8dfacb1e880000000000002f5fcedfcd5 <|
  consChunk 288 0x7ffffffffffffb3bb4f1fd3c80000000000002cb4effe9ea7ffffffffffffe1278a78ff3 <|
  consChunk 288 0x7ffffffffffff9f7cfc8705f800000000000007fc26dd2647ffffffffffffd144621ec2a <|
  consChunk 288 0x80000000032f0c2ccc37d2228000000004d28a155ec6465a7ffffffffffffd0b299ec4b5 <|
  consChunk 288 0x80000000004f370720370408800000000016fb796ba1ee558000000000ce7341550169e9 <|
  consChunk 288 0x8000000000318e634179bb5d8000000000a092ce53307bb78000000000b0418fef3dc95f <|
  consChunk 288 0x80000000000eea64a40409ec80000000001ece1994d4bc9680000000006b14e6d23595c7 <|
  consChunk 288 0x800000000000d2b91c10c7e080000000001b4949a5a3274280000000000cb8e97b78aa62 <|
  consChunk 288 0x80000000001004e82ffc20cc800000000006bd6a08018a2180000000002b774f303e514c <|
  consChunk 288 0x80000000000700686f8ef7a080000000000b7e685e2a3e318000000000195d1044970295 <|
  consChunk 288 0x800000000004c48233ae1f9d8000000000107e69c1174aaf80000000000e7dd86cbb4881 <|
  consChunk 288 0x8000000000001305b416eaa580000000000ab39f3ed5344b8000000000133631af5d8357 <|
  0x800000000000e985ad2edd03800000000002a49a53af8e738000000000000003b9feef4e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `856` pass. -/
theorem node0856_first : firstCheck 856 node0856 = true := by
  cega

/-- The fields `13` to `24` of the node `856` pass. -/
theorem node0856_second : fieldsCheck 13 12 856 node0856 = true := by
  cega

/-- The stored value of the node `857`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0857 : ℕ :=
  consChunk 288 0x80000000000033f87478aafa8000000000009db454add77f7fffffffffff3309da6ec8f1 <|
  consChunk 288 0x80000000000029fdfd43e96b7fffffffffffdff5c2c50d467fffffffffffd12268f66a69 <|
  consChunk 288 0x7fffffffffffe2e869b547208000000000000e1894dff9fd7ffffffffffffa024f407d99 <|
  consChunk 288 0x8000000000000a7a8029a7077ffffffffffff8e4955f5b808000000000000852297650ad <|
  consChunk 288 0x800000000000024c9c495d437ffffffffffffa1cbcc94e918000000000000da2080893f1 <|
  consChunk 288 0x7ffffffffffff7fa1f5a99988000000000000a1b22780a8680000000000002eb343da43a <|
  consChunk 288 0x7ffffffffffffb18ec8f8017800000000000028cc62678907ffffffffffffdf17ac8c496 <|
  consChunk 288 0x7ffffffffffff9dfb3e62a1680000000000000c4605e99657ffffffffffffcd4d4db7656 <|
  consChunk 288 0x80000000032b6e9f0c2bf6478000000004c8bde311c512677ffffffffffffd2cf5c0b493 <|
  consChunk 288 0x80000000004b48214ac2ae01800000000017b8dd7ded64508000000000d072e1019fd975 <|
  consChunk 288 0x800000000031e2d9507c994580000000009f99dd3840a21a8000000000abbf44e4cf35b2 <|
  consChunk 288 0x80000000000df696e0e862cd8000000000211d645aafe97580000000006dba544baa8a43 <|
  consChunk 288 0x800000000000d62d0591d0ef800000000019146bcf394e5580000000000d6f0fb6c3d7a8 <|
  consChunk 288 0x8000000000102153d9279ccb80000000000622f2081946cf80000000002b993cfe0a512d <|
  consChunk 288 0x8000000000074ff99d2ef38e80000000000b57000284e56180000000001a3badb7b6d02f <|
  consChunk 288 0x8000000000052fcc0fb82d6880000000001024cb2017602c80000000000e25517534d7cb <|
  consChunk 288 0x8000000000001389adf1ccc2800000000009b1cfb66fbe62800000000013346b363ca440 <|
  0x800000000000e8de406c9e6b800000000002afcd626398c78000000000000003cdeb8632

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `857` pass. -/
theorem node0857_first : firstCheck 857 node0857 = true := by
  cega

/-- The fields `13` to `24` of the node `857` pass. -/
theorem node0857_second : fieldsCheck 13 12 857 node0857 = true := by
  cega

/-- The stored value of the node `858`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0858 : ℕ :=
  consChunk 288 0x80000000000035a75ecabc59800000000000a19937c9c63e7fffffffffff2cf26a6455ea <|
  consChunk 288 0x8000000000002b1a72007bfe7fffffffffffdef426feb1287fffffffffffd00d3717f3c7 <|
  consChunk 288 0x7fffffffffffe1dd4fa42c188000000000000e5d6186713a7ffffffffffff9e8bd32f0b4 <|
  consChunk 288 0x8000000000000af9cda551647ffffffffffff86eab1cde7280000000000008356ac18300 <|
  consChunk 288 0x800000000000026782e2206c7ffffffffffff9e54284924b8000000000000db9fb389b65 <|
  consChunk 288 0x7ffffffffffff7983cb960b68000000000000a814f147f8b80000000000002dd004e2895 <|
  consChunk 288 0x7ffffffffffffaf89056be26800000000000024a2405a9227ffffffffffffdcec955cc8e <|
  consChunk 288 0x7ffffffffffff9caf957e4a7800000000000010ad80745367ffffffffffffc8f6daba34c <|
  consChunk 288 0x800000000327711869dff5788000000004be827459a12a5d7ffffffffffffd539d5e4ebc <|
  consChunk 288 0x800000000047726e3848042e80000000001884ef2a14437c8000000000d250de40703e3d <|
  consChunk 288 0x800000000032328a49bc917a80000000009e687affd0fef58000000000a728396c104785 <|
  consChunk 288 0x80000000000d1d55e73c1b508000000000237dfce474fffa80000000007038ee96bd8d8c <|
  consChunk 288 0x800000000000da1e87e3c67b800000000016ee5de6a7ae3580000000000e226c09a7589d <|
  consChunk 288 0x80000000001040de764fc8f18000000000058c38f41c825580000000002b983dfe69fe88 <|
  consChunk 288 0x800000000007be654b9748ac80000000000b2f19aa99f9eb80000000001b024eea443ec5 <|
  consChunk 288 0x800000000005a3b53c1fcbd480000000000fcec860cc41d880000000000dbff5d18055c0 <|
  consChunk 288 0x80000000000014123afdbd65800000000008bd1b728bdecf8000000000132583f9ce2f78 <|
  0x800000000000e828b4ab6317800000000002bb3a679aadb08000000000000003e27f3de8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `858` pass. -/
theorem node0858_first : firstCheck 858 node0858 = true := by
  cega

/-- The fields `13` to `24` of the node `858` pass. -/
theorem node0858_second : fieldsCheck 13 12 858 node0858 = true := by
  cega

/-- The stored value of the node `859`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0859 : ℕ :=
  consChunk 288 0x8000000000003761ed3e8fb2800000000000a5a8d577054b7fffffffffff26aedf7dc44c <|
  consChunk 288 0x8000000000002c3ab9e2a1407fffffffffffdde52dedfe0b7fffffffffffceef336936f8 <|
  consChunk 288 0x7fffffffffffe0cc344933458000000000000ea492fa466b7ffffffffffff9c89af47ad7 <|
  consChunk 288 0x8000000000000b7c1fbacf677ffffffffffff7f0c4f486df8000000000000817b1912c4c <|
  consChunk 288 0x800000000000027e9ddf40b17ffffffffffff9abc74dc81f8000000000000dcd755f492b <|
  consChunk 288 0x7ffffffffffff736dfc8378c8000000000000aeb590eedaf80000000000002cb47e9d61a <|
  consChunk 288 0x7ffffffffffffadae183e6be80000000000002039ee428a57ffffffffffffdaa5d631fc4 <|
  consChunk 288 0x7ffffffffffff9b9da3569c18000000000000152daff11ff7ffffffffffffc43eeeb5b12 <|
  consChunk 288 0x8000000003231341684172c98000000004b3d9d28d2519ac7ffffffffffffd7f2bd28fad <|
  consChunk 288 0x800000000043b6ef00d08aaa8000000000195e6f947e143a8000000000d40c88f690f8dc <|
  consChunk 288 0x8000000000327d6164e1360f80000000009cffa61d0d49458000000000a27f8482119395 <|
  consChunk 288 0x80000000000c5ff1cfd63ee1800000000025ec87f60eddc58000000000728ea736ed4d30 <|
  consChunk 288 0x800000000000de7da6955ad5800000000014da41954afd8380000000000ed16fcb1cbef8 <|
  consChunk 288 0x80000000001062f1fd36e128800000000004fa44e77393ce80000000002b742ee9999274 <|
  consChunk 288 0x8000000000084a0f98791df580000000000b06bb458e58d280000000001baf2c2b3dad91 <|
  consChunk 288 0x8000000000061e2220be01ef80000000000f7df20584005380000000000d4e8959a05bc9 <|
  consChunk 288 0x800000000000149f8a27d825800000000007d73670c35bfc8000000000130ac33b7bac58 <|
  0x800000000000e764cfa230f5800000000002c6d11c56a0c28000000000000003f742e6a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `859` pass. -/
theorem node0859_first : firstCheck 859 node0859 = true := by
  cega

/-- The fields `13` to `24` of the node `859` pass. -/
theorem node0859_second : fieldsCheck 13 12 859 node0859 = true := by
  cega

/-- The stored value of the node `860`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0860 : ℕ :=
  consChunk 288 0x80000000000039283d5d7711800000000000a9e552b4aac37fffffffffff203e15523de0 <|
  consChunk 288 0x8000000000002d5ed1f97faf7fffffffffffdcc85dc08cbb7fffffffffffcdc7d785afe0 <|
  consChunk 288 0x7fffffffffffdfb53e318fa18000000000000eee44b60fed7ffffffffffff9a15fcd2e07 <|
  consChunk 288 0x8000000000000c0149c8e9147ffffffffffff76ab96633d780000000000007f94fdfb6ec <|
  consChunk 288 0x80000000000002917c11cc807ffffffffffff970457fd41d8000000000000ddc5c4f5ee3 <|
  consChunk 288 0x7ffffffffffff6d66e352a5e8000000000000b593038ce9b80000000000002b5f4fa52c8 <|
  consChunk 288 0x7ffffffffffffac0203d56c680000000000001b97632189f7ffffffffffffd8430b5125b <|
  consChunk 288 0x7ffffffffffff9ac8c312d1a800000000000019c153a7d947ffffffffffffbf23d51306e <|
  consChunk 288 0x80000000031e558f48a8b3588000000004a8c5b2e26dfbb97ffffffffffffdafa560f62f <|
  consChunk 288 0x80000000004016abac21b4a080000000001a4425912560b68000000000d5a50433e6b292 <|
  consChunk 288 0x800000000032c352e33b3af180000000009b60c1eda2dde480000000009dc80f416d29ad <|
  consChunk 288 0x80000000000bbf89c2f8be7d80000000002865acc2df2379800000000074b9880873e72a <|
  consChunk 288 0x800000000000e339cb68141c800000000012dafe452b10d180000000000f7a9920268db1 <|
  consChunk 288 0x80000000001086e8508a99e18000000000046e0e8537b4fd80000000002b2d45347b08a5 <|
  consChunk 288 0x800000000008f106e10e41f680000000000addea91024daa80000000001c40c38235e97e <|
  consChunk 288 0x8000000000069cec9a8638f780000000000f33b40cdb116880000000000cd1f4c63f8d38 <|
  consChunk 288 0x8000000000001531cb1f83ab800000000007019ef1011b9a800000000012e58b0a0d620e <|
  0x800000000000e69225764240800000000002d2831075c62680000000000000040c352e3c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `860` pass. -/
theorem node0860_first : firstCheck 860 node0860 = true := by
  cega

/-- The fields `13` to `24` of the node `860` pass. -/
theorem node0860_second : fieldsCheck 13 12 860 node0860 = true := by
  cega

/-- The stored value of the node `861`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0861 : ℕ :=
  consChunk 288 0x8000000000003afa6cf55e19800000000000ae50dfce684e7fffffffffff199ee3d87c79 <|
  consChunk 288 0x8000000000002e86ba91d3af7fffffffffffdb9d3bfd60457fffffffffffcc9696ea5bfd <|
  consChunk 288 0x7fffffffffffde9895690d4e8000000000000f3a930fb66b7ffffffffffff9727fdea507 <|
  consChunk 288 0x8000000000000c891cdd44677ffffffffffff6dc62d024b280000000000007da9e9d06ac <|
  consChunk 288 0x800000000000029faaa85a217ffffffffffff932b82a3aaa8000000000000de69c57c6a4 <|
  consChunk 288 0x7ffffffffffff6774f507b558000000000000bcac0bfdb25800000000000029cf4ac41c3 <|
  consChunk 288 0x7ffffffffffffaa88b37f144800000000000016bf2bfd6067ffffffffffffd5c3dc5c5d4 <|
  consChunk 288 0x7ffffffffffff9a33fe0c02b80000000000001e62d734ac77ffffffffffffb9a445311c6 <|
  consChunk 288 0x800000000319393d805590f180000000049d47632e814ee17ffffffffffffde506ba0382 <|
  consChunk 288 0x80000000003c92b04b3b94b380000000001b34e2b74d23d28000000000d7193e113ea0d5 <|
  consChunk 288 0x800000000033045cedf3a8b48000000000998d940d25a88e800000000099049308f215f0 <|
  consChunk 288 0x80000000000b3d086bac3e1480000000002ae61dc5d7c233800000000076b7b2a53e9e85 <|
  consChunk 288 0x800000000000e841f9a069c2800000000010f33d6c79f7958000000000101c7518dc72bf <|
  consChunk 288 0x800000000010ac0d5c262ce3800000000003e87dfa5fe3e280000000002ac40e384cc0b3 <|
  consChunk 288 0x800000000009b10c9524a67c80000000000ab4ad1b781c9980000000001cb5db8a9ce9ec <|
  consChunk 288 0x8000000000071deb3dd32aa080000000000ef150d247d33f80000000000c4b42528dc7a4 <|
  consChunk 288 0x80000000000015c92e33470c8000000000063d9a06f1681d800000000012b7515c999320 <|
  0x800000000000e5b16278b678800000000002de4f854ef5d380000000000000042154ad3d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `861` pass. -/
theorem node0861_first : firstCheck 861 node0861 = true := by
  cega

/-- The fields `13` to `24` of the node `861` pass. -/
theorem node0861_second : fieldsCheck 13 12 861 node0861 = true := by
  cega

/-- The stored value of the node `862`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0862 : ℕ :=
  consChunk 288 0x8000000000003cd899c6f6f5800000000000b2edb7d08a917fffffffffff12d021045ade <|
  consChunk 288 0x8000000000002fb2779660127fffffffffffda634de08a637fffffffffffcb5adea267aa <|
  consChunk 288 0x7fffffffffffdd76633dbc2f8000000000000f899afadf687ffffffffffff93b6c34ddb4 <|
  consChunk 288 0x8000000000000d1367e72df87ffffffffffff6459fb94c5580000000000007bbfde42cbe <|
  consChunk 288 0x80000000000002a8b5a7eeab7ffffffffffff8f31b1a59a28000000000000dec28e3e5e4 <|
  consChunk 288 0x7ffffffffffff619eb5f79768000000000000c3ff32b4aed800000000000028037acee05 <|
  consChunk 288 0x7ffffffffffffa945f45ce9a800000000000011b66d30d257ffffffffffffd327fc67408 <|
  consChunk 288 0x7ffffffffffff99e2003c4658000000000000230c5882a8b7ffffffffffffb3bf69b1bef <|
  consChunk 288 0x800000000313c0279b45c3758000000004915fdc34e5e5e67ffffffffffffe1f4482506b <|
  consChunk 288 0x8000000000392c038f3817b780000000001c2f83e323137f8000000000d867f809419eed <|
  consChunk 288 0x8000000000334086affccc928000000000978837b904341f80000000009437a2fca495ab <|
  consChunk 288 0x80000000000ad91ff25e5e2080000000002d6a9d1c6cd5758000000000788767be8e5fcb <|
  consChunk 288 0x800000000000ed85059c9df780000000000f2568f27e7b87800000000010b5a3317db231 <|
  consChunk 288 0x800000000010d1a19e5b0a458000000000036a6809a07ba080000000002a396aed53d7c3 <|
  consChunk 288 0x80000000000a879e6d4b222080000000000a8b08532b689380000000001d0d86ec5a1ee2 <|
  consChunk 288 0x8000000000079ef9036a484e80000000000eb7dc59991d4380000000000bbb9981f5a692 <|
  consChunk 288 0x8000000000001665e429810f8000000000058c311a1a911480000000001281993beb9f9e <|
  0x800000000000e4d0fe975f4a800000000002ea35b46ada8d8000000000000004369fe78c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `862` pass. -/
theorem node0862_first : firstCheck 862 node0862 = true := by
  cega

/-- The fields `13` to `24` of the node `862` pass. -/
theorem node0862_second : fieldsCheck 13 12 862 node0862 = true := by
  cega

/-- The stored value of the node `863`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0863 : ℕ :=
  consChunk 288 0x8000000000003ec2e07fea0e800000000000b7be1fa207af7fffffffffff0bd0a35bf2ba <|
  consChunk 288 0x80000000000030e2109288177fffffffffffd91a193c21f57fffffffffffca14154882db <|
  consChunk 288 0x7fffffffffffdc4ed2588faa8000000000000fdb7994c3367ffffffffffff8fb932c3a7f <|
  consChunk 288 0x8000000000000d9ff7c2896f7ffffffffffff5a6535d613f800000000000079dd4ec8e90 <|
  consChunk 288 0x80000000000002ac289bba867ffffffffffff8b16ae40a938000000000000decfcf485c4 <|
  consChunk 288 0x7ffffffffffff5beaafeae548000000000000cb8ac432297800000000000025fb28014f6 <|
  consChunk 288 0x7ffffffffffffa83d6ce6f0a80000000000000c82e1102687ffffffffffffd06f29d8529 <|
  consChunk 288 0x7ffffffffffff99d50d09424800000000000027b7ad844217ffffffffffffad74e88afc0 <|
  consChunk 288 0x80000000030dec8cea4ba9e08000000004850ff53b41e7097ffffffffffffe5e4ae562d1 <|
  consChunk 288 0x800000000035e399421a65a880000000001d32ed05598b9d8000000000d98fde4bee40b6 <|
  consChunk 288 0x80000000003377ddec7004098000000000955309c3de491b80000000008f63bd8e6cded8 <|
  consChunk 288 0x80000000000a944672017cc180000000002feffc9bfd06d480000000007a27155a6b769c <|
  consChunk 288 0x800000000000f2f1ccb73f5b80000000000d73aaa6cfc5d380000000001144da129d301e <|
  consChunk 288 0x800000000010f6dd2b328b2c800000000002f48b6256c02c8000000000298e88c5f9d2d4 <|
  consChunk 288 0x80000000000b71ffabdc1b5280000000000a61019eeb3f7a80000000001d47281b08d5d0 <|
  consChunk 288 0x8000000000081dfd56aff6f880000000000e8838425af04e80000000000b243a46a08cf4 <|
  consChunk 288 0x80000000000017081e14db28800000000004ee301be9c11480000000001245ebff7bb7f9 <|
  0x800000000000e3df7d7e5a8a800000000002f634cefd7def80000000000000044c154803

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `863` pass. -/
theorem node0863_first : firstCheck 863 node0863 = true := by
  cega

/-- The fields `13` to `24` of the node `863` pass. -/
theorem node0863_second : fieldsCheck 13 12 863 node0863 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
