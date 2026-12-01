/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0535
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4376` to `4383` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4376` to `4383`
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

* `node4376` to `node4383`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4376_first`, `_second` to `node4383_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4376`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4376 : ℕ :=
  consChunk 288 0x80000000000003c87cbfa63e80000000000004589209f0d67ffffffffffffba3b8858911 <|
  consChunk 288 0x80000000000001d4472380577ffffffffffffdb8d68c77057ffffffffffffd1a116368c0 <|
  consChunk 288 0x7ffffffffffffee68057bb328000000000000074bae2f88e7ffffffffffffea028050da6 <|
  consChunk 288 0x80000000000000561d45f3e97fffffffffffff63fb0d593380000000000000d5f5e4043f <|
  consChunk 288 0x7fffffffffffff914bedbf487fffffffffffffaa27368b4d80000000000000774332284f <|
  consChunk 288 0x7fffffffffffffd787771d898000000000000063b240da7180000000000000114d596385 <|
  consChunk 288 0x7ffffffffffffff3e1a3f3f9800000000000003fe955076f7fffffffffffffc23f1dc4b1 <|
  consChunk 288 0x7fffffffffffffcf3bab85cd7ffffffffffffff7fcc785077fffffffffffffbf4614279d <|
  consChunk 288 0x80000006694d59d84f7448be8000000721b6915e3ba310668000000000000007228756a6 <|
  consChunk 288 0x80000001232d8348c64436af8000000211dc4497792590e280000004297c5c2fefea550c <|
  consChunk 288 0x800000000bf35554763ecba58000000069bf03cb4ef4d39b80000000b519ed18fb55090b <|
  consChunk 288 0x8000000018a6ddc2bf04f211800000002d3e26c2f7e4779f800000004a2f449e51c16991 <|
  consChunk 288 0x8000000008605574b0b9046c800000000d5defc1d41f42c18000000006e6aa0db94301ec <|
  consChunk 288 0x8000000007a8e6d8f9e8cc0780000000004af35402719d0e800000000a78c25382448bcd <|
  consChunk 288 0x80000000038bf3dd2d76d83b8000000002c26dc752aa38db800000000182c2bd2e9c75bc <|
  consChunk 288 0x800000000015700a2fb8ee2180000000041bc61587724e4180000000002a5f1e96909d17 <|
  consChunk 288 0x80000000000000002ebce90e80000000001b8b402469473c8000000002de90576722ffeb <|
  0x8000000000082f8e377a21258000000000082fd1ec7fc55e800000000000000003251797

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4376` pass. -/
theorem node4376_first : firstCheck 4376 node4376 = true := by
  cega

/-- The fields `13` to `24` of the node `4376` pass. -/
theorem node4376_second : fieldsCheck 13 12 4376 node4376 = true := by
  cega

/-- The stored value of the node `4377`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4377 : ℕ :=
  consChunk 288 0x80000000000003cf546e695b80000000000004624d0d9b6d7ffffffffffffb98af23defb <|
  consChunk 288 0x80000000000001d6c46788147ffffffffffffdb5ea95d2537ffffffffffffd15e7ea9462 <|
  consChunk 288 0x7ffffffffffffee4bbee89f3800000000000007572541d4d7ffffffffffffe9e1790f4da <|
  consChunk 288 0x800000000000005681fb90b67fffffffffffff631703b80a80000000000000d73a8a77df <|
  consChunk 288 0x7fffffffffffff90b1ac8d6a7fffffffffffffa98bd1063f8000000000000077f09c01aa <|
  consChunk 288 0x7fffffffffffffd73757c2c880000000000000642d60c82580000000000000113e60fd11 <|
  consChunk 288 0x7ffffffffffffff3be8175398000000000000040500c36f97fffffffffffffc1f92de290 <|
  consChunk 288 0x7fffffffffffffceeeaaf8cf7ffffffffffffff7d41b51f37fffffffffffffbed7e38f63 <|
  consChunk 288 0x80000006643d4d6e6c790ac6800000071dc11ccbd29cc94f800000000000000740abc94f <|
  consChunk 288 0x80000001218b3fa0c29bf762800000020effb172ae185de18000000424ccf23115017cfe <|
  consChunk 288 0x800000000be8053d5844660480000000695500e8fa822e2780000000b436f2d5bf5c18b0 <|
  consChunk 288 0x800000001886930dcc20316a800000002d0f9037b40dccee8000000049ed6d19f9750e93 <|
  consChunk 288 0x800000000855d91457898f25800000000d479ec07ab528f98000000006db8228ea5d8e3c <|
  consChunk 288 0x80000000079d19e5542e0aec80000000004a7cdf0a3cae81800000000a67ed2bafeb58b9 <|
  consChunk 288 0x8000000003893d19329a4f998000000002bf2d525c5f01c8800000000182b79c722accb3 <|
  consChunk 288 0x800000000015f3025c5d51f180000000041a78da9fe79fbc80000000002a5c8bd5c7d36d <|
  consChunk 288 0x80000000000000002f1fd2a080000000001c3400d38bc94a8000000002de8ed5de1e308a <|
  0x8000000000082e8e8e0a54d38000000000082ed3c6e0b17d800000000000000003266f91

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4377` pass. -/
theorem node4377_first : firstCheck 4377 node4377 = true := by
  cega

/-- The fields `13` to `24` of the node `4377` pass. -/
theorem node4377_second : fieldsCheck 13 12 4377 node4377 = true := by
  cega

/-- The stored value of the node `4378`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4378 : ℕ :=
  consChunk 288 0x80000000000003d603917dd7800000000000046bde5a77337ffffffffffffb8dcaf45426 <|
  consChunk 288 0x80000000000001d932b7260f7ffffffffffffdb3148c319f7ffffffffffffd11ddb65b31 <|
  consChunk 288 0x7ffffffffffffee302365cfa800000000000007626012f557ffffffffffffe9c1221190f <|
  consChunk 288 0x8000000000000056e2ef221f7fffffffffffff623a1bf8e080000000000000d8755525aa <|
  consChunk 288 0x7fffffffffffff901a8b14d27fffffffffffffa8f46c491c800000000000007899f805e9 <|
  consChunk 288 0x7fffffffffffffd6e852b8c58000000000000064a593678980000000000000112dd8cbba <|
  consChunk 288 0x7ffffffffffffff39a6385d58000000000000040b415d28a7fffffffffffffc1b46af0cc <|
  consChunk 288 0x7fffffffffffffcea47c2b087ffffffffffffff7aabeaf0f7fffffffffffffbe6ccebbd3 <|
  consChunk 288 0x800000065f24cc7b9caa547f8000000719c0caa69f824ad680000000000000075e4d33ea <|
  consChunk 288 0x800000011fea7ea80bab39d0800000020c2458a1eded5fa980000004201b1bc295d59df0 <|
  consChunk 288 0x800000000bdcb0437ebab8d88000000068eb08727953a73480000000b354c58084489740 <|
  consChunk 288 0x80000000186612066b5c7f32800000002ce09bb8e0adfe488000000049ab34810dae2b62 <|
  consChunk 288 0x80000000084b5d3c276faee8800000000d315d91993a7a688000000006d05097c8f62f61 <|
  consChunk 288 0x8000000007916dfa157b8f3e80000000004a0aab7fafbfd6800000000a5746c43c75178b <|
  consChunk 288 0x80000000038677b2daa59bc08000000002bbf8e800356924800000000182a8f1f5e56b44 <|
  consChunk 288 0x8000000000167dc6178925c98000000004192db5aa241a3580000000002a5d22443ee8aa <|
  consChunk 288 0x80000000000000002f854fed80000000001cdaf1df8d94ab8000000002de74f0a99b29e2 <|
  0x8000000000082d84dd0073578000000000082dcb9a7509c180000000000000000327bd61

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4378` pass. -/
theorem node4378_first : firstCheck 4378 node4378 = true := by
  cega

/-- The fields `13` to `24` of the node `4378` pass. -/
theorem node4378_second : fieldsCheck 13 12 4378 node4378 = true := by
  cega

/-- The stored value of the node `4379`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4379 : ℕ :=
  consChunk 288 0x80000000000003dc896ab5c6800000000000047545052e637ffffffffffffb830ce519f7 <|
  consChunk 288 0x80000000000001db91c4be307ffffffffffffdb054c4c0db7ffffffffffffd0df3429bdf <|
  consChunk 288 0x7ffffffffffffee15383e9f18000000000000076d5cbdc4c7ffffffffffffe9a18071b10 <|
  consChunk 288 0x800000000000005740163e207fffffffffffff616473fbe680000000000000d9a606c53c <|
  consChunk 288 0x7fffffffffffff8f869ada427fffffffffffffa86116e13d80000000000000793f39f181 <|
  consChunk 288 0x7fffffffffffffd69a85af7480000000000000651ac3fc0e80000000000000111bc8103c <|
  consChunk 288 0x7ffffffffffffff3754636128000000000000041154abf497fffffffffffffc170db79be <|
  consChunk 288 0x7fffffffffffffce5d2548667ffffffffffffff780bb62cb7fffffffffffffbe04f2cafe <|
  consChunk 288 0x800000065a03c983f0423eaf8000000715b588fee80d9d0780000000000000077b58b143 <|
  consChunk 288 0x800000011e4b2fe8ec0ca6e880000002094a2be1101797c1800000041b66cdf26cbf4d24 <|
  consChunk 288 0x800000000bd15569bf183541800000006881117cb540141e80000000b27356d92c7e21a6 <|
  consChunk 288 0x80000000184559ef7883d5d0800000002cb1469f9bc7da9280000000496895a94be27835 <|
  consChunk 288 0x800000000840e1fca9ffef87800000000d1b2c8ecf84a4648000000006c5154637faffaf <|
  consChunk 288 0x800000000785e17d41f01dc38000000000499cb0ffd3b5fa800000000a46ce2adab693c9 <|
  consChunk 288 0x800000000383a3b9785050da8000000002b8d008c9ee8b7d80000000018295d2a684290e <|
  consChunk 288 0x800000000017101a072cd9ee800000000417e461a2241c9980000000002a611d5ccc633c <|
  consChunk 288 0x80000000000000002fed6fb980000000001d7f9697c33d498000000002de4124169b14c9 <|
  0x8000000000082c7141feac118000000000082cb984db52358000000000000000032900ea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4379` pass. -/
theorem node4379_first : firstCheck 4379 node4379 = true := by
  cega

/-- The fields `13` to `24` of the node `4379` pass. -/
theorem node4379_second : fieldsCheck 13 12 4379 node4379 = true := by
  cega

/-- The stored value of the node `4380`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4380 : ℕ :=
  consChunk 288 0x80000000000003e2e578fde1800000000000047e80627f9f7ffffffffffffb7875a7407a <|
  consChunk 288 0x80000000000001dde16b4e957ffffffffffffdadab66ce617ffffffffffffd0a28d6d039 <|
  consChunk 288 0x7ffffffffffffedfb00d4f12800000000000007781a19b417ffffffffffffe982972bf06 <|
  consChunk 288 0x800000000000005799730ebc7fffffffffffff609614d42680000000000000dacc7c8e6f <|
  consChunk 288 0x7fffffffffffff8ef5df84cc7fffffffffffffa7d1dc42b38000000000000079e06617f9 <|
  consChunk 288 0x7fffffffffffffd64e0610c080000000000000658ce769db800000000000001108330808 <|
  consChunk 288 0x7ffffffffffffff34f28c6fc8000000000000041738dfca37fffffffffffffc12e82c147 <|
  consChunk 288 0x7fffffffffffffce18a5a1f57ffffffffffffff7561f30ad7fffffffffffffbda063f75d <|
  consChunk 288 0x8000000654da8a5a10218d6f80000007119f9593ff4f4187800000000000000797b88a0a <|
  consChunk 288 0x800000011cad5eff69a6727c8000000206714814ade1d7238000000416b042392de3c456 <|
  consChunk 288 0x800000000bc5f51b1707fd9e8000000068171f22491736cb80000000b192abab77139571 <|
  consChunk 288 0x8000000018246e8285300312800000002c8195626a3232bd80000000492594f932c7137b <|
  consChunk 288 0x8000000008366777314f4e94800000000d050ecce8c848df8000000006b9d1a9fb77a627 <|
  consChunk 288 0x80000000077a73c15669657480000000004932bdacf94edc800000000a368452bea1034a <|
  consChunk 288 0x800000000380c1db59097e288000000002b5b24f011dab228000000001827dbcfbdbfdd2 <|
  consChunk 288 0x800000000017a9b2442826f28000000004169d02286c798580000000002a68b2a5c733d6 <|
  consChunk 288 0x80000000000000003058410e80000000001e216c61515c3e8000000002ddf23f952a7ccc <|
  0x8000000000082b53fce46f7f8000000000082b9dc5ef5b088000000000000000032a3a0f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4380` pass. -/
theorem node4380_first : firstCheck 4380 node4380 = true := by
  cega

/-- The fields `13` to `24` of the node `4380` pass. -/
theorem node4380_second : fieldsCheck 13 12 4380 node4380 = true := by
  cega

/-- The stored value of the node `4381`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4381 : ℕ :=
  consChunk 288 0x80000000000003e9177df1b38000000000000487900d4d827ffffffffffffb6e05a8d444 <|
  consChunk 288 0x80000000000001e021b1bad17ffffffffffffdab1867f0c87ffffffffffffd067e8176e5 <|
  consChunk 288 0x7ffffffffffffede17e7dccf8000000000000078297c8f1d7ffffffffffffe96466f4bdd <|
  consChunk 288 0x8000000000000057ef150a747fffffffffffff5fcef1843d80000000000000dbe8aff81e <|
  consChunk 288 0x7fffffffffffff8e684df9797fffffffffffffa746c43e81800000000000007a7d925a15 <|
  consChunk 288 0x7fffffffffffffd602e09c338000000000000065fbfd14d78000000000000010f31b0489 <|
  consChunk 288 0x7ffffffffffffff3280d82488000000000000041cecd5b4d7fffffffffffffc0ed6023ba <|
  consChunk 288 0x7fffffffffffffcdd6f502167ffffffffffffff72afbbc497fffffffffffffbd3f2cc62f <|
  consChunk 288 0x800000064fa99ff34f949c86800000070d7f756813c051d48000000000000007b3545757 <|
  consChunk 288 0x800000011b11318d7f5de22e800000020399f1f8a1cbffd18000000411f7f092fbf95818 <|
  consChunk 288 0x800000000bba910c93926cc18000000067ad3f85f41c455380000000b0b2da589432e6da <|
  consChunk 288 0x8000000018035781e0dfcfb4800000002c5192f2e0ae4e958000000048e23f92e126c2bf <|
  consChunk 288 0x80000000082bede5ed347347800000000cef09cae057d4838000000006ae889b7986e10b <|
  consChunk 288 0x80000000076f24f323170410800000000048cc7ad0df0132800000000a266bd6b9345031 <|
  consChunk 288 0x80000000037dd358efe9036f8000000002b29f742cf44e9f80000000018260876c8f3a4f <|
  consChunk 288 0x8000000000184a34f76f71c28000000004155821ae18b02280000000002a74115f4ff62e <|
  consChunk 288 0x800000000000000030c5d33e80000000001ebfee02a72b928000000002dd876603e38b17 <|
  0x8000000000082a2d6717159a8000000000082a78b712e4038000000000000000032b68b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4381` pass. -/
theorem node4381_first : firstCheck 4381 node4381 = true := by
  cega

/-- The fields `13` to `24` of the node `4381` pass. -/
theorem node4381_second : fieldsCheck 13 12 4381 node4381 = true := by
  cega

/-- The stored value of the node `4382`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4382 : ℕ :=
  consChunk 288 0x80000000000003ef1f750503800000000000049073dd6b3f7ffffffffffffb63bd1da006 <|
  consChunk 288 0x80000000000001e252c46c8c7ffffffffffffda89b92f8f17ffffffffffffd02f41fc77a <|
  consChunk 288 0x7ffffffffffffedc8b0d0f318000000000000078cd619a3a7ffffffffffffe946ee903b7 <|
  consChunk 288 0x80000000000000584116d3fc7fffffffffffff5f0eea693180000000000000dcfab26e04 <|
  consChunk 288 0x7fffffffffffff8dddcedca17fffffffffffffa6bfd33838800000000000007b16e33dc2 <|
  consChunk 288 0x7fffffffffffffd5b91b11b28000000000000066680d52778000000000000010dc7f4943 <|
  consChunk 288 0x7ffffffffffffff2fff90c11800000000000004226ffd7da7fffffffffffffc0ad6f59be <|
  consChunk 288 0x7fffffffffffffcd98046ddf7ffffffffffffff6ff65c5e27fffffffffffffbce14f25cc <|
  consChunk 288 0x800000064a71cde5a6ebbaab800000070955dcd1ec125dd08000000000000007ce11ad90 <|
  consChunk 288 0x800000011976df867e0ee1a68000000200c48a21b9bcd2a4800000040d3e7bffb5b51268 <|
  consChunk 288 0x800000000baf2bd7d1e0b92a8000000067438871fe25964680000000afd40590772230f3 <|
  consChunk 288 0x8000000017e21f6a9a8bcafd800000002c214eb2a6f3db1c80000000489ea89ac301a680 <|
  consChunk 288 0x800000000821759e80e11151800000000cd9249852bba3d78000000006a33de18b521bf3 <|
  consChunk 288 0x800000000763f5d8b37446f080000000004869790672c16e800000000a16885bba602397 <|
  consChunk 288 0x80000000037ad9dbfe9fdcc98000000002af97500ee0307d8000000001823e3e1e3e6448 <|
  consChunk 288 0x800000000018f13e4e06902380000000041416958ac7c2aa80000000002a8363251736b2 <|
  consChunk 288 0x8000000000000000313635e280000000001f5a987e8b622e8000000002dcfffe1dca301b <|
  0x8000000000082c78c949af618000000000082dd0c31423f68000000000000000032c8cb5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4382` pass. -/
theorem node4382_first : firstCheck 4382 node4382 = true := by
  cega

/-- The fields `13` to `24` of the node `4382` pass. -/
theorem node4382_second : fieldsCheck 13 12 4382 node4382 = true := by
  cega

/-- The stored value of the node `4383`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4383 : ℕ :=
  consChunk 288 0x80000000000003f4fd7e3e5c80000000000004992bd1368c7ffffffffffffb599c149af6 <|
  consChunk 288 0x80000000000001e474e6b7ca7ffffffffffffda6349821447ffffffffffffcff896ff648 <|
  consChunk 288 0x7ffffffffffffedb096596ac80000000000000796d5c12257ffffffffffffe92a2b979cf <|
  consChunk 288 0x80000000000000588f99bb2a7fffffffffffff5e55d48ea380000000000000de02a3f650 <|
  consChunk 288 0x7fffffffffffff8d5643e9bb7fffffffffffffa63d0b0f56800000000000007bac85cdc3 <|
  consChunk 288 0x7fffffffffffffd570b788d78000000000000066d125c7ff8000000000000010c45e7e56 <|
  consChunk 288 0x7ffffffffffffff2d6f157eb80000000000000427c21fb617fffffffffffffc06ea992ba <|
  consChunk 288 0x7fffffffffffffcd5bc02a6f7ffffffffffffff6d373ecd77fffffffffffffbc86c739f1 <|
  consChunk 288 0x800000064533e7042a4959468000000705238d5e8e73bb958000000000000007e7d52bc4 <|
  consChunk 288 0x8000000117dea78e7ab9182f80000001fdf17b03c924342780000004088495c502520a97 <|
  consChunk 288 0x800000000ba3c864ab46b04c8000000066da125591423e3780000000aef6546b3be86e2c <|
  consChunk 288 0x8000000017c0d1910cf3fd13800000002bf0d9734e25ba2d80000000485ae533f58a02dc <|
  consChunk 288 0x800000000816ff0e988c1572800000000cc366a4c8174f71800000000697f58a9173d980 <|
  consChunk 288 0x800000000758e770437999a880000000004809414d93ec56800000000a06ddb7dfb57cd5 <|
  consChunk 288 0x800000000377d73b2d18795c8000000002ac99d1625ed3cd80000000018216f79d012756 <|
  consChunk 288 0x8000000000199e64eff3bb6c800000000412d94dd46f642f80000000002a96cd3ef667b9 <|
  consChunk 288 0x800000000000000031a978da80000000001ff0f09aef9ba08000000002dc5b96cec492b2 <|
  0x8000000000083496081f7abc80000000000835ebd89c89168000000000000000032da5fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4383` pass. -/
theorem node4383_first : firstCheck 4383 node4383 = true := by
  cega

/-- The fields `13` to `24` of the node `4383` pass. -/
theorem node4383_second : fieldsCheck 13 12 4383 node4383 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
