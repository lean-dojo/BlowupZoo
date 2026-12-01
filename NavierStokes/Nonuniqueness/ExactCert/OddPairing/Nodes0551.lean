/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0539
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4408` to `4415` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4408` to `4415`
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

* `node4408` to `node4415`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4408_first`, `_second` to `node4415_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4408`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4408 : ℕ :=
  consChunk 288 0x800000000000044ec6c9e2278000000000000535db262ec17ffffffffffffa94976152c0 <|
  consChunk 288 0x800000000000020618e2253f7ffffffffffffd8645db7a4b7ffffffffffffcd3bf8f2456 <|
  consChunk 288 0x7ffffffffffffec5390c23b280000000000000837c5d2d937ffffffffffffe7591491029 <|
  consChunk 288 0x800000000000005c3ca0afa57fffffffffffff54c1c645c980000000000000ea6477c1c8 <|
  consChunk 288 0x7fffffffffffff84143ae5ba7fffffffffffff9f04d6167180000000000000860627618d <|
  consChunk 288 0x7fffffffffffffd12933940d800000000000006cd98ac2ad800000000000000cee1213fc <|
  consChunk 288 0x7fffffffffffffedeb3dcd228000000000000046032a69fd7fffffffffffffbbdb999227 <|
  consChunk 288 0x7fffffffffffffca4b7232a27ffffffffffffff30e7e0cda7fffffffffffffb824343efe <|
  consChunk 288 0x80000005bbc99cdbfd62e0618000000692118f317017c1bb80000000000000083ea7f3c7 <|
  consChunk 288 0x80000000f2c21b53fd49c36480000001baddb4048ede1de4800000039315867bd4626a5b <|
  consChunk 288 0x800000000a889996f3825911800000005cd5085733b9d87f800000009ab0164cc993c333 <|
  consChunk 288 0x8000000014787f52d6a74d058000000027087c22e1eb086180000000418e1c51e428ffc8 <|
  consChunk 288 0x8000000007171a039454f7de800000000ae162798bd44eb280000000058912592180a3cf <|
  consChunk 288 0x800000000664599c2473e01c8000000000407b2354cae1ce8000000008bdbdaa4209f59d <|
  consChunk 288 0x80000000032a174880ff3ea280000000026d0bcd62bd83a28000000001734daffce16d76 <|
  consChunk 288 0x80000000002d3015a69f2e4a8000000003f3e4b202a524ac80000000003260f7303a754b <|
  consChunk 288 0x8000000000000000415db26980000000002731eaf294693d8000000002a1fc09bad140d1 <|
  0x80000000000908a0c553a410800000000009099230afe3548000000000000000033a18b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4408` pass. -/
theorem node4408_first : firstCheck 4408 node4408 = true := by
  cega

/-- The fields `13` to `24` of the node `4408` pass. -/
theorem node4408_second : fieldsCheck 13 12 4408 node4408 = true := by
  cega

/-- The stored value of the node `4409`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4409 : ℕ :=
  consChunk 288 0x800000000000044fecd33ae980000000000005396bb70a137ffffffffffffa8f3b443124 <|
  consChunk 288 0x80000000000002069a0b0e6e7ffffffffffffd8627b6c2257ffffffffffffcd3bbdb5601 <|
  consChunk 288 0x7ffffffffffffec50f36658b8000000000000083a2a382567ffffffffffffe751ea4a98e <|
  consChunk 288 0x800000000000005c3cc0c5c47fffffffffffff54b41fcd9f80000000000000ea53a4c0ea <|
  consChunk 288 0x7fffffffffffff83e52a9bea7fffffffffffff9ef66dac1b8000000000000086450d7cc8 <|
  consChunk 288 0x7fffffffffffffd125ecbdc6800000000000006ce49c9c13800000000000000cbe16d8aa <|
  consChunk 288 0x7fffffffffffffedb53e4e8e8000000000000045ee9cf8727fffffffffffffbbbee31d97 <|
  consChunk 288 0x7fffffffffffffca42ffd72a7ffffffffffffff2f8e10d397fffffffffffffb824f57fd7 <|
  consChunk 288 0x80000005b61366683fe195e9800000068d1572b24ec40cf28000000000000008242fd5ea <|
  consChunk 288 0x80000000f1611bedc71eeb8b80000001b8558c753ca859ed800000038e7382cace803353 <|
  consChunk 288 0x800000000a7d42393732ae78800000005c7065d625a40f978000000099ecbabebfb92123 <|
  consChunk 288 0x8000000014572a3fe77e00358000000026d4d4d8db0194f8800000004146b297bfdb1b3b <|
  consChunk 288 0x80000000070d32d497f8949b800000000ad0b338493ac64480000000057ee7ea48475f1b <|
  consChunk 288 0x80000000065b7c0d94751b5f80000000004030ea8d274fb28000000008b27a697ad3d67a <|
  consChunk 288 0x8000000003273210388bc1de80000000026adb5a442d08ae80000000017240964fb5a40e <|
  consChunk 288 0x80000000002ddf7ce316c83c8000000003f246afe7a62006800000000032e5c813b4ddb1 <|
  consChunk 288 0x8000000000000000423538f98000000000273645e917ba6e80000000029e01434f6821e7 <|
  0x8000000000091030c8b8a896800000000009111f0733210280000000000000000339ef8d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4409` pass. -/
theorem node4409_first : firstCheck 4409 node4409 = true := by
  cega

/-- The fields `13` to `24` of the node `4409` pass. -/
theorem node4409_second : fieldsCheck 13 12 4409 node4409 = true := by
  cega

/-- The stored value of the node `4410`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4410 : ℕ :=
  consChunk 288 0x8000000000000450e07f8f0b800000000000053cc313646d7ffffffffffffa8a15526b89 <|
  consChunk 288 0x80000000000002070a0ec0627ffffffffffffd862069b9b17ffffffffffffcd3dae262fe <|
  consChunk 288 0x7ffffffffffffec4f447cbe98000000000000083c37e89847ffffffffffffe74bb405a9b <|
  consChunk 288 0x800000000000005c3a6816887fffffffffffff54ac65785180000000000000ea37dcb843 <|
  consChunk 288 0x7fffffffffffff83ba55ff3c7fffffffffffff9eecbb193d800000000000008680bc70ee <|
  consChunk 288 0x7fffffffffffffd126849332800000000000006ceb47a537800000000000000c8dfc2faf <|
  consChunk 288 0x7fffffffffffffed7fac056e8000000000000045d58778f27fffffffffffffbba3c32f33 <|
  consChunk 288 0x7fffffffffffffca3bcd5ebe7ffffffffffffff2e59558d07fffffffffffffb828e1cbbd <|
  consChunk 288 0x80000005b05afe1511ede4d8800000068813889397e73ef780000000000000080704a1be <|
  consChunk 288 0x80000000f002756921c49c5f80000001b5d11ed1b967b2048000000389d46d50a974c4a6 <|
  consChunk 288 0x800000000a71ef067e5ae869800000005c0c0a0eb498efa580000000992a70e9867d7cd6 <|
  consChunk 288 0x800000001435f647ea006ec98000000026a1368eb45a1bb98000000040ff50b559aac9ce <|
  consChunk 288 0x80000000070353bdd69cc69c800000000ac03ec640565897800000000574d394f4186a77 <|
  consChunk 288 0x800000000652ae9ad12ef7c980000000003fe56e3716294d8000000008a7562e37cea75d <|
  consChunk 288 0x80000000032457a4cdc0d002800000000268b0803379a0e38000000001712eb33b67005d <|
  consChunk 288 0x80000000002e89b1073024748000000003f09abb2879d2a28000000000336cfea263ef1d <|
  consChunk 288 0x80000000000000004311bfb4800000000027371bc115b27e800000000299ed957962d69c <|
  0x80000000000917ac384dc2f680000000000918973bc9f8a280000000000000000339b83a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4410` pass. -/
theorem node4410_first : firstCheck 4410 node4410 = true := by
  cega

/-- The fields `13` to `24` of the node `4410` pass. -/
theorem node4410_second : fieldsCheck 13 12 4410 node4410 = true := by
  cega

/-- The stored value of the node `4411`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4411 : ℕ :=
  consChunk 288 0x8000000000000451a20bc348800000000000053fe14bcd1a7ffffffffffffa852592e7fc <|
  consChunk 288 0x8000000000000207692714087ffffffffffffd862f9c46e27ffffffffffffcd41c495ff8 <|
  consChunk 288 0x7ffffffffffffec4e81efcb88000000000000083def795b47ffffffffffffe7466ff18ec <|
  consChunk 288 0x800000000000005c35b688957fffffffffffff54aa62242980000000000000ea1156e58c <|
  consChunk 288 0x7fffffffffffff8393b96cef7fffffffffffff9ee7ba6b008000000000000086b94da9fe <|
  consChunk 288 0x7fffffffffffffd12afe97ff800000000000006ced9019a1800000000000000c5dcfaf8f <|
  consChunk 288 0x7fffffffffffffed4aa2e0ed8000000000000045b8003f217fffffffffffffbb8a380216 <|
  consChunk 288 0x7fffffffffffffca35c2ede17ffffffffffffff2d4ba55707fffffffffffffb82fd994fa <|
  consChunk 288 0x80000005aaa100175a9774ea80000006830c5cfb598fada08000000000000007e72186e7 <|
  consChunk 288 0x80000000eea651b42b0f28d380000001b350b4e0673a90cb800000038538c7f5221c2696 <|
  consChunk 288 0x800000000a66a24df9939e75800000005ba80820b6fcac7f80000000986953f389d80c53 <|
  consChunk 288 0x800000001414eb6d5fa5703380000000266dae4b799fc28d8000000040b80802afcfb401 <|
  consChunk 288 0x8000000006f97cf0f824e1d2800000000ab00833ae58916680000000056ad7e3ca647ef5 <|
  consChunk 288 0x800000000649f267e705f2d680000000003f986470ffdc7580000000089c522e916c5f72 <|
  consChunk 288 0x80000000032189460793f0828000000002668b5920952fac80000000017019311cc51b2b <|
  consChunk 288 0x80000000002f2e7f794c2a408000000003eee0f99d4260e2800000000033f6545722813c <|
  consChunk 288 0x800000000000000043f35fdb80000000002734ac65f85069800000000295c2bb8c07e7fc <|
  0x8000000000091f12d51ddce78000000000091ffa8f59ea518000000000000000033972a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4411` pass. -/
theorem node4411_first : firstCheck 4411 node4411 = true := by
  cega

/-- The fields `13` to `24` of the node `4411` pass. -/
theorem node4411_second : fieldsCheck 13 12 4411 node4411 = true := by
  cega

/-- The stored value of the node `4412`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4412 : ℕ :=
  consChunk 288 0x80000000000004523193a9a58000000000000542c64d8fc07ffffffffffffa806c2e9049 <|
  consChunk 288 0x8000000000000207b775b2517ffffffffffffd8655105bc87ffffffffffffcd47fd1fc27 <|
  consChunk 288 0x7ffffffffffffec4eaac2ed98000000000000083f510e6367ffffffffffffe7421d8364a <|
  consChunk 288 0x800000000000005c2ec4363c7fffffffffffff54adecf01e80000000000000e9e03bd11d <|
  consChunk 288 0x7fffffffffffff83715aeeee7fffffffffffff9ee768fc598000000000000086eecf4431 <|
  consChunk 288 0x7fffffffffffffd133635984800000000000006ceb745660800000000000000c2da1d6f6 <|
  consChunk 288 0x7fffffffffffffed163d6a2f80000000000000459618e98f7fffffffffffffbb72417f58 <|
  consChunk 288 0x7fffffffffffffca30cc8a327ffffffffffffff2c66c94837fffffffffffffb839c13c57 <|
  consChunk 288 0x80000005a4e5cbf7359aea4c800000067e00405f9ddb74cd8000000000000007c4853cfb <|
  consChunk 288 0x80000000ed4cc8b3d7c9e90180000001b0d47bc01c4a00c68000000380a0e4f87cf06c34 <|
  consChunk 288 0x800000000a5b5d5b1e19044d800000005b446ac737b087bb8000000097a97289a6a65ed0 <|
  consChunk 288 0x8000000013f40e9214f96bd880000000263a43d588e71d38800000004070e2b6d821647b <|
  consChunk 288 0x8000000006efae94144c65a4800000000aa010bb527e360b800000000560f65f9433478f <|
  consChunk 288 0x8000000006414811ca1168fd80000000003f49a042ff47fa8000000008916e6bb5b52abd <|
  consChunk 288 0x80000000031ec7a4edf0b4838000000002646bf98ea90a3180000000016f00eca6f1ae39 <|
  consChunk 288 0x80000000002fcdc99ecc74e18000000003ed19368bfd41968000000000348184a52ba770 <|
  consChunk 288 0x800000000000000044da33188000000000272f458ce7f9198000000002918249aee651b5 <|
  0x800000000009266461e54c9b8000000000092748c4798203800000000000000003391ea0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4412` pass. -/
theorem node4412_first : firstCheck 4412 node4412 = true := by
  cega

/-- The fields `13` to `24` of the node `4412` pass. -/
theorem node4412_second : fieldsCheck 13 12 4412 node4412 = true := by
  cega

/-- The stored value of the node `4413`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4413 : ℕ :=
  consChunk 288 0x80000000000004528efe844c800000000000054571cddc0f7ffffffffffffa7be9845736 <|
  consChunk 288 0x8000000000000207f4f796e27ffffffffffffd8690b027867ffffffffffffcd5056aebb7 <|
  consChunk 288 0x7ffffffffffffec4fbfa1051800000000000008405c2250d7ffffffffffffe73ebe1a0e9 <|
  consChunk 288 0x800000000000005c259e0a367fffffffffffff54b6eedb4580000000000000e9a49df415 <|
  consChunk 288 0x7fffffffffffff83534e427f7fffffffffffff9eebc6bb5b8000000000000087213f7d38 <|
  consChunk 288 0x7fffffffffffffd13fc2958f800000000000006ce4e9b7aa800000000000000bfd868bc0 <|
  consChunk 288 0x7fffffffffffffece2948c8e80000000000000456fdb8ef37fffffffffffffbb5be2d7ba <|
  consChunk 288 0x7fffffffffffffca2cdc4af07ffffffffffffff2bac55e917fffffffffffffb84683c72e <|
  consChunk 288 0x800000059f2977741d38d1ec8000000678ef3b9a200bc38d80000000000000079f325e63 <|
  consChunk 288 0x80000000ebf5db63b93b8e4180000001ae5c7c6625609b14800000037c0cdb743d9f699e <|
  consChunk 288 0x800000000a502036a5b38c32800000005ae132417bf297848000000096eacb9ff7bb0f56 <|
  consChunk 288 0x8000000013d360ceaa806dd6800000002606f87d8b64b008800000004029e235ff9fc262 <|
  consChunk 288 0x8000000006e5e8b8f6b839ea800000000a90576fad5922918000000005572f59cdef1723 <|
  consChunk 288 0x800000000638af84e75fd69580000000003ef9171341daff800000000886a976db55e284 <|
  consChunk 288 0x80000000031c12bfc3aeb6788000000002625266c59cb13480000000016de6650f1eb808 <|
  consChunk 288 0x8000000000306785a6df955b8000000003eb42c46b8bd8238000000000350e4d4a655592 <|
  consChunk 288 0x800000000000000045c6537e80000000002727441d427a6d80000000028d2d9c33a26d19 <|
  0x8000000000092da0a3f953c88000000000092e81a057d56480000000000000000338bc1c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4413` pass. -/
theorem node4413_first : firstCheck 4413 node4413 = true := by
  cega

/-- The fields `13` to `24` of the node `4413` pass. -/
theorem node4413_second : fieldsCheck 13 12 4413 node4413 = true := by
  cega

/-- The stored value of the node `4414`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4414 : ℕ :=
  consChunk 288 0x8000000000000452b9f7833d8000000000000547e34199c37ffffffffffffa779e311fd4 <|
  consChunk 288 0x80000000000002082180b3517ffffffffffffd86e2933dfa7ffffffffffffcd5ad361267 <|
  consChunk 288 0x7ffffffffffffec51c309265800000000000008410f746ab7ffffffffffffe73c5534cdb <|
  consChunk 288 0x800000000000005c1a44cbac7fffffffffffff54c564611d80000000000000e95e7783d7 <|
  consChunk 288 0x7fffffffffffff8339b5f4f57fffffffffffff9ef4d6d56b8000000000000087508b7a54 <|
  consChunk 288 0x7fffffffffffffd15033933b800000000000006cd9db805b800000000000000bcd94de51 <|
  consChunk 288 0x7fffffffffffffecafbfe1a280000000000000454549f0a07fffffffffffffbb47237062 <|
  consChunk 288 0x7fffffffffffffca29eb63527ffffffffffffff2b1dadcfd7fffffffffffffb85613fbdb <|
  consChunk 288 0x80000005996bd18c9b1757268000000673d913a5e4d5b12d8000000000000007772f402b <|
  consChunk 288 0x80000000eaa173f8c44cbf8080000001abe89bfeb583caa180000003777c88c57ac519a0 <|
  consChunk 288 0x800000000a44e9ae760a00df800000005a7e548ba36a1e1d80000000962d4ea726e71b69 <|
  consChunk 288 0x8000000013b2df9d3cc6deba8000000025d3c753b258c965800000003fe2ff4f4282099e <|
  consChunk 288 0x8000000006dc2b57e14f040f800000000a80d95df90aed9380000000054d81faa0b9872a <|
  consChunk 288 0x80000000063027fc0fdca00280000000003ea6df1b2ccbbc80000000087c00882411da26 <|
  consChunk 288 0x80000000031969e10b8599f78000000002603e90ce4b49ff80000000016cc9c123615ef3 <|
  consChunk 288 0x800000000030fbbcc2ccc4748000000003e95c7b7893591b8000000000359c6deacacb9b <|
  consChunk 288 0x800000000000000046b7db878000000000271d1226daf700800000000288c5d54a879d1a <|
  0x80000000000934c7640e4bb480000000000935a4eb82ae47800000000000000003384afc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4414` pass. -/
theorem node4414_first : firstCheck 4414 node4414 = true := by
  cega

/-- The fields `13` to `24` of the node `4414` pass. -/
theorem node4414_second : fieldsCheck 13 12 4414 node4414 = true := by
  cega

/-- The stored value of the node `4415`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4415 : ℕ :=
  consChunk 288 0x8000000000000452b1f3d718800000000000054a19e3a9f67ffffffffffffa738b09d3df <|
  consChunk 288 0x80000000000002083cc09e317ffffffffffffd874af99f4d7ffffffffffffcd677831f10 <|
  consChunk 288 0x7ffffffffffffec54b9105728000000000000084169208737ffffffffffffe73ae830efd <|
  consChunk 288 0x800000000000005c0caec9577fffffffffffff54d95abf4d80000000000000e90dadd6ea <|
  consChunk 288 0x7fffffffffffff8324c15a477fffffffffffff9f029fa07580000000000000877c91a346 <|
  consChunk 288 0x7fffffffffffffd164d39b10800000000000006cca2c095e800000000000000b9de61ef7 <|
  consChunk 288 0x7fffffffffffffec7dd66c7a8000000000000045165edd267fffffffffffffbb340eeeb3 <|
  consChunk 288 0x7fffffffffffffca27f9d0727ffffffffffffff2abc0d3547fffffffffffffb8686baa98 <|
  consChunk 288 0x8000000593ac74e52730e59d800000066ebd5c1eddd2f2de80000000000000074c855295 <|
  consChunk 288 0x80000000e94f6af0e36b354d80000001a978a406233171b28000000372ef9e76ce7f8005 <|
  consChunk 288 0x800000000a39b7a267a81cd0800000005a1bbfd6cf09fd91800000009570df21e69e8833 <|
  consChunk 288 0x80000000139285cb2ef85e2b8000000025a0a6b8e81b44e4800000003f9c2c5aa73842f2 <|
  consChunk 288 0x8000000006d2764f58541c54800000000a71921d4dcda9df800000000543ec8def1b14c6 <|
  consChunk 288 0x800000000627b027ab10787280000000003e5327693411d38000000008716fe16dd38726 <|
  consChunk 288 0x800000000316cbc233d2c78080000000025e3051792b819280000000016baae84730f8f6 <|
  consChunk 288 0x8000000000318a87081d62118000000003e764d5a7b0c1668000000000362ba7178c2428 <|
  consChunk 288 0x800000000000000047aee61980000000002711219061e9008000000002844be90b5a24f3 <|
  0x8000000000093bd86cc321848000000000093cb2707205ba80000000000000000337cb2e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4415` pass. -/
theorem node4415_first : firstCheck 4415 node4415 = true := by
  cega

/-- The fields `13` to `24` of the node `4415` pass. -/
theorem node4415_second : fieldsCheck 13 12 4415 node4415 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
