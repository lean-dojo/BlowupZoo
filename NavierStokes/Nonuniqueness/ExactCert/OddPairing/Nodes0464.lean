/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0452
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3712` to `3719` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3712` to `3719`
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

* `node3712` to `node3719`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3712_first`, `_second` to `node3719_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3712`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3712 : ℕ :=
  consChunk 288 0x80000000000000086f6c17eb7fffffffffffffc54cef3af080000000000000600be91f67 <|
  consChunk 288 0x800000000000003baf83e0057fffffffffffffbe8dc64c4b7fffffffffffffcbcc67ca07 <|
  consChunk 288 0x7fffffffffffffe129f0c312800000000000000db7d9ba8e7fffffffffffffd2f617be0a <|
  consChunk 288 0x800000000000000a280524827ffffffffffffff504a1331f80000000000000149e9e1175 <|
  consChunk 288 0x7ffffffffffffff72867d453800000000000000664d047048000000000000006507c30e8 <|
  consChunk 288 0x8000000000000001760240b38000000000000010f11d4ea3800000000000000979e3f9f9 <|
  consChunk 288 0x7ffffffffffffff9ff7034438000000000000007f67848387fffffffffffffeb1115bf59 <|
  consChunk 288 0x7ffffffffffffffd65d6a05f8000000000000000402d47b77ffffffffffffff69f447dce <|
  consChunk 288 0x80000005bad993aeefc20a5f80000005a89d17bf4327776f7ffffffffffffffc961057fe <|
  consChunk 288 0x80000001a9739f5c1849898180000002b3ecb8c5f738d5ef800000047d419cf2ae39c317 <|
  consChunk 288 0x800000000e692d7e02645f9a8000000087d9c659f4aa7a0e8000000104fd28f60ba5c9ba <|
  consChunk 288 0x8000000018fd2d6f2e30dee2800000002cdb5d030e32b68a800000004fb4022ec8690da8 <|
  consChunk 288 0x80000000085bb5605b031f9a8000000010929141c6a105f680000000083bb1f9b398cd71 <|
  consChunk 288 0x800000000dd0149ad0caddfd80000000007ec1432c5bbbc4800000000fe918c79acf01e2 <|
  consChunk 288 0x80000000055d3be88de119c58000000005e527c5c0e509fb800000000248d77b8ab090e6 <|
  consChunk 288 0x80000000001bcd424909a3b48000000004a17052ec28d2e780000000004431831a9568b7 <|
  consChunk 288 0x800000000000000023a70a1080000000001aecd6615d07c38000000001fda9ab7267e3e4 <|
  0x80000000000a8f3597895d1b80000000000a8ef0f179512e800000000000000002a7303d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3712` pass. -/
theorem node3712_first : firstCheck 3712 node3712 = true := by
  cega

/-- The fields `13` to `24` of the node `3712` pass. -/
theorem node3712_second : fieldsCheck 13 12 3712 node3712 = true := by
  cega

/-- The stored value of the node `3713`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3713 : ℕ :=
  consChunk 288 0x7ffffffffffffffdba622f467fffffffffffffb923a5f314800000000000006c242f82aa <|
  consChunk 288 0x8000000000000036e07d69db7fffffffffffffc4d670ad747fffffffffffffd3fda7107a <|
  consChunk 288 0x7fffffffffffffe3c56de168800000000000000c9c22edbf7fffffffffffffd65ebcbf1d <|
  consChunk 288 0x800000000000000952a3e23b7ffffffffffffff68014be798000000000000012a719ff16 <|
  consChunk 288 0x7ffffffffffffff8615d205a800000000000000775cfd41a80000000000000051a6ebb4d <|
  consChunk 288 0x8000000000000001edb57507800000000000000fc76d86cc800000000000000933554ae8 <|
  consChunk 288 0x7ffffffffffffff9f04fea9e80000000000000073df4eff47fffffffffffffeba897f3d6 <|
  consChunk 288 0x7ffffffffffffffdbc434440800000000000000024e346c07ffffffffffffff72997482e <|
  consChunk 288 0x80000005b839d647786c9a1080000005a5bd416d8d42ceeb7ffffffffffffffc9fd0d9b5 <|
  consChunk 288 0x80000001a9e0c21d703d239e80000002b3b7d02990ad4165800000047bcb6115576a6793 <|
  consChunk 288 0x800000000e74f7ac317f3cd9800000008844856cb560759f80000001059829c3054a592c <|
  consChunk 288 0x8000000018e790b391ee7dd7800000002cd72ac81e8dc4d6800000004fe125180fb408bd <|
  consChunk 288 0x8000000008586867687e44be80000000107d0df825a04787800000000831c2a8191b5f52 <|
  consChunk 288 0x800000000dd1d8a32799ebf680000000007e7c085983e498800000000fdc74ff3044dd43 <|
  consChunk 288 0x800000000569c0a3087ed7578000000005eac8dffc5e372080000000024af48aecb3e5f8 <|
  consChunk 288 0x80000000001b2f7fa43a63c08000000004af76c39c09f28280000000004454d6ac918966 <|
  consChunk 288 0x80000000000000002390e60280000000001a566b550a2ab5800000000201197b22953a0f <|
  0x80000000000a895a0f247dcf80000000000a891359b2296e800000000000000002a43ea3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3713` pass. -/
theorem node3713_first : firstCheck 3713 node3713 = true := by
  cega

/-- The fields `13` to `24` of the node `3713` pass. -/
theorem node3713_second : fieldsCheck 13 12 3713 node3713 = true := by
  cega

/-- The stored value of the node `3714`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3714 : ℕ :=
  consChunk 288 0x7ffffffffffffff31053a5157fffffffffffffad09fb796880000000000000782b41999c <|
  consChunk 288 0x8000000000000032125b6bfb7fffffffffffffcb1c83ea917fffffffffffffdc2909f4f6 <|
  consChunk 288 0x7fffffffffffffe65fd81796800000000000000b80a143d17fffffffffffffd9c700fdd9 <|
  consChunk 288 0x80000000000000087ed1e6817ffffffffffffff7f90957a68000000000000010b18d9520 <|
  consChunk 288 0x7ffffffffffffff99847ba25800000000000000885f081378000000000000003e7099ba3 <|
  consChunk 288 0x800000000000000264596ec1800000000000000e9e0aa9a18000000000000008ebb1ecda <|
  consChunk 288 0x7ffffffffffffff9e13272338000000000000006851591d27fffffffffffffec413ca13a <|
  consChunk 288 0x7ffffffffffffffe12bac7678000000000000000087da1ef7ffffffffffffff7b4e84b25 <|
  consChunk 288 0x80000005b5952b516dc4bde980000005a2d99d0b5f61ac457ffffffffffffffcab1e59ac <|
  consChunk 288 0x80000001aa4a2058daae392580000002b37da256c50a5872800000047a4f2a90b1d54942 <|
  consChunk 288 0x800000000e80d27ac3323b648000000088af5b55536544fc80000001063171cc36e9adb5 <|
  consChunk 288 0x8000000018d2584531ec53b5800000002cd3de4a1609f32680000000500f3e12bfe40422 <|
  consChunk 288 0x8000000008551d85a40f41598000000010675244e35c7f7d800000000827e14892a019a8 <|
  consChunk 288 0x800000000dd30636a243169f80000000007e43ed3328ca2c800000000fcf2aa505fe9839 <|
  consChunk 288 0x80000000057608511835485f8000000005f04b25b6be1d9c80000000024cd009d2436ced <|
  consChunk 288 0x80000000001a94ecec0c7cfb8000000004bdb09c3760cd708000000000447c9ec855a775 <|
  consChunk 288 0x8000000000000000237b3aa8800000000019b9c4902d3b87800000000204d33afcf07bf4 <|
  0x80000000000a837706df5ab080000000000a832e48a4b628800000000000000002a14887

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3714` pass. -/
theorem node3714_first : firstCheck 3714 node3714 = true := by
  cega

/-- The fields `13` to `24` of the node `3714` pass. -/
theorem node3714_second : fieldsCheck 13 12 3714 node3714 = true := by
  cega

/-- The stored value of the node `3715`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3715 : ℕ :=
  consChunk 288 0x7fffffffffffffe8714d698a7fffffffffffffa0fff9e61f80000000000000842117c455 <|
  consChunk 288 0x800000000000002d4522a2eb7fffffffffffffd15ff566507fffffffffffffe44e837d89 <|
  consChunk 288 0x7fffffffffffffe8f93d0866800000000000000a6551ea3b7fffffffffffffdd2ee85db4 <|
  consChunk 288 0x8000000000000007ac88154f7ffffffffffffff96f8d3f40800000000000000ebde6db77 <|
  consChunk 288 0x7ffffffffffffffacd20ccaf8000000000000009952e1f928000000000000002b64899c7 <|
  consChunk 288 0x8000000000000002d9dfb1a2800000000000000d74fff9378000000000000008a2f81e62 <|
  consChunk 288 0x7ffffffffffffff9d2257d4d8000000000000005cbeadf077fffffffffffffecdb06082e <|
  consChunk 288 0x7ffffffffffffffe694d522b7fffffffffffffffeb0545e67ffffffffffffff84138ffe4 <|
  consChunk 288 0x80000005b2eb5920bee13eba800000059ff1f26248970f367ffffffffffffffcb7fae286 <|
  consChunk 288 0x80000001aaaf984c6d66389780000002b33e09d22dd378818000000478ccc87218a05883 <|
  consChunk 288 0x800000000e8cbb9d7778687480000000891a33a4db1bad048000000106c8e292f1a6c5f9 <|
  consChunk 288 0x8000000018bd847941442eba800000002cd173031ce41f2a80000000503e4116edb45d2f <|
  consChunk 288 0x800000000851d4b2abb04244800000001051615b22ed52b080000000081e0ece89e2ed29 <|
  consChunk 288 0x800000000dd39bf0a98c974d80000000007e1937c6caff40800000000fc13bafd7f5a543 <|
  consChunk 288 0x8000000005820cc538da3c508000000005f5ae15fa5d704480000000024e68208ebb5ac9 <|
  consChunk 288 0x800000000019fe3fda0373828000000004cc196e7c80a3f6800000000044a919494789cb <|
  consChunk 288 0x8000000000000000236602c08000000000191779f0d8c0ec800000000208d69b0c38139c <|
  0x80000000000a7d8c3eec025a80000000000a7d417e78c0c68000000000000000029e4e00

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3715` pass. -/
theorem node3715_first : firstCheck 3715 node3715 = true := by
  cega

/-- The fields `13` to `24` of the node `3715` pass. -/
theorem node3715_second : fieldsCheck 13 12 3715 node3715 = true := by
  cega

/-- The stored value of the node `3716`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3716 : ℕ :=
  consChunk 288 0x7fffffffffffffdddd23975b7fffffffffffff95056f61e2800000000000009005e40463 <|
  consChunk 288 0x800000000000002878b1556f7fffffffffffffd7a0e565cb7fffffffffffffec6e374fea <|
  consChunk 288 0x7fffffffffffffeb91c701a380000000000000094a26dea87fffffffffffffe09696fcf0 <|
  consChunk 288 0x8000000000000006dbb377497ffffffffffffffae3c1e49c800000000000000ccbfb8ac3 <|
  consChunk 288 0x7ffffffffffffffbffeff153800000000000000aa3872f38800000000000000188172764 <|
  consChunk 288 0x80000000000000034e429edb800000000000000c4c4ed09880000000000000085929e79d <|
  consChunk 288 0x7ffffffffffffff9c334abe48000000000000005127c41eb7fffffffffffffed75f98b50 <|
  consChunk 288 0x7ffffffffffffffec00fbb467fffffffffffffffcc811c957ffffffffffffff8ce919b89 <|
  consChunk 288 0x80000005b03c6390954d4efd800000059d064431aed059857ffffffffffffffcc669e60e <|
  consChunk 288 0x80000001ab111feef2355ed080000002b2f903b7c51157fe8000000477443e18d4eb03b5 <|
  consChunk 288 0x800000000e98b1e1cb7576be80000000898503c84f77185780000001075e6e083e22de31 <|
  consChunk 288 0x8000000018a91880fe17a287800000002ccfe8fe8336b69980000000506e28f6f72e1527 <|
  consChunk 288 0x80000000084e8dd35358660680000000103b40a2b0bbaa478000000008144d3d2b673217 <|
  consChunk 288 0x800000000dd39983daa7943880000000007dfc0c527d814b800000000fb2ac2d4e338246 <|
  consChunk 288 0x80000000058dc88d1691992f8000000005faf12ccb49d61a80000000024fbbb198077384 <|
  consChunk 288 0x8000000000196c1fa3100f448000000004daacee1b42ff0c800000000044da7aeb98e44d <|
  consChunk 288 0x80000000000000002351391a800000000018701fb3bcf40680000000020d234f805e6a72 <|
  0x80000000000a7799b376d00180000000000a774cf7672a308000000000000000029b4f20

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3716` pass. -/
theorem node3716_first : firstCheck 3716 node3716 = true := by
  cega

/-- The fields `13` to `24` of the node `3716` pass. -/
theorem node3716_second : fieldsCheck 13 12 3716 node3716 = true := by
  cega

/-- The stored value of the node `3717`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3717 : ℕ :=
  consChunk 288 0x7fffffffffffffd35384d6367fffffffffffff891a02b7f0800000000000009bd9fe2f2b <|
  consChunk 288 0x8000000000000023accc23e67fffffffffffffdddf90ae5f7ffffffffffffff488693dca <|
  consChunk 288 0x7fffffffffffffee29b3932080000000000000082f0a9d257fffffffffffffe3fe468a86 <|
  consChunk 288 0x80000000000000060c38e7797ffffffffffffffc55d5d3c5800000000000000adb90e6d8 <|
  consChunk 288 0x7ffffffffffffffd30c6cb52800000000000000bb0fbc12680000000000000005c555d65 <|
  consChunk 288 0x8000000000000003c182e790800000000000000b23f1dd1180000000000000080e4c3b9d <|
  consChunk 288 0x7ffffffffffffff9b46a0d17800000000000000458cae2fd7fffffffffffffee121e58fc <|
  consChunk 288 0x7fffffffffffffff171985037fffffffffffffffacf6bffb7ffffffffffffff95cfe7412 <|
  consChunk 288 0x80000005ad888e1b48972e1c800000059a16d1eee394aa8a7ffffffffffffffcd66fa2bb <|
  consChunk 288 0x80000001ab6ec692be3fd34080000002b2aeb19a2638a2ff8000000475b5c5581c007e2d <|
  consChunk 288 0x800000000ea4b54c91b4e9678000000089efcbfa983811f18000000107f217f0ac58c4f6 <|
  consChunk 288 0x8000000018951a98b785390b800000002ccf453a690d13aa80000000509ef80670896234 <|
  consChunk 288 0x80000000084b48b8f287828e800000001024f7d3877fae7280000000080a9fb63fc8540e <|
  consChunk 288 0x800000000dd2ffce8d457dc880000000007dec688a86976b800000000fa3825a97d829c7 <|
  consChunk 288 0x8000000005993709a1206d8280000000060013e22a4ca469800000000250ca61f6d54b4f <|
  consChunk 288 0x800000000018df2425a74f1f8000000004e966fd5725adf580000000004510ec6d35419b <|
  consChunk 288 0x8000000000000000233cd89c800000000017c44609f12159800000000211b912836eec1b <|
  0x80000000000a719f96757bbe80000000000a7150e52d8bf9800000000000000002984bfe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3717` pass. -/
theorem node3717_first : firstCheck 3717 node3717 = true := by
  cega

/-- The fields `13` to `24` of the node `3717` pass. -/
theorem node3717_second : fieldsCheck 13 12 3717 node3717 = true := by
  cega

/-- The stored value of the node `3718`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3718 : ℕ :=
  consChunk 288 0x7fffffffffffffc8d415cdda7fffffffffffff7d3d5061ff80000000000000a79dc7fc25 <|
  consChunk 288 0x800000000000001ee130643d7fffffffffffffe41c3bfee57ffffffffffffffc9d65e3c2 <|
  consChunk 288 0x7ffffffffffffff0c145f224800000000000000713e5713e7fffffffffffffe76636eb10 <|
  consChunk 288 0x80000000000000053dfa74837ffffffffffffffdc5fbdcfc8000000000000008ec672843 <|
  consChunk 288 0x7ffffffffffffffe5fba9ec8800000000000000cbd8bfe707fffffffffffffff32df490c <|
  consChunk 288 0x800000000000000433a3b8ba8000000000000009fbe1ba508000000000000007c2658e86 <|
  consChunk 288 0x7ffffffffffffff9a5cf05bb80000000000000039ed613dd7fffffffffffffeeaf7ba75e <|
  consChunk 288 0x7fffffffffffffff6e8218307fffffffffffffff8c6ba1a77ffffffffffffff9ec8c516a <|
  consChunk 288 0x80000005aad04fe7e3bc53388000000597240c1e9427000d7ffffffffffffffce8102a33 <|
  consChunk 288 0x80000001abc8b0f6ef269f9080000002b25f535c70b7bfa3800000047421c497a06972cf <|
  consChunk 288 0x800000000eb0c6f223b4a57c800000008a5a95d0373c1386800000010883f35b033272d4 <|
  consChunk 288 0x8000000018819385c5c0508f800000002ccf90ec616b899c8000000050d0b7132ad803af <|
  consChunk 288 0x80000000084805248163910380000000100e908eada91bff8000000008010a47f92be760 <|
  consChunk 288 0x800000000dd1d0b73873d2b980000000007dea26e5e8d10c800000000f93c64b04d9ca87 <|
  consChunk 288 0x8000000005a4545b5e84536880000000060515ab018d73a8800000000251947d96f1adf4 <|
  consChunk 288 0x80000000001857d74c64a5678000000004f843a6b402d0738000000000454c8922d5ae49 <|
  consChunk 288 0x80000000000000002328dc43800000000017147b5b7d897780000000021697a04cbcb320 <|
  0x80000000000a6b9e489ab05980000000000a6b4da88c32f28000000000000000029544ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3718` pass. -/
theorem node3718_first : firstCheck 3718 node3718 = true := by
  cega

/-- The fields `13` to `24` of the node `3718` pass. -/
theorem node3718_second : fieldsCheck 13 12 3718 node3718 = true := by
  cega

/-- The stored value of the node `3719`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3719 : ℕ :=
  consChunk 288 0x7fffffffffffffbe5e8eb2f47fffffffffffff716f09bd9080000000000000b3518f01d4 <|
  consChunk 288 0x800000000000001a15a80e027fffffffffffffea571dd93c8000000000000004ad696ede <|
  consChunk 288 0x7ffffffffffffff358b81ccf8000000000000005f8a342b07fffffffffffffeace9d81af <|
  consChunk 288 0x800000000000000470dd4b8d7fffffffffffffff34615f9b8000000000000006fe45fc4d <|
  consChunk 288 0x7fffffffffffffff8cdd46d4800000000000000dc936a6ff7ffffffffffffffe0b94f461 <|
  consChunk 288 0x8000000000000004a4a675f68000000000000008d419f05d8000000000000007757c2e6b <|
  consChunk 288 0x7ffffffffffffff9976d692f8000000000000002e4a028967fffffffffffffef4e16e58d <|
  consChunk 288 0x7fffffffffffffffc65dd64e7fffffffffffffff6ae666817ffffffffffffffa7d4478ec <|
  consChunk 288 0x80000005a8143c63ef02e9b680000005942e7dcf943d7e367ffffffffffffffcfb4e3dce <|
  consChunk 288 0x80000001ac1f109b3d8e7b9880000002b20b3a56789ec208800000047288bb12fd0a082b <|
  consChunk 288 0x800000000ebce8916d96172c800000008ac570aa14c28cc38000000109141cb12e8574b5 <|
  consChunk 288 0x80000000186e8d8083b74d9f800000002cd0d7d1fb094b6b80000000510372e7ded3704f <|
  consChunk 288 0x800000000844c2ccde346a7b800000000ff8158b4e378cee8000000007f79184f7774426 <|
  consChunk 288 0x800000000dd00ed834a27b6580000000007df5096cbed704800000000f83812feb422af9 <|
  consChunk 288 0x8000000005af1d2764523cd5800000000609f5fbd46276398000000002521abd99ad1f80 <|
  consChunk 288 0x800000000017d6b7f31ba2f78000000005073f04e87985b28000000000458d5f38193f1d <|
  consChunk 288 0x800000000000000023153f2780000000001661506ccc790c80000000021bbeade875290b <|
  0x80000000000a659648a2511480000000000a6543c03539e9800000000000000002923941

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3719` pass. -/
theorem node3719_first : firstCheck 3719 node3719 = true := by
  cega

/-- The fields `13` to `24` of the node `3719` pass. -/
theorem node3719_second : fieldsCheck 13 12 3719 node3719 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
