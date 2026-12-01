/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0686
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5584` to `5591` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5584` to `5591`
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

* `node5584` to `node5591`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5584_first`, `_second` to `node5591_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5584`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5584 : ℕ :=
  consChunk 288 0x80000000000000001ee087738000000000000000643bb6da7ffffffffffffffec58c1d23 <|
  consChunk 288 0x8000000000000000121783d47fffffffffffffffe300edf57fffffffffffffffdf9d310d <|
  consChunk 288 0x7ffffffffffffffff5c0d32b80000000000000000e2210bd7ffffffffffffffff0cecedb <|
  consChunk 288 0x800000000000000005968b6f7ffffffffffffffffaa40d4980000000000000000b81f20d <|
  consChunk 288 0x7ffffffffffffffffba7603e7ffffffffffffffffbf89a4a8000000000000000059d1135 <|
  consChunk 288 0x7ffffffffffffffffe885774800000000000000004ff11857ffffffffffffffffffca7a0 <|
  consChunk 288 0x7fffffffffffffffff469f418000000000000000030878797ffffffffffffffffdb773ad <|
  consChunk 288 0x7ffffffffffffffffdf103b97fffffffffffffffff8aba4e7ffffffffffffffffcd2eee9 <|
  consChunk 288 0x80000000000136a26dbfe01b8000000000383468be009e837fffffffffffffffffc528ca <|
  consChunk 288 0x800000000000021cc7f68a61800000000000061ccf93e5a880000000000010d18a2e9ff6 <|
  consChunk 288 0x80000000000004e6a926aa538000000000000006005fe53a80000000000000d18f3f62b7 <|
  consChunk 288 0x800000000000001b66444259800000000000002118f1ad1a8000000000000083a66af072 <|
  consChunk 288 0x80000000000000003222d85c80000000000000025414959e8000000000000002246c7dbb <|
  consChunk 288 0x8000000000000000848506f98000000000000000dd9d0b4580000000000000027c6025de <|
  consChunk 288 0x80000000000000000a54162280000000000000039e2ea7e480000000000000001d859afa <|
  consChunk 288 0x8000000000000000e49cdf1a80000000000000003da81f398000000000000003b433d877 <|
  consChunk 288 0x80000000000000000d52db79800000000000000093b5d51a800000000000000146c64dd0 <|
  0x8000000000006de92fae79dc80000000000018902181fbe6800000000000000012f318cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5584` pass. -/
theorem node5584_first : firstCheck 5584 node5584 = true := by
  cega

/-- The fields `13` to `24` of the node `5584` pass. -/
theorem node5584_second : fieldsCheck 13 12 5584 node5584 = true := by
  cega

/-- The stored value of the node `5585`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5585 : ℕ :=
  consChunk 288 0x80000000000000001e6a351c800000000000000062a1f93b7ffffffffffffffeca71d678 <|
  consChunk 288 0x800000000000000011d2bcd97fffffffffffffffe3719d1e7fffffffffffffffe01c4d12 <|
  consChunk 288 0x7ffffffffffffffff5e6696780000000000000000dea623c7ffffffffffffffff1081ec7 <|
  consChunk 288 0x80000000000000000581a00f7ffffffffffffffffab6bf2c80000000000000000b56fb99 <|
  consChunk 288 0x7ffffffffffffffffbb6c43c7ffffffffffffffffc09449080000000000000000588f9c5 <|
  consChunk 288 0x7ffffffffffffffffe8c826a800000000000000004ebe5bf7ffffffffffffffffffbad66 <|
  consChunk 288 0x7fffffffffffffffff4a8002800000000000000002fdbe2c7ffffffffffffffffdc0ef5f <|
  consChunk 288 0x7ffffffffffffffffdf904797fffffffffffffffff8d9c9c7ffffffffffffffffcdf0ce7 <|
  consChunk 288 0x800000000001348afb9486ff800000000037d8450d52511a7fffffffffffffffffc54995 <|
  consChunk 288 0x800000000000021a0a12b37a8000000000000610b71a3ae580000000000010b9732b615d <|
  consChunk 288 0x80000000000004def98c960b8000000000000005dade2e9580000000000000cfa242292b <|
  consChunk 288 0x800000000000001b21183ec88000000000000020f5fb23d280000000000000827f969452 <|
  consChunk 288 0x8000000000000000312c12b5800000000000000252320d0780000000000000022290db97 <|
  consChunk 288 0x800000000000000083a71ba48000000000000000dbf56ae98000000000000002722b9d95 <|
  consChunk 288 0x800000000000000009650cd3800000000000000396b1875280000000000000001d6456a4 <|
  consChunk 288 0x8000000000000000e3a2b60980000000000000003d05b5048000000000000003adb04782 <|
  consChunk 288 0x80000000000000000d1bf35680000000000000009319a8d88000000000000001434f28e9 <|
  0x8000000000006db56eed414f8000000000001877f5a75ea4800000000000000012de7925

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5585` pass. -/
theorem node5585_first : firstCheck 5585 node5585 = true := by
  cega

/-- The fields `13` to `24` of the node `5585` pass. -/
theorem node5585_second : fieldsCheck 13 12 5585 node5585 = true := by
  cega

/-- The stored value of the node `5586`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5586 : ℕ :=
  consChunk 288 0x80000000000000001dd3f48d800000000000000060ec11047ffffffffffffffecf65da7a <|
  consChunk 288 0x80000000000000001174513f7fffffffffffffffe3fccd637fffffffffffffffe0b7dd60 <|
  consChunk 288 0x7ffffffffffffffff621a73380000000000000000dab251c7ffffffffffffffff1583f5d <|
  consChunk 288 0x800000000000000005631cf47ffffffffffffffffad900a780000000000000000b190c0a <|
  consChunk 288 0x7ffffffffffffffffbd17c307ffffffffffffffffc19264980000000000000000567a216 <|
  consChunk 288 0x7ffffffffffffffffe995a0c800000000000000004d2adcd8000000000000000000001c3 <|
  consChunk 288 0x7fffffffffffffffff49a513800000000000000002eb43967ffffffffffffffffdc9d3f3 <|
  consChunk 288 0x7ffffffffffffffffe02ed967fffffffffffffffff8bbec27ffffffffffffffffcef443e <|
  consChunk 288 0x8000000000013278d10a39158000000000377c969a4d19487fffffffffffffffffc947a5 <|
  consChunk 288 0x80000000000002171c16d0178000000000000604e20d993e80000000000010a0ef22e023 <|
  consChunk 288 0x80000000000004d745ee18ff8000000000000005abe8741f80000000000000cdbda7e512 <|
  consChunk 288 0x800000000000001adb1094e28000000000000020c4b09fbf80000000000000815cf094f4 <|
  consChunk 288 0x8000000000000000303a0b8880000000000000024af5a9d180000000000000021db5b795 <|
  consChunk 288 0x800000000000000081af33938000000000000000d9c92583800000000000000265db25f5 <|
  consChunk 288 0x800000000000000006fc8b4d80000000000000038f447d5680000000000000001b423e9f <|
  consChunk 288 0x8000000000000000e1e98c7880000000000000003be901388000000000000003a7039440 <|
  consChunk 288 0x80000000000000000ce5dc21800000000000000091f7030280000000000000013fe9249a <|
  0x8000000000006d8206ec716e800000000000185ffdb5c928800000000000000012c9cde9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5586` pass. -/
theorem node5586_first : firstCheck 5586 node5586 = true := by
  cega

/-- The fields `13` to `24` of the node `5586` pass. -/
theorem node5586_second : fieldsCheck 13 12 5586 node5586 = true := by
  cega

/-- The stored value of the node `5587`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5587 : ℕ :=
  consChunk 288 0x80000000000000001d2489e380000000000000005f20c3c87ffffffffffffffed461f2be <|
  consChunk 288 0x800000000000000011019e687fffffffffffffffe49cd6e37fffffffffffffffe169d184 <|
  consChunk 288 0x7ffffffffffffffff66e0e5d80000000000000000d6603d57ffffffffffffffff1ba6ddf <|
  consChunk 288 0x8000000000000000053d05c77ffffffffffffffffb079d4780000000000000000acc155f <|
  consChunk 288 0x7ffffffffffffffffbf532627ffffffffffffffffc285d7f8000000000000000053bc47c <|
  consChunk 288 0x7ffffffffffffffffead1905800000000000000004b4b009800000000000000000088e18 <|
  consChunk 288 0x7fffffffffffffffff450496800000000000000002d2a0637ffffffffffffffffdd23ad3 <|
  consChunk 288 0x7ffffffffffffffffe0e58e77fffffffffffffffff8616d07ffffffffffffffffd02b929 <|
  consChunk 288 0x800000000001306c58bc91798000000000372156d90250ac7fffffffffffffffffd059b0 <|
  consChunk 288 0x80000000000002141452b4f780000000000005f97f675d06800000000000108817809995 <|
  consChunk 288 0x80000000000004cf8c3668b3800000000000000585f35aff80000000000000cbfdc08367 <|
  consChunk 288 0x800000000000001a9bf030ed80000000000000208ec0e70580000000000000804ffe4989 <|
  consChunk 288 0x80000000000000002f65b61880000000000000024308f43f8000000000000002184d7083 <|
  consChunk 288 0x80000000000000008005bd8a8000000000000000d7ad8ead80000000000000025b4a2634 <|
  consChunk 288 0x800000000000000004d71ac68000000000000003880459bb800000000000000018d8bb82 <|
  consChunk 288 0x8000000000000000dfc9524180000000000000003b1faa998000000000000003a0ab8e97 <|
  consChunk 288 0x80000000000000000cb092ed8000000000000000908c976e80000000000000013cf6cdae <|
  0x8000000000006d4ee6041484800000000000184831b66f4f800000000000000012b51d09

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5587` pass. -/
theorem node5587_first : firstCheck 5587 node5587 = true := by
  cega

/-- The fields `13` to `24` of the node `5587` pass. -/
theorem node5587_second : fieldsCheck 13 12 5587 node5587 = true := by
  cega

/-- The stored value of the node `5588`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5588 : ℕ :=
  consChunk 288 0x80000000000000001c6872c980000000000000005d4cb4d37ffffffffffffffed95a723f <|
  consChunk 288 0x800000000000000010848b2e7fffffffffffffffe54746e97fffffffffffffffe226ece2 <|
  consChunk 288 0x7ffffffffffffffff6c35a6080000000000000000d1e16117ffffffffffffffff225e0cb <|
  consChunk 288 0x800000000000000005130c237ffffffffffffffffb3cafaa80000000000000000a775fa6 <|
  consChunk 288 0x7ffffffffffffffffc1d9a3b7ffffffffffffffffc371f328000000000000000050a6965 <|
  consChunk 288 0x7ffffffffffffffffec47e20800000000000000004944675800000000000000000135692 <|
  consChunk 288 0x7fffffffffffffffff3e5f36800000000000000002b6c4ce7ffffffffffffffffdda5086 <|
  consChunk 288 0x7ffffffffffffffffe1a876e7fffffffffffffffff7e67217ffffffffffffffffd17d56d <|
  consChunk 288 0x8000000000012e656be28d0d800000000036c683d3e1f2747fffffffffffffffffd90e7c <|
  consChunk 288 0x8000000000000211093ed38b80000000000005eea21c959a800000000000106f107854ee <|
  consChunk 288 0x80000000000004c7cd8dfcc28000000000000005772348f080000000000000ca73b8a36c <|
  consChunk 288 0x800000000000001a69baf8fe80000000000000205e0595a9800000000000007f648467dd <|
  consChunk 288 0x80000000000000002eb0810080000000000000023f0eddf7800000000000000214cef75f <|
  consChunk 288 0x80000000000000007fb663a48000000000000000d6530945800000000000000255c80e83 <|
  consChunk 288 0x80000000000000000488bd19800000000000000380ee9bf08000000000000000180c8da4 <|
  consChunk 288 0x8000000000000000ddc9f65680000000000000003b26f93880000000000000039b304a96 <|
  consChunk 288 0x80000000000000000c7c14d580000000000000008f39de1480000000000000013a95a7fe <|
  0x8000000000006d1bcb41de0e800000000000183075d2f283800000000000000012a07bec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5588` pass. -/
theorem node5588_first : firstCheck 5588 node5588 = true := by
  cega

/-- The fields `13` to `24` of the node `5588` pass. -/
theorem node5588_second : fieldsCheck 13 12 5588 node5588 = true := by
  cega

/-- The stored value of the node `5589`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5589 : ℕ :=
  consChunk 288 0x80000000000000001baf196d80000000000000005b7f8bb77ffffffffffffffede40df9c <|
  consChunk 288 0x800000000000000010094fb37fffffffffffffffe5ef37e87fffffffffffffffe2e14c39 <|
  consChunk 288 0x7ffffffffffffffff7175a8a80000000000000000cd72ec87ffffffffffffffff28fc008 <|
  consChunk 288 0x800000000000000004e9bbc27ffffffffffffffffb70f38480000000000000000a23e743 <|
  consChunk 288 0x7ffffffffffffffffc4566d07ffffffffffffffffc45abb4800000000000000004d9c6c2 <|
  consChunk 288 0x7ffffffffffffffffedb86ce8000000000000000047457c38000000000000000001debc1 <|
  consChunk 288 0x7fffffffffffffffff37dbd88000000000000000029b51217ffffffffffffffffde24ad5 <|
  consChunk 288 0x7ffffffffffffffffe268c3c7fffffffffffffffff76d9a37ffffffffffffffffd2ca367 <|
  consChunk 288 0x8000000000012c6349eb61b48000000000366c204b456da57fffffffffffffffffe19f7e <|
  consChunk 288 0x800000000000020e0061e26d80000000000005e42f3bae2e8000000000001055ef385f02 <|
  consChunk 288 0x80000000000004c00cf531bb80000000000000057dc9a0e280000000000000c91730a28f <|
  consChunk 288 0x800000000000001a43aa795d8000000000000020349093ca800000000000007e96999a63 <|
  consChunk 288 0x80000000000000002e026f0280000000000000023fe095ca800000000000000213b20ad0 <|
  consChunk 288 0x800000000000000080998bc98000000000000000d5f4b0d3800000000000000255611b6a <|
  consChunk 288 0x80000000000000000634c090800000000000000379e0748a800000000000000019612559 <|
  consChunk 288 0x8000000000000000dc31b0be80000000000000003bc86917800000000000000396b483b3 <|
  consChunk 288 0x80000000000000000c485efc80000000000000008e319004800000000000000138866486 <|
  0x8000000000006ce8a87a83348000000000001818c3ec6cd78000000000000000128bef1f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5589` pass. -/
theorem node5589_first : firstCheck 5589 node5589 = true := by
  cega

/-- The fields `13` to `24` of the node `5589` pass. -/
theorem node5589_second : fieldsCheck 13 12 5589 node5589 = true := by
  cega

/-- The stored value of the node `5590`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5590 : ℕ :=
  consChunk 288 0x80000000000000001b0770ac800000000000000059c87f1a7ffffffffffffffee3072f8c <|
  consChunk 288 0x80000000000000000f9bc5ac7fffffffffffffffe68827be7fffffffffffffffe38b73e6 <|
  consChunk 288 0x7ffffffffffffffff7602f3580000000000000000c9504ad7ffffffffffffffff2ed872e <|
  consChunk 288 0x800000000000000004c57ac27ffffffffffffffffb9d5e50800000000000000009da6348 <|
  consChunk 288 0x7ffffffffffffffffc6774fa7ffffffffffffffffc5440ba800000000000000004afe29f <|
  consChunk 288 0x7ffffffffffffffffeee509a80000000000000000457b40a80000000000000000025f36d <|
  consChunk 288 0x7fffffffffffffffff338eb880000000000000000283c9bd7ffffffffffffffffdea5d20 <|
  consChunk 288 0x7ffffffffffffffffe3180927fffffffffffffffff7186407ffffffffffffffffd3f3c5c <|
  consChunk 288 0x8000000000012a64cb49b0d18000000000361232eddfa3b17fffffffffffffffffe854a5 <|
  consChunk 288 0x800000000000020aefa2220f80000000000005d9e837a855800000000000103cbc0d8917 <|
  consChunk 288 0x80000000000004b84e98368680000000000000058945cffc80000000000000c7c98ed0e0 <|
  consChunk 288 0x800000000000001a2200eff680000000000000200bde6c82800000000000007dd37ecf5c <|
  consChunk 288 0x80000000000000002d3dba3980000000000000024204e2ae80000000000000021326b769 <|
  consChunk 288 0x8000000000000000817eeee18000000000000000d6202476800000000000000256a96a28 <|
  consChunk 288 0x80000000000000000871192a800000000000000372b2b71080000000000000001b91a62f <|
  consChunk 288 0x8000000000000000dad21af180000000000000003c4b8e2e800000000000000392c9d8f4 <|
  consChunk 288 0x80000000000000000c156e8b80000000000000008d569a0a8000000000000001365cf91d <|
  0x8000000000006cb57948712c80000000000018011a2c52978000000000000000127777ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5590` pass. -/
theorem node5590_first : firstCheck 5590 node5590 = true := by
  cega

/-- The fields `13` to `24` of the node `5590` pass. -/
theorem node5590_second : fieldsCheck 13 12 5590 node5590 = true := by
  cega

/-- The stored value of the node `5591`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5591 : ℕ :=
  consChunk 288 0x80000000000000001a7cb7ca80000000000000005833061b7ffffffffffffffee7a2da48 <|
  consChunk 288 0x80000000000000000f44d8017fffffffffffffffe708acf67fffffffffffffffe41b3b57 <|
  consChunk 288 0x7ffffffffffffffff7966c6580000000000000000c5a64137ffffffffffffffff3374bfe <|
  consChunk 288 0x800000000000000004a9961d7ffffffffffffffffbbca501800000000000000009a162de <|
  consChunk 288 0x7ffffffffffffffffc7fe7b57ffffffffffffffffc630c428000000000000000049145b6 <|
  consChunk 288 0x7ffffffffffffffffef9f00e8000000000000000044078f180000000000000000029aaa9 <|
  consChunk 288 0x7fffffffffffffffff33067d80000000000000000272d4677ffffffffffffffffdf2ad62 <|
  consChunk 288 0x7ffffffffffffffffe3ab5df7fffffffffffffffff6fff247ffffffffffffffffd4e31ce <|
  consChunk 288 0x8000000000012868bcfe1082800000000035b8c4d09e803e7fffffffffffffffffebe371 <|
  consChunk 288 0x8000000000000207cea08d5f80000000000005cf8ba18bf480000000000010238a50baa2 <|
  consChunk 288 0x80000000000004b097fc6cb0800000000000000586b3e7e680000000000000c66928c3a2 <|
  consChunk 288 0x8000000000000019fb10e4b4800000000000001fdba4c97d800000000000007d0519bb57 <|
  consChunk 288 0x80000000000000002c57df4e800000000000000240ca01ba800000000000000210be5b82 <|
  consChunk 288 0x800000000000000081346b228000000000000000d6057d2880000000000000025540a899 <|
  consChunk 288 0x8000000000000000096d2ea180000000000000036b5bdc6080000000000000001ca37207 <|
  consChunk 288 0x8000000000000000d93c5e3580000000000000003c135f8c80000000000000038eb06e0e <|
  consChunk 288 0x80000000000000000be340b480000000000000008c5ed6eb800000000000000133d2141e <|
  0x8000000000006c8244a74aec80000000000017e97b85eead8000000000000000126313e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5591` pass. -/
theorem node5591_first : firstCheck 5591 node5591 = true := by
  cega

/-- The fields `13` to `24` of the node `5591` pass. -/
theorem node5591_second : fieldsCheck 13 12 5591 node5591 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
