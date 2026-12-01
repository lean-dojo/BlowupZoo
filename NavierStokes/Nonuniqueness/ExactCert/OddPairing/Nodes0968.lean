/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0956
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7744` to `7751` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7744` to `7751`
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

* `node7744` to `node7751`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7744_first`, `_second` to `node7751_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7744`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7744 : ℕ :=
  consChunk 288 0x8000000000000060204e4d67800000000000005e7afd8f157fffffffffffffadac91a59d <|
  consChunk 288 0x800000000000005285c8c6997fffffffffffffa3a15176527fffffffffffffa073f45be9 <|
  consChunk 288 0x7fffffffffffffd57063c3a0800000000000001506f425eb7fffffffffffffc2c7056a55 <|
  consChunk 288 0x80000000000000089d05fddb7fffffffffffffee2df674b9800000000000001abf219fb4 <|
  consChunk 288 0x7fffffffffffffef8267c3c07ffffffffffffff000fe713e800000000000000fa053232b <|
  consChunk 288 0x7ffffffffffffff7f4745bfd800000000000001174d3294880000000000000018a6b1c78 <|
  consChunk 288 0x7ffffffffffffffe6c1963a3800000000000000d21e34b1d7ffffffffffffff5fc4726dd <|
  consChunk 288 0x7ffffffffffffffba51bda7f7fffffffffffffff81206fe67ffffffffffffff581d1e53a <|
  consChunk 288 0x80000004a0cb77cdc126802a800000048b77092d082e04478000000000000000877da57d <|
  consChunk 288 0x80000001800a21485009b5f68000000259224b13bcd452b680000003c2bb9410e7801f52 <|
  consChunk 288 0x800000000e21f4a2ddaf2b108000000082ed527aa466001080000000f3db002012b08ad7 <|
  consChunk 288 0x8000000017896a415fb7b8c3800000002c30cb7e33782ca5800000004ea79d66008444fb <|
  consChunk 288 0x8000000005bce2d7d28a021f800000000e57b40bbb1e310880000000079acf58d0bfa958 <|
  consChunk 288 0x800000000c3711c544403a2880000000007620f1a1cf0d1b800000000cf84a0ff5e1f82a <|
  consChunk 288 0x8000000004e2a57ab477bcf88000000006736c5ebdab273a8000000001976c6828a005ee <|
  consChunk 288 0x80000000002872b5a780c8fb8000000005305c8ece2a04df80000000007a91ee01a351db <|
  consChunk 288 0x80000000000000002272829c8000000000100902b44860d68000000002529d81502f3e05 <|
  0x80000000000861dddc859bab8000000000086152450746f5800000000000000002973b7f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7744` pass. -/
theorem node7744_first : firstCheck 7744 node7744 = true := by
  cega

/-- The fields `13` to `24` of the node `7744` pass. -/
theorem node7744_second : fieldsCheck 13 12 7744 node7744 = true := by
  cega

/-- The stored value of the node `7745`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7745 : ℕ :=
  consChunk 288 0x800000000000005ca8c412c2800000000000005ab4b848167fffffffffffffb165033689 <|
  consChunk 288 0x800000000000005115e358e87fffffffffffffa5a9511e8c7fffffffffffffa3278c6c10 <|
  consChunk 288 0x7fffffffffffffd617e809b28000000000000014bbcfc8cc7fffffffffffffc3ad8421af <|
  consChunk 288 0x80000000000000084d6a7ab57fffffffffffffeeb2b91b38800000000000001a30ed2537 <|
  consChunk 288 0x7fffffffffffffeff3a303617ffffffffffffff04541c187800000000000000f1fcda215 <|
  consChunk 288 0x7ffffffffffffff815b43bec80000000000000111c62e1da80000000000000018be4be96 <|
  consChunk 288 0x7ffffffffffffffe7fe9d597800000000000000d013680507ffffffffffffff627f4fd12 <|
  consChunk 288 0x7ffffffffffffffbb3b8137d7fffffffffffffff91a4ae537ffffffffffffff59376714f <|
  consChunk 288 0x800000049a7de9de7502862a8000000484a6c9868dc5bf9580000000000000007f04e71c <|
  consChunk 288 0x800000017f4ffa2071c8c2dd800000025730cbd763cafbc080000003be7700418120c8e4 <|
  consChunk 288 0x800000000e2331c836eee6658000000082f2878815d7957d80000000f3b3b5be6669023f <|
  consChunk 288 0x800000001774ee76826061bb800000002c1e9c54d465410c800000004ea255f48d716298 <|
  consChunk 288 0x8000000005b2330b59c67e30800000000e45677b9e11bc85800000000792f7a5a8604868 <|
  consChunk 288 0x800000000c2b4ac56d48d0c6800000000074b8be51f0ddba800000000ce79da90c8f308f <|
  consChunk 288 0x8000000004e58c8e9fb49ebf8000000006721d4ad727e5ff8000000001979b387fde2fdf <|
  consChunk 288 0x8000000000292829b0f8459c8000000005378d3c69e0fdc080000000007b9b817128446b <|
  consChunk 288 0x80000000000000002261a70d800000000010414b0a20cf94800000000256259d046b8964 <|
  0x8000000000085ab33d0c238c8000000000085a274d82d73280000000000000000296a6fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7745` pass. -/
theorem node7745_first : firstCheck 7745 node7745 = true := by
  cega

/-- The fields `13` to `24` of the node `7745` pass. -/
theorem node7745_second : fieldsCheck 13 12 7745 node7745 = true := by
  cega

/-- The stored value of the node `7746`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7746 : ℕ :=
  consChunk 288 0x80000000000000592fe855c78000000000000056eefed4687fffffffffffffb51b70870b <|
  consChunk 288 0x800000000000004fa2035d6f7fffffffffffffa7b58ca1f17fffffffffffffa5de67e5d2 <|
  consChunk 288 0x7fffffffffffffd6bfff571a80000000000000146ff38c5d7fffffffffffffc49673c0cf <|
  consChunk 288 0x8000000000000007fe1e54f27fffffffffffffef36d6c0ae8000000000000019a3578c17 <|
  consChunk 288 0x7ffffffffffffff065e86b207ffffffffffffff089f01b29800000000000000e9f092d6d <|
  consChunk 288 0x7ffffffffffffff838222ac48000000000000010c2a6684b80000000000000018dc16142 <|
  consChunk 288 0x7ffffffffffffffe93e488f3800000000000000cdf3ef00a7ffffffffffffff654416c5d <|
  consChunk 288 0x7ffffffffffffffbc16383b67fffffffffffffffa2ac98797ffffffffffffff5a56b5805 <|
  consChunk 288 0x800000049425e1c06b879870800000047dceb5fb606ff437800000000000000075ddc278 <|
  consChunk 288 0x800000017e8f6f8bcf510d028000000255367896f5b1404a80000003ba272f424f28f92c <|
  consChunk 288 0x800000000e244fc9d0552f108000000082f6468ba427517080000000f3888d3f1e2b6ad0 <|
  consChunk 288 0x8000000017608a83d560817c800000002c0c8538b7aab2c0800000004e9cc781ad00c002 <|
  consChunk 288 0x8000000005a77c92d246d9e4800000000e3309abc6b96a6e80000000078b25b78494b46c <|
  consChunk 288 0x800000000c1f15d1eb53ba26800000000073510b3701e82a800000000cd6a53d7c378128 <|
  consChunk 288 0x8000000004e8433bd0c05ade8000000006708c003bac5129800000000197adee8f235119 <|
  consChunk 288 0x800000000029e161d4d44a4c80000000053eb5626216e45d80000000007ca16a1e053e21 <|
  consChunk 288 0x80000000000000002250fb3a8000000000107c12d3732754800000000259bfacba0e7dd7 <|
  0x8000000000085378b6603f2780000000000852ec6e6a1c22800000000000000002960a10

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7746` pass. -/
theorem node7746_first : firstCheck 7746 node7746 = true := by
  cega

/-- The fields `13` to `24` of the node `7746` pass. -/
theorem node7746_second : fieldsCheck 13 12 7746 node7746 = true := by
  cega

/-- The stored value of the node `7747`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7747 : ℕ :=
  consChunk 288 0x8000000000000055b570fb2f8000000000000053297eda397fffffffffffffb8d02e3bd7 <|
  consChunk 288 0x800000000000004e29de11837fffffffffffffa9c646e6e27fffffffffffffa898c7d8c0 <|
  consChunk 288 0x7fffffffffffffd768f13c18800000000000001423446c867fffffffffffffc5821fb0e3 <|
  consChunk 288 0x8000000000000007af10691f7fffffffffffffefba7047458000000000000019162a630b <|
  consChunk 288 0x7ffffffffffffff0d9495a147ffffffffffffff0cf0c09e4800000000000000e1df2b78e <|
  consChunk 288 0x7ffffffffffffff85bd37ad98000000000000010678e47c280000000000000019007d090 <|
  consChunk 288 0x7ffffffffffffffea7faefbb800000000000000cbbdbaccf7ffffffffffffff6813069da <|
  consChunk 288 0x7ffffffffffffffbce33ac7c7fffffffffffffffb428ec237ffffffffffffff5b7d0fa15 <|
  consChunk 288 0x800000048dc32584eef5817e8000000476ee9c68176fb6fb80000000000000006c0f1658 <|
  consChunk 288 0x800000017dc8548ab742df808000000253331dc1278cc01f80000003b5cbe4f159a611db <|
  consChunk 288 0x800000000e254c029a87d38c8000000082f877ff3236da4780000000f359610c39e31357 <|
  consChunk 288 0x80000000174c3b950beed268800000002bfa7fd55f8f7a55800000004e96e4d1a5e7be61 <|
  consChunk 288 0x80000000059cbf59d8bb8ed1800000000e209a27111012e580000000078358f045f03694 <|
  consChunk 288 0x800000000c12721ff680351b800000000071e9ec04689b64800000000cc560e684cf62fb <|
  consChunk 288 0x8000000004eac5b3912388dd80000000066eb7e6af91671c800000000197a34bccbea520 <|
  consChunk 288 0x80000000002a9e65008bdda2800000000545d228fb0c2f5c80000000007da366a8cb26a2 <|
  consChunk 288 0x800000000000000022407b44800000000010b99dfaa3080780000000025d6b5b423ebf93 <|
  0x8000000000084c2e6bd764208000000000084ba1cb1cc5a28000000000000000029564d5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7747` pass. -/
theorem node7747_first : firstCheck 7747 node7747 = true := by
  cega

/-- The fields `13` to `24` of the node `7747` pass. -/
theorem node7747_second : fieldsCheck 13 12 7747 node7747 = true := by
  cega

/-- The stored value of the node `7748`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7748 : ℕ :=
  consChunk 288 0x80000000000000523922f674800000000000004f63f5c4177fffffffffffffbc8381db7f <|
  consChunk 288 0x800000000000004cad3374e27fffffffffffffabdbb6ff217fffffffffffffab56e0362e <|
  consChunk 288 0x7fffffffffffffd812fdc2718000000000000013d5aa6ddb7fffffffffffffc670ca7310 <|
  consChunk 288 0x8000000000000007603267c27ffffffffffffff03da2018c800000000000001889352d2c <|
  consChunk 288 0x7ffffffffffffff14dd32b0d7ffffffffffffff114975203800000000000000d9c7b4ec4 <|
  consChunk 288 0x7ffffffffffffff880daa1cd80000000000000100b0e18c1800000000000000192bdb583 <|
  consChunk 288 0x7ffffffffffffffebc1f0bde800000000000000c96eee7147ffffffffffffff6aec4dfe8 <|
  consChunk 288 0x7ffffffffffffffbda3d4a067fffffffffffffffc60ab94f7ffffffffffffff5cac5b238 <|
  consChunk 288 0x8000000487558cc4e7d7d84a8000000470065a901425009a8000000000000000619fc5ae <|
  consChunk 288 0x800000017cfa8494406ca6728000000251269339b4f36f3180000003b164f50eea630ddf <|
  consChunk 288 0x800000000e2624419a6913598000000082f90854f20fe59d80000000f32611d334977431 <|
  consChunk 288 0x800000001737fff9a09efdb2800000002be887cf88ea1ed2800000004e90a3895911a281 <|
  consChunk 288 0x800000000591fb531d6653a0800000000e0e1931392c91aa80000000077b911cfd76df58 <|
  consChunk 288 0x800000000c055f527169cc12800000000070836a88d896ec800000000cb3d163c358c32b <|
  consChunk 288 0x8000000004ed105dd526477b80000000066ca077287368f48000000001977a4116b3f32a <|
  consChunk 288 0x80000000002b5f24a984827380000000054ce0c4e2f5758080000000007ea124a579599a <|
  consChunk 288 0x80000000000000002230235e800000000010fa28727c1f1c80000000026128653ada9b98 <|
  0x80000000000844d47fb58a55800000000008444785e8eb3780000000000000000294b764

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7748` pass. -/
theorem node7748_first : firstCheck 7748 node7748 = true := by
  cega

/-- The fields `13` to `24` of the node `7748` pass. -/
theorem node7748_second : fieldsCheck 13 12 7748 node7748 = true := by
  cega

/-- The stored value of the node `7749`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7749 : ℕ :=
  consChunk 288 0x800000000000004ebaee82fa800000000000004b9e4e79de7fffffffffffffc035853a04 <|
  consChunk 288 0x800000000000004b2be185b07fffffffffffffadf5f2cb4c7fffffffffffffae18bfa71a <|
  consChunk 288 0x7fffffffffffffd8be4ef27d8000000000000013871642f77fffffffffffffc7629d693a <|
  consChunk 288 0x8000000000000007117ea4347ffffffffffffff0c07a31e68000000000000017fc599b75 <|
  consChunk 288 0x7ffffffffffffff1c3884efc7ffffffffffffff15a919f2a800000000000000d1a9fff0d <|
  consChunk 288 0x7ffffffffffffff8a742e493800000000000000fad214f1a800000000000000195e5cfad <|
  consChunk 288 0x7ffffffffffffffed044bc60800000000000000c7062c27a7ffffffffffffff6dcff1bc3 <|
  consChunk 288 0x7ffffffffffffffbe59199f37fffffffffffffffd844ea097ffffffffffffff5de620489 <|
  consChunk 288 0x8000000480dd11c3e7d1f6a1800000046915edce09d07de4800000000000000056957a97 <|
  consChunk 288 0x800000017c25eb830265f964800000024f10c76343d574f980000003acf252b7447d2d5d <|
  consChunk 288 0x800000000e26d71d4a5fa7328000000082f7eae7d75c171080000000f2ee8bf4ae6078e3 <|
  consChunk 288 0x800000001723d7b6bedf426d800000002bd69ba6584bb769800000004e89fdd11398bda1 <|
  consChunk 288 0x800000000587308df6e88fc1800000000dfb8851bcbc750a800000000773cea7aa3bc8e3 <|
  consChunk 288 0x800000000bf7ddd65fa50d2c80000000006f1d8ce04f83d5800000000ca1f8a17b46acc6 <|
  consChunk 288 0x8000000004ef201c3d15763280000000066a4551b9a5089c800000000197321e7983840e <|
  consChunk 288 0x80000000002c2382b01cf48c800000000553de974ace93a980000000007f9a4854e3ec52 <|
  consChunk 288 0x8000000000000000221fefd68000000000113de649f7f758800000000264f6a4e9bb114e <|
  0x8000000000083d6b057e28148000000000083cddb25c08678000000000000000029401d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7749` pass. -/
theorem node7749_first : firstCheck 7749 node7749 = true := by
  cega

/-- The fields `13` to `24` of the node `7749` pass. -/
theorem node7749_second : fieldsCheck 13 12 7749 node7749 = true := by
  cega

/-- The stored value of the node `7750`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7750 : ℕ :=
  consChunk 288 0x800000000000004b3b01bd4c8000000000000047d8b4f3c77fffffffffffffc3e613a4ce <|
  consChunk 288 0x8000000000000049a5f0f4477fffffffffffffb014e0e22a7fffffffffffffb0de3f9d65 <|
  consChunk 288 0x7fffffffffffffd96aef3e7a80000000000000133785097b7fffffffffffffc8579e1d99 <|
  consChunk 288 0x8000000000000006c2fbed727ffffffffffffff142f2c05d80000000000000176f93a540 <|
  consChunk 288 0x7ffffffffffffff23a5bbd5c7ffffffffffffff1a0f7aada800000000000000c986f0994 <|
  consChunk 288 0x7ffffffffffffff8cf0d75f4800000000000000f4dce64d58000000000000001997ec416 <|
  consChunk 288 0x7ffffffffffffffee462a175800000000000000c482c8c317ffffffffffffff70bdbc905 <|
  consChunk 288 0x7ffffffffffffffbf03c8e027fffffffffffffffeacd4dbb7ffffffffffffff5f2b6173b <|
  consChunk 288 0x800000047a59db259001034980000004621d7bfc8c09f09880000000000000004af3cf30 <|
  consChunk 288 0x800000017b4a8a0957dc571d800000024cf1c55feb01332e80000003a8741928f5fab1cc <|
  consChunk 288 0x800000000e27641c19b3c0b78000000082f51b72159ef6c980000000f2b2ca7a503a52ab <|
  consChunk 288 0x80000000170fc4b3b6cb7fb9800000002bc4bcf1d61c004a800000004e82f2fbb6cc8677 <|
  consChunk 288 0x80000000057c5f45ccece28c800000000de8ea91d04af8cc80000000076c12a35ba78d6c <|
  consChunk 288 0x800000000be9ef193af3a5f780000000006db85c64f8ee66800000000c8fd9fde43d3bb7 <|
  consChunk 288 0x8000000004f0f2770e189adc800000000667a64d09887a6a800000000196cab2b3b89c06 <|
  consChunk 288 0x80000000002ceb5a1d54196280000000055ac94047ad9ad88000000000808e765f1867cb <|
  consChunk 288 0x8000000000000000220fdd0e8000000000118506350bc81e800000000268d61706bda2b1 <|
  0x80000000000835f217e902d580000000000835646b37cdab80000000000000000293443d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7750` pass. -/
theorem node7750_first : firstCheck 7750 node7750 = true := by
  cega

/-- The fields `13` to `24` of the node `7750` pass. -/
theorem node7750_second : fieldsCheck 13 12 7750 node7750 = true := by
  cega

/-- The stored value of the node `7751`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7751 : ℕ :=
  consChunk 288 0x8000000000000047b9cd8a098000000000000044139b5f0a7fffffffffffffc794c4edae <|
  consChunk 288 0x80000000000000481b9886047fffffffffffffb23834d2db7fffffffffffffb3a7001e10 <|
  consChunk 288 0x7fffffffffffffda18c6ed9c8000000000000012e7014d1f7fffffffffffffc94fab6298 <|
  consChunk 288 0x800000000000000674be97ac7ffffffffffffff1c4ef89328000000000000016e2fbb918 <|
  consChunk 288 0x7ffffffffffffff2b22fbc657ffffffffffffff1e7c3098f800000000000000c16094ae6 <|
  consChunk 288 0x7ffffffffffffff8f830aa2b800000000000000eed27afc280000000000000019d82c5b2 <|
  consChunk 288 0x7ffffffffffffffef87265f7800000000000000c1e4d9f377ffffffffffffff73b53b37e <|
  consChunk 288 0x7ffffffffffffffbfa444dfc7ffffffffffffffffd9cedd07ffffffffffffff607c90015 <|
  consChunk 288 0x8000000473cc3c119fc8bc12800000045b1d539fd402aa1780000000000000003ebc0b8f <|
  consChunk 288 0x800000017a6875af2fb6271e800000024ac9b5265d2349d880000003a3ea8be89f5ec498 <|
  consChunk 288 0x800000000e27cba8cb6ea8958000000082f09db45d8d037980000000f272d6e864c51e6e <|
  consChunk 288 0x8000000016fbca78100a5167800000002bb2eff13657b55a800000004e7b870bf7768dea <|
  consChunk 288 0x80000000057187e7ebda4a25800000000dd6446039e29cbd8000000007645eb073b776ff <|
  consChunk 288 0x800000000bdb958cd0aa375a80000000006c53ebc669d2b1800000000c7d7a3df3a0caa9 <|
  consChunk 288 0x8000000004f285a9ed179a5d800000000664c37bdeec0f50800000000196445321c87a9c <|
  consChunk 288 0x80000000002db688864a357a8000000005619e9f34c569598000000000817d5d43ef834a <|
  consChunk 288 0x800000000000000021ffe786800000000011cfb5c83afd1880000000026cc6d6f6df4afc <|
  0x8000000000082e69d72925a18000000000082ddbd0b916d7800000000000000002927eb8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7751` pass. -/
theorem node7751_first : firstCheck 7751 node7751 = true := by
  cega

/-- The fields `13` to `24` of the node `7751` pass. -/
theorem node7751_second : fieldsCheck 13 12 7751 node7751 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
