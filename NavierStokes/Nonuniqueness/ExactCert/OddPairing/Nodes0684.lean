/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0672
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5472` to `5479` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5472` to `5479`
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

* `node5472` to `node5479`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5472_first`, `_second` to `node5479_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5472`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5472 : ℕ :=
  consChunk 288 0x8000000000000000a2d2430880000000000000023fb7ed017ffffffffffffff99e8bd316 <|
  consChunk 288 0x8000000000000000621b09a77fffffffffffffff635d14047fffffffffffffff4cad64af <|
  consChunk 288 0x7fffffffffffffffc931172f80000000000000004bb29c157fffffffffffffffae5392a0 <|
  consChunk 288 0x80000000000000001dd3fa5c7fffffffffffffffe41605e980000000000000003d3edec2 <|
  consChunk 288 0x7fffffffffffffffe94e8c2a7fffffffffffffffe95f829b80000000000000001d59f8ec <|
  consChunk 288 0x7ffffffffffffffff910ccf480000000000000001b05907f80000000000000000094ffa8 <|
  consChunk 288 0x7ffffffffffffffffb6cf5f580000000000000000fccef397ffffffffffffffff3122a7f <|
  consChunk 288 0x7ffffffffffffffff4b7cecb7ffffffffffffffffcb10c7f7fffffffffffffffeede2c05 <|
  consChunk 288 0x80000000000290daeb22476a8000000000712ce4743ee07e7fffffffffffffffff4b12b7 <|
  consChunk 288 0x800000000000038910e4b20b8000000000000e869cd235278000000000001e11348bf68c <|
  consChunk 288 0x80000000000009896361608780000000000000214ef371508000000000000236606d3adc <|
  consChunk 288 0x800000000000004a7e4739878000000000000032b0398d5d800000000000014c392d9779 <|
  consChunk 288 0x80000000000000019d3856eb8000000000000002e3f91bbc8000000000000002fb504ffd <|
  consChunk 288 0x8000000000000000af6e77d7800000000000000185aee48980000000000000097f013a63 <|
  consChunk 288 0x80000000000000007cba6bdf8000000000000009b014e788800000000000000024a187ff <|
  consChunk 288 0x8000000000000001ebe6a878800000000000000054a93f2a8000000000000006f87f18a3 <|
  consChunk 288 0x80000000000000004af5d8e080000000000000012d03a3a38000000000000003cd305fc7 <|
  0x800000000000866aeda4b9eb80000000000025967a9898cd80000000000000001d6cddd4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5472` pass. -/
theorem node5472_first : firstCheck 5472 node5472 = true := by
  cega

/-- The fields `13` to `24` of the node `5472` pass. -/
theorem node5472_second : fieldsCheck 13 12 5472 node5472 = true := by
  cega

/-- The stored value of the node `5473`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5473 : ℕ :=
  consChunk 288 0x8000000000000000a0d09320800000000000000237509a637ffffffffffffff9b4e306c7 <|
  consChunk 288 0x800000000000000060ea17487fffffffffffffff656081817fffffffffffffff4f0ddde0 <|
  consChunk 288 0x7fffffffffffffffc9c91e0480000000000000004ab06b1a7fffffffffffffffaf4c2842 <|
  consChunk 288 0x80000000000000001d7cde427fffffffffffffffe45768af80000000000000003c8a73bb <|
  consChunk 288 0x7fffffffffffffffe986c2e87fffffffffffffffe9b696d980000000000000001d0df5c3 <|
  consChunk 288 0x7ffffffffffffffff914714c80000000000000001aafb3e380000000000000000085422a <|
  consChunk 288 0x7ffffffffffffffffb8a0d3880000000000000000fa57dfc7ffffffffffffffff344a043 <|
  consChunk 288 0x7ffffffffffffffff4dda13e7ffffffffffffffffcc9f9b17fffffffffffffffef13eba0 <|
  consChunk 288 0x8000000000028c662b21a8118000000000707b2c921bb8b67fffffffffffffffff439edf <|
  consChunk 288 0x8000000000000385bfa079e18000000000000e679a2973788000000000001dee5a7e8e0b <|
  consChunk 288 0x800000000000097b84c46bb08000000000000020af77a1488000000000000230b1175759 <|
  consChunk 288 0x8000000000000049b7aded9c800000000000003288322a6180000000000001492576a0a2 <|
  consChunk 288 0x80000000000000019503e0ae8000000000000002ded076d38000000000000002f7df6728 <|
  consChunk 288 0x8000000000000000ad2762dc80000000000000018306f10d800000000000000959f17527 <|
  consChunk 288 0x800000000000000078039934800000000000000997aeb3128000000000000000225e2a86 <|
  consChunk 288 0x8000000000000001e7ca6eff8000000000000000536a51468000000000000006ee4258b8 <|
  consChunk 288 0x800000000000000049d9206780000000000000012ac7ad4d8000000000000003c240b365 <|
  0x800000000000862de13493ca800000000000257206ee0c8180000000000000001d50df19

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5473` pass. -/
theorem node5473_first : firstCheck 5473 node5473 = true := by
  cega

/-- The fields `13` to `24` of the node `5473` pass. -/
theorem node5473_second : fieldsCheck 13 12 5473 node5473 = true := by
  cega

/-- The stored value of the node `5474`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5474 : ℕ :=
  consChunk 288 0x80000000000000009f0d28f080000000000000022f427e437ffffffffffffff9caba2573 <|
  consChunk 288 0x80000000000000005fe954107fffffffffffffff672e5b6a7fffffffffffffff51336f92 <|
  consChunk 288 0x7fffffffffffffffca3a9020800000000000000049bf9b357fffffffffffffffb01a519e <|
  consChunk 288 0x80000000000000001d3721737fffffffffffffffe47de65980000000000000003bf8c588 <|
  consChunk 288 0x7fffffffffffffffe9ab3b127fffffffffffffffea0d443680000000000000001cd941b8 <|
  consChunk 288 0x7ffffffffffffffff909c31b80000000000000001a6576c28000000000000000006d29dc <|
  consChunk 288 0x7ffffffffffffffffbae505d80000000000000000f8b983a7ffffffffffffffff377125a <|
  consChunk 288 0x7ffffffffffffffff4ff8f607ffffffffffffffffcea33787fffffffffffffffef41daf0 <|
  consChunk 288 0x80000000000287f30514430680000000006fcabb57ce668f7fffffffffffffffff35f5ec <|
  consChunk 288 0x8000000000000382d2614cf68000000000000e47fa4b1aab8000000000001dccec8a9118 <|
  consChunk 288 0x800000000000096de962ea768000000000000020038a6d0f800000000000022ac1c9c875 <|
  consChunk 288 0x8000000000000048e198e5a6800000000000003270f2c81f8000000000000145e6e69fdf <|
  consChunk 288 0x80000000000000018d41939a8000000000000002dc3c84ee8000000000000002f6b1fe4c <|
  consChunk 288 0x8000000000000000ab8031eb80000000000000017fcf4e53800000000000000930f400af <|
  consChunk 288 0x8000000000000000730eda068000000000000009800568258000000000000000207ce9fa <|
  consChunk 288 0x8000000000000001e49a32998000000000000000529f15b08000000000000006e2bfe488 <|
  consChunk 288 0x800000000000000048c091a88000000000000001292032408000000000000003b7466962 <|
  0x80000000000085f0e72e618d800000000000254db301f7a480000000000000001d34fc1b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5474` pass. -/
theorem node5474_first : firstCheck 5474 node5474 = true := by
  cega

/-- The fields `13` to `24` of the node `5474` pass. -/
theorem node5474_second : fieldsCheck 13 12 5474 node5474 = true := by
  cega

/-- The stored value of the node `5475`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5475 : ℕ :=
  consChunk 288 0x80000000000000009d67e35b8000000000000002276c7f767ffffffffffffff9e030a3cf <|
  consChunk 288 0x80000000000000005eff4a167fffffffffffffff68e18f8b7fffffffffffffff533b1335 <|
  consChunk 288 0x7fffffffffffffffca9aabe1800000000000000048d82dc37fffffffffffffffb0d4a73d <|
  consChunk 288 0x80000000000000001cf949887fffffffffffffffe498a73380000000000000003b771fe5 <|
  consChunk 288 0x7fffffffffffffffe9c700c87fffffffffffffffea63064e80000000000000001caef20a <|
  consChunk 288 0x7ffffffffffffffff8f919ff80000000000000001a20cb4e80000000000000000051cbb9 <|
  consChunk 288 0x7ffffffffffffffffbd5420780000000000000000f77b3337ffffffffffffffff3a90e52 <|
  consChunk 288 0x7ffffffffffffffff51f80597ffffffffffffffffd0d38c07fffffffffffffffef6c10f2 <|
  consChunk 288 0x8000000000028383d007037380000000006f1b8293400c2d7fffffffffffffffff25ccb9 <|
  consChunk 288 0x8000000000000380324f1bf18000000000000e2811a2f1098000000000001dac8367984c <|
  consChunk 288 0x800000000000096084a4527b800000000000001f580a142e8000000000000224b4ba7057 <|
  consChunk 288 0x800000000000004805ceaec180000000000000326bd5079b800000000000014294ef4d60 <|
  consChunk 288 0x800000000000000185d8b2e88000000000000002debf72f28000000000000002f8e33c13 <|
  consChunk 288 0x8000000000000000aacf287c80000000000000017cd492b9800000000000000907af3e4c <|
  consChunk 288 0x80000000000000006f07c8e8800000000000000968faded58000000000000000206b4884 <|
  consChunk 288 0x8000000000000001e29d3ec080000000000000005250f5dd8000000000000006d6d917f5 <|
  consChunk 288 0x800000000000000047ac1c998000000000000001283995658000000000000003ac48a3e0 <|
  0x80000000000085b3eca0b296800000000000252974804fa580000000000000001d193c94

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5475` pass. -/
theorem node5475_first : firstCheck 5475 node5475 = true := by
  cega

/-- The fields `13` to `24` of the node `5475` pass. -/
theorem node5475_second : fieldsCheck 13 12 5475 node5475 = true := by
  cega

/-- The stored value of the node `5476`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5476 : ℕ :=
  consChunk 288 0x80000000000000009bbc5ba880000000000000021fa90bad7ffffffffffffff9f56a0d55 <|
  consChunk 288 0x80000000000000005e0f208b7fffffffffffffff6a98a03d7fffffffffffffff5545a9dd <|
  consChunk 288 0x7fffffffffffffffcb0179ef800000000000000047f10fbe7fffffffffffffffb194c367 <|
  consChunk 288 0x80000000000000001cb8a2e57fffffffffffffffe4b8d0e580000000000000003af050bc <|
  consChunk 288 0x7fffffffffffffffe9e694f67fffffffffffffffeab749bd80000000000000001c806324 <|
  consChunk 288 0x7ffffffffffffffff8ebe58a800000000000000019dad65580000000000000000038e079 <|
  consChunk 288 0x7ffffffffffffffffbf9d3fb80000000000000000f61429e7ffffffffffffffff3da15bc <|
  consChunk 288 0x7ffffffffffffffff53fa0797ffffffffffffffffd2df3ef7fffffffffffffffef9730aa <|
  consChunk 288 0x8000000000027f1baa0d769780000000006e6d6c135affb37fffffffffffffffff175310 <|
  consChunk 288 0x800000000000037da7bc2fbe8000000000000e083ecb577a8000000000001d8c6bec180c <|
  consChunk 288 0x800000000000095340fd2b16800000000000001eaf381216800000000000021ea71b0b58 <|
  consChunk 288 0x80000000000000472b21a94180000000000000326f48c666800000000000013f433dea79 <|
  consChunk 288 0x80000000000000017e9c22c28000000000000002e486211a8000000000000002fd17b1c4 <|
  consChunk 288 0x8000000000000000aa6067ca80000000000000017a699a038000000000000008df843bf5 <|
  consChunk 288 0x80000000000000006bc7e9e78000000000000009525124b0800000000000000021f169b6 <|
  consChunk 288 0x8000000000000001e18738f1800000000000000051ff5c148000000000000006cb32863b <|
  consChunk 288 0x8000000000000000469bb177800000000000000127df09508000000000000003a12c84ee <|
  0x8000000000008576e7bd33a280000000000025054626420680000000000000001cfda454

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5476` pass. -/
theorem node5476_first : firstCheck 5476 node5476 = true := by
  cega

/-- The fields `13` to `24` of the node `5476` pass. -/
theorem node5476_second : fieldsCheck 13 12 5476 node5476 = true := by
  cega

/-- The stored value of the node `5477`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5477 : ℕ :=
  consChunk 288 0x800000000000000099e9cd78800000000000000217d62b0b7ffffffffffffffa0a867ca3 <|
  consChunk 288 0x80000000000000005cfee0527fffffffffffffff6c6f055b7fffffffffffffff5770da52 <|
  consChunk 288 0x7fffffffffffffffcb8493508000000000000000470210ef7fffffffffffffffb271b1a6 <|
  consChunk 288 0x80000000000000001c6b941f7fffffffffffffffe4edcb6480000000000000003a5143cb <|
  consChunk 288 0x7fffffffffffffffea1534f97fffffffffffffffeb098d3280000000000000001c4067ed <|
  consChunk 288 0x7ffffffffffffffff8ea9f578000000000000000198d6c85800000000000000000278598 <|
  consChunk 288 0x7ffffffffffffffffc17812380000000000000000f4094be7ffffffffffffffff409ba42 <|
  consChunk 288 0x7ffffffffffffffff561e86c7ffffffffffffffffd47d6907fffffffffffffffefc76739 <|
  consChunk 288 0x8000000000027abdd91b535080000000006dc05e2ddb69ac7fffffffffffffffff0e4a33 <|
  consChunk 288 0x800000000000037aef82ab3a8000000000000de8e1d88c708000000000001d6bdfdc8b39 <|
  consChunk 288 0x8000000000000946053391dd800000000000001e04e2b6ba8000000000000218b19ee597 <|
  consChunk 288 0x8000000000000046553dcada80000000000000326b397eca800000000000013c00d8cbb0 <|
  consChunk 288 0x8000000000000001776834458000000000000002e8a78b1c80000000000000030040d9ba <|
  consChunk 288 0x8000000000000000a91483778000000000000001784ecda38000000000000008b7eff136 <|
  consChunk 288 0x8000000000000000683531e980000000000000093bd3f2e780000000000000002366d5c2 <|
  consChunk 288 0x8000000000000001e082422480000000000000005110a06b8000000000000006c0071dff <|
  consChunk 288 0x8000000000000000458f40c880000000000000012781b0a0800000000000000395f09877 <|
  0x8000000000008539dfb0539380000000000024e12bc9eb7380000000000000001ce2300f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5477` pass. -/
theorem node5477_first : firstCheck 5477 node5477 = true := by
  cega

/-- The fields `13` to `24` of the node `5477` pass. -/
theorem node5477_second : fieldsCheck 13 12 5477 node5477 = true := by
  cega

/-- The stored value of the node `5478`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5478 : ℕ :=
  consChunk 288 0x800000000000000097da19b680000000000000020fdcb0187ffffffffffffffa1f9bec2f <|
  consChunk 288 0x80000000000000005bbd02ff7fffffffffffffff6e774cdb7fffffffffffffff59d0baf3 <|
  consChunk 288 0x7fffffffffffffffcc3280da80000000000000004605a3307fffffffffffffffb37aff86 <|
  consChunk 288 0x80000000000000001c0bac407fffffffffffffffe541f37a8000000000000000398d18db <|
  consChunk 288 0x7fffffffffffffffea5a71d67fffffffffffffffeb597e1880000000000000001be61cd7 <|
  consChunk 288 0x7ffffffffffffffff8faf98280000000000000001934645380000000000000000021244f <|
  consChunk 288 0x7ffffffffffffffffc2b460980000000000000000f1078b37ffffffffffffffff437b5d1 <|
  consChunk 288 0x7ffffffffffffffff587b1437ffffffffffffffffd57d3d87fffffffffffffffefff870b <|
  consChunk 288 0x800000000002766d2cf1b16980000000006d1440f722b0bf7fffffffffffffffff0d3692 <|
  consChunk 288 0x8000000000000377d8b3daea8000000000000dca5a1129a68000000000001d4a48d9ea24 <|
  consChunk 288 0x8000000000000938bafd8502800000000000001d5907f5ca8000000000000212f015b5a1 <|
  consChunk 288 0x800000000000004587ca82dd800000000000003252b2b7278000000000000138dd17ebf2 <|
  consChunk 288 0x800000000000000170361da58000000000000002e702c25a8000000000000002ffc8b303 <|
  consChunk 288 0x8000000000000000a663bdc9800000000000000176177bc2800000000000000890bc8e88 <|
  consChunk 288 0x8000000000000000637acc2e80000000000000092573dbf08000000000000000231d2103 <|
  consChunk 288 0x8000000000000001dea156cb80000000000000004f5e1da88000000000000006b55daa12 <|
  consChunk 288 0x80000000000000004486bb5780000000000000012685b7f180000000000000038ad87a91 <|
  0x80000000000084fce78c090e80000000000024bd2fbbe08080000000000000001cc6d752

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5478` pass. -/
theorem node5478_first : firstCheck 5478 node5478 = true := by
  cega

/-- The fields `13` to `24` of the node `5478` pass. -/
theorem node5478_second : fieldsCheck 13 12 5478 node5478 = true := by
  cega

/-- The stored value of the node `5479`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5479 : ℕ :=
  consChunk 288 0x800000000000000095866351800000000000000207b4f92b7ffffffffffffffa34b1cea1 <|
  consChunk 288 0x80000000000000005a441add7fffffffffffffff70b73db27fffffffffffffff5c6ba37f <|
  consChunk 288 0x7fffffffffffffffcd0fb206800000000000000044fa01c17fffffffffffffffb4b57d9a <|
  consChunk 288 0x80000000000000001b96fae27fffffffffffffffe5b870468000000000000000389fd415 <|
  consChunk 288 0x7fffffffffffffffeab89b5d7fffffffffffffffeba70ac280000000000000001b6ec396 <|
  consChunk 288 0x7ffffffffffffffff91ead7e800000000000000018ce742d80000000000000000026bacd <|
  consChunk 288 0x7ffffffffffffffffc34427f80000000000000000ecf54527ffffffffffffffff463f9bb <|
  consChunk 288 0x7ffffffffffffffff5b16c747ffffffffffffffffd5d044f7ffffffffffffffff0407129 <|
  consChunk 288 0x800000000002722b6e7862d880000000006c6902f924c3aa7fffffffffffffffff14d8e0 <|
  consChunk 288 0x800000000000037457b0182b8000000000000dacfb414ab48000000000001d276b191a86 <|
  consChunk 288 0x800000000000092b548f7f97800000000000001cb6a277fb800000000000020d83c9d0e0 <|
  consChunk 288 0x8000000000000044c8f7785d8000000000000032239a25898000000000000135ea9f8797 <|
  consChunk 288 0x8000000000000001691736188000000000000002df961a9c8000000000000002fb6f396f <|
  consChunk 288 0x8000000000000000a2ebbf62800000000000000173af36da80000000000000086bd2a030 <|
  consChunk 288 0x80000000000000005e09366780000000000000090f4043b7800000000000000020d3029a <|
  consChunk 288 0x8000000000000001db6a108680000000000000004d6558c28000000000000006ab5e94a9 <|
  consChunk 288 0x80000000000000004382122f8000000000000001249ea61a8000000000000003805bba02 <|
  0x80000000000084c03d857168800000000000249972b1dc1c80000000000000001cab8033

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5479` pass. -/
theorem node5479_first : firstCheck 5479 node5479 = true := by
  cega

/-- The fields `13` to `24` of the node `5479` pass. -/
theorem node5479_second : fieldsCheck 13 12 5479 node5479 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
