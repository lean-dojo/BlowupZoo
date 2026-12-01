/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0434
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3568` to `3575` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3568` to `3575`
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

* `node3568` to `node3575`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3568_first`, `_second` to `node3575_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3568`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3568 : ℕ :=
  consChunk 288 0x8000000000000659bece04ed80000000000007ac0c9c918c7ffffffffffff82e8a3b1008 <|
  consChunk 288 0x800000000000028034c1ab607ffffffffffffccd0fc5aac47ffffffffffffb8a730becdb <|
  consChunk 288 0x7ffffffffffffe3e76dd2a6780000000000000b20ac41b1a7ffffffffffffe0181b78d08 <|
  consChunk 288 0x800000000000007335e6dfda7fffffffffffff157e8cae5280000000000001589be9be64 <|
  consChunk 288 0x7fffffffffffff6876f648487fffffffffffff72ea9c474580000000000000a14e087259 <|
  consChunk 288 0x7fffffffffffffb908f832ae800000000000008deb69cc00800000000000001481280aaf <|
  consChunk 288 0x7fffffffffffffef9f5e8ae1800000000000006ba8b1770d7fffffffffffffab8d3b2907 <|
  consChunk 288 0x7fffffffffffffb9fe1e52f37fffffffffffffebd48379207fffffffffffff984309c24a <|
  consChunk 288 0x8000000635f5cf7f34674e36800000067b4d7dd682509a2b8000000000000013cb7cf068 <|
  consChunk 288 0x800000011420bc568ee7713f8000000215df762031958361800000043dd4870dea84fbcd <|
  consChunk 288 0x800000000c1c2b8644e68dc88000000069da47da1f5d943380000000a7b1524d0ea1e485 <|
  consChunk 288 0x80000000164c8e55a155a7ee800000002fa116b831ddf865800000005093078f4454c810 <|
  consChunk 288 0x8000000008b02b8e800b8f8f800000000ad7bbbb53c5d1368000000005fc4393d9e9e0bf <|
  consChunk 288 0x800000000811bb5284527f78800000000077ffbb542c1b608000000009dd33399f80ada6 <|
  consChunk 288 0x8000000004632a1c8ff007ad8000000002a2351d0b15c7df80000000021231792d4356cc <|
  consChunk 288 0x800000000033343dcd5bb80780000000044b89a26b3221768000000000388bc5eea2b96d <|
  consChunk 288 0x80000000000000009c1c18b1800000000044e016e0ebc3fd800000000262ed62d7d146ba <|
  0x80000000000cb5703627f98480000000000cb7cf1636de678000000000000000050377fd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3568` pass. -/
theorem node3568_first : firstCheck 3568 node3568 = true := by
  cega

/-- The fields `13` to `24` of the node `3568` pass. -/
theorem node3568_second : fieldsCheck 13 12 3568 node3568 = true := by
  cega

/-- The stored value of the node `3569`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3569 : ℕ :=
  consChunk 288 0x80000000000006501caa03a8800000000000079e18eb177f7ffffffffffff83d9f47019f <|
  consChunk 288 0x800000000000027d26e267ce7ffffffffffffcd015aad8d67ffffffffffffb8f85198597 <|
  consChunk 288 0x7ffffffffffffe4163fa084f80000000000000b0c785c6867ffffffffffffe04cc225373 <|
  consChunk 288 0x80000000000000731dce1d1a7fffffffffffff16161acf6980000000000001571e52c63b <|
  consChunk 288 0x7fffffffffffff698235fc607fffffffffffff739c5cb7f380000000000000a0a234538b <|
  consChunk 288 0x7fffffffffffffb9deb00a75800000000000008cfab7c1658000000000000014f256fc60 <|
  consChunk 288 0x7ffffffffffffff026a01dd5800000000000006b0e7804577fffffffffffffac19023717 <|
  consChunk 288 0x7fffffffffffffba0a4873b37fffffffffffffec6aed2fd27fffffffffffff9883c5cb6e <|
  consChunk 288 0x80000006374fdf6a11916bb4800000067bbd18c2704975b98000000000000013a537adaa <|
  consChunk 288 0x80000001155ddf3451ecdaf28000000217f69aedd02a2537800000044047324d502a5fa8 <|
  consChunk 288 0x800000000c1d277e3ca320bc8000000069e79a22f48ce85380000000a82974caa732005a <|
  consChunk 288 0x8000000016737349954529a9800000002fd7fffbf3802cbd8000000050a8cbd45a89cffc <|
  consChunk 288 0x8000000008b6830f56d498af800000000ae133f9e7699ad9800000000607393db73b876a <|
  consChunk 288 0x8000000008142d67c911944080000000007a149a590af0178000000009dac08ea7856998 <|
  consChunk 288 0x800000000467e386939698448000000002a3ce4fb13ea6f380000000020e176051e3fc08 <|
  consChunk 288 0x8000000000314368df090aec800000000453325dc5c0eed6800000000037e4052bf32ef9 <|
  consChunk 288 0x800000000000000099687cdc8000000000448050d2101bb68000000002658318fa01d52e <|
  0x80000000000cb3cbebd4454a80000000000cb6227db99466800000000000000004f57a4c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3569` pass. -/
theorem node3569_first : firstCheck 3569 node3569 = true := by
  cega

/-- The fields `13` to `24` of the node `3569` pass. -/
theorem node3569_second : fieldsCheck 13 12 3569 node3569 = true := by
  cega

/-- The stored value of the node `3570`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3570 : ℕ :=
  consChunk 288 0x80000000000006466d761dae80000000000007901eae47527ffffffffffff84cb9008f43 <|
  consChunk 288 0x800000000000027a16d4a42c7ffffffffffffcd326103cdc7ffffffffffffb94a66f6eaf <|
  consChunk 288 0x7ffffffffffffe445581bc9580000000000000af8493700c7ffffffffffffe0815c4e23b <|
  consChunk 288 0x8000000000000073042aa9a27fffffffffffff16b31aa13b800000000000015597b77010 <|
  consChunk 288 0x7fffffffffffff6a895a91d47fffffffffffff7450805b60800000000000009ff91b2628 <|
  consChunk 288 0x7fffffffffffffbab5f0d934800000000000008c0abb23b1800000000000001560a134f3 <|
  consChunk 288 0x7ffffffffffffff0a9f4130b800000000000006a6da1f79f7fffffffffffffaca3c411c7 <|
  consChunk 288 0x7fffffffffffffba158406567fffffffffffffed0158923e7fffffffffffff98c9beb5ed <|
  consChunk 288 0x8000000638a065b2d24b2dda800000067c23c87fb4d51ed880000000000000137a03c0b4 <|
  consChunk 288 0x80000001169b4d9a4d518206800000021a0b837e88c4681c8000000442b2af04aac648ca <|
  consChunk 288 0x800000000c1e0b67608d90338000000069f4a895131d4f6f80000000a8a23ddbe87877dd <|
  consChunk 288 0x80000000169a75eec02391c280000000300dfc5fbc5b182c8000000050bd157acdce19c6 <|
  consChunk 288 0x8000000008bcc0be5560ae35800000000aeb18a88613784d8000000006125756a0d97a47 <|
  consChunk 288 0x8000000008168995b61fc66580000000007c32d42648d1e18000000009d889a6f7f16cc9 <|
  consChunk 288 0x80000000046c3716ea23cd648000000002a57415731e1c1a800000000209cf76dd584c7c <|
  consChunk 288 0x80000000002f5803d9c3604b80000000045ad5c4b360d39e80000000003748775972b75e <|
  consChunk 288 0x800000000000000096c2720280000000004407b5901a1bcf8000000002683f33f7a9c739 <|
  0x80000000000cb21e444e7f1b80000000000cb46c99e71dbb800000000000000004e79515

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3570` pass. -/
theorem node3570_first : firstCheck 3570 node3570 = true := by
  cega

/-- The fields `13` to `24` of the node `3570` pass. -/
theorem node3570_second : fieldsCheck 13 12 3570 node3570 = true := by
  cega

/-- The stored value of the node `3571`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3571 : ℕ :=
  consChunk 288 0x800000000000063cb0b1f37680000000000007821d5281bc7ffffffffffff85bd7ed42de <|
  consChunk 288 0x80000000000002770412c5bd7ffffffffffffcd64173f60f7ffffffffffffb99d77e83cd <|
  consChunk 288 0x7ffffffffffffe474b9d323480000000000000ae41d14e5b7ffffffffffffe0b5efa65de <|
  consChunk 288 0x8000000000000072e8b968d67fffffffffffff1755de79d6800000000000015407eac9f8 <|
  consChunk 288 0x7fffffffffffff6b8c9318cd7fffffffffffff7507081517800000000000009f525a9d73 <|
  consChunk 288 0x7fffffffffffffbb8e964c10800000000000008b1b743ba08000000000000015cc0245e9 <|
  consChunk 288 0x7ffffffffffffff12945fa858000000000000069c64620117fffffffffffffad2d87c7be <|
  consChunk 288 0x7fffffffffffffba202358477fffffffffffffed977c9bb57fffffffffffff991521bc7d <|
  consChunk 288 0x8000000639e7810fc10ea41c800000067c81b13901f5c53980000000000000134a1f8b9f <|
  consChunk 288 0x8000000117d90991d35c574e800000021c1e30113c2b45818000000445170a51f70980ab <|
  consChunk 288 0x800000000c1ed87ef6a2d6d6800000006a017ca17d796fc780000000a91bb4599799654d <|
  consChunk 288 0x8000000016c19312457ca7fa80000000304307ed20c528fa8000000050cfea9acd9600c8 <|
  consChunk 288 0x8000000008c2e41ab1127186800000000af56aae6fe78a4d80000000061d9d8524964a22 <|
  consChunk 288 0x800000000818d275d5442ed880000000007e5a168d325a178000000009d691d6765a4efc <|
  consChunk 288 0x8000000004702352c0a2df2d8000000002a726b4b9eb510a8000000002055c4b48f44790 <|
  consChunk 288 0x80000000002d737189dbe71a80000000046270615989d1d8800000000036b8c5e13b7042 <|
  consChunk 288 0x80000000000000009429baa7800000000043768c5b9072b180000000026b219ec91ff0eb <|
  0x80000000000cb0675f95ba0380000000000cb2ad8a9a6f01800000000000000004d9c834

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3571` pass. -/
theorem node3571_first : firstCheck 3571 node3571 = true := by
  cega

/-- The fields `13` to `24` of the node `3571` pass. -/
theorem node3571_second : fieldsCheck 13 12 3571 node3571 = true := by
  cega

/-- The stored value of the node `3572`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3572 : ℕ :=
  consChunk 288 0x8000000000000632e5fc3d73800000000000077414647f0b7ffffffffffff86afc73d99f <|
  consChunk 288 0x8000000000000273ee2e2aec7ffffffffffffcd9683b0a457ffffffffffffb9f189c474b <|
  consChunk 288 0x7ffffffffffffe4a4663cc5580000000000000acff2a4d257ffffffffffffe0ea80aeb0a <|
  consChunk 288 0x8000000000000072cb3fc5767fffffffffffff17feaabd7a80000000000001526ed08cc6 <|
  consChunk 288 0x7fffffffffffff6c8c07a2d77fffffffffffff75bff414a6800000000000009ead9abf1b <|
  consChunk 288 0x7fffffffffffffbc6876e062800000000000008a2ce786f880000000000000163473ae44 <|
  consChunk 288 0x7ffffffffffffff1a48668e4800000000000006918835cd47fffffffffffffadb653e890 <|
  consChunk 288 0x7fffffffffffffba2a761fc57fffffffffffffee2d1525fe7fffffffffffff996614f870 <|
  consChunk 288 0x800000063b257329bff3754d800000067cd7198121cdb7ca800000000000001315c841c7 <|
  consChunk 288 0x8000000119171f4dcc9af6af800000021e2eb0f5a39a44f58000000447746c84f617579d <|
  consChunk 288 0x800000000c1f90af8a45d076800000006a0e252f86c081c180000000a995e69aaa259a08 <|
  consChunk 288 0x8000000016e8c91f9cbfe36980000000307721fe1be7cab18000000050e156237f7e2c25 <|
  consChunk 288 0x8000000008c8ec9db5643da6800000000b002bd80cca887d8000000006290be8aa5ee695 <|
  consChunk 288 0x80000000081b0b09218f4a9980000000008089fad4c512a38000000009d4dd1cc2b8aa15 <|
  consChunk 288 0x800000000473a7606b23060d8000000002a8e67029ead538800000000200c0c86aac800a <|
  consChunk 288 0x80000000002b96fc84f2c2b2800000000469fee9343af62a8000000000363487ea10a068 <|
  consChunk 288 0x8000000000000000919e1a5d800000000042cd2e1f4c29e080000000026e2a40caaa9b91 <|
  0x80000000000caea7821b050680000000000cb0e59420dec5800000000000000004cc1386

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3572` pass. -/
theorem node3572_first : firstCheck 3572 node3572 = true := by
  cega

/-- The fields `13` to `24` of the node `3572` pass. -/
theorem node3572_second : fieldsCheck 13 12 3572 node3572 = true := by
  cega

/-- The stored value of the node `3573`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3573 : ℕ :=
  consChunk 288 0x80000000000006290d30e9c5800000000000076603b11a477ffffffffffff87a26be13f2 <|
  consChunk 288 0x8000000000000270d4e3d2b97ffffffffffffcdc9a9a83247ffffffffffffba469e8ff33 <|
  consChunk 288 0x7ffffffffffffe4d45cbd91e80000000000000abbc9620af7ffffffffffffe11f119eea7 <|
  consChunk 288 0x8000000000000072ab91fc177fffffffffffff18adab99f58000000000000150cc6a4102 <|
  consChunk 288 0x7fffffffffffff6d87d1bbdb7fffffffffffff767b427d96800000000000009e0a9681e8 <|
  consChunk 288 0x7fffffffffffffbd435f478b80000000000000893f22d9bf800000000000001699eae41f <|
  consChunk 288 0x7ffffffffffffff21bac576b80000000000000686485ab1e7fffffffffffffae3e2ce23d <|
  consChunk 288 0x7fffffffffffffba34c66feb7fffffffffffffeec1e4a8697fffffffffffff99bcb35a86 <|
  consChunk 288 0x800000063c5a92a23027b832800000067d245c2c47ad717b8000000000000012dd385ff4 <|
  consChunk 288 0x800000011a55a1af73a9886b80000002203d20de41f085268000000449cb0ec957649090 <|
  consChunk 288 0x800000000c2036533857c601800000006a1ab4a2ee733fc580000000aa10e7d801f8084d <|
  consChunk 288 0x8000000017101789d7a3e8c68000000030aa4c1e5404219f8000000050f166258f30da59 <|
  consChunk 288 0x8000000008ced9be2e5c3b22800000000b0b5e8177a95c2d800000000634a2ee3514441e <|
  consChunk 288 0x80000000081d36962006bba9800000000082c205ae0016f38000000009d36fe0ab8af7ed <|
  consChunk 288 0x800000000476c2e2c17e6d238000000002aab3883b0084338000000001fc00141e676d51 <|
  consChunk 288 0x800000000029c3dc3e2472f68000000004717e2ae6583488800000000035bb47f448c0d0 <|
  consChunk 288 0x80000000000000008f1f55bf8000000000420c093c2ee16a80000000027158f73cf40cf5 <|
  0x80000000000cacdf0916d97780000000000caf15138f8c17800000000000000004be76e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3573` pass. -/
theorem node3573_first : firstCheck 3573 node3573 = true := by
  cega

/-- The fields `13` to `24` of the node `3573` pass. -/
theorem node3573_second : fieldsCheck 13 12 3573 node3573 = true := by
  cega

/-- The stored value of the node `3574`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3574 : ℕ :=
  consChunk 288 0x800000000000061f2679e1a08000000000000757eb572b7f7ffffffffffff88956a7cd85 <|
  consChunk 288 0x800000000000026db82788c47ffffffffffffcdfd88aec607ffffffffffffba9cb4168e4 <|
  consChunk 288 0x7ffffffffffffe5049a25dbb80000000000000aa7a1c803c7ffffffffffffe153a1d0b85 <|
  consChunk 288 0x80000000000000728996542a7fffffffffffff1962efb5a2800000000000014f20de1386 <|
  consChunk 288 0x7fffffffffffff6e7ff87e467fffffffffffff7738ee779f800000000000009d69204094 <|
  consChunk 288 0x7fffffffffffffbe1f103360800000000000008852402ab48000000000000016fc588972 <|
  consChunk 288 0x7ffffffffffffff28eb595e48000000000000067aa88b47b7fffffffffffffaec513e132 <|
  consChunk 288 0x7fffffffffffffba3f56d65d7fffffffffffffef55b4f35b7fffffffffffff9a190a6622 <|
  consChunk 288 0x800000063d87385afde8adef800000067d69d593bc934ea08000000000000012a0a6f756 <|
  consChunk 288 0x800000011b94a53dc179ec468000000222499ccfff0288d4800000044c1b2cfd8de82a66 <|
  consChunk 288 0x800000000c20cbdd3928e725800000006a273e185359a26780000000aa8ccc70a3edd3c4 <|
  consChunk 288 0x8000000017377df1f4bc47ab8000000030dc88728806359e80000000510029734017ad1d <|
  consChunk 288 0x8000000008d4aaf507caa402800000000b17051bf9d00a2b80000000064063102710045a <|
  consChunk 288 0x80000000081f5878b20c4e9d80000000008501aa1c9f71c78000000009d24e8fd05498c1 <|
  consChunk 288 0x80000000047975c510cd9bf18000000002ac8e3d507538688000000001f71d643e23a20e <|
  consChunk 288 0x800000000027fb3b29b17fbb800000000478eaf3b28424d58000000000354c89ef4cf286 <|
  consChunk 288 0x80000000000000008cad327280000000004133a6a9085044800000000274ad8bd4d68178 <|
  0x80000000000cab0e4d8dcac280000000000cad3c61c80883800000000000000004b0f237

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3574` pass. -/
theorem node3574_first : firstCheck 3574 node3574 = true := by
  cega

/-- The fields `13` to `24` of the node `3574` pass. -/
theorem node3574_second : fieldsCheck 13 12 3574 node3574 = true := by
  cega

/-- The stored value of the node `3575`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3575 : ℕ :=
  consChunk 288 0x8000000000000615324ee3268000000000000749cbc7a1af7ffffffffffff8988bbef966 <|
  consChunk 288 0x800000000000026a982338127ffffffffffffce321c8db3f7ffffffffffffbaf3c3f0e4e <|
  consChunk 288 0x7ffffffffffffe53518bf7b580000000000000a937d4d8f87ffffffffffffe1882dcbdc9 <|
  consChunk 288 0x800000000000007265449b907fffffffffffff1a1e68f078800000000000014d6c75e7a3 <|
  consChunk 288 0x7fffffffffffff6f7471128e7fffffffffffff77f8efdc75800000000000009cc9211584 <|
  consChunk 288 0x7fffffffffffffbefb3f04588000000000000087666571a080000000000000175ba8f415 <|
  consChunk 288 0x7ffffffffffffff2fda636708000000000000066ead74c217fffffffffffffaf4b0671f1 <|
  consChunk 288 0x7fffffffffffffba4a6201137fffffffffffffefe856c7407fffffffffffff9a7b1a2b94 <|
  consChunk 288 0x800000063eabac1be99853e2800000067da7d060685d8fdf80000000000000126047e6d7 <|
  consChunk 288 0x800000011cd43aa86e26d5b08000000224543b727e227875800000044e64f6d0587149a2 <|
  consChunk 288 0x800000000c21537d94b3695c800000006a33d272da6cd05080000000ab09a5def716254f <|
  consChunk 288 0x80000000175efb39b71d5ff880000000310dd7ffd917101580000000510dad1b32c6874b <|
  consChunk 288 0x8000000008da5fc22360d4c9800000000b2321a8ee00196480000000064c4c8ee04d168f <|
  consChunk 288 0x80000000082173edf3ed1e85800000000087484ecaf3c3b88000000009d17d3774886055 <|
  consChunk 288 0x80000000047bc00366036ca18000000002ae76d1d694bc188000000001f21bd31859c7fb <|
  consChunk 288 0x8000000000263e3c2bbe8b8780000000048041f2e8239453800000000034e7d09a5b9c1b <|
  consChunk 288 0x80000000000000008a47771b80000000004044af0cd9261980000000027827aa322bf71b <|
  0x80000000000ca9359d84203380000000000cab5bcb8d14bc800000000000000004a3854f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3575` pass. -/
theorem node3575_first : firstCheck 3575 node3575 = true := by
  cega

/-- The fields `13` to `24` of the node `3575` pass. -/
theorem node3575_second : fieldsCheck 13 12 3575 node3575 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
