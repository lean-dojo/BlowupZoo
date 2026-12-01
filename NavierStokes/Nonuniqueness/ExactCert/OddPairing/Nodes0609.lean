/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0597
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4872` to `4879` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4872` to `4879`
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

* `node4872` to `node4879`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4872_first`, `_second` to `node4879_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4872`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4872 : ℕ :=
  consChunk 288 0x7ffffffffffd762c40b359657ffffffffffb5fc05f5f82d88000000000035c6940c76ef5 <|
  consChunk 288 0x7ffffffffffef445b647dedc800000000001accef814a5dd800000000001b129166f74ff <|
  consChunk 288 0x800000000000b14e64afd72d7fffffffffffae1b242df28a800000000000ff5c8fcf5376 <|
  consChunk 288 0x7fffffffffffdbfe137c6e848000000000007ba8d9d9030b7fffffffffff7336ba205a91 <|
  consChunk 288 0x800000000000514383edb6ef80000000000036f19e7217757fffffffffffb6a6354fd66f <|
  consChunk 288 0x800000000000104512057c3e7fffffffffffbe12d05aedb67ffffffffffffa058360ace9 <|
  consChunk 288 0x80000000000006fba5ce4a4b7fffffffffffd53c9220c8b580000000000025b18688c01c <|
  consChunk 288 0x8000000000001a15a5576ab780000000000007b3c55010c7800000000000323fce480a5d <|
  consChunk 288 0x8000001c556957fe27748a748000000ba6ff4680629cc3727ffffffffffff8f396494128 <|
  consChunk 288 0x80000003fa2fbfb51a48ab6b80000004de2a18a88652e3788000000c158337937b71879a <|
  consChunk 288 0x800000003e4950b6c59bbc74800000013695655a8a33fd6d800000025cd67850f78910c3 <|
  consChunk 288 0x800000004332da0854b1a8fc800000007d98b13b079273ac80000000f00e18663af6f632 <|
  consChunk 288 0x8000000017a2ae6a99146ea1800000002aa6f5a35e773277800000001d1a0ea0e06b74fc <|
  consChunk 288 0x800000001f9533aa8dd9c92a80000000001c48f0b39ffaa180000000197f0724a9535d1a <|
  consChunk 288 0x800000000968279e89e598cd800000000c1a342e0e92afcc8000000004e6f570dc3b6a72 <|
  consChunk 288 0x80000000005b992b295e2a4f800000000d3340b0d1059b22800000000059cc51db963fc7 <|
  consChunk 288 0x8000000000001305b416eaa580000000001e1b429abd432880000000087b309c7c6feaef <|
  0x8000000000248921ae848f49800000000022bdfd50894e2b8000000000000003e627076d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4872` pass. -/
theorem node4872_first : firstCheck 4872 node4872 = true := by
  cega

/-- The fields `13` to `24` of the node `4872` pass. -/
theorem node4872_second : fieldsCheck 13 12 4872 node4872 = true := by
  cega

/-- The stored value of the node `4873`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4873 : ℕ :=
  consChunk 288 0x7ffffffffffd5d2957f0eca47ffffffffffb39e6fb1c9ad880000000000373d4718f8134 <|
  consChunk 288 0x7ffffffffffee96a3a92d2b7800000000001bb32df6dc188800000000001c106e17a29d2 <|
  consChunk 288 0x800000000000b7f09f199f157fffffffffffaaddd227ce1480000000000107a148b07ed7 <|
  consChunk 288 0x7fffffffffffda3abfb6cb778000000000007f39476749877fffffffffff6dce1291a768 <|
  consChunk 288 0x80000000000053bc628dbcd58000000000003900e88ce0c07fffffffffffb3677650aa79 <|
  consChunk 288 0x8000000000001102c19b87ee7fffffffffffbbcec534fdeb7ffffffffffff9ad82d82617 <|
  consChunk 288 0x80000000000007432344b2ee7fffffffffffd367024edcbd800000000000272594e0ac73 <|
  consChunk 288 0x8000000000001b6f35db32ef800000000000083ba0491de480000000000033a50edc16ac <|
  consChunk 288 0x8000001da2baa933f22438788000000c18a54e3ab8ac2b807ffffffffffff90bd9a58efd <|
  consChunk 288 0x8000000428fe48497a60da968000000515aa5ce3245795228000000c9eee1ebe277dfb22 <|
  consChunk 288 0x800000004172ff58445581d8800000014460831edfabcd10800000027750b1e70069e306 <|
  consChunk 288 0x80000000464ef88aba06a71a8000000083016741087f962280000000faeff7d8b845418c <|
  consChunk 288 0x8000000018b2bd285e3548e6800000002c54bfa0ad8b05e8800000001e724b42d6d0aace <|
  consChunk 288 0x800000002118f25655ef495980000000001cc2867da05de0800000001aa8fe93590b7837 <|
  consChunk 288 0x8000000009c787aed6791d98800000000c975aa652af643080000000051a947efbc2717a <|
  consChunk 288 0x80000000005f286e903b7c7c800000000de1b53cb7013ff280000000005cc6eb489c8c3e <|
  consChunk 288 0x8000000000001389adf1ccc280000000001dfac692efd8e88000000008bf96fc01913dde <|
  0x80000000002448aa7471b9d8800000000022715f4c0010298000000000000003fa450738

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4873` pass. -/
theorem node4873_first : firstCheck 4873 node4873 = true := by
  cega

/-- The fields `13` to `24` of the node `4873` pass. -/
theorem node4873_second : fieldsCheck 13 12 4873 node4873 = true := by
  cega

/-- The stored value of the node `4874`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4874 : ℕ :=
  consChunk 288 0x7ffffffffffd428bb87be1f17ffffffffffb115d6a1d72768000000000038cf5b16efb7d <|
  consChunk 288 0x7ffffffffffedddd30687750800000000001ca935e677fe0800000000001d1eb58ab9a0e <|
  consChunk 288 0x800000000000bf08850291a77fffffffffffa761119fd519800000000001106e7f390d52 <|
  consChunk 288 0x7fffffffffffd852fe396ae1800000000000830da9aca51e7fffffffffff68148456f028 <|
  consChunk 288 0x800000000000565b6acc91498000000000003b3393e8a6387fffffffffffaff8d7103549 <|
  consChunk 288 0x80000000000011d2794521ca7fffffffffffb95ded99e8607ffffffffffff95198d5ff29 <|
  consChunk 288 0x8000000000000792e9a1a0147fffffffffffd17b97cf37b780000000000028b01c713737 <|
  consChunk 288 0x8000000000001cdc8ca05fac80000000000008c5fece06b08000000000003527f5ab65c9 <|
  consChunk 288 0x8000001f04f699064f0b95788000000c93479a1515755b707ffffffffffff924ad9285f3 <|
  consChunk 288 0x800000045a7caac9af13667c800000054ffe229e23bab7248000000d2eebbb070d862f3c <|
  consChunk 288 0x8000000044c4fe1a7b338fe38000000152fd9bbe22db25f38000000292ff5ab7098fa944 <|
  consChunk 288 0x8000000049a1496d353014698000000088af554727c6cc1880000001065aab08f16d69b6 <|
  consChunk 288 0x8000000019cfa695c33a5f5f800000002e14e88905162f3e800000001fd53d35611fcb49 <|
  consChunk 288 0x8000000022b0e37a79392f8080000000001d4be7250715e7800000001be76550e8ef5e06 <|
  consChunk 288 0x800000000a2c1f0eb6094248800000000d19d576fc851b8f80000000054f655d270aae2d <|
  consChunk 288 0x800000000062ec785e773aaa800000000e9bc15fb4e1787980000000005ff8593a6c59af <|
  consChunk 288 0x80000000000014123afdbd6580000000001dff115d84a2b6800000000905aa5879dce76e <|
  0x8000000000240302e0e2e2c38000000000221f64d54d776f80000000000000040f07796e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4874` pass. -/
theorem node4874_first : firstCheck 4874 node4874 = true := by
  cega

/-- The fields `13` to `24` of the node `4874` pass. -/
theorem node4874_second : fieldsCheck 13 12 4874 node4874 = true := by
  cega

/-- The stored value of the node `4875`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4875 : ℕ :=
  consChunk 288 0x7ffffffffffd2646963a51eb7ffffffffffae6097304b880800000000003a7e155fe4944 <|
  consChunk 288 0x7ffffffffffed1996a4adc31800000000001daf98f181e39800000000001e3df0e519284 <|
  consChunk 288 0x800000000000c699b031abfa7fffffffffffa3a2f7aee1b180000000000119c97a63d777 <|
  consChunk 288 0x7fffffffffffd6462dac23168000000000008728e5e371df7fffffffffff62075ea70160 <|
  consChunk 288 0x80000000000059228414c7158000000000003d8ab0c763ef7fffffffffffac592b7af5f3 <|
  consChunk 288 0x80000000000012b474e859287fffffffffffb6bed82984857ffffffffffff8f1b53c6197 <|
  consChunk 288 0x80000000000007eb2064a85b7fffffffffffcf799ff7654f8000000000002a51c051b6af <|
  consChunk 288 0x8000000000001e5dcd5ac2fb8000000000000952e3db966d80000000000036c9de74a0a3 <|
  consChunk 288 0x800000207c8177508a9ee9888000000d1734849b7045c7a67ffffffffffff93dcb346af0 <|
  consChunk 288 0x800000048eb44cbf21b74403800000058d2a9ccdd15877558000000dc5818cfbcd132dce <|
  consChunk 288 0x80000000483f315f3ed0eb88800000016270b1106ffbc45180000002afe24080de37d045 <|
  consChunk 288 0x800000004d2aee39dcbdd215800000008ea3486ef40ae1ac80000001124e5c008b2512da <|
  consChunk 288 0x800000001af96773aed4f6cc800000002fe77eebd44fa2a880000000214255a0b4bce9bb <|
  consChunk 288 0x80000000245cf8f5b6bb236b80000000001de5ad668e47ea800000001d3af2592f3a9f57 <|
  consChunk 288 0x800000000a961d6ad848902c800000000da19d329f3d15b980000000058547e0b4e2e031 <|
  consChunk 288 0x800000000066e761f984015b800000000f6186e81f6a98ce80000000006360c85467c50c <|
  consChunk 288 0x800000000000149f8a27d82680000000001e29a685f4d85980000000094d614f6549e17d <|
  0x800000000023b81188a2563e800000000021c7f5bcf3ac4e800000000000000423f71761

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4875` pass. -/
theorem node4875_first : firstCheck 4875 node4875 = true := by
  cega

/-- The fields `13` to `24` of the node `4875` pass. -/
theorem node4875_second : fieldsCheck 13 12 4875 node4875 = true := by
  cega

/-- The stored value of the node `4876`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4876 : ℕ :=
  consChunk 288 0x7ffffffffffd084e37feb2cc7ffffffffffab7d26051b42c800000000003c4ab01428fb9 <|
  consChunk 288 0x7ffffffffffec49a372e73b2800000000001ec6df4feff6b800000000001f6e9e86a53cd <|
  consChunk 288 0x800000000000cea7697b8b417fffffffffff9fa1ca317f5e80000000000123b735acb1a5 <|
  consChunk 288 0x7fffffffffffd413d3f152618000000000008b8dba5bf87f7fffffffffff5ba420778a8c <|
  consChunk 288 0x8000000000005c1385b7cf8980000000000040073564980f7fffffffffffa887628459b6 <|
  consChunk 288 0x80000000000013a8deca7a197fffffffffffb3f0368f34397ffffffffffff88dc4668193 <|
  consChunk 288 0x800000000000084beb76287e7fffffffffffcd606b6286288000000000002c0b126b0bdc <|
  consChunk 288 0x8000000000001ff30f6b40c780000000000009e2557aaec5800000000000388c0d5cd2c8 <|
  consChunk 288 0x8000002209adc3a97542c8388000000da4b4eee6fdefc19e7ffffffffffff956ee3747d2 <|
  consChunk 288 0x80000004c5ac1bfbc7a668c380000005cd321995ca306a628000000e62ae18c01d1a8d0c <|
  consChunk 288 0x800000004be14ceaf2a815fd8000000172bd1175010982eb80000002cdf7d8aaa861daa9 <|
  consChunk 288 0x8000000050ecd80823759b2a8000000094ddcd6c375f8643800000011ecaa22f396d28ca <|
  consChunk 288 0x800000001c2fedaa9a5d13da8000000031cc81a1986e12df8000000022b8f24ef1a2c498 <|
  consChunk 288 0x80000000261d0bffe0c0fe5e80000000001e90753ab1fa56800000001ea44e6d96067322 <|
  consChunk 288 0x800000000b05b157b5b493c7800000000e2ea3d19f6914be8000000005bc1a55a5e7e7c9 <|
  consChunk 288 0x80000000006b1b664f48ae98800000001033184c549eae0080000000006700924724d0f1 <|
  consChunk 288 0x8000000000001531cb1f83ab80000000001e7b7f92bd0f46800000000996b1b8b0508dfe <|
  0x80000000002367bea3cca13e8000000000218472e4abeb408000000000000004391277fe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4876` pass. -/
theorem node4876_first : firstCheck 4876 node4876 = true := by
  cega

/-- The fields `13` to `24` of the node `4876` pass. -/
theorem node4876_second : fieldsCheck 13 12 4876 node4876 = true := by
  cega

/-- The stored value of the node `4877`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4877 : ℕ :=
  consChunk 288 0x7ffffffffffce8982157a9917ffffffffffa86a147bab9af800000000003e36573d89a1c <|
  consChunk 288 0x7ffffffffffeb6db754a4f52800000000001fef8627b61938000000000020b13047f6523 <|
  consChunk 288 0x800000000000d7349c5932a97fffffffffff9b5c067d9c9e8000000000012e3c51a08a48 <|
  consChunk 288 0x7fffffffffffd1bba23cddf6800000000000903eb67f4d8d7fffffffffff54e881e02182 <|
  consChunk 288 0x8000000000005f303183c1f780000000000042a9fa71f7707fffffffffffa4828ac31556 <|
  consChunk 288 0x80000000000014afce297acc7fffffffffffb0f0e24391207ffffffffffff825ae97205a <|
  consChunk 288 0x80000000000008b56b81dfea7fffffffffffcb2f50527bd98000000000002ddc911aec71 <|
  consChunk 288 0x800000000000219c5cf28dce8000000000000a745c8615af8000000000003a6faaeffb0a <|
  consChunk 288 0x80000023acba7548c12d57a08000000e3c0b78ac36f06fd07ffffffffffff96fd5409c8b <|
  consChunk 288 0x80000004ff685cb17816cfc0800000061013ce86da27d91a8000000f0668703acd4746a8 <|
  consChunk 288 0x800000004faad181aaa9706b8000000183e5484053f86fd980000002ed3d2d67d8e22976 <|
  consChunk 288 0x8000000054e7c3bb34eba7e7800000009b5f2c0d6654eb9e800000012bce7b1826fddea5 <|
  consChunk 288 0x800000001d7317499f8d3f6c8000000033c3df1eb04cc2ac8000000024385dd74805a643 <|
  consChunk 288 0x8000000027f0dc26a1819f1480000000001f4cde38aa773e800000002024121e8c14e40f <|
  consChunk 288 0x800000000b7b07ff9cb2c9a9800000000ec0d4402f368a278000000005f3b9c751790eec <|
  consChunk 288 0x80000000006f8ad9d5c7286c80000000111077c1d5e9330680000000006ad83a38f0cf6d <|
  consChunk 288 0x80000000000015c92e33470c80000000001ef5050720510f8000000009e1909523f24218 <|
  0x800000000024222d14bf45e0800000000022cbba29d6d55c80000000000000044e581ce8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4877` pass. -/
theorem node4877_first : firstCheck 4877 node4877 = true := by
  cega

/-- The fields `13` to `24` of the node `4877` pass. -/
theorem node4877_second : fieldsCheck 13 12 4877 node4877 = true := by
  cega

/-- The stored value of the node `4878`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4878 : ℕ :=
  consChunk 288 0x7ffffffffffcc71b3cfac9e37ffffffffffa52615455b72b80000000000404225dd19f2d <|
  consChunk 288 0x7ffffffffffea859a51029b3800000000002129fddd5923f80000000000220609ada27d0 <|
  consChunk 288 0x800000000000e043ca8afd5e7fffffffffff96d06802564d800000000001395d04274fb2 <|
  consChunk 288 0x7fffffffffffcf3d78f67274800000000000953e32dc48a47fffffffffff4dd27d94b0b5 <|
  consChunk 288 0x800000000000627a2e4e464f8000000000004573b77795ab7fffffffffffa049d712d0bc <|
  consChunk 288 0x80000000000015c945ff3a097fffffffffffadbfe142d6b77ffffffffffff7b957920712 <|
  consChunk 288 0x8000000000000927be3aba387fffffffffffc8e5ad289af68000000000002fc6a4c00e9d <|
  consChunk 288 0x8000000000002359b1d66aea8000000000000b09043c88438000000000003c75c02b21d9 <|
  consChunk 288 0x8000002565d139b3b43744d08000000edd73b1b8ed86f5247ffffffffffff98842573100 <|
  consChunk 288 0x800000053bea7693535c36768000000655cba37cd17fe66c8000000fb09fbca39518ad78 <|
  consChunk 288 0x80000000539b0a8ad402b6a28000000195eb0d83ecbf0514800000030dadca4dc1273515 <|
  consChunk 288 0x80000000591c3637cb299c3080000000a227625d46db9bc380000001395842cef7bc0f2a <|
  consChunk 288 0x800000001ec2b18a5be568c08000000035cd74972a1d5a4c8000000025bfcfc866e4e91b <|
  consChunk 288 0x8000000029d80e53e90590a58000000000201b8e9fd354208000000021bac3bcf4b81e75 <|
  consChunk 288 0x800000000bf64cbab609fc5c800000000f5811edf51812cd80000000062c0241575021a7 <|
  consChunk 288 0x8000000000743821a661ec638000000011f99665338c43e880000000006ee8688cf85a34 <|
  consChunk 288 0x8000000000001665e429810f80000000001f9609a8db7f3f800000000a2df1f2c9159743 <|
  0x8000000000257711ec849f28800000000024155327689a28800000000000000463c6731f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4878` pass. -/
theorem node4878_first : firstCheck 4878 node4878 = true := by
  cega

/-- The fields `13` to `24` of the node `4878` pass. -/
theorem node4878_second : fieldsCheck 13 12 4878 node4878 = true := by
  cega

/-- The stored value of the node `4879`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4879 : ℕ :=
  consChunk 288 0x7ffffffffffca3d007753c987ffffffffffa1b0012e8ff1380000000000426f22e7578f6 <|
  consChunk 288 0x7ffffffffffe9911fc05fc07800000000002276a862352c880000000000236d7e1799153 <|
  consChunk 288 0x800000000000e9d6fff77c6c7fffffffffff91fdeec49402800000000001451d08ce29b9 <|
  consChunk 288 0x7fffffffffffcc996b524d198000000000009a8e495db4fe7fffffffffff46605a3d68fe <|
  consChunk 288 0x80000000000065f3029164598000000000004864ff19ec637fffffffffff9bdca316958b <|
  consChunk 288 0x80000000000016f533ffcca27fffffffffffaa5c6aab62b87ffffffffffff7489e6a4644 <|
  consChunk 288 0x80000000000009a2fe7c42027fffffffffffc682eadf0fc080000000000031c99d32cad8 <|
  consChunk 288 0x800000000000252afac2101e8000000000000ba0599accd38000000000003e9f32978441 <|
  consChunk 288 0x800000273504a8ab4cf656388000000f892142ef28ac9c087ffffffffffff99ffb4e6847 <|
  consChunk 288 0x800000057b30bfd10e4cff74800000069e51fad3f93432bc80000010613ac50a397ba1f8 <|
  consChunk 288 0x8000000057b10b9fd08a8e4780000001a8cf34a2532ae466800000032f43a762d27fb4ff <|
  consChunk 288 0x800000005d8a78607d5ae55280000000a9361f0e26c21b34800000014765abb7be7f8259 <|
  consChunk 288 0x80000000201e77dcb8b310628000000037e90cd1a33f393e80000000274e6cb6e4904fbe <|
  consChunk 288 0x800000002bd22bcf1e04b491800000000020fd37268fab76800000002368d52047c058ce <|
  consChunk 288 0x800000000c77a888d9b4e7d3800000000ff438611f0ce01f800000000664cefee3d27e67 <|
  consChunk 288 0x80000000007925aa914824c78000000012ee536da9ede5ba80000000007331e76ca43ed8 <|
  consChunk 288 0x80000000000017081e14db288000000000205dc86ece9898800000000a7bc8c5a5f71cbc <|
  0x800000000026ce21e37ae3eb80000000002560e4810c1f918000000000000004795bcea7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4879` pass. -/
theorem node4879_first : firstCheck 4879 node4879 = true := by
  cega

/-- The fields `13` to `24` of the node `4879` pass. -/
theorem node4879_second : fieldsCheck 13 12 4879 node4879 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
