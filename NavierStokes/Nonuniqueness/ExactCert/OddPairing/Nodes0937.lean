/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0925
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7496` to `7503` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7496` to `7503`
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

* `node7496` to `node7503`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7496_first`, `_second` to `node7503_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7496`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7496 : ℕ :=
  consChunk 288 0x7ffffffffffff93f566fd4017ffffffffffff7e504c00eed800000000000079a2826d38c <|
  consChunk 288 0x7ffffffffffffd6532e489a680000000000002fcca620ec380000000000004717e9a2e77 <|
  consChunk 288 0x80000000000001d0b3815cd67fffffffffffff2aeabdf5398000000000000256dc9c924c <|
  consChunk 288 0x7fffffffffffff81753ec18380000000000000d1dd2cddaf7ffffffffffffee8946dcbd7 <|
  consChunk 288 0x80000000000000c80925637e8000000000000090b9fcf7c67fffffffffffff24b21476e1 <|
  consChunk 288 0x8000000000000031217c781f7fffffffffffff88b7d69c8c7ffffffffffffff7e73636f6 <|
  consChunk 288 0x8000000000000023d595aba37fffffffffffffc15c2697d48000000000000060cf39a8c9 <|
  consChunk 288 0x800000000000005989fd3daa800000000000000730574ae88000000000000083bf5885d2 <|
  consChunk 288 0x800000045f4b4ec1d98c2e00800000052b8b332b93bb60678000000000000010c1a02201 <|
  consChunk 288 0x800000009c06afc30bc6dc80800000012bf9a3610b38a22280000002ae7dce9ff801d886 <|
  consChunk 288 0x80000000086df694f759b17a800000004dd789bea0ba56108000000072786eb4a46dc844 <|
  consChunk 288 0x800000000cda30c35b2a531980000000170c5b3433daa85c800000002f695f3a478bf6bd <|
  consChunk 288 0x8000000004f7af67265e5a1e80000000097303d8f8fb6e6080000000042d383b800827aa <|
  consChunk 288 0x800000000421809a1000a2428000000000162ac1d9488ea580000000077c6891da0d5a15 <|
  consChunk 288 0x8000000001dd57588b65935e8000000001f459dd5aee07dd8000000000d8851e6bbece13 <|
  consChunk 288 0x80000000002143a2b1ad6cc78000000003814ef1dfd29bd5800000000047418a4b21769f <|
  consChunk 288 0x80000000000000030769341180000000000ca7a2160a921280000000019d81fed7f69de9 <|
  0x80000000000940c8ba0c3c418000000000093f27a6105b2680000000000000000c9234bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7496` pass. -/
theorem node7496_first : firstCheck 7496 node7496 = true := by
  cega

/-- The fields `13` to `24` of the node `7496` pass. -/
theorem node7496_second : fieldsCheck 13 12 7496 node7496 = true := by
  cega

/-- The stored value of the node `7497`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7497 : ℕ :=
  consChunk 288 0x7ffffffffffff9535434e2f57ffffffffffff80124b05dfe800000000000077be7880b65 <|
  consChunk 288 0x7ffffffffffffd6e1b129da680000000000002f48eca7acb800000000000046639e35130 <|
  consChunk 288 0x80000000000001cca387ea817fffffffffffff2d4fc68833800000000000024f6ff0a828 <|
  consChunk 288 0x7fffffffffffff83a5e6cb3080000000000000ce8479918d7ffffffffffffeeb0087b758 <|
  consChunk 288 0x80000000000000c6896c3723800000000000008f0cdde3107fffffffffffff27f557d759 <|
  consChunk 288 0x800000000000003162c442d77fffffffffffff89313061e27ffffffffffffff856ef593b <|
  consChunk 288 0x8000000000000023f1c3c05b7fffffffffffffc2c41c70df800000000000005f59558edb <|
  consChunk 288 0x8000000000000059752a85488000000000000007c717d23e800000000000008152b5d101 <|
  consChunk 288 0x8000000463d40df785d0959080000005305a39fad17858ac8000000000000010d61c8c84 <|
  consChunk 288 0x800000009d01405963b5f026800000012e04bd0161c3d98180000002b21e9e63a2eec3bf <|
  consChunk 288 0x800000000879b4ffd4c00f26800000004e295d0ab17c8d2c8000000072e1dc89e9c332b9 <|
  consChunk 288 0x800000000ce24de839f93d5f8000000017390a72823d1141800000002fc973f1532b07d6 <|
  consChunk 288 0x8000000004ff3e0d9760c60880000000097823080ce10c7080000000042d9c6a876882b4 <|
  consChunk 288 0x80000000042bee4b3b6f3e848000000000164eedaf52ba4b80000000078e329bf565d320 <|
  consChunk 288 0x8000000001dcf4d514e8f4078000000001f47e160640df478000000000db8b69f95e3344 <|
  consChunk 288 0x800000000021a88e2e26f569800000000380fbaa5d027d8b800000000048588c5f6fb7aa <|
  consChunk 288 0x8000000000000002f93dc39680000000000d1530b612e2ad8000000001a42456bb3a701b <|
  0x8000000000093c43ba1a39ab8000000000093aa78b34bef780000000000000000c6db05e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7497` pass. -/
theorem node7497_first : firstCheck 7497 node7497 = true := by
  cega

/-- The fields `13` to `24` of the node `7497` pass. -/
theorem node7497_second : fieldsCheck 13 12 7497 node7497 = true := by
  cega

/-- The stored value of the node `7498`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7498 : ℕ :=
  consChunk 288 0x7ffffffffffff96754881feb7ffffffffffff81d2d2d509e800000000000075dd5fc40cc <|
  consChunk 288 0x7ffffffffffffd76fc0747ff80000000000002ec51245e90800000000000045ae98a66ca <|
  consChunk 288 0x80000000000001c8896897cf7fffffffffffff2fb6c339a380000000000002480206f504 <|
  consChunk 288 0x7fffffffffffff85d30e77b380000000000000cb35517b677ffffffffffffeed6c1f71fb <|
  consChunk 288 0x80000000000000c4fe254fa8800000000000008d60ab14727fffffffffffff2b3ad11489 <|
  consChunk 288 0x8000000000000031a574562b7fffffffffffff89ae1c204a7ffffffffffffff8c3515be3 <|
  consChunk 288 0x800000000000002408de35197fffffffffffffc41ec30072800000000000005de6263c29 <|
  consChunk 288 0x80000000000000595263f3a2800000000000000860721a6d800000000000007ee55e262b <|
  consChunk 288 0x80000004685e43eaa7a52033800000053523f5dba351a57f8000000000000010e23374ee <|
  consChunk 288 0x800000009dfdee9b468cc8fa800000013012bf0a72a6230a80000002b5c2727e8107508c <|
  consChunk 288 0x800000000885685c8141c8bc800000004e7abe202c859b4f80000000734c242895d55024 <|
  consChunk 288 0x800000000ceac48f036955168000000017666342bde52a7d800000003029adf929aa239c <|
  consChunk 288 0x800000000506daddd5f13a7d80000000097cf3b18c8df5b980000000042e069636bf431a <|
  consChunk 288 0x80000000043685799074af3680000000001679c688923cb780000000079fd27a4b243b2c <|
  consChunk 288 0x8000000001dcc0c8274560598000000001f4a20d06ff62798000000000dea4945aaa1e20 <|
  consChunk 288 0x8000000000220e3b08851bf780000000038079562e3bdab680000000004971e26bb0fce5 <|
  consChunk 288 0x8000000000000002eb55288180000000000d84647a859d698000000001aabdcae3f38f99 <|
  0x80000000000937b36aedf5a6800000000009361c1cbc3ed180000000000000000c4981bc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7498` pass. -/
theorem node7498_first : firstCheck 7498 node7498 = true := by
  cega

/-- The fields `13` to `24` of the node `7498` pass. -/
theorem node7498_second : fieldsCheck 13 12 7498 node7498 = true := by
  cega

/-- The stored value of the node `7499`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7499 : ℕ :=
  consChunk 288 0x7ffffffffffff97b56746b8e7ffffffffffff8391d6023a2800000000000073ff3efac14 <|
  consChunk 288 0x7ffffffffffffd7fd562b3bb80000000000002e411d7c8a4800000000000044f8e3eec8e <|
  consChunk 288 0x80000000000001c465822d757fffffffffffff321f84414c80000000000002409361a5d6 <|
  consChunk 288 0x7fffffffffffff87fc7b53b980000000000000c7efd09eb67ffffffffffffeefd730bc72 <|
  consChunk 288 0x80000000000000c367986119800000000000008bb56934d67fffffffffffff2e8209c19e <|
  consChunk 288 0x8000000000000031e943bddb7fffffffffffff8a2eb7d00e7ffffffffffffff92c554c3b <|
  consChunk 288 0x80000000000000241abbbf847fffffffffffffc56c3409e4800000000000005c75a9d701 <|
  consChunk 288 0x800000000000005921c34f528000000000000008fc004522800000000000007c77e209a0 <|
  consChunk 288 0x800000046ce9f48a104f0b638000000539e8749961c585858000000000000010e5f46188 <|
  consChunk 288 0x800000009efcc8210d690103800000013223ba27e1b84e2680000002b9695c382bb5c645 <|
  consChunk 288 0x8000000008911145ea06df5d800000004ecbb58441cb1dfe8000000073b752fdaf54e194 <|
  consChunk 288 0x800000000cf398736e0ca55b80000000179467f0c2adadc780000000308a0e496e76d4d0 <|
  consChunk 288 0x80000000050e85c0c3a07f3280000000098179688deced6a80000000042e78f5670740bc <|
  consChunk 288 0x80000000044145b393b8de13800000000016ab50b19e71fb8000000007b14684373349e3 <|
  consChunk 288 0x8000000001dcbbb1f9541f6c8000000001f4c5faa43214728000000000e1d0f591f8c0c0 <|
  consChunk 288 0x80000000002275134298343980000000037fcaefe542c56680000000004a8ce986507743 <|
  consChunk 288 0x8000000000000002ddae1dd680000000000df4b16b2c52b38000000001b14c34d6e4feff <|
  0x80000000000933181ce254e98000000000093185a0ef825a80000000000000000c25a81b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7499` pass. -/
theorem node7499_first : firstCheck 7499 node7499 = true := by
  cega

/-- The fields `13` to `24` of the node `7499` pass. -/
theorem node7499_second : fieldsCheck 13 12 7499 node7499 = true := by
  cega

/-- The stored value of the node `7500`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7500 : ℕ :=
  consChunk 288 0x7ffffffffffff98f591b95c07ffffffffffff854f48a7952800000000000072241b8f3bc <|
  consChunk 288 0x7ffffffffffffd88a6d43c7380000000000002dbd13c39888000000000000444289d8830 <|
  consChunk 288 0x80000000000001c03829464e7fffffffffffff3489de2ba68000000000000239247627ba <|
  consChunk 288 0x7fffffffffffff8a21f87b6780000000000000c4b40a52887ffffffffffffef241bfa7d5 <|
  consChunk 288 0x80000000000000c1c60a0b9e800000000000008a0b1b98c17fffffffffffff31ca91f51e <|
  consChunk 288 0x80000000000000322de7af097fffffffffffff8ab3234f427ffffffffffffff991f4b011 <|
  consChunk 288 0x8000000000000024273690927fffffffffffffc6ac90b32c800000000000005b07dd1f1d <|
  consChunk 288 0x8000000000000058e365eafe8000000000000009995d1fc4800000000000007a0acc1d1a <|
  consChunk 288 0x8000000471772a8b538ac4f0800000053ea7cb91341473418000000000000010e1728ba2 <|
  consChunk 288 0x800000009ffddb3e7fd0261e800000013437c0b374497a0580000002bd1371982b2057cf <|
  consChunk 288 0x80000000089cb0775c4eb84d800000004f1c4d0d3d3e18898000000074237795094b26a3 <|
  consChunk 288 0x800000000cfccd48c999dac98000000017c31ac58cf9cc2a8000000030ea967353af8432 <|
  consChunk 288 0x8000000005163ea1dfe6abe5800000000985b81920a7854c80000000042ef5cef4b200a1 <|
  consChunk 288 0x80000000044c2e8a039f9d51800000000016e39105aca4568000000007c28d50a921e453 <|
  consChunk 288 0x8000000001dce5ffdb3abea28000000001f4ea1b1cf980288000000000e510ddfec62547 <|
  consChunk 288 0x800000000022dd8cd62ce12580000000037ef38d241278a580000000004ba8ecd23015a4 <|
  consChunk 288 0x8000000000000002d047657c80000000000e6595b6d5361d8000000001b7cd79aa3a1cd6 <|
  0x8000000000092e7248d2c8278000000000092ce490f63c3880000000000000000c0222c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7500` pass. -/
theorem node7500_first : firstCheck 7500 node7500 = true := by
  cega

/-- The fields `13` to `24` of the node `7500` pass. -/
theorem node7500_second : fieldsCheck 13 12 7500 node7500 = true := by
  cega

/-- The stored value of the node `7501`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7501 : ℕ :=
  consChunk 288 0x7ffffffffffff9a35bb592527ffffffffffff870b20436e98000000000000704bf9afc48 <|
  consChunk 288 0x7ffffffffffffd91701caae580000000000002d38f974e418000000000000438b92fc101 <|
  consChunk 288 0x80000000000001bc01a4f1987fffffffffffff36f5aadb4c8000000000000231b5aa640e <|
  consChunk 288 0x7fffffffffffff8c4358d55680000000000000c1820634d57ffffffffffffef4abdc003e <|
  consChunk 288 0x80000000000000c019b9866d800000000000008861c5e6657fffffffffffff351403364a <|
  consChunk 288 0x80000000000000327310fa167fffffffffffff8b3b80a7497ffffffffffffff9f427154d <|
  consChunk 288 0x80000000000000242e2ec5b97fffffffffffffc7e002e05880000000000000599cbd40fe <|
  consChunk 288 0x8000000000000058976d7ae1800000000000000a382692b280000000000000779ea1489a <|
  consChunk 288 0x800000047605e92724dc317b8000000543620a77d98076058000000000000010d4c30750 <|
  consChunk 288 0x80000000a10132d6eb49078680000001364ee02999be41bc80000002c0c0c20a5d771cac <|
  consChunk 288 0x8000000008a8468577658d8c800000004f6c8d63c11a616e8000000074909e32f687470e <|
  consChunk 288 0x800000000d0666273923c1528000000017f27d1a3f32824080000000314b46f926ffb2b5 <|
  consChunk 288 0x80000000051e0568affc00cf800000000989b38e80f058f980000000042f7f401ad6e3d5 <|
  consChunk 288 0x8000000004573f68a998ea1a800000000017228de1b3eced8000000007d3a5606a45b8fe <|
  consChunk 288 0x8000000001dd3ff2cd37f9e48000000001f50ea9996c40b58000000000e86489d64da787 <|
  consChunk 288 0x800000000023482663b6407780000000037df640f521f4c980000000004cc52afdb4e9fc <|
  consChunk 288 0x8000000000000002c31fc80a80000000000ed698652c0db58000000001be3f80fe33bc50 <|
  0x80000000000929c282a56e8880000000000928398100c25f80000000000000000bdef101

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7501` pass. -/
theorem node7501_first : firstCheck 7501 node7501 = true := by
  cega

/-- The fields `13` to `24` of the node `7501` pass. -/
theorem node7501_second : fieldsCheck 13 12 7501 node7501 = true := by
  cega

/-- The stored value of the node `7502`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7502 : ℕ :=
  consChunk 288 0x7ffffffffffff9b75d8a98c77ffffffffffff88c55344c7480000000000006e76dcb7536 <|
  consChunk 288 0x7ffffffffffffd9a310c60f180000000000002cb4d1fb125800000000000042d407044f9 <|
  consChunk 288 0x80000000000001b7c22ec7b77fffffffffffff3962c94916800000000000022a475598f9 <|
  consChunk 288 0x7fffffffffffff8e6077c13080000000000000be59bf99b77ffffffffffffef715a1b8e7 <|
  consChunk 288 0x80000000000000be62e017898000000000000086b96d9aea7fffffffffffff385e01557d <|
  consChunk 288 0x8000000000000032b86add947fffffffffffff8bc7f35bef7ffffffffffffffa52e07de9 <|
  consChunk 288 0x80000000000000242f8c135e7fffffffffffffc906bd574d800000000000005834498b6f <|
  consChunk 288 0x80000000000000583e012d9f800000000000000ad7ff4a55800000000000007533e18cee <|
  consChunk 288 0x800000047a961f835653ece38000000548172f6b410479cc8000000000000010bffb88f1 <|
  consChunk 288 0x80000000a206d2e94679cfdd8000000138691b9a4773010e80000002c4714c5fd377ce06 <|
  consChunk 288 0x8000000008b3d39f8cf34460800000004fbc7bc73705c9d88000000074fecdeaa4e65631 <|
  consChunk 288 0x800000000d106516fc124a928000000018228e9a9ac4bbff8000000031ac1ddae580e138 <|
  consChunk 288 0x800000000525d9f27f65986280000000098d6f065ed421f1800000000430170b17147b37 <|
  consChunk 288 0x8000000004627774cfc7d6de800000000017684e9c1bcbb88000000007e48ccf7ccafeb3 <|
  consChunk 288 0x8000000001ddc98cec3130b18000000001f533db8ad7bf7c8000000000ebcc17d9c597c9 <|
  consChunk 288 0x800000000023b56343a5794980000000037cd6015ff5286a80000000004de0dd3c3e8684 <|
  consChunk 288 0x8000000000000002b63614a280000000000f47461e591bec8000000001c4a02d8010befd <|
  0x80000000000925093d17cda28000000000092384e414cfa380000000000000000bbc1219

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7502` pass. -/
theorem node7502_first : firstCheck 7502 node7502 = true := by
  cega

/-- The fields `13` to `24` of the node `7502` pass. -/
theorem node7502_second : fieldsCheck 13 12 7502 node7502 = true := by
  cega

/-- The stored value of the node `7503`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7503 : ℕ :=
  consChunk 288 0x7ffffffffffff9cb5de990a37ffffffffffff8a7dd86151880000000000006ca4c7c9ad2 <|
  consChunk 288 0x7ffffffffffffda2e97ded2f80000000000002c30a0399bb8000000000000421bed2b639 <|
  consChunk 288 0x80000000000001b379f65e187fffffffffffff3bd11c161f8000000000000222d9c48f2c <|
  consChunk 288 0x7fffffffffffff9079381a7480000000000000bb3b278d6e7ffffffffffffef97f364cc5 <|
  consChunk 288 0x80000000000000bca1b26b7d8000000000000085121b1a367fffffffffffff3ba8390b51 <|
  consChunk 288 0x8000000000000032fd9b7c5a7fffffffffffff8c589eed8e7ffffffffffffffaae10fd10 <|
  consChunk 288 0x80000000000000242b3e4ef87fffffffffffffca20faa1768000000000000056ce84a783 <|
  consChunk 288 0x8000000000000057d74ec16b800000000000000b788f49f18000000000000072cb094708 <|
  consChunk 288 0x800000047f27a08ad9174667800000054cc71eec62790f6f8000000000000010a33206fc <|
  consChunk 288 0x80000000a30eb69679ae0c51800000013a86684e6fa84d7d80000002c824f85cd62090e6 <|
  consChunk 288 0x8000000008bf576729048f0080000000500c1892df87122780000000756e06d4d09e8125 <|
  consChunk 288 0x800000000d1acad37638d7888000000018534ce04e5a3bcc80000000320d15a9515ff91b <|
  consChunk 288 0x80000000052dbc0dd57255c0800000000990ece90a082155800000000430be78ebef5a90 <|
  consChunk 288 0x80000000046dd578b30252bc800000000017b4d99d589b968000000007f5411f3fc61cc2 <|
  consChunk 288 0x8000000001de8289fced55ec8000000001f559dd7bdc86138000000000ef478500967ff1 <|
  consChunk 288 0x80000000002425c7b6e86c4a80000000037b95957d920a8080000000004efb3e53327706 <|
  consChunk 288 0x8000000000000002a98920bf80000000000fb72d0dde9bcc8000000001caed591df45499 <|
  0x8000000000092046ce69a7148000000000091ec710b860ea80000000000000000b998558

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7503` pass. -/
theorem node7503_first : firstCheck 7503 node7503 = true := by
  cega

/-- The fields `13` to `24` of the node `7503` pass. -/
theorem node7503_second : fieldsCheck 13 12 7503 node7503 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
