/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0422
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3472` to `3479` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3472` to `3479`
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

* `node3472` to `node3479`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3472_first`, `_second` to `node3479_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3472`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3472 : ℕ :=
  consChunk 288 0x80000000000008aad070630e8000000000000c3faf67e4ad7ffffffffffff32614c135c6 <|
  consChunk 288 0x800000000000039ed577fa0d7ffffffffffffc5aad7c00007ffffffffffffb006d201350 <|
  consChunk 288 0x7ffffffffffffdecdf87d81a8000000000000110d5de4f247ffffffffffffcfc017cf3b9 <|
  consChunk 288 0x80000000000000a42bfb17db7ffffffffffffed1da7b4979800000000000014e8efe4b0f <|
  consChunk 288 0x7fffffffffffff289b386a417fffffffffffff5a79c193ed8000000000000127d0e17db8 <|
  consChunk 288 0x7fffffffffffffe1197ab7eb80000000000000a59024d6ab8000000000000009122e1e61 <|
  consChunk 288 0x7fffffffffffffe69b7b29da80000000000000672d00fbad7fffffffffffff7592e0e2d2 <|
  consChunk 288 0x7fffffffffffff99cb52a2bb8000000000000011927dcc3e7fffffffffffff6b84160e0a <|
  consChunk 288 0x8000000518084a804c28423b80000005b3a5dd9ce45f096a7ffffffffffffff9fae8c07d <|
  consChunk 288 0x80000000aaa92a0a251cabf3800000013ff80f74264fa81d80000002f19d8b1c176d47f5 <|
  consChunk 288 0x80000000092d53ad841d70ce80000000569f09414f05ae328000000081438e4957600728 <|
  consChunk 288 0x800000000e721296cfc2a67d80000000190153bb256e59f480000000332d37d602b96251 <|
  consChunk 288 0x8000000005a282c6c1e163df800000000ac54e774f67304c80000000048f1eb6eaf00f10 <|
  consChunk 288 0x80000000046565a056496bce80000000001830b371e57e588000000007f00180ab176774 <|
  consChunk 288 0x80000000022257b4755cc3c5800000000260ef4bce032db58000000000e74f0766ebe1b3 <|
  consChunk 288 0x80000000002660b9f0b0b08a8000000003e6d8a29f449e78800000000052cc31a0f37e90 <|
  consChunk 288 0x800000000000000382cc7959800000000004fc9a0887c15f8000000001a523f10d45192f <|
  0x80000000000ca73f54383d6280000000000cae7062a88a0480000000000000000d8d1e4b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3472` pass. -/
theorem node3472_first : firstCheck 3472 node3472 = true := by
  cega

/-- The fields `13` to `24` of the node `3472` pass. -/
theorem node3472_second : fieldsCheck 13 12 3472 node3472 = true := by
  cega

/-- The stored value of the node `3473`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3473 : ℕ :=
  consChunk 288 0x80000000000008a8c5dc46e58000000000000c35216464a27ffffffffffff3317cb11a12 <|
  consChunk 288 0x800000000000039ba6b0c18c7ffffffffffffc5a96eb87a57ffffffffffffafdd06c1532 <|
  consChunk 288 0x7ffffffffffffdeadd57e4d18000000000000110859963577ffffffffffffcfd0e38677a <|
  consChunk 288 0x80000000000000a315d69ff97ffffffffffffed3cda7a202800000000000014f1be82072 <|
  consChunk 288 0x7fffffffffffff2746bcf6c97fffffffffffff5a7351218d8000000000000126cf343c41 <|
  consChunk 288 0x7fffffffffffffe01a99d3c880000000000000a61b1478d780000000000000082f58d98e <|
  consChunk 288 0x7fffffffffffffe558f825118000000000000065f1ae04477fffffffffffff75decb9b1b <|
  consChunk 288 0x7fffffffffffff9913e1c21880000000000000110b2d1fad7fffffffffffff6c5792704c <|
  consChunk 288 0x800000051c77569115cb7e2a80000005b75c0e37ecd4a1a57ffffffffffffff8f6868f83 <|
  consChunk 288 0x80000000ab9d47fb2fbd2380800000014224144ac1ded07580000002f5c6aaeca20e612a <|
  consChunk 288 0x80000000093c086ff57374ae800000005708327d855f23148000000081afe0f096fa42cd <|
  consChunk 288 0x800000000e76f2ab0a6c348c80000000192bf980766e2154800000003395c4d515fcb140 <|
  consChunk 288 0x8000000005aa48fc4504d289800000000ace266fb80eea5880000000049036c3cdc20a7e <|
  consChunk 288 0x8000000004703e92c112c31080000000001895e905dcd73880000000080408237bb3981c <|
  consChunk 288 0x800000000220ad61229f148b800000000261afb5468887f98000000000ea12bd7b8cd197 <|
  consChunk 288 0x800000000026f8cf3cf4d3728000000003e73615ce48088e800000000053ca6db58204a8 <|
  consChunk 288 0x8000000000000003725936a68000000000053f3aae4a93d28000000001ac73ee25715342 <|
  0x80000000000ca943ae66f3f780000000000cb061f426d30780000000000000000d679c71

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3473` pass. -/
theorem node3473_first : firstCheck 3473 node3473 = true := by
  cega

/-- The fields `13` to `24` of the node `3473` pass. -/
theorem node3473_second : fieldsCheck 13 12 3473 node3473 = true := by
  cega

/-- The stored value of the node `3474`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3474 : ℕ :=
  consChunk 288 0x80000000000008a6a47555628000000000000c2a913413997ffffffffffff33cecaa003b <|
  consChunk 288 0x80000000000003987af924cb7ffffffffffffc5a80bf82947ffffffffffffafb48da94f2 <|
  consChunk 288 0x7ffffffffffffde8e9bedb9280000000000001102ff9e13d7ffffffffffffcfe2a8ed176 <|
  consChunk 288 0x80000000000000a1ff4a74f67ffffffffffffed5b6e4c2e8800000000000014fb2114b0b <|
  consChunk 288 0x7fffffffffffff2601ce1de37fffffffffffff5a6d346dfb8000000000000125bfba784b <|
  consChunk 288 0x7fffffffffffffdf114abc5080000000000000a6a82d4cfd80000000000000075126abca <|
  consChunk 288 0x7fffffffffffffe41b1f176c8000000000000064c62fbc087fffffffffffff762ddaa81b <|
  consChunk 288 0x7fffffffffffff98683aba1780000000000000107696729a7fffffffffffff6d33835b2a <|
  consChunk 288 0x8000000520e00a644468f22e80000005bb09ee3cb163dff87ffffffffffffff7fe479e6a <|
  consChunk 288 0x80000000ac9221ea47f56745800000014451510bb2a52c2d80000002f9edf2d240a84eb6 <|
  consChunk 288 0x80000000094aa5c528f63d5b80000000577042d498fc6d5680000000821ba6cfeb9c30f2 <|
  consChunk 288 0x800000000e7bf4422900d07180000000195729d376fa3cfd8000000033fe874b07416e08 <|
  consChunk 288 0x8000000005b215605f672ad1800000000ad681f059d8d7c480000000049139a2e6fb765f <|
  consChunk 288 0x80000000047b4096d620bc5c80000000001900a448d20a78800000000817f6cde1240d40 <|
  consChunk 288 0x80000000021f2d47d844b9818000000002626cd424a844598000000000ecea6ec692085f <|
  consChunk 288 0x8000000000278e6b1ad530bb8000000003e74bb751c1c592800000000054cfcae85ad720 <|
  consChunk 288 0x80000000000000036233fe1f80000000000588e2865e946a8000000001b3bee8430ca7be <|
  0x80000000000cab3dc000306d80000000000cb2496717386280000000000000000d426ee6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3474` pass. -/
theorem node3474_first : firstCheck 3474 node3474 = true := by
  cega

/-- The fields `13` to `24` of the node `3474` pass. -/
theorem node3474_second : fieldsCheck 13 12 3474 node3474 = true := by
  cega

/-- The stored value of the node `3475`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3475 : ℕ :=
  consChunk 288 0x80000000000008a46bba56268000000000000c1ffdf672917ffffffffffff3486558100a <|
  consChunk 288 0x800000000000039551f197237ffffffffffffc5a6ba23ef47ffffffffffffaf8d6eaa7a2 <|
  consChunk 288 0x7ffffffffffffde7053dc829800000000000010fd4ece85f7ffffffffffffcff568f8155 <|
  consChunk 288 0x80000000000000a0e88438f87ffffffffffffed79643f3a7800000000000015050c2ef9b <|
  consChunk 288 0x7fffffffffffff24ccbc6df07fffffffffffff5a67732fcf8000000000000124a2c0d8c1 <|
  consChunk 288 0x7fffffffffffffddfe481e0780000000000000a736ea6894800000000000000677e5a1a5 <|
  consChunk 288 0x7fffffffffffffe2e25afa018000000000000063aa928ddb7fffffffffffff7680027c04 <|
  consChunk 288 0x7fffffffffffff97c8a62ec9800000000000000fd53140077fffffffffffff6e174b9fa6 <|
  consChunk 288 0x8000000525421cbee262b9f780000005beaf3d3f683ecf3e7ffffffffffffff7128f0f44 <|
  consChunk 288 0x80000000ad87ac23478d0b3d80000001467fac9a78d74c2a80000002fe132bf1e3b605bc <|
  consChunk 288 0x80000000095929dc2de859688000000057d72e2c391c6f6e800000008286d7343813565d <|
  consChunk 288 0x800000000e81181dd0a6454e800000001982e220bd4b9584800000003467743562891edd <|
  consChunk 288 0x8000000005b9e811445b6279800000000ade5f2e048c05f180000000049227e8e0476edb <|
  consChunk 288 0x8000000004866a81eac87caa80000000001970e77c8bd4b680000000082bc866e13a838b <|
  consChunk 288 0x80000000021dd81c3466a40280000000026326b5b4a59a388000000000efd65c98c6a89a <|
  consChunk 288 0x80000000002821c88b0d9eff8000000003e71b65fe6b89ce800000000055dc1185cbea84 <|
  consChunk 288 0x8000000000000003525b4d50800000000005d91c9d8ca81d8000000001bb01e7c40ee588 <|
  0x80000000000cad2d48d976c980000000000cb4267ae5f83a80000000000000000d1d9503

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3475` pass. -/
theorem node3475_first : firstCheck 3475 node3475 = true := by
  cega

/-- The fields `13` to `24` of the node `3475` pass. -/
theorem node3475_second : fieldsCheck 13 12 3475 node3475 = true := by
  cega

/-- The stored value of the node `3476`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3476 : ℕ :=
  consChunk 288 0x80000000000008a21af023a38000000000000c15668fadd67ffffffffffff353e79f3d5c <|
  consChunk 288 0x80000000000003922b10bc8c7ffffffffffffc5a586a57937ffffffffffffaf67b4d6e6c <|
  consChunk 288 0x7ffffffffffffde530726bf6800000000000010f7453b3907ffffffffffffd00926ceb62 <|
  consChunk 288 0x800000000000009fd1a2aa337ffffffffffffed96bef50de8000000000000150f72b0a7b <|
  consChunk 288 0x7fffffffffffff23a7e210b17fffffffffffff5a6217947d800000000000012378836837 <|
  consChunk 288 0x7fffffffffffffdce257cb1880000000000000a7c6be4d698000000000000005a3e59439 <|
  consChunk 288 0x7fffffffffffffe1af0f281d80000000000000629ecf2e537fffffffffffff76d539e107 <|
  consChunk 288 0x7fffffffffffff973568e28f800000000000000f277586807fffffffffffff6f02560b92 <|
  consChunk 288 0x80000005299d537b6e3dbcc580000005c24bcabdef72d6ff7ffffffffffffff633ba8ee5 <|
  consChunk 288 0x80000000ae7dddad29c7a86d8000000148af11e53a9c0c0480000003023628ac5b94d5b1 <|
  consChunk 288 0x80000000096793245571e00380000000583cea8f142845778000000082f16c247d5efcb9 <|
  consChunk 288 0x800000000e865f7ac9e490318000000019af207dea76b7068000000034d081c655aadee6 <|
  consChunk 288 0x8000000005c1c1288ece6e8b800000000ae5bcfce353b5778000000004930259956ff10a <|
  consChunk 288 0x800000000491bb3438b478d6800000000019e6b40d0dd1f180000000083f781007582e84 <|
  consChunk 288 0x80000000021cae94499ed062800000000263dd6609ba5bba8000000000f2d6d3e58e4441 <|
  consChunk 288 0x800000000028b3311f5043738000000003e6a73a3c01e3c6800000000056eef827af6ff1 <|
  consChunk 288 0x800000000000000342cdaa1b8000000000062f6ca43efe168000000001c239f5113499c6 <|
  0x80000000000caf120fbf9efe80000000000cb5f8f5f7de0e80000000000000000cf90e25

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3476` pass. -/
theorem node3476_first : firstCheck 3476 node3476 = true := by
  cega

/-- The fields `13` to `24` of the node `3476` pass. -/
theorem node3476_second : fieldsCheck 13 12 3476 node3476 = true := by
  cega

/-- The stored value of the node `3477`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3477 : ℕ :=
  consChunk 288 0x800000000000089fb149bc618000000000000c0ac9d22a6e7ffffffffffff35f7473fd44 <|
  consChunk 288 0x800000000000038f05c11bd47ffffffffffffc5a47faa4257ffffffffffffaf436c2c49e <|
  consChunk 288 0x7ffffffffffffde36bffa949800000000000010f0e0cc7e57ffffffffffffd01de62e292 <|
  consChunk 288 0x800000000000009ebabfc0c37ffffffffffffedb3819822e8000000000000151a4712fe0 <|
  consChunk 288 0x7fffffffffffff229396ff527fffffffffffff5a5d2daaab8000000000000122413b5108 <|
  consChunk 288 0x7fffffffffffffdbbe42113d80000000000000a8571a3c7c8000000000000004d57397a1 <|
  consChunk 288 0x7fffffffffffffe0819b04c28000000000000061a2d2f64e7fffffffffffff772d79274e <|
  consChunk 288 0x7fffffffffffff96aec0a676800000000000000e6ddf55c47fffffffffffff6ff410a4d5 <|
  consChunk 288 0x800000052df18beb1301f49b80000005c5df7e6d0c58ff5f7ffffffffffffff5621f0ea7 <|
  consChunk 288 0x80000000af74b269f969ddab800000014adf731f70e5ea93800000030656ca9155375dc8 <|
  consChunk 288 0x800000000975e078b4c6d8b28000000058a171976d89fb1d80000000835b64401b5cadcf <|
  consChunk 288 0x800000000e8bcc68e59f015d8000000019dbe439798d6559800000003539a863f0a4e4bb <|
  consChunk 288 0x8000000005c9a0b982d029ae800000000aec9b1b4b19b544800000000493ca06347444eb <|
  consChunk 288 0x80000000049d31ad34e74a8080000000001a620b50e7fe5a800000000853015df162c43c <|
  consChunk 288 0x80000000021bb178d05dcdbd80000000026490eefde4a73e8000000000f5ec36fad8a909 <|
  consChunk 288 0x80000000002942fbf1955e6c8000000003e5f18fe26e8eb7800000000058081ef514e888 <|
  consChunk 288 0x80000000000000033389a2898000000000068b516f8413a88000000001c96420994dfe67 <|
  0x80000000000cb0ebfeb4be0d80000000000cb7c0c1e826b780000000000000000cd4d9a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3477` pass. -/
theorem node3477_first : firstCheck 3477 node3477 = true := by
  cega

/-- The fields `13` to `24` of the node `3477` pass. -/
theorem node3477_second : fieldsCheck 13 12 3477 node3477 = true := by
  cega

/-- The stored value of the node `3478`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3478 : ℕ :=
  consChunk 288 0x800000000000089d2e1448828000000000000c0026ac6ab97ffffffffffff36b0cb017e4 <|
  consChunk 288 0x800000000000038be18134b87ffffffffffffc5a3b1f61797ffffffffffffaf209f2a325 <|
  consChunk 288 0x7ffffffffffffde1b874501b800000000000010ea1fdca027ffffffffffffd033a9ae721 <|
  consChunk 288 0x800000000000009da3fb5a0a7ffffffffffffedcfaec744d800000000000015257cc95a6 <|
  consChunk 288 0x7fffffffffffff2190247fc17fffffffffffff5a58c2733a8000000000000120fd2d5ba6 <|
  consChunk 288 0x7fffffffffffffda92c8c40280000000000000a8e776273180000000000000040cd57220 <|
  consChunk 288 0x7fffffffffffffdf5a5d8b358000000000000060b688c39b7fffffffffffff7788b8edac <|
  consChunk 288 0x7fffffffffffff9634e0d57b800000000000000da8f2540b7fffffffffffff70ebe752dc <|
  consChunk 288 0x80000005323ebe34245998fe80000005c96a5b56a0cf14df7ffffffffffffff49e058a09 <|
  consChunk 288 0x80000000b06c2c2ba9d90af8800000014d10cb6a7d3f9ce2800000030a750510aee4ebd7 <|
  consChunk 288 0x8000000009841134dd90b6f0800000005904c11bc9fcfb108000000083c4c3a1876aa693 <|
  consChunk 288 0x800000000e9161f28bf3f6f8800000001a092e24e1e720c78000000035a2e327fc54387c <|
  consChunk 288 0x8000000005d186d05c7fec8a800000000af2fa5342716659800000000494805b5ad2f391 <|
  consChunk 288 0x8000000004a8cd162a4dbd2a80000000001ae2ee52053d2980000000086660770446915c <|
  consChunk 288 0x80000000021ae1ad195f08108000000002654157d25d7d928000000000f917033cd015fb <|
  consChunk 288 0x800000000029d18bf61d5cf38000000003e4fd08f4e87a46800000000059270d0053de0e <|
  consChunk 288 0x8000000000000003248dcc93800000000006ec470854b0cd8000000001d07d88bdf9fabb <|
  0x80000000000cb2bb1d6984fc80000000000cb97de601dd0a80000000000000000cb0f6e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3478` pass. -/
theorem node3478_first : firstCheck 3478 node3478 = true := by
  cega

/-- The fields `13` to `24` of the node `3478` pass. -/
theorem node3478_second : fieldsCheck 13 12 3478 node3478 = true := by
  cega

/-- The stored value of the node `3479`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3479 : ℕ :=
  consChunk 288 0x800000000000089a90dd95058000000000000bf57c51629e7ffffffffffff376b0ece65c <|
  consChunk 288 0x8000000000000388bdff104a7ffffffffffffc5a327014bd7ffffffffffffaeff54b8d0e <|
  consChunk 288 0x7ffffffffffffde01635bb99800000000000010e301bda5f7ffffffffffffd04a71482d3 <|
  consChunk 288 0x800000000000009c8d8422d77ffffffffffffedeb47acd5e80000000000001531096ac4e <|
  consChunk 288 0x7fffffffffffff209dbaa1f67fffffffffffff5a54e2cc4a800000000000011facb60754 <|
  consChunk 288 0x7fffffffffffffd9609fd9e280000000000000a977578f7f80000000000000034a4613db <|
  consChunk 288 0x7fffffffffffffde39b7ff09800000000000005fd9e07df97fffffffffffff77e6f0c910 <|
  consChunk 288 0x7fffffffffffff95c7ef2205800000000000000cd93c64ee7fffffffffffff71e93f318d <|
  consChunk 288 0x800000053684fae0673e82ca80000005ccec7d099d2b394a7ffffffffffffff3e7a888dd <|
  consChunk 288 0x80000000b164527c73402f6a800000014f431e865ef9de1b800000030e90dc44d061e029 <|
  consChunk 288 0x800000000992252de9d52752800000005966daf507b791ef80000000842d9390c1083865 <|
  consChunk 288 0x800000000e97240aeb5b8482800000001a37008731e2b79c80000000360c2fc1834add49 <|
  consChunk 288 0x8000000005d97372d352f3cd800000000af8dc6af6a6fb3a800000000495271be49062d2 <|
  consChunk 288 0x8000000004b48cc0705c35ba80000000001b695c9914081680000000087992114e079ab0 <|
  consChunk 288 0x80000000021a402d4a16d2c8800000000265eea58818611c8000000000fc57d11e35b9d0 <|
  consChunk 288 0x80000000002a5f4df03f04478000000003e3cc8812fbb2a680000000005a4b30808c21d5 <|
  consChunk 288 0x800000000000000315d8c5fa80000000000751c80d4e67478000000001d7835cf9c9371e <|
  0x80000000000cb47f98b36d6f80000000000cbb308eb600db80000000000000000c8d6542

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3479` pass. -/
theorem node3479_first : firstCheck 3479 node3479 = true := by
  cega

/-- The fields `13` to `24` of the node `3479` pass. -/
theorem node3479_second : fieldsCheck 13 12 3479 node3479 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
