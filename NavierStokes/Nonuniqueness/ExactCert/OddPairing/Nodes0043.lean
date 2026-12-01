/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0031
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `344` to `351` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `344` to `351`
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

* `node0344` to `node0351`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0344_first`, `_second` to `node0351_first`, `_second`: the two tests of a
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

/-- The stored value of the node `344`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0344 : ℕ :=
  consChunk 288 0x8000000000000001ddd3716e8000000000000012571bb1487fffffffffffffe52448c1ce <|
  consChunk 288 0x7ffffffffffffffcba9ebdc2800000000000000725df3a278000000000000006319d5bde <|
  consChunk 288 0x7ffffffffffffffc02228dfe80000000000000011bc6d6447ffffffffffffffeba8f6069 <|
  consChunk 288 0x7fffffffffffffff4323c2f87fffffffffffffff0f0d6b35800000000000000322734b00 <|
  consChunk 288 0x8000000000000002b0f68d3680000000000000002399308d7ffffffffffffffeb3b0e346 <|
  consChunk 288 0x80000000000000008606b1027ffffffffffffffd76cf6ba57ffffffffffffffed8dfd408 <|
  consChunk 288 0x7fffffffffffffff51ab6c5480000000000000007cabebe28000000000000000bc281156 <|
  consChunk 288 0x7ffffffffffffffdc54ba4517fffffffffffffff9aeb30667ffffffffffffffd489a86a9 <|
  consChunk 288 0x8000000001ac908c172a651b80000000045504ededc65efd80000000000000001dae316f <|
  consChunk 288 0x8000000000842509f539662e8000000000a997fa0761b3fe8000000000113f5dd43ebe57 <|
  consChunk 288 0x800000000005b1b4b96cbb9980000000002847f7d88801e680000000000bfb80151fe713 <|
  consChunk 288 0x800000000007615882b4f99f80000000001263faccd04d2780000000004957e26edcf7d2 <|
  consChunk 288 0x800000000014226e63dc895080000000002573be585cd30c80000000000796179e803515 <|
  consChunk 288 0x800000000006fcaa6e24ec448000000000143766049f788880000000000e61799c1ad0d7 <|
  consChunk 288 0x8000000000089d32f38efbc880000000000c2d8a7813d10e80000000000384ebafd9fb9e <|
  consChunk 288 0x800000000009f35202142d2280000000000c73e26feb65b980000000001bdcc621607838 <|
  consChunk 288 0x800000000000000029c13d2b800000000002ab8f91f7d8f18000000000077b54f5cbb5d3 <|
  0x80000000000071de7345069080000000000071b9bdad76af8000000000000000030a8cd2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `344` pass. -/
theorem node0344_first : firstCheck 344 node0344 = true := by
  cega

/-- The fields `13` to `24` of the node `344` pass. -/
theorem node0344_second : fieldsCheck 13 12 344 node0344 = true := by
  cega

/-- The stored value of the node `345`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0345 : ℕ :=
  consChunk 288 0x8000000000000001cbb639268000000000000011c9b264c27fffffffffffffe5f1dfe832 <|
  consChunk 288 0x7ffffffffffffffce15a499c8000000000000006ddebea538000000000000005f74ec0e6 <|
  consChunk 288 0x7ffffffffffffffc28b9cc4e8000000000000001158d1aae7ffffffffffffffec264b7c8 <|
  consChunk 288 0x7fffffffffffffff4721f0fc7fffffffffffffff187b1512800000000000000301353d95 <|
  consChunk 288 0x80000000000000029bf6489180000000000000003c30a6737ffffffffffffffec5512115 <|
  consChunk 288 0x800000000000000080376cec7ffffffffffffffd8d1e56957ffffffffffffffecc5ec4c1 <|
  consChunk 288 0x7fffffffffffffff3d43aa2a800000000000000080ce64b78000000000000000a32cc2cf <|
  consChunk 288 0x7ffffffffffffffddf93ec8a7fffffffffffffff8fd2c25c7ffffffffffffffd50db9b80 <|
  consChunk 288 0x8000000001a981d7673111828000000004563173460dc63880000000000000001b8b27b4 <|
  consChunk 288 0x8000000000829aef5fcbc3058000000000ab5a0138309641800000000011c87815962b39 <|
  consChunk 288 0x800000000005da02df384b30800000000029d183642bccd580000000000b3618d33bb596 <|
  consChunk 288 0x800000000008019a172998ef8000000000113a3c91013a018000000000490281009599df <|
  consChunk 288 0x800000000014058551bff0a3800000000025c73fd134d652800000000008026aa5d5ca64 <|
  consChunk 288 0x800000000006ba9cb8cb296c800000000013856885d4cdab80000000000de92762ff18d0 <|
  consChunk 288 0x80000000000947c6f46c269280000000000c37a89ebe395b800000000003f584680deebe <|
  consChunk 288 0x800000000009550805294d3780000000000c8c7429ac327c80000000001bc7ea1aee23de <|
  consChunk 288 0x80000000000000002a0208bb800000000002d3a4ec47ba58800000000006fbe8fc102073 <|
  0x800000000000721d8c4cac3080000000000071f5afc3e93f8000000000000000030c785e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `345` pass. -/
theorem node0345_first : firstCheck 345 node0345 = true := by
  cega

/-- The fields `13` to `24` of the node `345` pass. -/
theorem node0345_second : fieldsCheck 13 12 345 node0345 = true := by
  cega

/-- The stored value of the node `346`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0346 : ℕ :=
  consChunk 288 0x8000000000000001bc582f5880000000000000113cd93f217fffffffffffffe6c0cb9640 <|
  consChunk 288 0x7ffffffffffffffd0703a32980000000000000069523a6b68000000000000005ba73ece8 <|
  consChunk 288 0x7ffffffffffffffc4fb2a34180000000000000010ed36c967ffffffffffffffecbc8eb80 <|
  consChunk 288 0x7fffffffffffffff4c8b664a7fffffffffffffff1fe214968000000000000002e16406bb <|
  consChunk 288 0x800000000000000286c91cb3800000000000000054b205117ffffffffffffffed842dde0 <|
  consChunk 288 0x80000000000000007bed830f7ffffffffffffffda32bb29c7ffffffffffffffec0b8eb31 <|
  consChunk 288 0x7fffffffffffffff28c6f40780000000000000008355864a80000000000000008a0238be <|
  consChunk 288 0x7ffffffffffffffdf954e63b7fffffffffffffff858d42a27ffffffffffffffd59f7e6ae <|
  consChunk 288 0x8000000001a66fe1deaccfc38000000004575749bc3c42f280000000000000001817fa45 <|
  consChunk 288 0x80000000008108c45fc518de8000000000ad15ea38df62288000000000125cb6d49f8c5b <|
  consChunk 288 0x800000000006019769d5e2b680000000002b5cf0a1917c4280000000000a7ec153a3fcc1 <|
  consChunk 288 0x800000000008ac5423323f5e80000000001018fa24e238be8000000000489c6b3e2b5f13 <|
  consChunk 288 0x800000000013e81003475b088000000000260c337559bafa8000000000086f74878167dd <|
  consChunk 288 0x8000000000067a726c08c250800000000012d617eac501d680000000000d6d1706a1cc4b <|
  consChunk 288 0x800000000009f225b1dae8b680000000000c422ed3310da4800000000004741f51904d9e <|
  consChunk 288 0x800000000008b84d5554472f80000000000c9ca8c34bc11080000000001ba77ee4b007b7 <|
  consChunk 288 0x80000000000000002a449a5d80000000000306b8e4c8e8cd8000000000067f82486b1458 <|
  0x800000000000725c2c8f237a8000000000007231216a521c8000000000000000030e5b7f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `346` pass. -/
theorem node0346_first : firstCheck 346 node0346 = true := by
  cega

/-- The fields `13` to `24` of the node `346` pass. -/
theorem node0346_second : fieldsCheck 13 12 346 node0346 = true := by
  cega

/-- The stored value of the node `347`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0347 : ℕ :=
  consChunk 288 0x8000000000000001af3c083e8000000000000010b009ed8f7fffffffffffffe791923146 <|
  consChunk 288 0x7ffffffffffffffd2b361b0f80000000000000064bf5324f80000000000000057b7fb9ad <|
  consChunk 288 0x7ffffffffffffffc773f195f8000000000000001078222177ffffffffffffffed706014d <|
  consChunk 288 0x7fffffffffffffff5341b29d7fffffffffffffff2569c0b58000000000000002c2d9e62b <|
  consChunk 288 0x800000000000000271a5b9cd80000000000000006d1fc84f7ffffffffffffffeec50bf0d <|
  consChunk 288 0x800000000000000079451e997ffffffffffffffdb8d53b397ffffffffffffffeb601ae23 <|
  consChunk 288 0x7fffffffffffffff1440dbde80000000000000008434f0eb800000000000000070b53c69 <|
  consChunk 288 0x7ffffffffffffffe12858a8c7fffffffffffffff7c29051b7ffffffffffffffd63eaa38c <|
  consChunk 288 0x8000000001a3580c96b77ad580000000045871d5280410ee80000000000000001351dc97 <|
  consChunk 288 0x80000000007f7071e34600b68000000000aecdcb6aa04ffc800000000012fd1a9a541ca4 <|
  consChunk 288 0x80000000000628448553df4780000000002ce8b91d4ac962800000000009d5c72102ab82 <|
  consChunk 288 0x800000000009614ed76458b380000000000f008f915b511d80000000004824c0d50de7c8 <|
  consChunk 288 0x800000000013ca111848c6db80000000002642d645d98f6d800000000008dcf17cfc5df5 <|
  consChunk 288 0x8000000000063c66a6ae7da28000000000122a02cdf5537d80000000000cee2c57b6c79b <|
  consChunk 288 0x80000000000a9b04786e399380000000000c4d132c8f598b80000000000500478ec7812c <|
  consChunk 288 0x8000000000081e06ae2a3ec180000000000ca484f0c2b1bc80000000001b7b83e7b1f2df <|
  consChunk 288 0x80000000000000002a88fd4e80000000000344b1ccc42b7c80000000000606d49e5a46d8 <|
  0x8000000000007299f96678d7800000000000726bb7f0d9ff80000000000000000310361a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `347` pass. -/
theorem node0347_first : firstCheck 347 node0347 = true := by
  cega

/-- The fields `13` to `24` of the node `347` pass. -/
theorem node0347_second : fieldsCheck 13 12 347 node0347 = true := by
  cega

/-- The stored value of the node `348`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0348 : ℕ :=
  consChunk 288 0x8000000000000001a3d5e79d800000000000001022aebdd07fffffffffffffe864c8e836 <|
  consChunk 288 0x7ffffffffffffffd4d837971800000000000000602da465380000000000000053af1884b <|
  consChunk 288 0x7ffffffffffffffc9f98045a8000000000000000ff7ef2cc7ffffffffffffffee46da6d5 <|
  consChunk 288 0x7fffffffffffffff5b2303657fffffffffffffff293ecb978000000000000002a56ae110 <|
  consChunk 288 0x80000000000000025cc631538000000000000000857d3e4b7fffffffffffffff0140ea71 <|
  consChunk 288 0x8000000000000000785b4e167ffffffffffffffdcdf6b4507ffffffffffffffeac4ce388 <|
  consChunk 288 0x7ffffffffffffffeffbcf9898000000000000000835f61fa800000000000000057539887 <|
  consChunk 288 0x7ffffffffffffffe2b1f2d997fffffffffffffff73b373e47ffffffffffffffd6eb084f0 <|
  consChunk 288 0x8000000001a038c265b704608000000004597e176ff7f1e880000000000000000d37a886 <|
  consChunk 288 0x80000000007dd35025d69f738000000000b0830d7f4d8fdb800000000013aa76f9ddf16b <|
  consChunk 288 0x8000000000064de5602978c380000000002e7393d14a9beb8000000000093b5148d96d91 <|
  consChunk 288 0x80000000000a20418e97a4f580000000000df18084ef69ac8000000000479b04e2baa3d6 <|
  consChunk 288 0x800000000013ab8b0b9adb4a8000000000266b4afde473188000000000094a94799ad4f5 <|
  consChunk 288 0x80000000000600ac01e0426580000000001181a8b6ffc24980000000000c6d39f99c2aa1 <|
  consChunk 288 0x80000000000b4124feb979c480000000000c584ba8e8aa448000000000059975df37ab3c <|
  consChunk 288 0x800000000007871effb2cba080000000000ca422adcc2fb380000000001b44101af9c2a1 <|
  consChunk 288 0x80000000000000002acf3cfe8000000000038d642db5e59e800000000005928c4604fcb7 <|
  0x80000000000072d6c06baddf80000000000072a540e699d0800000000000000003120814

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `348` pass. -/
theorem node0348_first : firstCheck 348 node0348 = true := by
  cega

/-- The fields `13` to `24` of the node `348` pass. -/
theorem node0348_second : fieldsCheck 13 12 348 node0348 = true := by
  cega

/-- The stored value of the node `349`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0349 : ℕ :=
  consChunk 288 0x800000000000000199ab0e20800000000000000f9444159d7fffffffffffffe93af3962d <|
  consChunk 288 0x7ffffffffffffffd6d89640f8000000000000005ba3fbacd8000000000000004f93a3286 <|
  consChunk 288 0x7ffffffffffffffcc8ed112f8000000000000000f6b336337ffffffffffffffef4473944 <|
  consChunk 288 0x7fffffffffffffff641081557fffffffffffffff2b88d40d800000000000000288f22f3c <|
  consChunk 288 0x80000000000000024860538a80000000000000009dccf1ee7fffffffffffffff16ddb2f9 <|
  consChunk 288 0x8000000000000000794954527ffffffffffffffde26f4ffe7ffffffffffffffea3acf839 <|
  consChunk 288 0x7ffffffffffffffeeb4821e2800000000000000080cbf57180000000000000003dea3305 <|
  consChunk 288 0x7ffffffffffffffe431a77b17fffffffffffffff6c3a82db7ffffffffffffffd7a438555 <|
  consChunk 288 0x80000000019d11d2bf7587f280000000045a7b598802974b800000000000000005c8aabd <|
  consChunk 288 0x80000000007c31ee596f80fd8000000000b2360fa7743ed1800000000014653d01d0a2f5 <|
  consChunk 288 0x8000000000067262ca2abc4680000000002ffca171fef28b800000000008af6756c236fb <|
  consChunk 288 0x80000000000ae8c34494283780000000000cec7e0ac3975d800000000046ff44e75bca8c <|
  consChunk 288 0x8000000000138c801f031ae78000000000268586124a45fb800000000009b8016c0b5f60 <|
  consChunk 288 0x800000000005c76d88a8cec7800000000010dd75a10f3c3080000000000beafcb15a6861 <|
  consChunk 288 0x80000000000be35ed43e927680000000000c63ce21af26af8000000000063f1771910985 <|
  consChunk 288 0x800000000006f4869eca8d8580000000000c9bb3c4031be980000000001b0155eabb21a9 <|
  consChunk 288 0x80000000000000002b176512800000000003e09143ad89f2800000000005234d29a23b3d <|
  0x8000000000007312889a2bf180000000000072ddc33d12ca80000000000000000313d150

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `349` pass. -/
theorem node0349_first : firstCheck 349 node0349 = true := by
  cega

/-- The fields `13` to `24` of the node `349` pass. -/
theorem node0349_second : fieldsCheck 13 12 349 node0349 = true := by
  cega

/-- The stored value of the node `350`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0350 : ℕ :=
  consChunk 288 0x8000000000000001906de74d800000000000000f0476188b7fffffffffffffea14684fea <|
  consChunk 288 0x7ffffffffffffffd8b044d9e800000000000000572706c9f8000000000000004b6a41558 <|
  consChunk 288 0x7ffffffffffffffcf356a6f78000000000000000ed1168287fffffffffffffff06bfe0a7 <|
  consChunk 288 0x7fffffffffffffff6df3ef607fffffffffffffff2c612f0180000000000000026d5e17a1 <|
  consChunk 288 0x8000000000000002349ef0088000000000000000b60f3fd97fffffffffffffff2cfd4293 <|
  consChunk 288 0x80000000000000007c2087f77ffffffffffffffdf62676467ffffffffffffffe9c315241 <|
  consChunk 288 0x7ffffffffffffffed6f1731c80000000000000007c7ac849800000000000000024835a63 <|
  consChunk 288 0x7ffffffffffffffe5a6cb78b7fffffffffffffff65cdf14b7ffffffffffffffd86973473 <|
  consChunk 288 0x800000000199e47e48ee6e4680000000045b6b54afa08bf87ffffffffffffffffd039737 <|
  consChunk 288 0x80000000007a8c088ba92ac98000000000b3e6075948caba8000000000152d5b6310ff1f <|
  consChunk 288 0x80000000000695b4edf7af968000000000318381d8aff822800000000008320001d8b117 <|
  consChunk 288 0x80000000000bba403a42e33d80000000000bf25ffa149d1a80000000004652224325a375 <|
  consChunk 288 0x8000000000136cf2685e96bb80000000002691474b6b74df80000000000a24cae602a1e1 <|
  consChunk 288 0x80000000000590d0a29790328000000000103dc1396db9cf80000000000b681d08e2ab4c <|
  consChunk 288 0x80000000000c80a55125826980000000000c6f9047f209e0800000000006f093eace7694 <|
  consChunk 288 0x8000000000066730570d71c880000000000c8b8210704a2e80000000001ab3a3b258f5bc <|
  consChunk 288 0x80000000000000002b6181668000000000043de5843113f9800000000004b9b13b969722 <|
  0x800000000000734d7a8edd088000000000007315678749e58000000000000000031591b4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `350` pass. -/
theorem node0350_first : firstCheck 350 node0350 = true := by
  cega

/-- The fields `13` to `24` of the node `350` pass. -/
theorem node0350_second : fieldsCheck 13 12 350 node0350 = true := by
  cega

/-- The stored value of the node `351`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0351 : ℕ :=
  consChunk 288 0x800000000000000188106099800000000000000e73340bef7fffffffffffffeaf13cc9c4 <|
  consChunk 288 0x7ffffffffffffffda5dbd33280000000000000052b87750580000000000000047343682a <|
  consChunk 288 0x7ffffffffffffffd1eccb42b8000000000000000e298c1347fffffffffffffff1be03120 <|
  consChunk 288 0x7fffffffffffffff78c353cc7fffffffffffffff2bcce854800000000000000252b7a8dd <|
  consChunk 288 0x8000000000000002219d6cf58000000000000000ce4165567fffffffffffffff438699e1 <|
  consChunk 288 0x800000000000000080e7a4c17ffffffffffffffe090ee6847ffffffffffffffe95e5451d <|
  consChunk 288 0x7ffffffffffffffec2cafacd80000000000000007677f97780000000000000000b25a56e <|
  consChunk 288 0x7ffffffffffffffe7106264c7fffffffffffffff608010f17ffffffffffffffd939653b7 <|
  consChunk 288 0x800000000196b3321ca6199c80000000045c51d217165dcb7ffffffffffffffff2e5e180 <|
  consChunk 288 0x800000000078e0ac6731b7218000000000b591221ed16a3d800000000016023b5e74fe62 <|
  consChunk 288 0x800000000006b7e1aa54b0ea800000000033084cbf6bc9df800000000007c3125b8be34c <|
  consChunk 288 0x80000000000c93f7ba5c81bf80000000000b041454f0caaa80000000004594bc3a76af9d <|
  consChunk 288 0x8000000000134ce3fc77eb008000000000268e224e9e9a2980000000000a9073ee84e079 <|
  consChunk 288 0x8000000000055cf74476e0f180000000000fa2d1b6bb883680000000000ae536403d936b <|
  consChunk 288 0x80000000000d1808c5f4d95180000000000c7b87a7f2dd1b800000000007ad50e5dba9df <|
  consChunk 288 0x800000000005e00cd90fe4ae80000000000c73ed5e822a3480000000001a5b60a76d1f68 <|
  consChunk 288 0x80000000000000002bad9e11800000000004a4f7bc728d1080000000000456465d2fcb9f <|
  0x8000000000007387e2eb2be3800000000000734c7a5cc734800000000000000003174925

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `351` pass. -/
theorem node0351_first : firstCheck 351 node0351 = true := by
  cega

/-- The fields `13` to `24` of the node `351` pass. -/
theorem node0351_second : fieldsCheck 13 12 351 node0351 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
