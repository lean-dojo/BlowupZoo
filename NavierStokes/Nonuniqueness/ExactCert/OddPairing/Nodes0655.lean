/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0643
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5240` to `5247` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5240` to `5247`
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

* `node5240` to `node5247`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5240_first`, `_second` to `node5247_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5240`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5240 : ℕ :=
  consChunk 288 0x8000000000000015a6aa274a80000000000000660d3032a77fffffffffffff5a59961498 <|
  consChunk 288 0x800000000000000fb0967ff07fffffffffffffe8e97d7fa27fffffffffffffe2a65c6b0b <|
  consChunk 288 0x7ffffffffffffff70b99487b800000000000000a114980ab7ffffffffffffff341e17fd6 <|
  consChunk 288 0x80000000000000049909ba6c7ffffffffffffffb7b98bdfe80000000000000094188cfd2 <|
  consChunk 288 0x7ffffffffffffffc708d47de7ffffffffffffffc867f257c8000000000000004824ac9da <|
  consChunk 288 0x7ffffffffffffffee77d837d800000000000000428f1c9097ffffffffffffffffe44a516 <|
  consChunk 288 0x7fffffffffffffff6e019cd5800000000000000270b56d2c7ffffffffffffffdf391d350 <|
  consChunk 288 0x7ffffffffffffffe39b979ff7fffffffffffffff78a5506d7ffffffffffffffd5e40f64e <|
  consChunk 288 0x80000000000ffd0ba129aed08000000001f191027b2997b67fffffffffffffffe6c0ec35 <|
  consChunk 288 0x8000000000000b8be389ee78800000000000b2323ec7035780000000000044d011457a61 <|
  consChunk 288 0x800000000000200f9f21ba738000000000000a51602dbb0b8000000000002dc24770d9c6 <|
  consChunk 288 0x80000000000005f4d0d05e76800000000000019e1b10ad5180000000000014891a4e6ce6 <|
  consChunk 288 0x80000000000000b58e2d1c9a80000000000000b7c80bb5848000000000000041218a760f <|
  consChunk 288 0x8000000000000086943a84d780000000000000037a82825880000000000001b929d3ec80 <|
  consChunk 288 0x8000000000000063428e12ab80000000000000c467d6a02b80000000000000178ca20066 <|
  consChunk 288 0x800000000000000e243e4efd80000000000000490d41c3128000000000000011e2922e18 <|
  consChunk 288 0x800000000000000bbb4b372f8000000000000006b3ccd22b80000000000000669bb636cc <|
  0x800000000000ccffc6fd054080000000000061913fa16c3f80000000000000004c23e8ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5240` pass. -/
theorem node5240_first : firstCheck 5240 node5240 = true := by
  cega

/-- The fields `13` to `24` of the node `5240` pass. -/
theorem node5240_second : fieldsCheck 13 12 5240 node5240 = true := by
  cega

/-- The stored value of the node `5241`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5241 : ℕ :=
  consChunk 288 0x800000000000001543239ba280000000000000641dcf56067fffffffffffff5cebf9edbb <|
  consChunk 288 0x800000000000000f649bbde67fffffffffffffe9561f77937fffffffffffffe333c70bc3 <|
  consChunk 288 0x7ffffffffffffff737cdeed68000000000000009e43a64127ffffffffffffff37fa18467 <|
  consChunk 288 0x800000000000000482ce081f7ffffffffffffffb9221956a800000000000000914f60249 <|
  consChunk 288 0x7ffffffffffffffc81fd72877ffffffffffffffc96a87d1480000000000000046c0cd5c9 <|
  consChunk 288 0x7ffffffffffffffeed6c7e78800000000000000414ee6f7c7ffffffffffffffffee6653f <|
  consChunk 288 0x7fffffffffffffff6ffdb8c3800000000000000264d7ff0b7ffffffffffffffdfd3325c6 <|
  consChunk 288 0x7ffffffffffffffe4220ef597fffffffffffffff7acc22367ffffffffffffffd6af77d3d <|
  consChunk 288 0x80000000000fd65dec08db838000000001ee2b58d2665d207fffffffffffffffe772e4e4 <|
  consChunk 288 0x8000000000000b5bb2d296e5800000000000afd651d45e0c80000000000044671e15a708 <|
  consChunk 288 0x8000000000001febe11bbd8b8000000000000a1ee57489c38000000000002d12d3dfadf8 <|
  consChunk 288 0x80000000000005e11f6b7b0f80000000000001949243ae098000000000001442ed4451a2 <|
  consChunk 288 0x80000000000000b1a0d44b5b80000000000000b390249e2b800000000000003f820e5b8e <|
  consChunk 288 0x800000000000008366ad5b1a80000000000000037072d7ff80000000000001b2da00c4a2 <|
  consChunk 288 0x8000000000000061c22e9e9780000000000000c12f85ed6b80000000000000170ecb7b30 <|
  consChunk 288 0x800000000000000df46018c580000000000000473b1b6de18000000000000011db91c9ab <|
  consChunk 288 0x800000000000000b8487e8ae800000000000000693ac963d800000000000006532ef67c3 <|
  0x800000000000cc9d7a28374c800000000000611b707b727380000000000000004bc02f61

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5241` pass. -/
theorem node5241_first : firstCheck 5241 node5241 = true := by
  cega

/-- The fields `13` to `24` of the node `5241` pass. -/
theorem node5241_second : fieldsCheck 13 12 5241 node5241 = true := by
  cega

/-- The stored value of the node `5242`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5242 : ℕ :=
  consChunk 288 0x8000000000000014e1b37887800000000000006238d368ac7fffffffffffff5f72c05896 <|
  consChunk 288 0x800000000000000f1a4552697fffffffffffffe9c078537c7fffffffffffffe3be33e8f8 <|
  consChunk 288 0x7ffffffffffffff76304dab88000000000000009b80ef13a7ffffffffffffff3bc09976b <|
  consChunk 288 0x80000000000000046d0fff777ffffffffffffffba825cea98000000000000008e95aa9cb <|
  consChunk 288 0x7ffffffffffffffc930a27077ffffffffffffffca67e6e698000000000000004564f1bf6 <|
  consChunk 288 0x7ffffffffffffffef332db1f80000000000000040159f2167fffffffffffffffff7defee <|
  consChunk 288 0x7fffffffffffffff71f6e9eb8000000000000002593c66837ffffffffffffffe06a21f84 <|
  consChunk 288 0x7ffffffffffffffe4a5cd8787fffffffffffffff7cec5a627ffffffffffffffd77668e2f <|
  consChunk 288 0x80000000000fb02cfd7e2ab78000000001eacc5a09ea73197fffffffffffffffe81e8861 <|
  consChunk 288 0x8000000000000b2df5fc2a4c800000000000ad869fa4bc3a8000000000004403164626e8 <|
  consChunk 288 0x8000000000001fc844b8a30780000000000009ee20ea865b8000000000002c67e43120e2 <|
  consChunk 288 0x80000000000005ce18d91194800000000000018b9a47ce5680000000000013feadf3523a <|
  consChunk 288 0x80000000000000adc6fd02cd80000000000000af95883938800000000000003dfc820538 <|
  consChunk 288 0x80000000000000805794761c80000000000000036674328580000000000001accfc37adc <|
  consChunk 288 0x8000000000000060596ea6b180000000000000be04850a9b80000000000000169cb7af40 <|
  consChunk 288 0x800000000000000dc43597a38000000000000045793f000a8000000000000011d52187e3 <|
  consChunk 288 0x800000000000000b4ee0c847800000000000000674839e7a8000000000000063d3521804 <|
  0x800000000000cc3b650b9f7a80000000000060a66dc0cc0f80000000000000004b5d43e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5242` pass. -/
theorem node5242_first : firstCheck 5242 node5242 = true := by
  cega

/-- The fields `13` to `24` of the node `5242` pass. -/
theorem node5242_second : fieldsCheck 13 12 5242 node5242 = true := by
  cega

/-- The stored value of the node `5243`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5243 : ℕ :=
  consChunk 288 0x800000000000001482e75b0c80000000000000605ea689657fffffffffffff61ed96db6c <|
  consChunk 288 0x800000000000000ed20955fc7fffffffffffffea28143b4b7fffffffffffffe445233b80 <|
  consChunk 288 0x7ffffffffffffff78cda03a580000000000000098cef5c077ffffffffffffff3f6b74087 <|
  consChunk 288 0x800000000000000457faa5177ffffffffffffffbbd5a612a8000000000000008bf09bd4a <|
  consChunk 288 0x7ffffffffffffffca37a77d67ffffffffffffffcb605fc3b80000000000000044149b904 <|
  consChunk 288 0x7ffffffffffffffef8abc6d98000000000000003ee4d12147ffffffffffffffffff34f81 <|
  consChunk 288 0x7fffffffffffffff7400a79f80000000000000024e0a83687ffffffffffffffe0fe343fe <|
  consChunk 288 0x7ffffffffffffffe52628f487fffffffffffffff7f1c67c57ffffffffffffffd837e6d24 <|
  consChunk 288 0x80000000000f8a5d88c261838000000001e774833b2182c57fffffffffffffffe8afb438 <|
  consChunk 288 0x8000000000000b0148d933cf800000000000ab3d06aea10780000000000043a28c0f467a <|
  consChunk 288 0x8000000000001fa52a2eb8cb80000000000009bd9261a2f98000000000002bbe8c9666fa <|
  consChunk 288 0x80000000000005bb247bcb078000000000000182b116c74680000000000013bacb32d94d <|
  consChunk 288 0x80000000000000aa01bfe02380000000000000ab962a8afa800000000000003c75e1c6e2 <|
  consChunk 288 0x800000000000007d4cfd89fb80000000000000035d0fb86880000000000001a6cc1ce4c2 <|
  consChunk 288 0x800000000000005ef2d3a21a80000000000000bae826b265800000000000001625dc365d <|
  consChunk 288 0x800000000000000d97172ac98000000000000043b968f83b8000000000000011cd7521d6 <|
  consChunk 288 0x800000000000000b1a4f659c800000000000000657dd354d8000000000000062790ca4b9 <|
  0x800000000000cbd969574b8180000000000060321510c24e80000000000000004afb3d42

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5243` pass. -/
theorem node5243_first : firstCheck 5243 node5243 = true := by
  cega

/-- The fields `13` to `24` of the node `5243` pass. -/
theorem node5243_second : fieldsCheck 13 12 5243 node5243 = true := by
  cega

/-- The stored value of the node `5244`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5244 : ℕ :=
  consChunk 288 0x80000000000000142721c44d800000000000005e8f83a0587fffffffffffff645c50d09c <|
  consChunk 288 0x800000000000000e8c380b537fffffffffffffea8ca32ec67fffffffffffffe4c83f461c <|
  consChunk 288 0x7ffffffffffffff7b50926b0800000000000000962f5f5087ffffffffffffff42f64fcda <|
  consChunk 288 0x800000000000000443ab53287ffffffffffffffbd18c51368000000000000008963e1d16 <|
  consChunk 288 0x7ffffffffffffffcb3283cb77ffffffffffffffcc54306af80000000000000042d25757e <|
  consChunk 288 0x7ffffffffffffffefdbc67528000000000000003dbd9759680000000000000000035eaa5 <|
  consChunk 288 0x7fffffffffffffff7629236f8000000000000002435cfb087ffffffffffffffe18f9c468 <|
  consChunk 288 0x7ffffffffffffffe5a2b80dd7fffffffffffffff816c138b7ffffffffffffffd8f335f90 <|
  consChunk 288 0x80000000000f64d98bc88ef98000000001e4243511805c067fffffffffffffffe918e1fc <|
  consChunk 288 0x8000000000000ad475d56d29800000000000a8f476ea6e3b8000000000004344201b359c <|
  consChunk 288 0x8000000000001f82e01e9441800000000000098bfbe24ac18000000000002b1458d7f080 <|
  consChunk 288 0x80000000000005a7bef7f9b18000000000000179678134ec8000000000001375f2c7e04c <|
  consChunk 288 0x80000000000000a65254e28280000000000000a75abb85e5800000000000003ad6d94df8 <|
  consChunk 288 0x800000000000007a3204c63c8000000000000003546e669580000000000001a09796e7a0 <|
  consChunk 288 0x800000000000005d7b0abf7b80000000000000b7dc19906780000000000000159c460203 <|
  consChunk 288 0x800000000000000d6f8cbb438000000000000041f0ca6b248000000000000011c2f82a46 <|
  consChunk 288 0x800000000000000ae6cd79cf80000000000000063ec3c73380000000000000612110c656 <|
  0x800000000000cb77903cdde28000000000005fbe665d78c480000000000000004a9a1797

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5244` pass. -/
theorem node5244_first : firstCheck 5244 node5244 = true := by
  cega

/-- The fields `13` to `24` of the node `5244` pass. -/
theorem node5244_second : fieldsCheck 13 12 5244 node5244 = true := by
  cega

/-- The stored value of the node `5245`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5245 : ℕ :=
  consChunk 288 0x8000000000000013ce825ad2800000000000005ccb5ee71b7fffffffffffff66befe8624 <|
  consChunk 288 0x800000000000000e48e9f99a7fffffffffffffeaee0d0a307fffffffffffffe54770fa32 <|
  consChunk 288 0x7ffffffffffffff7db7ca12880000000000000093a29bf487ffffffffffffff465fb403a <|
  consChunk 288 0x8000000000000004302b23417ffffffffffffffbe4ab1c3880000000000000086f0c84d7 <|
  consChunk 288 0x7ffffffffffffffcc2075f2b7ffffffffffffffcd437f69d800000000000000419f1bd5e <|
  consChunk 288 0x7fffffffffffffff025a4e028000000000000003ca04f3628000000000000000004005cd <|
  consChunk 288 0x7fffffffffffffff7875e13c8000000000000002393c5c557ffffffffffffffe21e746da <|
  consChunk 288 0x7ffffffffffffffe61b625977fffffffffffffff83e14f557ffffffffffffffd9a811f45 <|
  consChunk 288 0x80000000000f3f94a876ffe38000000001e0db9c9f0bbe747fffffffffffffffe9558291 <|
  consChunk 288 0x8000000000000aa6b7d1f001800000000000a6a9fe5acab180000000000042e6c4bd8ad3 <|
  consChunk 288 0x8000000000001f6191ab8af08000000000000958a68f19ef8000000000002a67d38c5725 <|
  consChunk 288 0x8000000000000593990a5826800000000000016f7bf7a980800000000000132f5cf86a8d <|
  consChunk 288 0x80000000000000a2b99f378b80000000000000a2c3df4da3800000000000003911e055ce <|
  consChunk 288 0x8000000000000076fb15c82480000000000000034cda8d3b800000000000019a0fc46f4b <|
  consChunk 288 0x800000000000005be5c27f3680000000000000b4e1cbd3d38000000000000014f87c5d0d <|
  consChunk 288 0x800000000000000d4f30bea0800000000000004019ef066d8000000000000011b505f349 <|
  consChunk 288 0x800000000000000ab454e659800000000000000629c210c2800000000000005fc9998b7f <|
  0x800000000000cb15f5d708358000000000005f4b75c6893b80000000000000004a39bf4c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5245` pass. -/
theorem node5245_first : firstCheck 5245 node5245 = true := by
  cega

/-- The fields `13` to `24` of the node `5245` pass. -/
theorem node5245_second : fieldsCheck 13 12 5245 node5245 = true := by
  cega

/-- The stored value of the node `5246`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5246 : ℕ :=
  consChunk 288 0x800000000000001378dd3d39800000000000005b11ddb8a87fffffffffffff6915f60600 <|
  consChunk 288 0x800000000000000e07f9ff1b7fffffffffffffeb4c78f14b7fffffffffffffe5c2e71690 <|
  consChunk 288 0x7ffffffffffffff800523dfd8000000000000009127cd74c7ffffffffffffff49a96f5a7 <|
  consChunk 288 0x80000000000000041d6cc7a77ffffffffffffffbf6cbe2f38000000000000008495e2599 <|
  consChunk 288 0x7ffffffffffffffcd027daed7ffffffffffffffce2e5af35800000000000000407a089a0 <|
  consChunk 288 0x7fffffffffffffff068e0ea88000000000000003b8c7af2080000000000000000017de94 <|
  consChunk 288 0x7fffffffffffffff7ae2664180000000000000022f9ddafd7ffffffffffffffe2aabee83 <|
  consChunk 288 0x7ffffffffffffffe6906187b7fffffffffffffff8677250f7ffffffffffffffda56c64f0 <|
  consChunk 288 0x80000000000f1a8e2c2738c18000000001dd9aa6a10975277fffffffffffffffe96a9144 <|
  consChunk 288 0x8000000000000a77d9b3f8fb800000000000a45d4e04ce328000000000004289deb0cb37 <|
  consChunk 288 0x8000000000001f413b9a6d868000000000000923844c16f080000000000029b8cb0393c3 <|
  consChunk 288 0x800000000000057ea7c74fcd8000000000000164e77f63c280000000000012e6f35ab2f7 <|
  consChunk 288 0x800000000000009f37d15ff6800000000000009dd0889fb7800000000000003726383f20 <|
  consChunk 288 0x8000000000000073a7c15a3c8000000000000003470267b980000000000001932e9663ff <|
  consChunk 288 0x800000000000005a3058128480000000000000b1f9de265c80000000000000143b595d30 <|
  consChunk 288 0x800000000000000d369cdb43800000000000003e355632968000000000000011a446372e <|
  consChunk 288 0x800000000000000a82dfb3f6800000000000000618ecf6fb800000000000005e7244d74a <|
  0x800000000000cab4885e8a018000000000005ed96d4ca3f0800000000000000049da0fdc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5246` pass. -/
theorem node5246_first : firstCheck 5246 node5246 = true := by
  cega

/-- The fields `13` to `24` of the node `5246` pass. -/
theorem node5246_second : fieldsCheck 13 12 5246 node5246 = true := by
  cega

/-- The stored value of the node `5247`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5247 : ℕ :=
  consChunk 288 0x800000000000001325c300198000000000000059625f526c7fffffffffffff6b61cbf764 <|
  consChunk 288 0x800000000000000dc90c88857fffffffffffffeba846c0737fffffffffffffe63b0e560d <|
  consChunk 288 0x7ffffffffffffff823d505988000000000000008ebcf06d77ffffffffffffff4cd844cac <|
  consChunk 288 0x80000000000000040b4f3bb97ffffffffffffffc0824ad61800000000000000824f4e846 <|
  consChunk 288 0x7ffffffffffffffcddb203107ffffffffffffffcf14bc9c68000000000000003f608f929 <|
  consChunk 288 0x7fffffffffffffff0a7182bd8000000000000003a80d5b6f7fffffffffffffffffce2ca1 <|
  consChunk 288 0x7fffffffffffffff7d6138ed80000000000000022665ec4e7ffffffffffffffe3346a58e <|
  consChunk 288 0x7ffffffffffffffe702340ec7fffffffffffffff891efc707ffffffffffffffdb00247a2 <|
  consChunk 288 0x80000000000ef5d06a3a76158000000001da60ffd40688b47fffffffffffffffe9653d36 <|
  consChunk 288 0x8000000000000a48302bbddf800000000000a210a20329cc800000000000422d45dd6558 <|
  consChunk 288 0x8000000000001f21aa8875a280000000000008ed276df63c800000000000290847846b2c <|
  consChunk 288 0x800000000000056922471dc18000000000000159d94d7e1c800000000000129d4a976813 <|
  consChunk 288 0x800000000000009bcc4ee4e980000000000000989b7034cb80000000000000351ed6aa7b <|
  consChunk 288 0x800000000000007041e845db800000000000000343a9f522800000000000018c099cfe61 <|
  consChunk 288 0x800000000000005861967be480000000000000af23dc81f080000000000000136cf48e68 <|
  consChunk 288 0x800000000000000d252c8be3800000000000003c48c6dd9b8000000000000011925f8951 <|
  consChunk 288 0x800000000000000a5268119280000000000000060bcb784a800000000000005d1be3ce74 <|
  0x800000000000ca5339e8c1488000000000005e680ba1b8ee8000000000000000497b3859

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5247` pass. -/
theorem node5247_first : firstCheck 5247 node5247 = true := by
  cega

/-- The fields `13` to `24` of the node `5247` pass. -/
theorem node5247_second : fieldsCheck 13 12 5247 node5247 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
