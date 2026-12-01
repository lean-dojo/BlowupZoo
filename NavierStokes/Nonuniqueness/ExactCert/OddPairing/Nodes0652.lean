/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0640
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5216` to `5223` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5216` to `5223`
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

* `node5216` to `node5223`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5216_first`, `_second` to `node5223_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5216`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5216 : ℕ :=
  consChunk 288 0x80000000000000220728cba780000000000000a21d8668cf7fffffffffffff0b8a0f5e42 <|
  consChunk 288 0x800000000000001840e3039e7fffffffffffffdb68f2a76e7fffffffffffffd213c27b1d <|
  consChunk 288 0x7ffffffffffffff22f805f1d800000000000000ecc7e9fea7fffffffffffffeb4c7253c9 <|
  consChunk 288 0x8000000000000007395d23c47ffffffffffffff96aee21d1800000000000000ef452d362 <|
  consChunk 288 0x7ffffffffffffffb1db0c3157ffffffffffffffa773b33918000000000000007ad68f54a <|
  consChunk 288 0x7ffffffffffffffddd52ee2a8000000000000006e4061c897ffffffffffffffff0ab97c5 <|
  consChunk 288 0x7fffffffffffffff6e273470800000000000000333adbff27ffffffffffffffca2dcd7cc <|
  consChunk 288 0x7ffffffffffffffd94ff89b37fffffffffffffff1c5d104f7ffffffffffffffb6f308654 <|
  consChunk 288 0x8000000000143557d41411a980000000024ace2152ac7eef80000000000000002149ea87 <|
  consChunk 288 0x800000000000143ba94a8f86800000000000f9785235f89e800000000000558ca3c436b2 <|
  consChunk 288 0x80000000000024ffac16c6088000000000001361fc4faacb800000000000434c1b5cc623 <|
  consChunk 288 0x800000000000089eac145f8780000000000003f8436bf8768000000000001d3d2915cf72 <|
  consChunk 288 0x800000000000013b112c67d78000000000000280f97974d78000000000000089f70b111f <|
  consChunk 288 0x8000000000000162f2a7a4ee8000000000000004dc53c4b8800000000000033567470d44 <|
  consChunk 288 0x800000000000013fd4c28208800000000000013b0743d93d80000000000000ae1990aed6 <|
  consChunk 288 0x8000000000000012ec271f888000000000000116b880fac98000000000000043b1ba5ca6 <|
  consChunk 288 0x80000000000000127932fe97800000000000003b9683e65980000000000000ca7e3e5286 <|
  0x800000000000d72863ce81bd8000000000006e5acaab0e76800000000000000055f9a7fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5216` pass. -/
theorem node5216_first : firstCheck 5216 node5216 = true := by
  cega

/-- The fields `13` to `24` of the node `5216` pass. -/
theorem node5216_second : fieldsCheck 13 12 5216 node5216 = true := by
  cega

/-- The stored value of the node `5217`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5217 : ℕ :=
  consChunk 288 0x8000000000000021551c144b800000000000009efc360f8a7fffffffffffff0fa8469025 <|
  consChunk 288 0x8000000000000017d36c20707fffffffffffffdc28619ba87fffffffffffffd2ed1db699 <|
  consChunk 288 0x7ffffffffffffff26d1e5029800000000000000e96376e6c7fffffffffffffebc2fa000c <|
  consChunk 288 0x800000000000000714a552ab7ffffffffffffff97f65989e800000000000000e9f4b9319 <|
  consChunk 288 0x7ffffffffffffffb25f4ad477ffffffffffffffa94075937800000000000000779365987 <|
  consChunk 288 0x7ffffffffffffffdf1af3cde8000000000000006b997891c7ffffffffffffffff27d9c80 <|
  consChunk 288 0x7fffffffffffffff697fc748800000000000000331b4ab837ffffffffffffffcb64b2bd7 <|
  consChunk 288 0x7ffffffffffffffd987bdecc7fffffffffffffff21b5a84d7ffffffffffffffb8fa1b8ca <|
  consChunk 288 0x800000000014038a79780641800000000246c610810535ea80000000000000001ae5249a <|
  consChunk 288 0x80000000000013ab7a753dd8800000000000f6297fa4493a800000000000547e9a0cdc88 <|
  consChunk 288 0x80000000000024a37b6c060c80000000000012c5bcdd8ec5800000000000424f72ba42d5 <|
  consChunk 288 0x800000000000087b75a0f5e380000000000003c904533f8d8000000000001cda34d4af0d <|
  consChunk 288 0x80000000000001332fc30e78800000000000025244b62f4c8000000000000085fc3a5b70 <|
  consChunk 288 0x800000000000014f12c69ed88000000000000004abf143838000000000000312806108c8 <|
  consChunk 288 0x80000000000001250a7a202e800000000000013351d3d335800000000000009be9bef2e2 <|
  consChunk 288 0x8000000000000012733f0db180000000000001007b07a949800000000000003cc7063a0f <|
  consChunk 288 0x80000000000000121e3988ca8000000000000034947594fa80000000000000bff4211cd6 <|
  0x800000000000d6b24458e0698000000000006dc2879fd372800000000000000055894c25

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5217` pass. -/
theorem node5217_first : firstCheck 5217 node5217 = true := by
  cega

/-- The fields `13` to `24` of the node `5217` pass. -/
theorem node5217_second : fieldsCheck 13 12 5217 node5217 = true := by
  cega

/-- The stored value of the node `5218`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5218 : ℕ :=
  consChunk 288 0x8000000000000020a982f2e1800000000000009bec8dd95d7fffffffffffff13aed75dbb <|
  consChunk 288 0x800000000000001768d2cfa57fffffffffffffdce186565e7fffffffffffffd3c12c9366 <|
  consChunk 288 0x7ffffffffffffff2a8df10c4800000000000000e609764e97fffffffffffffec34d68acd <|
  consChunk 288 0x8000000000000006f158db687ffffffffffffff99380d9ac800000000000000e4dc10999 <|
  consChunk 288 0x7ffffffffffffffb2e76b6b67ffffffffffffffab01f426e80000000000000074798f6f3 <|
  consChunk 288 0x7ffffffffffffffe04aab55e800000000000000690e580607ffffffffffffffff3e7539d <|
  consChunk 288 0x7fffffffffffffff6595317380000000000000032f5a564f7ffffffffffffffcc92edcc0 <|
  consChunk 288 0x7ffffffffffffffd9c49de667fffffffffffffff2713cff87ffffffffffffffbae9a3c86 <|
  consChunk 288 0x800000000013d1e714c4a6f9800000000242c604a1b0c1f4800000000000000014bc1b7b <|
  consChunk 288 0x800000000000131ea009755e800000000000f2d4891c7d43800000000000537898a6377f <|
  consChunk 288 0x800000000000244d646d02bb800000000000122df2462b76800000000000414e86648986 <|
  consChunk 288 0x800000000000085838962a9a800000000000039b91a759548000000000001c746b4fc671 <|
  consChunk 288 0x800000000000012b9968add08000000000000226c28fa7078000000000000081eb74a4db <|
  consChunk 288 0x800000000000013c74a0b0548000000000000004825d82f680000000000002f2348dd216 <|
  consChunk 288 0x800000000000010cd3690672800000000000012bf544fc78800000000000008b3317c358 <|
  consChunk 288 0x80000000000000120cfa85aa80000000000000ec03fb9ff8800000000000003688c3b32e <|
  consChunk 288 0x8000000000000011c5364bd7800000000000002e484dd86080000000000000b659813618 <|
  0x800000000000d63ce5ba2bcc8000000000006d2b7d24f4da80000000000000005519dc0d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5218` pass. -/
theorem node5218_first : firstCheck 5218 node5218 = true := by
  cega

/-- The fields `13` to `24` of the node `5218` pass. -/
theorem node5218_second : fieldsCheck 13 12 5218 node5218 = true := by
  cega

/-- The stored value of the node `5219`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5219 : ℕ :=
  consChunk 288 0x8000000000000020041fefb88000000000000098ee255b557fffffffffffff179e6b1094 <|
  consChunk 288 0x80000000000000170100c9d17fffffffffffffdd9497c3dc7fffffffffffffd4901249a6 <|
  consChunk 288 0x7ffffffffffffff2e2d3ad9a800000000000000e2b9a671c7fffffffffffffeca231f95e <|
  consChunk 288 0x8000000000000006cf66399d7ffffffffffffff9a742d5ae800000000000000dff9310d2 <|
  consChunk 288 0x7ffffffffffffffb3735f8c57ffffffffffffffacb87e96f8000000000000007187a779a <|
  consChunk 288 0x7ffffffffffffffe1651babd800000000000000669e053b07ffffffffffffffff4efdfaf <|
  consChunk 288 0x7fffffffffffffff625f847480000000000000032ca03a6a7ffffffffffffffcdb8ae404 <|
  consChunk 288 0x7ffffffffffffffda066d9017fffffffffffffff2c763f587ffffffffffffffbcc25f72e <|
  consChunk 288 0x800000000013a06be80d17a780000000023ece0c53878d0f80000000000000000ecfcbba <|
  consChunk 288 0x8000000000001294466c8991800000000000ef785185c37f8000000000005278f608c1f7 <|
  consChunk 288 0x80000000000023fd156414b08000000000001199efcc7dd38000000000004048a34bc5b0 <|
  consChunk 288 0x8000000000000834aa51bc8e800000000000036fa12a949b8000000000001c0b6fc21858 <|
  consChunk 288 0x80000000000001244be663e280000000000001fe33558f6f800000000000007db8e44f04 <|
  consChunk 288 0x800000000000012afdf086f780000000000000045fd6c92a80000000000002d42c5ce3ae <|
  consChunk 288 0x80000000000000f6f21deca58000000000000124ef615afd800000000000007bddc7beef <|
  consChunk 288 0x8000000000000011b8ec482380000000000000d936ea701d8000000000000030ed9a9c84 <|
  consChunk 288 0x80000000000000116e1d1ea38000000000000028a689ab5780000000000000ad9b1f3a38 <|
  0x800000000000d5c8080e96f88000000000006c95e1f04634800000000000000054ab2773

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5219` pass. -/
theorem node5219_first : firstCheck 5219 node5219 = true := by
  cega

/-- The fields `13` to `24` of the node `5219` pass. -/
theorem node5219_second : fieldsCheck 13 12 5219 node5219 = true := by
  cega

/-- The stored value of the node `5220`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5220 : ℕ :=
  consChunk 288 0x800000000000001f64615f298000000000000096003f34e77fffffffffffff1b77f82e47 <|
  consChunk 288 0x80000000000000169b9cc1a47fffffffffffffde421370b37fffffffffffffd55a3e3978 <|
  consChunk 288 0x7ffffffffffffff31b4548cc800000000000000df727728d7fffffffffffffed0b71be79 <|
  consChunk 288 0x8000000000000006aea3d8e37ffffffffffffff9bad719b3800000000000000db4708b8e <|
  consChunk 288 0x7ffffffffffffffb404ec7cc7ffffffffffffffae644a93d8000000000000006eba25b1e <|
  consChunk 288 0x7ffffffffffffffe26c6d3d0800000000000000644685a877ffffffffffffffff5ab7bb4 <|
  consChunk 288 0x7fffffffffffffff5fcae5fd8000000000000003297428f37ffffffffffffffced60ee85 <|
  consChunk 288 0x7ffffffffffffffda4d4b9d87fffffffffffffff31cfce137ffffffffffffffbe85bffd9 <|
  consChunk 288 0x8000000000136f26b1bb6e6080000000023addf0394c813d8000000000000000092abcf0 <|
  consChunk 288 0x800000000000120ca5c21172800000000000ec1760896d32800000000000517f6b4c6d82 <|
  consChunk 288 0x80000000000023b20de8f270800000000000110a031bcb998000000000003f3edb6e3de2 <|
  consChunk 288 0x8000000000000810dc0b032a80000000000003454c509e5c8000000000001b9fd7d0db99 <|
  consChunk 288 0x800000000000011d43ae744d80000000000001d8899e855180000000000000796d22f530 <|
  consChunk 288 0x800000000000011aa64ef569800000000000000444bf8f4e80000000000002b834d3152e <|
  consChunk 288 0x80000000000000e3340e9740800000000000011e3c825b5c800000000000006de066f780 <|
  consChunk 288 0x800000000000001175330ac380000000000000c8009fd72b800000000000002bee1f48ac <|
  consChunk 288 0x800000000000001118e22c308000000000000023a1ba8c0a80000000000000a5a7d20b04 <|
  0x800000000000d553ce1446d78000000000006c01980155898000000000000000543d4032

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5220` pass. -/
theorem node5220_first : firstCheck 5220 node5220 = true := by
  cega

/-- The fields `13` to `24` of the node `5220` pass. -/
theorem node5220_second : fieldsCheck 13 12 5220 node5220 = true := by
  cega

/-- The stored value of the node `5221`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5221 : ℕ :=
  consChunk 288 0x800000000000001ec97a199a800000000000009321e01c397fffffffffffff1f3caa81e8 <|
  consChunk 288 0x8000000000000016381d39657fffffffffffffdeeaa90d9f7fffffffffffffd62056f505 <|
  consChunk 288 0x7ffffffffffffff352a50132800000000000000dc31601607fffffffffffffed71259421 <|
  consChunk 288 0x80000000000000068ed73daf7ffffffffffffff9ce865aad800000000000000d6be55988 <|
  consChunk 288 0x7ffffffffffffffb49f2b1ae7ffffffffffffffb0057aa6f8000000000000006c0bfcdc4 <|
  consChunk 288 0x7ffffffffffffffe363c19e880000000000000062052b90f7ffffffffffffffff6378393 <|
  consChunk 288 0x7fffffffffffffff5dbb4088800000000000000325b578d27ffffffffffffffcfeb1ad21 <|
  consChunk 288 0x7ffffffffffffffda99906087fffffffffffffff370ae75b7ffffffffffffffc035b3021 <|
  consChunk 288 0x8000000000133e319e4db26e800000000236f54053021926800000000000000003de6c7b <|
  consChunk 288 0x8000000000001188cab6ae7b800000000000e8b74061faee800000000000508cdaa03315 <|
  consChunk 288 0x800000000000236bacc7658b800000000000107f3a9748938000000000003e33bb03c29e <|
  consChunk 288 0x80000000000007ed2eb81ada800000000000031cf594a5108000000000001b3301a94081 <|
  consChunk 288 0x80000000000001167c06db5d80000000000001b5db47665c80000000000000752023fd49 <|
  consChunk 288 0x800000000000010b72b0ac67800000000000000430e48628800000000000029e3e91a6ff <|
  consChunk 288 0x80000000000000d173b169a18000000000000117d7c55e9d80000000000000613ab410e4 <|
  consChunk 288 0x80000000000000113e58afd280000000000000b854d0686e8000000000000027839dcaff <|
  consChunk 288 0x8000000000000010c579f11d800000000000001f2ba3d798800000000000009e7141e056 <|
  0x800000000000d4e01c16042b8000000000006b6ea65e7008800000000000000053d01b5c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5221` pass. -/
theorem node5221_first : firstCheck 5221 node5221 = true := by
  cega

/-- The fields `13` to `24` of the node `5221` pass. -/
theorem node5221_second : fieldsCheck 13 12 5221 node5221 = true := by
  cega

/-- The stored value of the node `5222`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5222 : ℕ :=
  consChunk 288 0x800000000000001e3286dd56800000000000009051f364167fffffffffffff22edbf30b0 <|
  consChunk 288 0x8000000000000015d5e578c47fffffffffffffdf8f1b3f047fffffffffffffd6e3199d17 <|
  consChunk 288 0x7ffffffffffffff389737c18800000000000000d8f36c1437fffffffffffffedd3ed57ce <|
  consChunk 288 0x80000000000000066fbfcf097ffffffffffffff9e2a4f535800000000000000d256fc0fd <|
  consChunk 288 0x7ffffffffffffffb545c0d807ffffffffffffffb19c287f480000000000000069778a4a0 <|
  consChunk 288 0x7ffffffffffffffe44e964cc8000000000000005fd708b3b7ffffffffffffffff6b48ed6 <|
  consChunk 288 0x7fffffffffffffff5c11a9108000000000000003213d435e7ffffffffffffffd0f7d59b8 <|
  consChunk 288 0x7ffffffffffffffdaebb16587fffffffffffffff3c0ebf6b7ffffffffffffffc1d45128d <|
  consChunk 288 0x8000000000130dad9da8e1d2800000000233136d2cf97c217ffffffffffffffffeff3e0f <|
  consChunk 288 0x800000000000110a3ca7e2e9800000000000e55f3f1245e88000000000004fa2eaad8421 <|
  consChunk 288 0x80000000000023294495dc1b8000000000000ffb09721da18000000000003d2ab0bc9d6b <|
  consChunk 288 0x80000000000007ca35d4742180000000000002f721c642358000000000001ac6c0ef4434 <|
  consChunk 288 0x800000000000010fef895da080000000000001964ce6518a8000000000000070f165c017 <|
  consChunk 288 0x80000000000000fd6ee2a178800000000000000422e34c1c800000000000028654ec9655 <|
  consChunk 288 0x80000000000000c19766f6f08000000000000111bb95138e8000000000000055eef200e9 <|
  consChunk 288 0x80000000000000110f792a4680000000000000aa2ae088538000000000000023a6da8f24 <|
  consChunk 288 0x800000000000001073d9394b800000000000001b3656a6418000000000000097ec19f775 <|
  0x800000000000d46c8c32a7338000000000006adca9ba3842800000000000000053640110

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5222` pass. -/
theorem node5222_first : firstCheck 5222 node5222 = true := by
  cega

/-- The fields `13` to `24` of the node `5222` pass. -/
theorem node5222_second : fieldsCheck 13 12 5222 node5222 = true := by
  cega

/-- The stored value of the node `5223`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5223 : ℕ :=
  consChunk 288 0x800000000000001d9eb82972800000000000008d8f74f5237fffffffffffff268c5cbd23 <|
  consChunk 288 0x800000000000001574664b397fffffffffffffe0301c8ea27fffffffffffffd7a334b83e <|
  consChunk 288 0x7ffffffffffffff3c0256bc9800000000000000d5b5db3037fffffffffffffee345ba3bc <|
  consChunk 288 0x80000000000000065122e3a17ffffffffffffff9f77f35be800000000000000ce0989b58 <|
  consChunk 288 0x7ffffffffffffffb5fbfd60e7ffffffffffffffb328707f380000000000000066f7a364c <|
  consChunk 288 0x7ffffffffffffffe53015a398000000000000005db96e2427ffffffffffffffff73fe7fb <|
  consChunk 288 0x7fffffffffffffff5ab24c7180000000000000031be7e02d7ffffffffffffffd1fc45319 <|
  consChunk 288 0x7ffffffffffffffdb441efd47fffffffffffffff40c526247ffffffffffffffc36384a65 <|
  consChunk 288 0x800000000012ddbb5e4ed0e480000000022f37e75c7e25697ffffffffffffffffa9fd62d <|
  consChunk 288 0x800000000000109297ada3f6800000000000e216dbffb5e58000000000004ec38d29913b <|
  consChunk 288 0x80000000000022ea331f109a8000000000000f7ee1494d108000000000003c274eaa7f8b <|
  consChunk 288 0x80000000000007a891fb50df80000000000002d4511577108000000000001a5cf8d2526b <|
  consChunk 288 0x800000000000010998c76ddf8000000000000179fdfc72a9800000000000006d000ed61b <|
  consChunk 288 0x80000000000000f0a68c5b6380000000000000041839d92c800000000000027090457af0 <|
  consChunk 288 0x80000000000000b38e102b00800000000000010be24d1bcb800000000000004bfc4aaaac <|
  consChunk 288 0x8000000000000010e2ff66c3800000000000009d7a68723b80000000000000204f6209d8 <|
  consChunk 288 0x800000000000001023f51d828000000000000017b546d0db80000000000000920f84163e <|
  0x800000000000d3fa06e3bcb08000000000006a4becaddfe6800000000000000052f8b1d6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5223` pass. -/
theorem node5223_first : firstCheck 5223 node5223 = true := by
  cega

/-- The fields `13` to `24` of the node `5223` pass. -/
theorem node5223_second : fieldsCheck 13 12 5223 node5223 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
