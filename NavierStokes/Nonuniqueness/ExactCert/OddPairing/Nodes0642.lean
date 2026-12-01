/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0630
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5136` to `5143` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5136` to `5143`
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

* `node5136` to `node5143`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5136_first`, `_second` to `node5143_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5136`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5136 : ℕ :=
  consChunk 288 0x80000000000000e12412bd188000000000000391537f5b867ffffffffffffb6750ddceb3 <|
  consChunk 288 0x800000000000007208f36ba77fffffffffffff13910e614f7fffffffffffff1235554fab <|
  consChunk 288 0x7fffffffffffffc20c3f1e8e8000000000000035c7f289577fffffffffffff682b25ed0a <|
  consChunk 288 0x800000000000002d5858bb5c7ffffffffffffff4b4931b77800000000000006d48ebfbaf <|
  consChunk 288 0x8000000000000000ccb61a077fffffffffffffdd526f5ae88000000000000045ab99e028 <|
  consChunk 288 0x7fffffffffffffe2f2b1ae4a8000000000000035b3f4213d7ffffffffffffffe3ad9c9f0 <|
  consChunk 288 0x800000000000000643ea12517ffffffffffffffba0aa9a0c7fffffffffffffe8cf1ea1aa <|
  consChunk 288 0x7fffffffffffffffb6e0243b7ffffffffffffffa5c61a3047fffffffffffffd60bcdc2d9 <|
  consChunk 288 0x80000000002937d5f5f5dace8000000003e4f381a059851e80000000000000086fa466c6 <|
  consChunk 288 0x800000000001d5bca939000c8000000000029c126b0979d5800000000003d8a2a11966ea <|
  consChunk 288 0x800000000000cddb17bb422c800000000001b7ec9bae298f800000000000d807e575b970 <|
  consChunk 288 0x8000000000005fc1fd8178d6800000000000c504c786343e8000000000005500e5b637fe <|
  consChunk 288 0x8000000000000d9440997f59800000000000baaf130602ce8000000000002c7b0d27ff25 <|
  consChunk 288 0x800000000000410e3b52ae1e80000000000006c531d8c3a38000000000008854336d5f57 <|
  consChunk 288 0x80000000000067a23d8fbd7c8000000000000b257821e87b80000000000051931be39144 <|
  consChunk 288 0x80000000000005bb392fbe19800000000000494adde7918780000000000012e732009fc1 <|
  consChunk 288 0x8000000000000069cc0c1f788000000000001eb0e149ddf3800000000000260d67e12b39 <|
  0x800000000001002acaf6ce07800000000000b4897c4c9b5980000000000000008a040db9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5136` pass. -/
theorem node5136_first : firstCheck 5136 node5136 = true := by
  cega

/-- The fields `13` to `24` of the node `5136` pass. -/
theorem node5136_second : fieldsCheck 13 12 5136 node5136 = true := by
  cega

/-- The stored value of the node `5137`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5137 : ℕ :=
  consChunk 288 0x80000000000000db739d6f9c800000000000037ac9de031c7ffffffffffffb813aca55f0 <|
  consChunk 288 0x800000000000006f591d1d487fffffffffffff1983af62257fffffffffffff17eed9cf08 <|
  consChunk 288 0x7fffffffffffffc381f718a08000000000000034a4d211d37fffffffffffff6c12a1daaa <|
  consChunk 288 0x800000000000002c5149543c7ffffffffffffff4efb1038b800000000000006a82ef9083 <|
  consChunk 288 0x8000000000000000b79d82f47fffffffffffffde2972ba198000000000000043d54b6b09 <|
  consChunk 288 0x7fffffffffffffe3c3dc4d6d8000000000000034649b4fd57ffffffffffffffe33c9a008 <|
  consChunk 288 0x80000000000000062404ccae7ffffffffffffffbc8d1ea907fffffffffffffe96439e637 <|
  consChunk 288 0x7fffffffffffffffb431f3f77ffffffffffffffa72b081667fffffffffffffd719785ad0 <|
  consChunk 288 0x800000000028e2304ebb4eea8000000003de9fe8fb9341a8800000000000000836f2a0cf <|
  consChunk 288 0x800000000001c4c980e82a2f800000000002944a33584368800000000003b53182647930 <|
  consChunk 288 0x800000000000c887eac05209800000000001a90f8aa75685800000000000d4b2e6dcf2f9 <|
  consChunk 288 0x8000000000005cba8aa275bc800000000000bde977eefe4d80000000000053bf0134b1f9 <|
  consChunk 288 0x8000000000000d33dd43888c800000000000b3f4cb0fa3c38000000000002a958dfe364f <|
  consChunk 288 0x8000000000003f1da816a916800000000000066ee07b120180000000000083e46e2f8448 <|
  consChunk 288 0x800000000000644d790651af8000000000000ade2898ecea8000000000004e79bafcbaeb <|
  consChunk 288 0x8000000000000566d7272aa580000000000047024a42b12680000000000012741d9f2286 <|
  consChunk 288 0x8000000000000067360ab0168000000000001d75a517570580000000000024e0fb6cc033 <|
  0x800000000000ff9d879cc5b8800000000000b3427a77a3cc80000000000000008912a882

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5137` pass. -/
theorem node5137_first : firstCheck 5137 node5137 = true := by
  cega

/-- The fields `13` to `24` of the node `5137` pass. -/
theorem node5137_second : fieldsCheck 13 12 5137 node5137 = true := by
  cega

/-- The stored value of the node `5138`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5138 : ℕ :=
  consChunk 288 0x80000000000000d5ee79fbf98000000000000364e8ed91037ffffffffffffb9a77f5d401 <|
  consChunk 288 0x800000000000006cbf9d41e67fffffffffffff1f497f1bef7fffffffffffff1d7bbdf6f0 <|
  consChunk 288 0x7fffffffffffffc4ea8434bc80000000000000338aab2fe07fffffffffffff6fdc89b3f9 <|
  consChunk 288 0x800000000000002b50f197897ffffffffffffff5261216528000000000000067d1a3afc0 <|
  consChunk 288 0x8000000000000000a09511c77fffffffffffffdeface581f80000000000000420cce8d99 <|
  consChunk 288 0x7fffffffffffffe48e9783a080000000000000331e05b3787ffffffffffffffe2d656292 <|
  consChunk 288 0x80000000000000060472727a7ffffffffffffffbf1b409df7fffffffffffffe9f542f65d <|
  consChunk 288 0x7fffffffffffffffb085ea5a7ffffffffffffffa894bff707fffffffffffffd82024ef88 <|
  consChunk 288 0x8000000000288c9347f9c8be8000000003d8564d12059c6c8000000000000007ff215518 <|
  consChunk 288 0x800000000001b44544d92c3f8000000000028c85e24490f380000000000392c645daf50f <|
  consChunk 288 0x800000000000c35f6ad923b18000000000019a8dc4940cad800000000000d16a47462963 <|
  consChunk 288 0x80000000000059cf8a8a6359800000000000b6f704d13200800000000000528357c14319 <|
  consChunk 288 0x8000000000000cd5f39137b4800000000000ad681074985b80000000000028be12a9cc0e <|
  consChunk 288 0x8000000000003d3468f7e9d8800000000000061c3267bc578000000000007f9771cd342c <|
  consChunk 288 0x80000000000061105492b9d08000000000000a98958ee7c38000000000004b778c000578 <|
  consChunk 288 0x80000000000005177dc1d6d480000000000044c58296e2b680000000000012016f5aabc6 <|
  consChunk 288 0x8000000000000064b29b91a98000000000001c46a2276d9c80000000000023bb948db212 <|
  0x800000000000ff10cb179729800000000000b1ff8ce97ecb80000000000000008823a158

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5138` pass. -/
theorem node5138_first : firstCheck 5138 node5138 = true := by
  cega

/-- The fields `13` to `24` of the node `5138` pass. -/
theorem node5138_second : fieldsCheck 13 12 5138 node5138 = true := by
  cega

/-- The stored value of the node `5139`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5139 : ℕ :=
  consChunk 288 0x80000000000000d092e4c4dd800000000000034faaef8cea7ffffffffffffbb30dfab544 <|
  consChunk 288 0x800000000000006a3b718ad87fffffffffffff24e4361f047fffffffffffff22ddbacfd6 <|
  consChunk 288 0x7fffffffffffffc646981a6480000000000000327921757e7fffffffffffff738a065ae5 <|
  consChunk 288 0x800000000000002a5706d6307ffffffffffffff55817864480000000000000653438e3f4 <|
  consChunk 288 0x800000000000000087d80d787fffffffffffffdfc6ad551a80000000000000405198e8cc <|
  consChunk 288 0x7fffffffffffffe5532aad408000000000000031dfe2822c7ffffffffffffffe27b3c651 <|
  consChunk 288 0x8000000000000005e5282d867ffffffffffffffc1b2dd4ab7fffffffffffffea8259c2a5 <|
  consChunk 288 0x7fffffffffffffffabf05aae7ffffffffffffffaa0220a7a7fffffffffffffd92010b8a5 <|
  consChunk 288 0x80000000002836fd6587caa78000000003d2169e0cfee36c8000000000000007c835ed15 <|
  consChunk 288 0x800000000001a42cd6b07f2180000000000284c217d5789f800000000003715809e8b8ba <|
  consChunk 288 0x800000000000be5fc426e7968000000000018c654a685a01800000000000ce2b4a4df20f <|
  consChunk 288 0x80000000000056ff35a05e41800000000000b02ccf21bf0d800000000000514c7107aab4 <|
  consChunk 288 0x8000000000000c7a7a1d8f74800000000000a707e5809b8d80000000000026f4414e0417 <|
  consChunk 288 0x8000000000003b529d31226880000000000005ccfe032ada8000000000007b6bc7706575 <|
  consChunk 288 0x8000000000005dea099a03ef8000000000000a54b5bf6362800000000000488bff4ab6fd <|
  consChunk 288 0x80000000000004cce99fe70480000000000042947dbc1bfc800000000000118f375face6 <|
  consChunk 288 0x8000000000000062412710f48000000000001b2356a589af800000000000229d0b8a16cc <|
  0x800000000000fe846e20e13f800000000000b0c095ec698a80000000000000008736f8e6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5139` pass. -/
theorem node5139_first : firstCheck 5139 node5139 = true := by
  cega

/-- The fields `13` to `24` of the node `5139` pass. -/
theorem node5139_second : fieldsCheck 13 12 5139 node5139 = true := by
  cega

/-- The stored value of the node `5140`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5140 : ℕ :=
  consChunk 288 0x80000000000000cb5ea55749800000000000033b09d341777ffffffffffffbcb02c065dc <|
  consChunk 288 0x8000000000000067cb38daa47fffffffffffff2a55ed2cb67fffffffffffff2816f01f0a <|
  consChunk 288 0x7fffffffffffffc797353daa80000000000000316fb99c9f7fffffffffffff771c93468e <|
  consChunk 288 0x8000000000000029631b11267ffffffffffffff5865e705d8000000000000062a99a8183 <|
  consChunk 288 0x80000000000000006dcd7e097fffffffffffffe08d36dcce800000000000003ea2f04418 <|
  consChunk 288 0x7fffffffffffffe611fc58158000000000000030a9ca63807ffffffffffffffe22d003cf <|
  consChunk 288 0x8000000000000005c608cefc7ffffffffffffffc44fea55b7fffffffffffffeb0b9ac06f <|
  consChunk 288 0x7fffffffffffffffa68b85c17ffffffffffffffab70f26bb7fffffffffffffda1988b6fd <|
  consChunk 288 0x800000000027e1847758a3b78000000003cbe06e0ad40f0180000000000000079244aca4 <|
  consChunk 288 0x8000000000019485425473d18000000000027d0075d6b68080000000000350ec2e8a28a4 <|
  consChunk 288 0x800000000000b98664ed2e698000000000017e9a6c11833b800000000000caf4c738859f <|
  consChunk 288 0x800000000000544697007ce8800000000000a98dd8dab52880000000000050194b491df5 <|
  consChunk 288 0x8000000000000c216041617f800000000000a0d55ee03cc880000000000025387ab3faa8 <|
  consChunk 288 0x8000000000003979061d8eb580000000000005813227d4d5800000000000775eebcee73c <|
  consChunk 288 0x8000000000005ad93918a93f8000000000000a127b0c79f280000000000045b73f4e4ba1 <|
  consChunk 288 0x8000000000000486cfe7a6d0800000000000406f943c10b1800000000000111db42d85b3 <|
  consChunk 288 0x800000000000005fe11aec8b8000000000001a0b26e86e408000000000002185212764da <|
  0x800000000000fdf81b7420b0800000000000af8541d9e24c8000000000000000864cd990

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5140` pass. -/
theorem node5140_first : firstCheck 5140 node5140 = true := by
  cega

/-- The fields `13` to `24` of the node `5140` pass. -/
theorem node5140_second : fieldsCheck 13 12 5140 node5140 = true := by
  cega

/-- The stored value of the node `5141`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5141 : ℕ :=
  consChunk 288 0x80000000000000c64f4564478000000000000326ff6445bc7ffffffffffffbe25c45c309 <|
  consChunk 288 0x80000000000000656d5c72f87fffffffffffff2fa0f0ab627fffffffffffff2d29b7dc3c <|
  consChunk 288 0x7fffffffffffffc8dd8b1b0380000000000000306de5b7877fffffffffffff7a95da39f2 <|
  consChunk 288 0x800000000000002874ad06da7ffffffffffffff5b1a61afb8000000000000060308bd1f0 <|
  consChunk 288 0x800000000000000052f621157fffffffffffffe14e8f0d32800000000000003cfffeb394 <|
  consChunk 288 0x7fffffffffffffe6cb84919a800000000000002f7b49d2017ffffffffffffffe1ee0d546 <|
  consChunk 288 0x8000000000000005a6ecd2787ffffffffffffffc6ed3bd047fffffffffffffeb911fa960 <|
  consChunk 288 0x7fffffffffffffffa075640e7ffffffffffffffacde603d57fffffffffffffdb0ce2398f <|
  consChunk 288 0x8000000000278c513d7e400a8000000003c5b309b161a32e80000000000000075d6b277b <|
  consChunk 288 0x800000000001855938364f8d80000000000275473570b32380000000000331921db6cace <|
  consChunk 288 0x800000000000b4d05287d7b08000000000017135c0352617800000000000c7c7569fe9de <|
  consChunk 288 0x80000000000051a2251f6f3c800000000000a31f92aacd238000000000004ee98d8e20cd <|
  consChunk 288 0x8000000000000bca8f2dfc5e8000000000009ad2f23c7966800000000000238b9f51fe67 <|
  consChunk 288 0x80000000000037a8d0ed6ae38000000000000538ce67a2ba800000000000736dc792edd5 <|
  consChunk 288 0x80000000000057dc2d43aa6480000000000009d1d3b91b1080000000000042f9f2bdabff <|
  consChunk 288 0x8000000000000444dfe2eccd8000000000003e575e16564e80000000000010ad437f4b91 <|
  consChunk 288 0x800000000000005d91ea1d3780000000000018fd6910308f80000000000020738a22978f <|
  0x800000000000fd6be01458f7800000000000ae4d72d6f1fb80000000000000008565450c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5141` pass. -/
theorem node5141_first : firstCheck 5141 node5141 = true := by
  cega

/-- The fields `13` to `24` of the node `5141` pass. -/
theorem node5141_second : fieldsCheck 13 12 5141 node5141 = true := by
  cega

/-- The stored value of the node `5142`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5142 : ℕ :=
  consChunk 288 0x80000000000000c1625693438000000000000313858a82e97ffffffffffffbf9205e0d3d <|
  consChunk 288 0x8000000000000063204553da7fffffffffffff34c78720457fffffffffffff32186b20ef <|
  consChunk 288 0x7fffffffffffffca1ac896ba800000000000002f7315c3dd7fffffffffffff7df783ed08 <|
  consChunk 288 0x80000000000000278b3c62807ffffffffffffff5daaeec45800000000000005dc7ce86bd <|
  consChunk 288 0x800000000000000037d4e2cc7fffffffffffffe20ad82e9a800000000000003b67ed1b81 <|
  consChunk 288 0x7fffffffffffffe7803b612d800000000000002e53ee52d97ffffffffffffffe1c0d40f0 <|
  consChunk 288 0x800000000000000587ac5ab37ffffffffffffffc985797c67fffffffffffffec13009473 <|
  consChunk 288 0x7fffffffffffffff99cc734c7ffffffffffffffae47914257fffffffffffffdbfa717b0c <|
  consChunk 288 0x8000000000273796ecc89f368000000003bf8d9f8153792b800000000000000729c8cce2 <|
  consChunk 288 0x80000000000176b57f2bd0038000000000026d9fbbc1c3e9800000000003135d4297eeef <|
  consChunk 288 0x800000000000b03a944737388000000000016441528f4a57800000000000c4a51a56887c <|
  consChunk 288 0x8000000000004f0e733e8a438000000000009ce836bc24868000000000004dbd916a2647 <|
  consChunk 288 0x8000000000000b75ec64c3ce800000000000950384fe5ff480000000000021eebc84bca3 <|
  consChunk 288 0x80000000000035e34b75944e80000000000004f3d8689d548000000000006f9542b433ce <|
  consChunk 288 0x80000000000054f12b13aa578000000000000992ac7106898000000000004054e8a10972 <|
  consChunk 288 0x8000000000000406c6abdc8f8000000000003c4c844d6338800000000000103e4cf84d79 <|
  consChunk 288 0x800000000000005b530ca0cf80000000000017f97465b6798000000000001f67fcb41054 <|
  0x800000000000fcdff419e681800000000000ad19183028a6800000000000000084803368

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5142` pass. -/
theorem node5142_first : firstCheck 5142 node5142 = true := by
  cega

/-- The fields `13` to `24` of the node `5142` pass. -/
theorem node5142_second : fieldsCheck 13 12 5142 node5142 = true := by
  cega

/-- The stored value of the node `5143`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5143 : ℕ :=
  consChunk 288 0x80000000000000bc95b7ff718000000000000300968d5af77ffffffffffffc0f546f2a91 <|
  consChunk 288 0x8000000000000060e292315d7fffffffffffff39cbb73cc27fffffffffffff36e5257d92 <|
  consChunk 288 0x7fffffffffffffcb4fee6472800000000000002e7ec8feda7fffffffffffff814307fb36 <|
  consChunk 288 0x8000000000000026a65dafe97ffffffffffffff6021941e0800000000000005b6e4a118f <|
  consChunk 288 0x80000000000000001cd6f73e7fffffffffffffe2c233fc688000000000000039d9fe4a12 <|
  consChunk 288 0x7fffffffffffffe830873b7f800000000000002d3353a4577ffffffffffffffe1a719947 <|
  consChunk 288 0x8000000000000005682902817ffffffffffffffcc141d59e7fffffffffffffec91552c66 <|
  consChunk 288 0x7fffffffffffffff92ac3c677ffffffffffffffafaa413157fffffffffffffdce280607e <|
  consChunk 288 0x800000000026e3886d88b8448000000003b96f6d52bfae4b8000000000000006f77727c3 <|
  consChunk 288 0x80000000000168a52bec0fe180000000000266147d8f3571800000000002f65e88ec4a85 <|
  consChunk 288 0x800000000000abc29cf8795c80000000000157c5ad99c274800000000000c1912dd429d5 <|
  consChunk 288 0x8000000000004c88d560c2ae80000000000096ed127c433d8000000000004c9644a79f3f <|
  consChunk 288 0x8000000000000b235ce445cf8000000000008f697304fc758000000000002062b5b09169 <|
  consChunk 288 0x800000000000342995231bd080000000000004b2512ee2758000000000006bd2d29a3102 <|
  consChunk 288 0x8000000000005216c1ea99f38000000000000954f28d08738000000000003dc8c200ae4c <|
  consChunk 288 0x80000000000003cc3462503a8000000000003a4f909b72608000000000000fd12bba5292 <|
  consChunk 288 0x800000000000005923ff475b80000000000016feb13541dd8000000000001e623ceedcfe <|
  0x800000000000fc545c737144800000000000abe85dacc9658000000000000000839d6ece

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5143` pass. -/
theorem node5143_first : firstCheck 5143 node5143 = true := by
  cega

/-- The fields `13` to `24` of the node `5143` pass. -/
theorem node5143_second : fieldsCheck 13 12 5143 node5143 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
