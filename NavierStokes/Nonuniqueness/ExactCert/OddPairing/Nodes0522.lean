/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0510
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4176` to `4183` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4176` to `4183`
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

* `node4176` to `node4183`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4176_first`, `_second` to `node4183_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4176`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4176 : ℕ :=
  consChunk 288 0x7ffffffffffffc7f90029c727ffffffffffffc124d2f329980000000000003e60276d273 <|
  consChunk 288 0x7ffffffffffffe38c189566a8000000000000234b287fadf80000000000002c0d2847ccb <|
  consChunk 288 0x8000000000000105a5c65e7d7fffffffffffff90844dbd868000000000000151a83de014 <|
  consChunk 288 0x7fffffffffffffb82429b91b8000000000000085c6ff36bd7fffffffffffff410d535615 <|
  consChunk 288 0x800000000000005bea4b1bf1800000000000004f17fc6c777fffffffffffff9dfc8dcc25 <|
  consChunk 288 0x800000000000001b820b1db07fffffffffffffa35cb5d7567fffffffffffffe75da07241 <|
  consChunk 288 0x800000000000001387f707387fffffffffffffc61714f0be800000000000004486a64ee8 <|
  consChunk 288 0x80000000000000316450767d800000000000000a710f90ed8000000000000042732461db <|
  consChunk 288 0x80000005ca3c22628032ff1380000005a0665c913b17cdeb7ffffffffffffff9fd7df260 <|
  consChunk 288 0x800000020487ca13a10272da80000003046de7de69b21d0d80000004b6a9b369e6393feb <|
  consChunk 288 0x8000000016bc5f2598e446c380000000cc3581e89ffcf045800000015f9ec135ce81878e <|
  consChunk 288 0x8000000024b4eee15633688b80000000490bd65e0a70429b8000000081c082c108b02d4c <|
  consChunk 288 0x8000000008a70394461fe4548000000013f81944e3a94537800000000b5558b1da4541c7 <|
  consChunk 288 0x800000000e6313751d53fb148000000001238e3eba79b60e80000000104c9b12c08a4d22 <|
  consChunk 288 0x80000000061681d32aebabe680000000080a8a2ee2e789cd800000000244a6e523daa959 <|
  consChunk 288 0x8000000000aa8f3ba7324a658000000007a7fb3e3391d58a80000000011f8d4b7e89e43c <|
  consChunk 288 0x8000000000000000157c08fd80000000005dfae39c82400280000000046a08654a28ab4d <|
  0x8000000000060ba1e4b45bab8000000000060b24364aacae800000000000000001a44cde

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4176` pass. -/
theorem node4176_first : firstCheck 4176 node4176 = true := by
  cega

/-- The fields `13` to `24` of the node `4176` pass. -/
theorem node4176_second : fieldsCheck 13 12 4176 node4176 = true := by
  cega

/-- The stored value of the node `4177`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4177 : ℕ :=
  consChunk 288 0x7ffffffffffffc7f9f8ec9507ffffffffffffc11ad121d0280000000000003e7000ecd50 <|
  consChunk 288 0x7ffffffffffffe3a3227ba94800000000000023388b1b83c80000000000002c01cceb3fd <|
  consChunk 288 0x80000000000001044584a6357fffffffffffff910adc8480800000000000015033351624 <|
  consChunk 288 0x7fffffffffffffb892dc603a80000000000000850c08400c7fffffffffffff422b3cf006 <|
  consChunk 288 0x800000000000005bb393a4bd800000000000004f4acb90567fffffffffffff9e660d7061 <|
  consChunk 288 0x800000000000001b7e149ab67fffffffffffffa37221824d7fffffffffffffe74c54b69a <|
  consChunk 288 0x8000000000000013562949497fffffffffffffc6195f4bd3800000000000004457b1c193 <|
  consChunk 288 0x80000000000000312774d279800000000000000a3b120bd1800000000000004248c4cfb2 <|
  consChunk 288 0x80000005d2e370c3d424906c80000005a96c174c3b375c467ffffffffffffffa29354050 <|
  consChunk 288 0x8000000205f3fac4987b2f4a80000003077da0792a1e81dc80000004bcc030a2593f628f <|
  consChunk 288 0x8000000016ba038d35b735e480000000cc3b6295fb8a7f9880000001602362d417379380 <|
  consChunk 288 0x80000000249f95116f1560658000000048e416cff1c5750b80000000819a9be17b0ca9f6 <|
  consChunk 288 0x8000000008bb393e4a4c6d2c8000000013eeeb34e2cb1e83800000000b4c9a849148a486 <|
  consChunk 288 0x800000000e6e8a800bfe942d80000000012733ede424d8a880000000104cd34849b6855b <|
  consChunk 288 0x800000000618718d86997f468000000008127515ddd8543c800000000242e776f8c08aad <|
  consChunk 288 0x8000000000a86b02951696a08000000007aacbbbabea0e9180000000011ed187407bf647 <|
  consChunk 288 0x800000000000000015a6010080000000005be60b23c1bbd78000000004695fb7c107ceea <|
  0x8000000000061264abf178c580000000000611e710dbf9ed800000000000000001a6efae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4177` pass. -/
theorem node4177_first : firstCheck 4177 node4177 = true := by
  cega

/-- The fields `13` to `24` of the node `4177` pass. -/
theorem node4177_second : fieldsCheck 13 12 4177 node4177 = true := by
  cega

/-- The stored value of the node `4178`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4178 : ℕ :=
  consChunk 288 0x7ffffffffffffc7fd812d9f57ffffffffffffc1138b4dbc180000000000003e7d3909223 <|
  consChunk 288 0x7ffffffffffffe3bb9ca976a8000000000000232429b413880000000000002bf45261f4d <|
  consChunk 288 0x8000000000000102d9b079027fffffffffffff9196c19bbc800000000000014ead923bfb <|
  consChunk 288 0x7fffffffffffffb902f2640980000000000000844d89ebb97fffffffffffff43500af0fc <|
  consChunk 288 0x800000000000005b7b3143a8800000000000004f797655827fffffffffffff9ed0f6e042 <|
  consChunk 288 0x800000000000001b7af28f967fffffffffffffa38b3a9df67fffffffffffffe73e2ae163 <|
  consChunk 288 0x8000000000000013225891dd7fffffffffffffc61da795a480000000000000442424f076 <|
  consChunk 288 0x8000000000000030e6f32c21800000000000000a044e50da80000000000000421a440a4c <|
  consChunk 288 0x80000005db7467501f4a39f580000005b25ef159135dea287ffffffffffffffa54d9a180 <|
  consChunk 288 0x8000000207532528ba13724f800000030a7c3aad273b087180000004c2c07d6b03de81c2 <|
  consChunk 288 0x8000000016b7130f869f89c480000000cc3be17a5abf108f80000001609e96eb8c0eafa5 <|
  consChunk 288 0x80000000248a0303dd48b62e8000000048bb3aea35852286800000008171cab6d3a56323 <|
  consChunk 288 0x8000000008cf403c639fca5c8000000013e5e0092770939c800000000b43def078d9f90d <|
  consChunk 288 0x800000000e79e01669320db180000000012ac3f32ee6957d80000000104d29be296d721d <|
  consChunk 288 0x80000000061a63ef7601918680000000081a061d9bbffdad8000000002413518c1f8e9a6 <|
  consChunk 288 0x8000000000a62c31bb43f6508000000007ad6c381ba157bd80000000011decd774ff3d32 <|
  consChunk 288 0x800000000000000015cfc50a800000000059c93f59c2e5938000000004689099f23e57f6 <|
  0x800000000006191a2e3b2ff6800000000006189ca948249c800000000000000001a99143

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4178` pass. -/
theorem node4178_first : firstCheck 4178 node4178 = true := by
  cega

/-- The fields `13` to `24` of the node `4178` pass. -/
theorem node4178_second : fieldsCheck 13 12 4178 node4178 = true := by
  cega

/-- The stored value of the node `4179`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4179 : ℕ :=
  consChunk 288 0x7ffffffffffffc803942f3ff7ffffffffffffc10efd6807880000000000003e87d33903a <|
  consChunk 288 0x7ffffffffffffe3d581019c98000000000000230e09ea4a780000000000002be4bdcc959 <|
  consChunk 288 0x800000000000010162a865aa7fffffffffffff9227da0a81800000000000014d17b570b1 <|
  consChunk 288 0x7fffffffffffffb9744a00d080000000000000838bbe917c7fffffffffffff447b6bc867 <|
  consChunk 288 0x800000000000005b4137ccb7800000000000004fa3f7c9dc7fffffffffffff9f3d256743 <|
  consChunk 288 0x800000000000001b78a544487fffffffffffffa3a7fb74b77fffffffffffffe733288352 <|
  consChunk 288 0x8000000000000012ec9381947fffffffffffffc623f34b218000000000000043ec07f57e <|
  consChunk 288 0x8000000000000030a2d691238000000000000009ccd60a0c8000000000000041e7a464ef <|
  consChunk 288 0x80000005e3ee7a09daecbc1980000005bb3e6662b8ca19f47ffffffffffffffa805cd7fa <|
  consChunk 288 0x8000000208a51ecdaf3d17cc800000030d696ee45312261280000004c8aa25f014b97ee4 <|
  consChunk 288 0x8000000016b38d0dccc11d6680000000cc36f6d2872c7c30800000016110471400287739 <|
  consChunk 288 0x8000000024743980382b69cb80000000489143d7174799908000000081460e33b5bfa12a <|
  consChunk 288 0x8000000008e316e1b98969ac8000000013dcf78ed23cef8e800000000b3b2620b169e09e <|
  consChunk 288 0x800000000e85121fdb35a8cf80000000012e3df1e9e6384c80000000104d9d4b1142455a <|
  consChunk 288 0x80000000061c57dc27b800f68000000008213c61855fe06680000000023f8f95fa548401 <|
  consChunk 288 0x8000000000a3d4b5971de12f8000000007afdb3963f9f2c880000000011ce05d85770544 <|
  consChunk 288 0x800000000000000015f95414800000000057a65e93b5d1d38000000004679a86c0800348 <|
  0x8000000000061fc21130cd398000000000061f44a52dac01800000000000000001ac3195

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4179` pass. -/
theorem node4179_first : firstCheck 4179 node4179 = true := by
  cega

/-- The fields `13` to `24` of the node `4179` pass. -/
theorem node4179_second : fieldsCheck 13 12 4179 node4179 = true := by
  cega

/-- The stored value of the node `4180`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4180 : ℕ :=
  consChunk 288 0x7ffffffffffffc80c2f73b5a7ffffffffffffc10d25c296480000000000003e8fd0a6008 <|
  consChunk 288 0x7ffffffffffffe3f0caed646800000000000022f62fae78080000000000002bd31261909 <|
  consChunk 288 0x80000000000000ffe0b803217fffffffffffff92be0a21c3800000000000014b71ea09c6 <|
  consChunk 288 0x7fffffffffffffb9e6c9b73a8000000000000082c6d34a117fffffffffffff45ad1e67cb <|
  consChunk 288 0x800000000000005b05b1143a800000000000004fca4974557fffffffffffff9faa7fb61c <|
  consChunk 288 0x800000000000001b7726a1db7fffffffffffffa3c864f1eb7fffffffffffffe72b503321 <|
  consChunk 288 0x8000000000000012b4ea92467fffffffffffffc62c4e64df8000000000000043af6131de <|
  consChunk 288 0x80000000000000305b275751800000000000000994bc972d8000000000000041b0e3c6bc <|
  consChunk 288 0x80000005ec5185915e14fde380000005c40a5251760d93307ffffffffffffffaabafa1e9 <|
  consChunk 288 0x8000000209e9f112f3de46e88000000310453966dbc1e5d280000004ce7d140129197ac6 <|
  consChunk 288 0x8000000016af74114df0b3fd80000000cc2cb5caebb1ca68800000016178854abc6d9f23 <|
  consChunk 288 0x80000000245e3f69822735ca8000000048663ebb7c15be7280000000811778adb1c00978 <|
  consChunk 288 0x8000000008f6bbacdbe90c198000000013d434a6c096586d800000000b327233b4aedfaa <|
  consChunk 288 0x800000000e902013b42567a5800000000131a103d3db607a80000000104e2ef1d8fde180 <|
  consChunk 288 0x80000000061e4cc5b08815e7800000000828173710976af480000000023df68c08651f13 <|
  consChunk 288 0x8000000000a165f6460507c88000000007b2181e3731453a80000000011bacadb9b2789f <|
  consChunk 288 0x80000000000000001622ad1f8000000000557eef10f8b5998000000004667d6b170c48f1 <|
  0x800000000006265c780611e580000000000625df27bfa208800000000000000001aed09d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4180` pass. -/
theorem node4180_first : firstCheck 4180 node4180 = true := by
  cega

/-- The fields `13` to `24` of the node `4180` pass. -/
theorem node4180_second : fieldsCheck 13 12 4180 node4180 = true := by
  cega

/-- The stored value of the node `4181`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4181 : ℕ :=
  consChunk 288 0x7ffffffffffffc8175382b047ffffffffffffc10e05ddcf180000000000003e952f677e5 <|
  consChunk 288 0x7ffffffffffffe40d77e9d37800000000000022dc9ca60db80000000000002bbf50c16d5 <|
  consChunk 288 0x80000000000000fe54110c057fffffffffffff93594022c78000000000000149bc5eff40 <|
  consChunk 288 0x7fffffffffffffba5a632f4f8000000000000081fee346837fffffffffffff46e4f82dac <|
  consChunk 288 0x800000000000005ac89990f7800000000000004fec6305147fffffffffffffa018fbca15 <|
  consChunk 288 0x800000000000001b7667ef797fffffffffffffa3ec80c4be7fffffffffffffe726a06be9 <|
  consChunk 288 0x80000000000000127b70fa2e7fffffffffffffc636cda24380000000000000436e34e063 <|
  consChunk 288 0x80000000000000300fea0fae80000000000000095c1800e8800000000000004175fa12b2 <|
  consChunk 288 0x80000005f49dd18494ba347580000005ccc2f37b2275baf47ffffffffffffffad6c0f1bf <|
  consChunk 288 0x800000020b21da1c00cddf1180000003130fdbbea47c844280000004d4399120bf52fc08 <|
  consChunk 288 0x8000000016aacdd0c2a9336c80000000cc1d4cbfc6edf2808000000161d78c8aa14a8055 <|
  consChunk 288 0x80000000244821922f66998e80000000483a449167d6133d8000000080e62fdfd9660bec <|
  consChunk 288 0x80000000090a2d545e6ecd288000000013cb9d1843b4dc1e800000000b29c725002eb81e <|
  consChunk 288 0x800000000e9b0afde6f6a158800000000134ebb1b6be1ee480000000104ee1c2bc4a1195 <|
  consChunk 288 0x80000000062042a67bdb698580000000082e963ae499712a80000000023c69554b7b19eb <|
  consChunk 288 0x80000000009ee0dcdfbae8798000000007b423280006bedf80000000011a51d16a3ce482 <|
  consChunk 288 0x8000000000000000164bcf348000000000535426232a5bf080000000046539af1636798d <|
  0x8000000000062ce9f5c6e78d8000000000062c6cc4095e1b800000000000000001b16e52

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4181` pass. -/
theorem node4181_first : firstCheck 4181 node4181 = true := by
  cega

/-- The fields `13` to `24` of the node `4181` pass. -/
theorem node4181_second : fieldsCheck 13 12 4181 node4181 = true := by
  cega

/-- The stored value of the node `4182`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4182 : ℕ :=
  consChunk 288 0x7ffffffffffffc82503fdad47ffffffffffffc111a27c1ec80000000000003e97ea71798 <|
  consChunk 288 0x7ffffffffffffe42b879baeb800000000000022c15017df780000000000002ba976e2fb2 <|
  consChunk 288 0x80000000000000fcbcca326b7fffffffffffff93f974ab518000000000000147f725bd5d <|
  consChunk 288 0x7fffffffffffffbacf13cbd6800000000000008133f6ec377fffffffffffff4822e5f9e5 <|
  consChunk 288 0x800000000000005a89dfbb5780000000000000500a3a83e07fffffffffffffa0889fb211 <|
  consChunk 288 0x800000000000001b765148d47fffffffffffffa414619fac7fffffffffffffe7251325ce <|
  consChunk 288 0x8000000000000012403d08037fffffffffffffc6438eef47800000000000004328854044 <|
  consChunk 288 0x800000000000002fc11f83ce800000000000000923014f79800000000000004136d9086d <|
  consChunk 288 0x80000005fcd3fb90b5a98d4b80000005d568d75f05ffe0007ffffffffffffffb017da5e7 <|
  consChunk 288 0x800000020c4d424cafebeb558000000315c9cf0f1b66481680000004d9e033c26d860632 <|
  consChunk 288 0x8000000016a5a28393225e2380000000cc08ff8c43a16a8480000001622db87928c033a4 <|
  consChunk 288 0x800000002431f13977fa71dc80000000480d775fc0a5108f8000000080b268a76a203be1 <|
  consChunk 288 0x80000000091d6ac8d8d945d98000000013c338b8f31e5c1a800000000b212a4a113b9476 <|
  consChunk 288 0x800000000ea5d5289e7379f78000000001381c0e6a7bb3d780000000104fba4362f71865 <|
  consChunk 288 0x80000000062239ddf4e426ae800000000834b9514e3f8a0980000000023ae704ee9776b4 <|
  consChunk 288 0x80000000009c45f91400ad008000000007b5fd5396ab81e5800000000118cf6cfa07d3d3 <|
  consChunk 288 0x80000000000000001674b9668000000000512701e863fb1f800000000463d02440cfa458 <|
  0x800000000006336b68e086ea80000000000632ee58779bc7800000000000000001b40aac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4182` pass. -/
theorem node4182_first : firstCheck 4182 node4182 = true := by
  cega

/-- The fields `13` to `24` of the node `4182` pass. -/
theorem node4182_second : fieldsCheck 13 12 4182 node4182 = true := by
  cega

/-- The stored value of the node `4183`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4183 : ℕ :=
  consChunk 288 0x7ffffffffffffc83546fd3207ffffffffffffc11802f56a980000000000003e97fa3bf9b <|
  consChunk 288 0x7ffffffffffffe44afb64ed7800000000000022a447644bb80000000000002b91809cf19 <|
  consChunk 288 0x80000000000000fb1ae3f8277fffffffffffff949ea8cb7680000000000001462237aa39 <|
  consChunk 288 0x7fffffffffffffbb44e2c94080000000000000806606eec37fffffffffffff4966e8264d <|
  consChunk 288 0x800000000000005a496653cb800000000000005023c4f3eb7fffffffffffffa0f97eff82 <|
  consChunk 288 0x800000000000001b76c2f2077fffffffffffffa44021815e7fffffffffffffe7269e41d4 <|
  consChunk 288 0x80000000000000120367e0537fffffffffffffc652b7c73b8000000000000042de535027 <|
  consChunk 288 0x800000000000002f6ec5c10f8000000000000008e9942da18000000000000040f36da9af <|
  consChunk 288 0x8000000604f4cfbd6c329ce080000005ddfcb617bdcf237e7ffffffffffffffb2bd0d33c <|
  consChunk 288 0x800000020d6ca89c9fd20e8b800000031873aa5a31bfba7b80000004df71bbc8f7d6ea00 <|
  consChunk 288 0x80000000169ffba98966ce9e80000000cbf01d2cd0842ced80000001627b75fde7845868 <|
  consChunk 288 0x80000000241bc18bd81c93338000000047dffd72a7a4c59380000000807c5f70dbe3fb2d <|
  consChunk 288 0x800000000930732be6a5dc6f8000000013bb101cafc857d6800000000b18a1818f8a1f1e <|
  consChunk 288 0x800000000eb0817da2bc0aa080000000013b2feefdcae022800000001050bd8113203947 <|
  consChunk 288 0x80000000062432f7c3f37fe880000000083a8099f41e584b8000000002396e75050f218d <|
  consChunk 288 0x80000000009995bd7c55338c8000000007b7a8090516a6ab8000000001172500ac7ea7e1 <|
  consChunk 288 0x8000000000000000169d6acc80000000004ef86e86ea8b8280000000046241dc6820ddd2 <|
  0x80000000000639e1c597af488000000000063964d94ea4ef800000000000000001b6a5a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4183` pass. -/
theorem node4183_first : firstCheck 4183 node4183 = true := by
  cega

/-- The fields `13` to `24` of the node `4183` pass. -/
theorem node4183_second : fieldsCheck 13 12 4183 node4183 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
