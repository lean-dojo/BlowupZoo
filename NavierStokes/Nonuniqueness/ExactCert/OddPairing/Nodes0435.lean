/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0423
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3480` to `3487` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3480` to `3487`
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

* `node3480` to `node3487`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3480_first`, `_second` to `node3487_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3480`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3480 : ℕ :=
  consChunk 288 0x8000000000000897d98cbe9e8000000000000beaca528d527ffffffffffff382616b1b77 <|
  consChunk 288 0x80000000000003859b2962387ffffffffffffc5a2e3ca16d7ffffffffffffaedf8ed3c5a <|
  consChunk 288 0x7ffffffffffffdde8572d797800000000000010db870ad037ffffffffffffd062396c633 <|
  consChunk 288 0x800000000000009b779cd5a97ffffffffffffee064b736a28000000000000153ce56502c <|
  consChunk 288 0x7fffffffffffff1fbc6a02447fffffffffffff5a519a7273800000000000011e50509dd5 <|
  consChunk 288 0x7fffffffffffffd82869216a80000000000000aa0655e39880000000000000028df3cde0 <|
  consChunk 288 0x7fffffffffffffdd200f2300800000000000005f0cd3acac7fffffffffffff78481616a3 <|
  consChunk 288 0x7fffffffffffff9568016c4d800000000000000bff56cd917fffffffffffff72eb73a367 <|
  consChunk 288 0x800000053ac46315c107f5db80000005d0660f6b347985957ffffffffffffff33f32e5b0 <|
  consChunk 288 0x80000000b25d31223edeb0e0800000015176769371e93db98000000312aa600cb3a2dfdf <|
  consChunk 288 0x8000000009a01c910ffbcb4e8000000059c7c3e807be125a800000008495e113ba45eaa4 <|
  consChunk 288 0x800000000e9d174656a82ca4800000001a655eb969009bd18000000036758dbbf7d41067 <|
  consChunk 288 0x8000000005e166a1b4b9c0a2800000000afe43e72abe91f7800000000495c049641260d7 <|
  consChunk 288 0x8000000004c070174bd45a2780000000001bf55230cf019c80000000088c934fddc8caf5 <|
  consChunk 288 0x800000000219ce03863d527e80000000026698dbdeb748128000000000ffaf4dc3a40d00 <|
  consChunk 288 0x80000000002aecb6678e8f728000000003e2632349fed13280000000005b73e20616cc94 <|
  consChunk 288 0x800000000000000307693411800000000007bb4e58abf9f58000000001de72de26dbbb13 <|
  0x80000000000cb639adf4ed6980000000000cbcd8f903b0f180000000000000000c6a2415

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3480` pass. -/
theorem node3480_first : firstCheck 3480 node3480 = true := by
  cega

/-- The fields `13` to `24` of the node `3480` pass. -/
theorem node3480_second : fieldsCheck 13 12 3480 node3480 = true := by
  cega

/-- The stored value of the node `3481`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3481 : ℕ :=
  consChunk 288 0x80000000000008950867c5c58000000000000be010a62e3e7ffffffffffff38e1e0d4638 <|
  consChunk 288 0x8000000000000382793296347ffffffffffffc5a2e899a527ffffffffffffaec14a41d08 <|
  consChunk 288 0x7ffffffffffffddd0622508f800000000000010d3b1b47667ffffffffffffd07afadfd7a <|
  consChunk 288 0x800000000000009a629caf2c7ffffffffffffee20b73510d800000000000015490c138cf <|
  consChunk 288 0x7fffffffffffff1eec2327dc7fffffffffffff5a4ef35030800000000000011ce897baec <|
  consChunk 288 0x7fffffffffffffd6eab3e6dd80000000000000aa941b6d588000000000000001d800a583 <|
  consChunk 288 0x7fffffffffffffdc0dcab182800000000000005e4f662d807fffffffffffff78ac1b3bee <|
  consChunk 288 0x7fffffffffffff95151d2018800000000000000b1be5865e7fffffffffffff73f1d5d6dc <|
  consChunk 288 0x800000053efd1d244394681a80000005d3d742eb3cff63597ffffffffffffff2a4c01a2a <|
  consChunk 288 0x80000000b356d5acf98276bb8000000153aae05cbb75f0148000000316c1a47f3cb85e37 <|
  consChunk 288 0x8000000009adf7aeda08720a800000005a2781ee31e770258000000084fdbaab49afd355 <|
  consChunk 288 0x800000000ea3406c3bea8f9d800000001a944c8102c70ade8000000036defd527452a480 <|
  consChunk 288 0x8000000005e9605b3ac732b9800000000b0333ace75245958000000004964dff46c93c6b <|
  consChunk 288 0x8000000004cc76884a913a0a80000000001c86c54906e90580000000089f61873049fa54 <|
  consChunk 288 0x8000000002198c369e3673c78000000002673ffec3168a268000000001031e2f26084c3f <|
  consChunk 288 0x80000000002b7a3ff53f13ae8000000003e0c4119f777beb80000000005ca06a1c4dbb54 <|
  consChunk 288 0x8000000000000002f93dc39680000000000828530eb781348000000001e5495c74c7306a <|
  0x80000000000cb7e9a8876ddc80000000000cbe776fe21fda80000000000000000c4732c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3481` pass. -/
theorem node3481_first : firstCheck 3481 node3481 = true := by
  cega

/-- The fields `13` to `24` of the node `3481` pass. -/
theorem node3481_second : fieldsCheck 13 12 3481 node3481 = true := by
  cega

/-- The stored value of the node `3482`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3482 : ℕ :=
  consChunk 288 0x80000000000008921e04e66b8000000000000bd54f9870af7ffffffffffff399e6663151 <|
  consChunk 288 0x800000000000037f5885306c7ffffffffffffc5a331c8acb7ffffffffffffaea47f681b4 <|
  consChunk 288 0x7ffffffffffffddb980c469c800000000000010cb84c40027ffffffffffffd094ab60f30 <|
  consChunk 288 0x80000000000000994eeb04a77ffffffffffffee3a8668171800000000000015557b368e2 <|
  consChunk 288 0x7fffffffffffff1e2cbba04e7fffffffffffff5a4cf542a7800000000000011b763f2b57 <|
  consChunk 288 0x7fffffffffffffd5a80088f980000000000000ab2062aaf980000000000000012884ac62 <|
  consChunk 288 0x7fffffffffffffdb03533292800000000000005da1a2f4ed7fffffffffffff7912ef80bf <|
  consChunk 288 0x7fffffffffffff94cf3844eb800000000000000a2f94cfbe7fffffffffffff74fbaeeabf <|
  consChunk 288 0x80000005432f47e994b3319880000005d7403faf92d3b8da7ffffffffffffff2185dffd2 <|
  consChunk 288 0x80000000b4514c9748f9e4658000000155e066f83ae78bff800000031ad6b95c7348a27d <|
  consChunk 288 0x8000000009bbb6be82028787800000005a861a3cb1b297928000000085652dbadba4af04 <|
  consChunk 288 0x800000000ea9a3faa863608a800000001ac3cd4c22ae670e8000000037487e103ae36319 <|
  consChunk 288 0x8000000005f1609d98a871dd800000000b07ae970a2fa253800000000496d2489f9d786d <|
  consChunk 288 0x8000000004d89f671f0ee42580000000001d1da3ff932c468000000008b1f9f61547f536 <|
  consChunk 288 0x8000000002197bb640575851800000000267e413dd6c75d8800000000106a524d2abc876 <|
  consChunk 288 0x80000000002c086a220e72e08000000003def296d76c6ec080000000005dd008371e94cc <|
  consChunk 288 0x8000000000000002eb552881800000000008984e63874e668000000001ec043426f29ebd <|
  0x80000000000cb98fbb2252d280000000000cc00c25a789a580000000000000000c2490a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3482` pass. -/
theorem node3482_first : firstCheck 3482 node3482 = true := by
  cega

/-- The fields `13` to `24` of the node `3482` pass. -/
theorem node3482_second : fieldsCheck 13 12 3482 node3482 = true := by
  cega

/-- The stored value of the node `3483`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3483 : ℕ :=
  consChunk 288 0x800000000000088f1b2aeaac8000000000000bca87aaa8467ffffffffffff3a5b9d7fb12 <|
  consChunk 288 0x800000000000037c39ac11297ffffffffffffc5a3b9584727ffffffffffffae89240ab33 <|
  consChunk 288 0x7ffffffffffffdda3add611a800000000000010c303e52ed7ffffffffffffd0af3ef3c33 <|
  consChunk 288 0x80000000000000983cf6f4697ffffffffffffee53b3b10ab8000000000000156231e87df <|
  consChunk 288 0x7fffffffffffff1d7df7bc8c7fffffffffffff5a4ba6615a8000000000000119fa0875ca <|
  consChunk 288 0x7fffffffffffffd460c7231e80000000000000abaaf0ac2380000000000000007f91d6ae <|
  consChunk 288 0x7fffffffffffffda010ea5b5800000000000005d03959a687fffffffffffff797c7f8d2f <|
  consChunk 288 0x7fffffffffffff94963c0ed380000000000000093b157eb27fffffffffffff7608444c34 <|
  consChunk 288 0x80000005475aefd31bdd443780000005daa11a8c347ecc987ffffffffffffff19a0fa4c6 <|
  consChunk 288 0x80000000b54c9e9b943216238000000158170fb461c8a1a0800000031ee9a260de021502 <|
  consChunk 288 0x8000000009c959a6de0c9ff6800000005ae38f7a0c060a2c8000000085cc442d4da1fa28 <|
  consChunk 288 0x800000000eb045b6a6fc9d1d800000001af3e37a43ace0368000000037b20d8c41d8f085 <|
  consChunk 288 0x8000000005f96769292813b1800000000b0bb71726d2bb898000000004974ef9c790c896 <|
  consChunk 288 0x8000000004e4e9d3244cdaf480000000001db9d2d77147f58000000008c459835487b9c8 <|
  consChunk 288 0x8000000002199d4937f0f8688000000002688523e7859d3880000000010a44c849cacee1 <|
  consChunk 288 0x80000000002c97b8dc6369458000000003dcf1f15e4dd46680000000005f01f974e3cbc2 <|
  consChunk 288 0x8000000000000002ddae1dd68000000000090ab77e7b68978000000001f2a0ca80fb12b2 <|
  0x80000000000cbb2c0e86545080000000000cc19742b490b180000000000000000c023d18

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3483` pass. -/
theorem node3483_first : firstCheck 3483 node3483 = true := by
  cega

/-- The fields `13` to `24` of the node `3483` pass. -/
theorem node3483_second : fieldsCheck 13 12 3483 node3483 = true := by
  cega

/-- The stored value of the node `3484`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3484 : ℕ :=
  consChunk 288 0x800000000000088c00a757d28000000000000bbfb967cb3d7ffffffffffff3b197bd29aa <|
  consChunk 288 0x80000000000003791d33c4c07ffffffffffffc5a4790648b7ffffffffffffae6f2d98dba <|
  consChunk 288 0x7ffffffffffffdd8ee3f1eb1800000000000010ba32ce7b97ffffffffffffd0caa98bf7b <|
  consChunk 288 0x80000000000000972d2cfdbd7ffffffffffffee6c39ec18d8000000000000156f2f4c99f <|
  consChunk 288 0x7fffffffffffff1cdf96d6c27fffffffffffff5a4b0bb963800000000000011874b484a3 <|
  consChunk 288 0x7fffffffffffffd3157fcb4580000000000000ac338db2197fffffffffffffffdd3878ae <|
  consChunk 288 0x7fffffffffffffd9075cb5f0800000000000005c754223c77fffffffffffff79e8b67232 <|
  consChunk 288 0x7fffffffffffff946a086beb80000000000000083f18bbfd7fffffffffffff7716dd6d70 <|
  consChunk 288 0x800000054b8007f4389c3b8e80000005ddf9ce3f5ebf8daf7ffffffffffffff129d09ac1 <|
  consChunk 288 0x80000000b648ced62abb51b4800000015a4ed73d17aa147e8000000322fa52340501928e <|
  consChunk 288 0x8000000009d6dfd93a75a89f800000005b3fe088d08c060a80000000863302dd59ff2875 <|
  consChunk 288 0x800000000eb72862290eee42800000001b248fda637b681280000000381ba68923477962 <|
  consChunk 288 0x80000000060174c1be5814b6800000000b0f4ef6cc233985800000000497c596385c83f7 <|
  consChunk 288 0x8000000004f154a47dadbf9480000000001e5b2c49f9f33e8000000008d67c8fa12ce27e <|
  consChunk 288 0x800000000219f181d9b433b4800000000269233b7f704abf80000000010dfd903de469ad <|
  consChunk 288 0x80000000002d28b45a2413ff8000000003dac54dc5d1a4d3800000000060357dbc2a61ad <|
  consChunk 288 0x8000000000000002d047657c8000000000097f04dfd05ddf8000000001f91c8c41b6abec <|
  0x80000000000cbcbea456e35b80000000000cc318c84d9a9880000000000000000be03787

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3484` pass. -/
theorem node3484_first : firstCheck 3484 node3484 = true := by
  cega

/-- The fields `13` to `24` of the node `3484` pass. -/
theorem node3484_second : fieldsCheck 13 12 3484 node3484 = true := by
  cega

/-- The stored value of the node `3485`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3485 : ℕ :=
  consChunk 288 0x8000000000000888cf2380238000000000000bb4e5378d8d7ffffffffffff3bd7f92dd0f <|
  consChunk 288 0x8000000000000376038b82f17ffffffffffffc5a56c6a0147ffffffffffffae569386100 <|
  consChunk 288 0x7ffffffffffffdd7b1f021bd800000000000010b114a943b7ffffffffffffd0e6e0b8d04 <|
  consChunk 288 0x80000000000000961fecbf527ffffffffffffee8415343488000000000000157c713f7fb <|
  consChunk 288 0x7fffffffffffff1c515f7f9f7fffffffffffff5a4b2a532f8000000000000116e6f581bf <|
  consChunk 288 0x7fffffffffffffd1c6aa8e0e80000000000000acb9fdb02d7fffffffffffffff418b7296 <|
  consChunk 288 0x7fffffffffffffd81693462e800000000000005bf69ce1f07fffffffffffff7a577f0459 <|
  consChunk 288 0x7fffffffffffff944a77d51d80000000000000073c4c0d3f7fffffffffffff7826c9a9fa <|
  consChunk 288 0x800000054f9e68c4cb8c77d180000005e14a3a7d3ddf81257ffffffffffffff0c7980ed2 <|
  consChunk 288 0x80000000b745da220066103b800000015c87b0a137593eaf800000032708a91ce248f28e <|
  consChunk 288 0x8000000009e44846ae1a0678800000005b9b082e43ed180e800000008699691dfae1e7cc <|
  consChunk 288 0x800000000ebe4da8160a59cf800000001b55d17c8bb4dd3f80000000388540adc7eb86c1 <|
  consChunk 288 0x80000000060988aec1068f93800000000b12774730f7a57280000000049837485c982f61 <|
  consChunk 288 0x8000000004fdde653a32f75b80000000001f0181a6f9cd188000000008e85ee729ff6eb5 <|
  consChunk 288 0x80000000021a78bb6d6d8a9f800000000269be6b474c17be800000000111cfc97b36725c <|
  consChunk 288 0x80000000002dbbe910d068f28000000003d86fc2088bd1c180000000006169da14ad7eca <|
  consChunk 288 0x8000000000000002c31fc80a800000000009f4ad8ff0d5bf8000000001ff74eeb5ffb0d2 <|
  0x80000000000cbe47686f233280000000000cc490a1efc95f80000000000000000bbe7f4e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3485` pass. -/
theorem node3485_first : firstCheck 3485 node3485 = true := by
  cega

/-- The fields `13` to `24` of the node `3485` pass. -/
theorem node3485_second : fieldsCheck 13 12 3485 node3485 = true := by
  cega

/-- The stored value of the node `3486`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3486 : ℕ :=
  consChunk 288 0x80000000000008858701ba038000000000000baa0b39c8bf7ffffffffffff3c9711b0802 <|
  consChunk 288 0x8000000000000372ecec8b7a7ffffffffffffc5a692a4f0e7ffffffffffffae3f512e3e6 <|
  consChunk 288 0x7ffffffffffffdd685d7400b800000000000010a7ab9a6047ffffffffffffd103dcf6f12 <|
  consChunk 288 0x800000000000009515810f917ffffffffffffee9b43af35b80000000000001589f352556 <|
  consChunk 288 0x7fffffffffffff1bd328fab27fffffffffffff5a4c08489580000000000001155163e706 <|
  consChunk 288 0x7fffffffffffffd074d564f780000000000000ad3dfa4eab7ffffffffffffffeaca32603 <|
  consChunk 288 0x7fffffffffffffd72efc0fb6800000000000005b87842b6f7fffffffffffff7ac8c53dfc <|
  consChunk 288 0x7fffffffffffff9437629af7800000000000000633566de27fffffffffffff7937652362 <|
  consChunk 288 0x8000000553b5d4ded72bfabf80000005e492291090676a237ffffffffffffff0735b06f2 <|
  consChunk 288 0x80000000b843b7d8f01e16e1800000015ec18678e5808f6d800000032b1477d3ea0bfdc2 <|
  consChunk 288 0x8000000009f19172abddfeae800000005bf4fdabb45e782f8000000086ff71801f0b867e <|
  consChunk 288 0x800000000ec5b6434b677396800000001b87a5e296babf8a8000000038eed0e9f388e97e <|
  consChunk 288 0x800000000611a33a10adf298800000000b153083063746a0800000000498a4ed1e9ab656 <|
  consChunk 288 0x80000000050a85584e1c816780000000001fac9d30be1ec48000000008f9fbd72d30c798 <|
  consChunk 288 0x80000000021b332175d2237080000000026a56c749cd48f1800000000115bb9717647ccf <|
  consChunk 288 0x80000000002e51e75c7c27d38000000003d5f4510ec38f8a8000000000629e57b914b809 <|
  consChunk 288 0x8000000000000002b63614a280000000000a6b2b2eef6771800000000205a773d4f6e156 <|
  0x80000000000cbfc6179d1feb80000000000cc5fe8c0c337080000000000000000b9d13d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3486` pass. -/
theorem node3486_first : firstCheck 3486 node3486 = true := by
  cega

/-- The fields `13` to `24` of the node `3486` pass. -/
theorem node3486_second : fieldsCheck 13 12 3486 node3486 = true := by
  cega

/-- The stored value of the node `3487`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3487 : ℕ :=
  consChunk 288 0x8000000000000882284a35498000000000000b9f2b320c377ffffffffffff3d56c6f5692 <|
  consChunk 288 0x800000000000036fd94d283e7ffffffffffffc5a7ef4aa727ffffffffffffae2966dd514 <|
  consChunk 288 0x7ffffffffffffdd56a0d43b58000000000000109df884a3c7ffffffffffffd1219a5fd80 <|
  consChunk 288 0x80000000000000940e1c1e1d7ffffffffffffeeb1c5f31e280000000000001597ae48820 <|
  consChunk 288 0x7fffffffffffff1b64e009847fffffffffffff5a4dadad058000000000000113b4791173 <|
  consChunk 288 0x7fffffffffffffcf209ed56b80000000000000adbf2fbd797ffffffffffffffe1e9e9557 <|
  consChunk 288 0x7fffffffffffffd650d3d010800000000000005b27bd58b27fffffffffffff7b3c775b8e <|
  consChunk 288 0x7fffffffffffff9430a104e9800000000000000524d701777fffffffffffff7a481b9a03 <|
  consChunk 288 0x8000000557c602bdab90e59680000005e7d157fc7743e5a37ffffffffffffff02d0d53f4 <|
  consChunk 288 0x80000000b9425bd1bbeafe6d8000000160fc3df43f46ad6a800000032f1d85e08bddb680 <|
  consChunk 288 0x8000000009feb99f16dcbd7a800000005c4db62b4602e2fd80000000876513acc31112ca <|
  consChunk 288 0x800000000ecd62585669135e800000001bba0986fc2e823a8000000039584a73a8113ee6 <|
  consChunk 288 0x800000000619c46ddaffec1f800000000b177adaff19a0ce8000000004990f30a09c00a8 <|
  consChunk 288 0x800000000517478d27cc428f8000000000205c451805918080000000090b4e63e842f686 <|
  consChunk 288 0x80000000021c20bf90ece44480000000026aec65c41b45c7800000000119c0f9ef13d66d <|
  consChunk 288 0x80000000002eeb4279ae57a88000000003d355f51a9d1e9f800000000063d2402106a7e1 <|
  consChunk 288 0x8000000000000002a98920bf80000000000ae1fcc07cf67780000000020bb1b121e9cc18 <|
  0x80000000000cc13a6a64d75480000000000cc7623ecaef4e80000000000000000b7bf46f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3487` pass. -/
theorem node3487_first : firstCheck 3487 node3487 = true := by
  cega

/-- The fields `13` to `24` of the node `3487` pass. -/
theorem node3487_second : fieldsCheck 13 12 3487 node3487 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
