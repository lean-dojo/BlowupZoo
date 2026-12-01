/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0367
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3032` to `3039` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3032` to `3039`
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

* `node3032` to `node3039`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3032_first`, `_second` to `node3039_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3032`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3032 : ℕ :=
  consChunk 288 0x7ffffffffffececb0d9831f17ffffffffffde3f9130190ed800000000001f30b9cbddf50 <|
  consChunk 288 0x7fffffffffffb34818802c36800000000000e76b69b37d6c80000000000098c860da04da <|
  consChunk 288 0x80000000000033266b33ab517ffffffffffffa132fcf17b18000000000009d2ef42f6275 <|
  consChunk 288 0x800000000000200333f732028000000000002d4fb7e96b467fffffffffffa71508d0e987 <|
  consChunk 288 0x80000000000015b04b4a3ef28000000000000e3bac781eac7fffffffffffb2b6a35e5513 <|
  consChunk 288 0x800000000000225961cdc8277fffffffffffec33aa1231177fffffffffffdb05693be3a2 <|
  consChunk 288 0x800000000000228dac2328557fffffffffffea48ccc43d038000000000000908941a145a <|
  consChunk 288 0x800000000000147ba6671fc17fffffffffffe372160494148000000000000df859c728e6 <|
  consChunk 288 0x80000006166f309505e9e92c80000003126c6e2c232f9f607fffffffffffe718a03b1056 <|
  consChunk 288 0x80000000d26f9fb53569749380000000c5d1f17358654e5380000001eee84dca16c6a1b2 <|
  consChunk 288 0x8000000007dc2824f728ebb78000000048ad0fdc3d664c7b80000000509452af8520af15 <|
  consChunk 288 0x800000001070f825f536d40680000000180f35ab25d283448000000022dba3d56bea0374 <|
  consChunk 288 0x8000000002c29a86ee314cbc8000000009a95ee5018007348000000000e4782a1d18c64c <|
  consChunk 288 0x8000000003c30dcc61ba05058000000000e874d6ac4ff28980000000072fe8582768fe59 <|
  consChunk 288 0x80000000036638de68480fd280000000010ac32eeba7ef048000000000f8a2cb3627502c <|
  consChunk 288 0x80000000004f85ca25303a568000000001adc791aefa18a48000000001215837035c1f0f <|
  consChunk 288 0x800000000000272dac2deaac8000000000447012908ac537800000000182483e3dbb44bf <|
  0x80000000001118bc6cd9150a80000000000f26674f29c10b8000000000000006084a7897

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3032` pass. -/
theorem node3032_first : firstCheck 3032 node3032 = true := by
  cega

/-- The fields `13` to `24` of the node `3032` pass. -/
theorem node3032_second : fieldsCheck 13 12 3032 node3032 = true := by
  cega

/-- The stored value of the node `3033`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3033 : ℕ :=
  consChunk 288 0x7ffffffffffe8af6834c422c7ffffffffffd6f2f74828bb68000000000024a8b704afc7e <|
  consChunk 288 0x7fffffffffff99c4df3a5b068000000000011447b5bd0540800000000000c14d44d4fdba <|
  consChunk 288 0x800000000000446cfc742f1f7ffffffffffff35800eaa10a800000000000b7e4099b9278 <|
  consChunk 288 0x8000000000002003361b4acb8000000000003a29b4b9ed297fffffffffff986e45bb14f2 <|
  consChunk 288 0x8000000000001dfdd50ba86d80000000000012c272f0357a7fffffffffffa90775d5ba2c <|
  consChunk 288 0x800000000000251aaf3806be7fffffffffffe6e70f82d78c7fffffffffffd7907d8d1786 <|
  consChunk 288 0x800000000000265f975394fe7fffffffffffe442fc8099028000000000000bb1e1e4ca52 <|
  consChunk 288 0x800000000000188bdd0b5f5b7fffffffffffe228efffba5f80000000000011631375f7cc <|
  consChunk 288 0x80000006b252984c0676776f8000000367eb42c50a42bdd27fffffffffffe5e2ad8b6e9c <|
  consChunk 288 0x80000000e736d84655ca22a880000000d84c0b3cb46383c5800000021d049b2b6a80f490 <|
  consChunk 288 0x800000000893b6f97f90de0a800000004febf2849e9047a88000000057d205d777bb4fb9 <|
  consChunk 288 0x8000000011f64e00494f9d2b800000001a6adcb57100e275800000002602c17f32ae242a <|
  consChunk 288 0x800000000304a4887a72085b800000000a9b5949298c37cb8000000000f61b1a68fd1175 <|
  consChunk 288 0x80000000041e6a1218038bde8000000000ff3a99f1b6b5f48000000007d624da47c92d5f <|
  consChunk 288 0x8000000003b691dfa931c18d800000000123c154cdfa33b980000000010d772f7fc10e16 <|
  consChunk 288 0x80000000005497037be439fd8000000001d63b0be70433cf80000000013c171189c4d442 <|
  consChunk 288 0x8000000000002850b9f5c6bb800000000048f6b630f8f2028000000001a7c1b33f788e99 <|
  0x8000000000121b17b70efeee80000000000fe33d3ba9b85b80000000000000062bda7b4f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3033` pass. -/
theorem node3033_first : firstCheck 3033 node3033 = true := by
  cega

/-- The fields `13` to `24` of the node `3033` pass. -/
theorem node3033_second : fieldsCheck 13 12 3033 node3033 = true := by
  cega

/-- The stored value of the node `3034`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3034 : ℕ :=
  consChunk 288 0x7ffffffffffe3fa14719d35d7ffffffffffced7e30730689800000000002aaca183e9800 <|
  consChunk 288 0x7fffffffffff7d1f27eff1f280000000000145e107aff626800000000000ee97c729853d <|
  consChunk 288 0x80000000000057c9ed3671e47fffffffffffeba3ac07a669800000000000d549ee3db03d <|
  consChunk 288 0x8000000000001fab719a8333800000000000486f676dec1c7fffffffffff88449ce0ba94 <|
  consChunk 288 0x800000000000273f9731e4a380000000000017dd6d55fc587fffffffffff9e7dcfe502de <|
  consChunk 288 0x80000000000028097c7361e87fffffffffffe0eed302fc747fffffffffffd3ef5ed0d3f8 <|
  consChunk 288 0x8000000000002a696976cbbd7fffffffffffdd9deff2f00a8000000000000eb66a9e3713 <|
  consChunk 288 0x8000000000001cfed3614fe27fffffffffffe0ef92e48d168000000000001540a94a84e9 <|
  consChunk 288 0x8000000763d4750f2d7a036c80000003c8e9c2ababddc1947fffffffffffe4adf96d6437 <|
  consChunk 288 0x80000000fee374ffce23181b80000000ed69fe1ed89273818000000251ba99a304770cec <|
  consChunk 288 0x800000000964e56386667739800000005828975e4de74d7180000000601d6c00ce9b8ba3 <|
  consChunk 288 0x8000000013b4c36bbc9c27a6800000001d1819aeebca76338000000029a054afaa98ad8f <|
  consChunk 288 0x800000000350334e93568bc3800000000bac143b71320ba880000000010959cb58410f3e <|
  consChunk 288 0x800000000486eced4c0e56cf800000000118342e7a5a3e38800000000894c9b9aa107b32 <|
  consChunk 288 0x8000000004125668bba2f327800000000140641485d33184800000000124703cfdb4282e <|
  consChunk 288 0x8000000000599e934ef6ef518000000002049015bbc961e9800000000159aa3ebf19d6f3 <|
  consChunk 288 0x8000000000002975546c1a7680000000004d99ebf90e95448000000001d25fe3757bfc32 <|
  0x8000000000134192e71a8687800000000010c3c720ec0d7280000000000000064f9270a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3034` pass. -/
theorem node3034_first : firstCheck 3034 node3034 = true := by
  cega

/-- The fields `13` to `24` of the node `3034` pass. -/
theorem node3034_second : fieldsCheck 13 12 3034 node3034 = true := by
  cega

/-- The stored value of the node `3035`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3035 : ℕ :=
  consChunk 288 0x7ffffffffffdec5c529fc9277ffffffffffc5e2dd73d21f1800000000003142f2ef83226 <|
  consChunk 288 0x7fffffffffff5d23c4d287758000000000017c7890bf8d3680000000000120f24b0b92b8 <|
  consChunk 288 0x8000000000006d5e4504d18f7fffffffffffe2e3b06f839a800000000000f58370191046 <|
  consChunk 288 0x8000000000001eefae63c3ec8000000000005834094e975d7fffffffffff768313fc0576 <|
  consChunk 288 0x8000000000003182a5a8ea618000000000001d96cccb8d927fffffffffff93105366af39 <|
  consChunk 288 0x8000000000002b27091c8a0c7fffffffffffda3ef90150d87fffffffffffd023b5c3f0e1 <|
  consChunk 288 0x8000000000002ea9dfa0b8167fffffffffffd652d095b3ea800000000000121d054cd840 <|
  consChunk 288 0x80000000000021d85ae907907fffffffffffdfca873575268000000000001999c7732a75 <|
  consChunk 288 0x800000082debb13deac476668000000436d32fd843a2b9867fffffffffffe37c80b79520 <|
  consChunk 288 0x8000000119dacb1f79e27c0280000001058fe6c18a4277a7800000028e005b32f8cbbdb1 <|
  consChunk 288 0x800000000a53cec4717d3d5f8000000061844ffa5159ffd68000000069a072a53b965ee2 <|
  consChunk 288 0x8000000015b4a76650fa3ffe800000002021c4284a0b8993800000002dc6b38dc07e95be <|
  consChunk 288 0x8000000003a6c3eac102e666800000000cdf2a91a47b589980000000011e8f19b6d5b189 <|
  consChunk 288 0x8000000004fe9fd32169a297800000000133795a7d68d7ea80000000096f798a655acd07 <|
  consChunk 288 0x80000000047b1094b88634dc80000000016141ca0876537f80000000013dbffbfc18c4ea <|
  consChunk 288 0x80000000005e8c9cde87e26b800000000239b588c5fd3ea080000000017a3a6d3362e94f <|
  consChunk 288 0x8000000000002a9b6f73bd37800000000052527be6729d5d800000000202c781a05bce46 <|
  0x80000000001490883848aa5a800000000011c99e6e9872048000000000000006735da062

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3035` pass. -/
theorem node3035_first : firstCheck 3035 node3035 = true := by
  cega

/-- The fields `13` to `24` of the node `3035` pass. -/
theorem node3035_second : fieldsCheck 13 12 3035 node3035 = true := by
  cega

/-- The stored value of the node `3036`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3036 : ℕ :=
  consChunk 288 0x7ffffffffffd90bee19557897ffffffffffbc0938cda918880000000000387173cf9f7ae <|
  consChunk 288 0x7fffffffffff39a1c1887a6b800000000001b84ae9d5029780000000000158a362130e41 <|
  consChunk 288 0x8000000000008549701ad5197fffffffffffd905f81e538d80000000000118b086cadc21 <|
  consChunk 288 0x8000000000001dc33bfd8bdf800000000000698959b961ac7fffffffffff63161b126209 <|
  consChunk 288 0x8000000000003cd312d5f74780000000000023f86f95837c7fffffffffff86b6a80ca4ff <|
  consChunk 288 0x8000000000002e7459480dd27fffffffffffd2cbdd54ba307fffffffffffcc2fc04665cf <|
  consChunk 288 0x800000000000331f0fa239727fffffffffffce5ba0f0b7ce80000000000015ec67a570dd <|
  consChunk 288 0x800000000000271bba0dbc2e7fffffffffffdebe9b4a68b48000000000001e76f43fc0a9 <|
  consChunk 288 0x8000000913d56c15aac0cf9a80000004b32d8858ac1d2d157fffffffffffe2506121397f <|
  consChunk 288 0x80000001388b6a239d40e07880000001212c60112ecc640e80000002d2e4bf34237044ce <|
  consChunk 288 0x800000000b6513a3397daaec800000006c233f2e44cb0879800000007489ba35e18ca6b8 <|
  consChunk 288 0x8000000017ff0fee507cd4e6800000002393ad060e8740d080000000328a35af839fca46 <|
  consChunk 288 0x80000000040a007d3d47cba1800000000e38773eb6c5880d8000000001362faf7fc06399 <|
  consChunk 288 0x800000000587c9ed6964f6008000000001511d55abf2d9a6800000000a6a2fe72802251f <|
  consChunk 288 0x8000000004f267eb698c67fd80000000018703f25cbe41a78000000001599abaf7e3288b <|
  consChunk 288 0x80000000006350d7d4211f55800000000276b84b424d748180000000019deb9f891a082d <|
  consChunk 288 0x8000000000002bc30eab78b5800000000057186f7d169170800000000239a837c2a33328 <|
  0x8000000000160aeebf16459a800000000012f74fa03cdf3680000000000000069735d14c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3036` pass. -/
theorem node3036_first : firstCheck 3036 node3036 = true := by
  cega

/-- The fields `13` to `24` of the node `3036` pass. -/
theorem node3036_second : fieldsCheck 13 12 3036 node3036 = true := by
  cega

/-- The stored value of the node `3037`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3037 : ℕ :=
  consChunk 288 0x7ffffffffffd2c68997c012b7ffffffffffb1414db671e2a80000000000403d125217ace <|
  consChunk 288 0x7fffffffffff126b512b3589800000000001f98eb6894c4580000000000195ec6238aeac <|
  consChunk 288 0x8000000000009fa8a1addb647fffffffffffcdf92492a91a8000000000013eed8f332eee <|
  consChunk 288 0x8000000000001c1911e5d42b8000000000007c7f35094ef87fffffffffff4debfb8fe7ca <|
  consChunk 288 0x800000000000493ba806461f8000000000002b0bb450efb67fffffffffff7969b6a20e5b <|
  consChunk 288 0x80000000000031f22b57d6877fffffffffffca8a670662397fffffffffffc816597e0278 <|
  consChunk 288 0x80000000000037c65d548d8b7fffffffffffc5b369b28b268000000000001a2b09f39841 <|
  consChunk 288 0x8000000000002ccb91a49d477fffffffffffddd0d8cd0c6f80000000000023e06cca18d8 <|
  consChunk 288 0x8000000a191321436ad3d5cc800000053f975ddf8a4a432b7fffffffffffe12bd4bb6cd4 <|
  consChunk 288 0x800000015b6cd9cf1c784c3a8000000140b880a60282b55c80000003218f44a419046000 <|
  consChunk 288 0x800000000c9ddebfeb12f9b180000000782c39b690a128c980000000810ca39e2ce6539e <|
  consChunk 288 0x800000001a9dd3a0cd4472de80000000277a97dfdfd108a480000000380136ac56e069c0 <|
  consChunk 288 0x80000000047bc15be4a382d4800000000fbc101e62f4157b800000000150ce8034338d1e <|
  consChunk 288 0x800000000624f1de196b94b18000000001712dd743b0a0b3800000000b893e9200ac0f99 <|
  consChunk 288 0x80000000057a1e82bd5de26e8000000001b267fc42ac9cfe80000000017836b7dfdc82d2 <|
  consChunk 288 0x800000000067db178f1abe838000000002bcc49db6289b158000000001c4dbe4f331d83a <|
  consChunk 288 0x8000000000002cec4585d1cd80000000005be32b76a80d4c800000000277bb62b2494021 <|
  0x800000000017b2942de96246800000000014522c273fa9408000000000000006bb046156

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3037` pass. -/
theorem node3037_first : firstCheck 3037 node3037 = true := by
  cega

/-- The fields `13` to `24` of the node `3037` pass. -/
theorem node3037_second : fieldsCheck 13 12 3037 node3037 = true := by
  cega

/-- The stored value of the node `3038`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3038 : ℕ :=
  consChunk 288 0x7ffffffffffcbf03ccbd32b87ffffffffffa582badf5e8f78000000000048a9b81f18f26 <|
  consChunk 288 0x7ffffffffffee756c9f61d57800000000002407339c8a2be800000000001d907e8fd0e4b <|
  consChunk 288 0x800000000000bc962dc8ef137fffffffffffc1ace1682b7c80000000000168528022a4f9 <|
  consChunk 288 0x80000000000019e3f5611d79800000000000912327d269197fffffffffff36f54c46de88 <|
  consChunk 288 0x80000000000056c59b6b2b2280000000000032d94a1a8fd17fffffffffff6b23e5c2fe37 <|
  consChunk 288 0x80000000000035a0edba54b07fffffffffffc1703fd47d617fffffffffffc3db0020ea37 <|
  consChunk 288 0x8000000000003c9c71de04ff7fffffffffffbc566750426b8000000000001edf08b85786 <|
  consChunk 288 0x80000000000032e9c24b59dc7fffffffffffdd0677ea218380000000000029ddfea60a7e <|
  consChunk 288 0x8000000b4166d0b11fbbfb9c80000005ddc4b37331fdb5fa7fffffffffffe0112c7323c0 <|
  consChunk 288 0x8000000182ff15bbd2cd09018000000164b7964446ef22e5800000037b3f3d79a89f1ab3 <|
  consChunk 288 0x800000000e03e79fcdc9e82f8000000085c8912b0a6c1472800000008f614278c0a11531 <|
  consChunk 288 0x800000001d9b7d871047f6f4800000002be42d8e3b4aac0d800000003e440c86d34e309c <|
  consChunk 288 0x8000000004fe0d4a8710f3ed80000000116e3e992db42dcc80000000016f2162f38c2f3c <|
  consChunk 288 0x8000000006d8de4a432f9c94800000000193b22802038081800000000cd147ee03ffd4e6 <|
  consChunk 288 0x8000000006140cfe368dd6558000000001e43fc190eefebe800000000199cbb5379edd1a <|
  consChunk 288 0x80000000006c1be6abc869a780000000030d26e313becd498000000001ef220d7a8182ce <|
  consChunk 288 0x8000000000002e1736e21feb800000000060a98ff3e7e6d98000000002bdc25fcfcf55e7 <|
  0x8000000000198e1c2b77cd06800000000015e2863ec0fd7e8000000000000006deb945d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3038` pass. -/
theorem node3038_first : firstCheck 3038 node3038 = true := by
  cega

/-- The fields `13` to `24` of the node `3038` pass. -/
theorem node3038_second : fieldsCheck 13 12 3038 node3038 = true := by
  cega

/-- The stored value of the node `3039`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3039 : ℕ :=
  consChunk 288 0x7ffffffffffc4847cfb6ef277ffffffffff98c6a6225dd1d8000000000051ba201149c02 <|
  consChunk 288 0x7ffffffffffeb83faac0edf28000000000028d1ee25d1628800000000002222851cafeae <|
  consChunk 288 0x800000000000dc28dd61028c7fffffffffffb4123b885f8a80000000000194f21b937259 <|
  consChunk 288 0x8000000000001716a47a586b800000000000a780005cfba97fffffffffff1e25686ee2bd <|
  consChunk 288 0x800000000000657844f136e98000000000003b68fe5cb75f7fffffffffff5be156f42e14 <|
  consChunk 288 0x8000000000003980b4c1f9c97fffffffffffb7740ea043c07fffffffffffbf81da951eb7 <|
  consChunk 288 0x800000000000419d355607ce7fffffffffffb24237488c05800000000000240e0466cbb3 <|
  consChunk 288 0x8000000000003977522f07057fffffffffffdc64d042ec9e8000000000003076df1df745 <|
  consChunk 288 0x8000000c90cceb585c89a8f2800000068f7aceed7872e4017fffffffffffdf02c9995669 <|
  consChunk 288 0x80000001afc9bef6fd0c2c42800000018db695e3ab5b677880000003e14a4d58166f8104 <|
  consChunk 288 0x800000000f9d7203ba919912800000009523c726b9a0649a800000009fc42f7f3d09d531 <|
  consChunk 288 0x8000000021033a743885aa578000000030dee71d1f622c3c80000000456cf00f027e1462 <|
  consChunk 288 0x8000000005931896e4a3d5ef80000000135375fb74097f3980000000019205a2dfb24cab <|
  consChunk 288 0x8000000007a694ed8d222e5d8000000001b8aa3ff1356b73800000000e47368a2b6b957e <|
  consChunk 288 0x8000000006c21d5d99d53d1f80000000021d7194c8e782198000000001be927a739bade9 <|
  consChunk 288 0x80000000007005339908ef558000000003694bc2e0867fab80000000021ccc63f9e46098 <|
  consChunk 288 0x8000000000002f44142203af800000000065621ed861b0ba80000000030c8468d4073ce8 <|
  0x80000000001b9e5e70620508800000000017a853e67c8f038000000000000007024f2ec2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3039` pass. -/
theorem node3039_first : firstCheck 3039 node3039 = true := by
  cega

/-- The fields `13` to `24` of the node `3039` pass. -/
theorem node3039_second : fieldsCheck 13 12 3039 node3039 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
