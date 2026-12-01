/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0513
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4200` to `4207` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4200` to `4207`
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

* `node4200` to `node4207`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4200_first`, `_second` to `node4207_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4200`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4200 : ℕ :=
  consChunk 288 0x7ffffffffffffcad7ea8685b7ffffffffffffc333e09d0e980000000000003cf6d75e659 <|
  consChunk 288 0x7ffffffffffffe72fbb8c19080000000000001fb10b0e5d7800000000000028b724fc9c9 <|
  consChunk 288 0x80000000000000d9810273687fffffffffffffa263c1b6c8800000000000011e1bead991 <|
  consChunk 288 0x7fffffffffffffc3b91f2b66800000000000007111f7c5757fffffffffffff622fcc3eb0 <|
  consChunk 288 0x8000000000000054b3e4e698800000000000004f30b030d97fffffffffffffa94e95d661 <|
  consChunk 288 0x800000000000001b70d0d41c7fffffffffffffa9afdc2b027fffffffffffffe8f36d732d <|
  consChunk 288 0x800000000000000d58ac84077fffffffffffffc92590b16e800000000000003b5db7cda0 <|
  consChunk 288 0x8000000000000027fb4ac2b680000000000000053c6b0f368000000000000039d40b626c <|
  consChunk 288 0x80000006824ef7ad0764a11a8000000664e80d971ea731687ffffffffffffffd8255cab4 <|
  consChunk 288 0x8000000219b10f9ff9c647a1800000033c5b01e5971df01c800000053193667c70d992fc <|
  consChunk 288 0x8000000016019c88e049cea280000000c7e832b9f3df3bf08000000163061cc8248db3b9 <|
  consChunk 288 0x8000000022b7a804af9233248000000044a2c9b32912ccad800000007bd83eee1677ea73 <|
  consChunk 288 0x800000000a50bdf7f9855961800000001358b4d40636b0e7800000000a98ae30e5d07f17 <|
  consChunk 288 0x800000000f51dcb0e49d79c980000000015bb9154f65430380000000107ab3867511563b <|
  consChunk 288 0x8000000006448f3d0ee3100d8000000008662fa4aceb2d08800000000223dbde92288ed9 <|
  consChunk 288 0x800000000065e05d1c0cb3d58000000007b68d4c2e5813208000000000e741a933a109e6 <|
  consChunk 288 0x8000000000000000192c0cd180000000002e8b0edd01fbf0800000000432883626b375e7 <|
  0x800000000006a104a6cc6b20800000000006a08bc8fbb597800000000000000001e1fbc4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4200` pass. -/
theorem node4200_first : firstCheck 4200 node4200 = true := by
  cega

/-- The fields `13` to `24` of the node `4200` pass. -/
theorem node4200_second : fieldsCheck 13 12 4200 node4200 = true := by
  cega

/-- The stored value of the node `4201`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4201 : ℕ :=
  consChunk 288 0x7ffffffffffffcb16c8c31e17ffffffffffffc36cfa6fe3080000000000003cc5a154aa5 <|
  consChunk 288 0x7ffffffffffffe766b28e39280000000000001f75d5a68c6800000000000028799f2c320 <|
  consChunk 288 0x80000000000000d7398518367fffffffffffffa35915e6a1800000000000011b470e5f3f <|
  consChunk 288 0x7fffffffffffffc440bbed40800000000000007015b6da507fffffffffffff63ceb4e137 <|
  consChunk 288 0x80000000000000544935cde2800000000000004efa0e3be37fffffffffffffa9d9625138 <|
  consChunk 288 0x800000000000001b6acbcd767fffffffffffffaa29fa94f77fffffffffffffe925a4205c <|
  consChunk 288 0x800000000000000d0da782e27fffffffffffffc96f97cfd0800000000000003ac8871b54 <|
  consChunk 288 0x80000000000000277104bafb80000000000000050b1fde368000000000000039419b7d78 <|
  consChunk 288 0x8000000688e9f7e37f79447b800000066c2f7fc933b552147ffffffffffffffd9c430d92 <|
  consChunk 288 0x800000021a075637351a8cd7800000033decb156e6b8488d8000000535aaa9c0f1bd75d9 <|
  consChunk 288 0x8000000015f531e009083be980000000c78c34e5fed315488000000162cde7aa555c0995 <|
  consChunk 288 0x8000000022a4c5366a44ea97800000004470d481eaf9721c800000007b86215c6394e6ac <|
  consChunk 288 0x800000000a5f6e51a61bf16880000000135557132d7aa4a2800000000a9253b661d67fec <|
  consChunk 288 0x800000000f59f483bb46944580000000015c6191e5d6fb6880000000107e70c7db4619bf <|
  consChunk 288 0x80000000064647eca4e0795f800000000865985641288569800000000222ba58b2255b50 <|
  consChunk 288 0x800000000062e6b6a11bf5728000000007b4abb4280dc4e38000000000e39fd2cc061a15 <|
  consChunk 288 0x80000000000000001950340580000000002d2e0c9d3cb57e80000000042e7e638c72f5f8 <|
  0x800000000006a6af707f3cdf800000000006a636e8856185800000000000000001e47804

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4201` pass. -/
theorem node4201_first : firstCheck 4201 node4201 = true := by
  cega

/-- The fields `13` to `24` of the node `4201` pass. -/
theorem node4201_second : fieldsCheck 13 12 4201 node4201 = true := by
  cega

/-- The stored value of the node `4202`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4202 : ℕ :=
  consChunk 288 0x7ffffffffffffcb583a56e767ffffffffffffc3a8eb371df80000000000003c91a47652a <|
  consChunk 288 0x7ffffffffffffe79ede862de80000000000001f3907799ca8000000000000283a10086ca <|
  consChunk 288 0x80000000000000d4ea343d227fffffffffffffa4524d42ca8000000000000118658fc5bc <|
  consChunk 288 0x7fffffffffffffc4c95d3e2d800000000000006f171d54cd7fffffffffffff6571cec5d8 <|
  consChunk 288 0x8000000000000053db72de5d800000000000004ebeea79327fffffffffffffaa660d154b <|
  consChunk 288 0x800000000000001b6378f7867fffffffffffffaaa8e587cb7fffffffffffffe95a07bbda <|
  consChunk 288 0x800000000000000cc2a4cfc67fffffffffffffc9bda081f6800000000000003a2fa08518 <|
  consChunk 288 0x8000000000000026e45237c68000000000000004dae8d4ce8000000000000038aaeeb227 <|
  consChunk 288 0x800000068f6f3dfd1d302d088000000673643fff8f6e03337ffffffffffffffdb4fb837f <|
  consChunk 288 0x800000021a536516a67aa3a8800000033f6f85ddd48ea71f8000000539ad3e3f2e769aa4 <|
  consChunk 288 0x8000000015e881a0ee1eb71980000000c72d567532b1a0f580000001628f4df13cd987a6 <|
  consChunk 288 0x80000000229233085bee785e80000000443efc3d1214fa43800000007b331ab228cfdb14 <|
  consChunk 288 0x800000000a6dda5e08a4d0c38000000013523d42012bb264800000000a8c1e55fd371835 <|
  consChunk 288 0x800000000f61df4a2aa586f480000000015ce4d7dac2352b8000000010824bda78df1c6a <|
  consChunk 288 0x800000000647f8f83190e347800000000864aac7d92a64488000000002219ba95b488a46 <|
  consChunk 288 0x80000000005ff9c9ab6675568000000007b29575f6fae9248000000000dff12748881209 <|
  consChunk 288 0x80000000000000001974141380000000002be59711c4539180000000042a533852eb1490 <|
  0x800000000006ac4ead309b91800000000006abd67dc73b7a800000000000000001e6f239

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4202` pass. -/
theorem node4202_first : firstCheck 4202 node4202 = true := by
  cega

/-- The fields `13` to `24` of the node `4202` pass. -/
theorem node4202_second : fieldsCheck 13 12 4202 node4202 = true := by
  cega

/-- The stored value of the node `4203`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4203 : ℕ :=
  consChunk 288 0x7ffffffffffffcb9c36cc69e7ffffffffffffc3e7ab096fe80000000000003c5ae7de4f5 <|
  consChunk 288 0x7ffffffffffffe7d8377959980000000000001efaa8b6612800000000000027f87fd40a6 <|
  consChunk 288 0x80000000000000d2936e5ccb7fffffffffffffa54f41323f800000000000011577de537d <|
  consChunk 288 0x7fffffffffffffc552efe7b4800000000000006e1652cb0f7fffffffffffff6718d590bd <|
  consChunk 288 0x80000000000000536aa274b6800000000000004e7f4b879e7fffffffffffffaaf4863a19 <|
  consChunk 288 0x800000000000001b5ad0deb97fffffffffffffab2c933b6b7fffffffffffffe9908e8281 <|
  consChunk 288 0x800000000000000c77b23e647fffffffffffffca0fa5b89f8000000000000039931981e8 <|
  consChunk 288 0x800000000000002655561e448000000000000004abcb57648000000000000038101fc45a <|
  consChunk 288 0x8000000695ddd9cebc59fefc800000067a856bfbc60c9a9e7ffffffffffffffdcc8208ba <|
  consChunk 288 0x800000021a94e3b91b99b4d18000000340e2fb3db6743876800000053d9a5983dbf33b80 <|
  consChunk 288 0x8000000015db87c64633b21380000000c6cb73e358187a2280000001624a1396b9bda371 <|
  consChunk 288 0x80000000227fe8124d8a20a980000000440d31165efdc929800000007adf12af66b1b578 <|
  consChunk 288 0x800000000a7c01479ddb7bcc80000000134f60e2857f51ab800000000a860aaa7591795a <|
  consChunk 288 0x800000000f6998536aeb007980000000015d447502bf0b798000000010863eefe4c774e8 <|
  consChunk 288 0x800000000649a0558e98f5768000000008636749a7c7d499800000000220805e5722d16f <|
  consChunk 288 0x80000000005d1bcaef5807478000000007b0483fe40f3e938000000000dc387a370ea9c0 <|
  consChunk 288 0x80000000000000001997ac5f80000000002ab248072faa3380000000042605e869d20a7c <|
  0x800000000006b1e18369b759800000000006b169af49112c800000000000000001e96a58

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4203` pass. -/
theorem node4203_first : firstCheck 4203 node4203 = true := by
  cega

/-- The fields `13` to `24` of the node `4203` pass. -/
theorem node4203_second : fieldsCheck 13 12 4203 node4203 = true := by
  cega

/-- The stored value of the node `4204`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4204 : ℕ :=
  consChunk 288 0x7ffffffffffffcbe2b4298347ffffffffffffc4293068c8380000000000003c21742996e <|
  consChunk 288 0x7ffffffffffffe812b46192b80000000000001ebac2b652e800000000000027b4f822269 <|
  consChunk 288 0x80000000000000d0359e05417fffffffffffffa64fc6546d80000000000001127e77307d <|
  consChunk 288 0x7fffffffffffffc5dd5bf92e800000000000006d13867dfa7fffffffffffff68c37af625 <|
  consChunk 288 0x8000000000000052f6d0fa68800000000000004e3b38ef9c7fffffffffffffab84b74edb <|
  consChunk 288 0x800000000000001b50d093d97fffffffffffffabb4f58ac57fffffffffffffe9c930873f <|
  consChunk 288 0x800000000000000c2cdb603e7fffffffffffffca659d1c1d8000000000000038f3089b4d <|
  consChunk 288 0x8000000000000025c435e2b780000000000000047dca07a88000000000000037714d81df <|
  consChunk 288 0x800000069c34e36398cce081800000068192291f1ddafd937ffffffffffffffde2dbdd38 <|
  consChunk 288 0x800000021acb7d9b285ef9088000000342469283f9648a4d8000000541713868657cca88 <|
  consChunk 288 0x8000000015ce408a270eae3380000000c6666bc5214f9b3a8000000161fdffb2612f54ae <|
  consChunk 288 0x80000000226ddb90382344178000000043db6456b2c79d45800000007a89f2ab6bc5c879 <|
  consChunk 288 0x800000000a89e22acddcc0b780000000134cbbe12f5cfdb6800000000a80158b6d479efa <|
  consChunk 288 0x800000000f711b07dc68d62180000000015d81f2fb22b3d580000000108a44867c54e6ee <|
  consChunk 288 0x80000000064b3c02d9dd5d6c800000000861ce1f88004f0680000000021f6914fe7d84ae <|
  consChunk 288 0x80000000005a4eb77d837acf8000000007adc1c3eb9c70418000000000d8787c46068b64 <|
  consChunk 288 0x800000000000000019bafc568000000000299484e06b397780000000042195a90e0e9a07 <|
  0x800000000006b767419b2e54800000000006b6efcb7a1d8c800000000000000001ebe058

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4204` pass. -/
theorem node4204_first : firstCheck 4204 node4204 = true := by
  cega

/-- The fields `13` to `24` of the node `4204` pass. -/
theorem node4204_second : fieldsCheck 13 12 4204 node4204 = true := by
  cega

/-- The stored value of the node `4205`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4205 : ℕ :=
  consChunk 288 0x7ffffffffffffcc2ba898a387ffffffffffffc46d720120180000000000003be551c8ee8 <|
  consChunk 288 0x7ffffffffffffe84e4c50afa80000000000001e795eba5d48000000000000276f82698e3 <|
  consChunk 288 0x80000000000000cdd12c14567fffffffffffffa753b1ddc5800000000000010f79d60216 <|
  consChunk 288 0x7fffffffffffffc6688a5310800000000000006c0ee64c227fffffffffffff6a71725cdc <|
  consChunk 288 0x8000000000000052800a5a15800000000000004df2b9f6ce7fffffffffffffac168adbe3 <|
  consChunk 288 0x800000000000001b45758e527fffffffffffffac41fe75c77fffffffffffffea03e5f62e <|
  consChunk 288 0x800000000000000be22ac9297fffffffffffffcabf7b959280000000000000384f84002f <|
  consChunk 288 0x80000000000000253116fe5d800000000000000450e6416d8000000000000036ce9736c9 <|
  consChunk 288 0x80000006a273ac95f2eb16b3800000068889d22e056f73f67ffffffffffffffdf80f6858 <|
  consChunk 288 0x800000021af6f9e1f0f2c18a800000034399f18e22ba30988000000545314b23060a8d58 <|
  consChunk 288 0x8000000015c0a9be1970a45280000000c5fe2a6c4fe838948000000161aaee7bf5335376 <|
  consChunk 288 0x80000000225c07add96cb0a38000000043a98d14938928ef800000007a33ad9cd309e748 <|
  consChunk 288 0x800000000a977c2cad584c0380000000134a49b02bb34ed3800000000a7a3cbf8beff864 <|
  consChunk 288 0x800000000f7863aa8c3dabb180000000015d9e889827440480000000108e584a93de4bb0 <|
  consChunk 288 0x80000000064cca5f2c9b3f9380000000085fdf9b5dd659e980000000021e56605f720bca <|
  consChunk 288 0x80000000005794320a2c352d8000000007ab002ad6957a878000000000d4b385414ce534 <|
  consChunk 288 0x800000000000000019de03688000000000288c758d53431b80000000041d01ed38fea05d <|
  0x800000000006bcdf7ee0c92c800000000006bc686974d2d5800000000000000001ee542f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4205` pass. -/
theorem node4205_first : firstCheck 4205 node4205 = true := by
  cega

/-- The fields `13` to `24` of the node `4205` pass. -/
theorem node4205_second : fieldsCheck 13 12 4205 node4205 = true := by
  cega

/-- The stored value of the node `4206`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4206 : ℕ :=
  consChunk 288 0x7ffffffffffffcc770c0594d7ffffffffffffc4b4685970980000000000003ba68760ac6 <|
  consChunk 288 0x7ffffffffffffe88af78de6d80000000000001e3684af7278000000000000272826a1d19 <|
  consChunk 288 0x80000000000000cb667228207fffffffffffffa85adedc55800000000000010c6a65ce1c <|
  consChunk 288 0x7fffffffffffffc6f46a2879800000000000006b0895ba417fffffffffffff6c227c5d84 <|
  consChunk 288 0x8000000000000052065381d9800000000000004da5d4952d7fffffffffffffaca9f3d6fe <|
  consChunk 288 0x800000000000001b38b985427fffffffffffffacd3a4877a7fffffffffffffea40a5419c <|
  consChunk 288 0x800000000000000b97ab6e907fffffffffffffcb1d39cf708000000000000037a8a03b90 <|
  consChunk 288 0x80000000000000249c1c81d280000000000000042521ae67800000000000003628193c8c <|
  consChunk 288 0x80000006a899e634669d303b800000068f6c1993d1981a757ffffffffffffffe0c22e94d <|
  consChunk 288 0x800000021b174cfbb993fcec8000000344dcfa9ad1cc612b8000000548da56459a3fbd04 <|
  consChunk 288 0x8000000015b2c3c6875f2f2c80000000c592b2735ac55fef800000016150dea390b87b30 <|
  consChunk 288 0x80000000224a6b1d320b1863800000004377ab8a2030d5808000000079dc45e7e9592b48 <|
  consChunk 288 0x800000000aa4ce91c13c4e9a800000001348080600e64044800000000a747f74d0eb41f6 <|
  consChunk 288 0x800000000f7f6feb5b55916b80000000015d9ae08f3cf6c980000000109277b406f0bd27 <|
  consChunk 288 0x80000000064e4a7151fa0dda80000000085d9c36a68d250680000000021d48b65e442d62 <|
  consChunk 288 0x800000000054ed721b4404368000000007a8026efdd33cd08000000000d0eb730eceff27 <|
  consChunk 288 0x80000000000000001a00c1108000000000279a05644cfd3e8000000004184a965495875d <|
  0x800000000006c24a1bb66215800000000006c1d369b3cb3f800000000000000001f0c5d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4206` pass. -/
theorem node4206_first : firstCheck 4206 node4206 = true := by
  cega

/-- The fields `13` to `24` of the node `4206` pass. -/
theorem node4206_second : fieldsCheck 13 12 4206 node4206 = true := by
  cega

/-- The stored value of the node `4207`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4207 : ℕ :=
  consChunk 288 0x7ffffffffffffccc4d952ddd7ffffffffffffc4fe0f1770c80000000000003b651892290 <|
  consChunk 288 0x7ffffffffffffe8c8b06e2f880000000000001df23a405f4800000000000026deea3841e <|
  consChunk 288 0x80000000000000c8f5b0401f7fffffffffffffa965323b818000000000000109507578de <|
  consChunk 288 0x7fffffffffffffc780f53f4e800000000000006a00a70c197fffffffffffff6dd66f95bf <|
  consChunk 288 0x800000000000005189a56478800000000000004d548cc62f7fffffffffffffad3ef363ed <|
  consChunk 288 0x800000000000001b2a8f2c397fffffffffffffad69e6269a7fffffffffffffea7f61a1ba <|
  consChunk 288 0x800000000000000b4d69d2797fffffffffffffcb7ed7ad4a8000000000000036fe6f56db <|
  consChunk 288 0x800000000000002405654a3e8000000000000003fa7f975480000000000000357dea654b <|
  consChunk 288 0x80000006aea7b083f50bb5e780000006963918983b8765087ffffffffffffffe1f1b5d93 <|
  consChunk 288 0x800000021b2ca05d33324ff880000003460fd6b816a4ae7c800000054c6c816798c60098 <|
  consChunk 288 0x8000000015a49203051c7c5080000000c524205532522e9e8000000160eff7157020b2a1 <|
  consChunk 288 0x80000000223909a1dc09b633800000004345ca5401806bde800000007983cfb2d2dcbab3 <|
  consChunk 288 0x800000000ab1d8cfcd74cda3800000001345f71782f2ea41800000000a6ede65e79c8180 <|
  consChunk 288 0x800000000f863f29a49666d880000000015d7702104c1cb1800000001096a23e3239265d <|
  consChunk 288 0x80000000064fbc0be799ce4480000000085b04a59ab374b880000000021c406769596b9f <|
  consChunk 288 0x8000000000525b479b7fed608000000007a4c88a841f66788000000000cd21a402244c38 <|
  consChunk 288 0x80000000000000001a2334d4800000000026bcece1188a70800000000413700e98279a40 <|
  0x800000000006c7a765f95bb2800000000006c7311a1342c3800000000000000001f3353a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4207` pass. -/
theorem node4207_first : firstCheck 4207 node4207 = true := by
  cega

/-- The fields `13` to `24` of the node `4207` pass. -/
theorem node4207_second : fieldsCheck 13 12 4207 node4207 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
