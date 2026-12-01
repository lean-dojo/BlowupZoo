/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0346
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2864` to `2871` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2864` to `2871`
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

* `node2864` to `node2871`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2864_first`, `_second` to `node2871_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2864`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2864 : ℕ :=
  consChunk 288 0x7ffffffffffffdd46a5295947ffffffffffffad184ef816f8000000000000150313a2ffe <|
  consChunk 288 0x7ffffffffffffe74f30c34ec80000000000001396a47de1b800000000000026293e39bc0 <|
  consChunk 288 0x80000000000000dc5a072ab47fffffffffffff41f7ac60d480000000000000a25a903b40 <|
  consChunk 288 0x7fffffffffffff942eeb40838000000000000074c8967eb67fffffffffffff80805fc9e6 <|
  consChunk 288 0x80000000000000630f3593f280000000000000445545efa27fffffffffffffd9b758fb44 <|
  consChunk 288 0x7ffffffffffffffcf98be9647fffffffffffffbe75113465800000000000000f29d953b8 <|
  consChunk 288 0x80000000000000062b8b0b777fffffffffffffc07fee415d800000000000002abb2f344c <|
  consChunk 288 0x800000000000002a3a19b64980000000000000127ed5e02c80000000000000253ce90dad <|
  consChunk 288 0x8000000008c2cc26dfb847b4800000000519029126186fcb800000000000000bc87dd9e1 <|
  consChunk 288 0x8000000000e29d2ea7e747158000000001a05ebec4255be98000000002797e3bbd22c06e <|
  consChunk 288 0x80000000001749124cb1677c80000000005023a7692bee968000000000a7b930fff2f06f <|
  consChunk 288 0x800000000014da1dd189dc128000000000205dc7211a655a80000000003bffba2343f2aa <|
  consChunk 288 0x80000000000561584934a80080000000000c2e4f40d539fc80000000000602dad9a3805c <|
  consChunk 288 0x8000000000068bf82d7ddc0e800000000000c7c621b4ed6c800000000008f2b4ccfef556 <|
  consChunk 288 0x8000000000030cc9beb1ae51800000000002d0ab5117c939800000000001fe52a103e1ec <|
  consChunk 288 0x80000000000057b768df5712800000000003a976b842de97800000000000641adeb0027a <|
  consChunk 288 0x8000000000000031fa9c07d8800000000000784d3d507502800000000001a1e68cec282d <|
  0x80000000000150b646f98b6d800000000000d288c8fc136880000000000000004d4ee77d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2864` pass. -/
theorem node2864_first : firstCheck 2864 node2864 = true := by
  cega

/-- The fields `13` to `24` of the node `2864` pass. -/
theorem node2864_second : fieldsCheck 13 12 2864 node2864 = true := by
  cega

/-- The stored value of the node `2865`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2865 : ℕ :=
  consChunk 288 0x7ffffffffffffdd058ccfc497ffffffffffffac36201da5480000000000001520a17b226 <|
  consChunk 288 0x7ffffffffffffe70a637a49c800000000000013b9e06ea2680000000000002695c8d3040 <|
  consChunk 288 0x80000000000000de72f1163f7fffffffffffff3f527294e380000000000000a357fa1dc6 <|
  consChunk 288 0x7fffffffffffff9223d1c776800000000000007563f001fa7fffffffffffff7f3171c4bc <|
  consChunk 288 0x8000000000000063d429bfba80000000000000452fbd175d7fffffffffffffd9aa846a87 <|
  consChunk 288 0x7ffffffffffffffcba7f91e67fffffffffffffbd948ceae7800000000000000fd0f29f4c <|
  consChunk 288 0x8000000000000005dd3189257fffffffffffffc007fe96bd800000000000002b3d2b7240 <|
  consChunk 288 0x800000000000002a844e3d8a8000000000000012fb9d65278000000000000025b753c515 <|
  consChunk 288 0x8000000008e1b295fee8ddb9800000000526dee03edad967800000000000000c108b66b9 <|
  consChunk 288 0x8000000000e6389c579cbc1c8000000001a5d12cc5202157800000000283546befafb17f <|
  consChunk 288 0x8000000000178f9f7df278318000000000517a9e94118df98000000000a9e1b02a58ce3a <|
  consChunk 288 0x8000000000151cc6b552b8d4800000000020e59515d8cca280000000003cc73a3a7b543f <|
  consChunk 288 0x80000000000574a180e4c86180000000000c6970a72110a38000000000061cda37239dc2 <|
  consChunk 288 0x800000000006a7a0ce760f90800000000000cd9118a0cd9980000000000908f525275b46 <|
  consChunk 288 0x80000000000312eed3801aaa800000000002da96d17bf463800000000002090cce6758a6 <|
  consChunk 288 0x8000000000005aa98e14e833800000000003b9f6a04c4f85800000000000670dbebed010 <|
  consChunk 288 0x80000000000000331a554e898000000000007bec816a0054800000000001a5823c59e0ef <|
  0x800000000001523e27c44dd0800000000000d4938deb27cf80000000000000004d8472bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2865` pass. -/
theorem node2865_first : firstCheck 2865 node2865 = true := by
  cega

/-- The fields `13` to `24` of the node `2865` pass. -/
theorem node2865_second : fieldsCheck 13 12 2865 node2865 = true := by
  cega

/-- The stored value of the node `2866`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2866 : ℕ :=
  consChunk 288 0x7ffffffffffffdcc5914b4c17ffffffffffffab534b641c58000000000000153cc02cad6 <|
  consChunk 288 0x7ffffffffffffe6c54ea53c2800000000000013dc653108380000000000002702de84d4a <|
  consChunk 288 0x80000000000000e08aefdf437fffffffffffff3ca55316dc80000000000000a44de91593 <|
  consChunk 288 0x7fffffffffffff900e84fc778000000000000075f951060f7fffffffffffff7de27aae35 <|
  consChunk 288 0x800000000000006496832ff080000000000000460c1cb54c7fffffffffffffd9a138f9a9 <|
  consChunk 288 0x7ffffffffffffffc79813ec27fffffffffffffbcb1c916ad80000000000000107d6f29a8 <|
  consChunk 288 0x80000000000000058a48e3057fffffffffffffbf9270abb1800000000000002bc07faff6 <|
  consChunk 288 0x800000000000002accd8bc6f80000000000000137c01fcda8000000000000026331e06b7 <|
  consChunk 288 0x8000000009011d858f9213c5800000000534f117965bcfc7800000000000000c5a7661e5 <|
  consChunk 288 0x8000000000e9e6bb46fa6a7d8000000001ab58e8ee0a3a3180000000028d5ce2810b8dee <|
  consChunk 288 0x800000000017d6f03a2b49b4800000000052d8b30957f7a48000000000ac127d7301ddec <|
  consChunk 288 0x800000000015609ae2cf7615800000000021700a56bf1be580000000003d91dcf573cbc9 <|
  consChunk 288 0x800000000005883a75bbd0de80000000000ca5de48ed4b3a80000000000637462abef5d0 <|
  consChunk 288 0x800000000006c3cbfcfd3239800000000000d38aef56cfe78000000000091f7a5ebf86fd <|
  consChunk 288 0x80000000000319204684a993800000000002e4a9b306259a8000000000021401cbf9a299 <|
  consChunk 288 0x8000000000005db5a6353129800000000003cac7ddbed9db8000000000006a227cd165ab <|
  consChunk 288 0x80000000000000344178111b8000000000007fa6c9169e9f800000000001a927ca05e305 <|
  0x80000000000153c9e1eb6ec3800000000000d6a61b8a04b680000000000000004dba0fd2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2866` pass. -/
theorem node2866_first : firstCheck 2866 node2866 = true := by
  cega

/-- The fields `13` to `24` of the node `2866` pass. -/
theorem node2866_second : fieldsCheck 13 12 2866 node2866 = true := by
  cega

/-- The stored value of the node `2867`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2867 : ℕ :=
  consChunk 288 0x7ffffffffffffdc86dab6e6b7ffffffffffffaa6ffa55e428000000000000155747c199c <|
  consChunk 288 0x7ffffffffffffe680059debe800000000000013fe16966278000000000000277067e9525 <|
  consChunk 288 0x80000000000000e2a0fbc90e7fffffffffffff39f091c05480000000000000a53b20cb2a <|
  consChunk 288 0x7fffffffffffff8def1e7f9f800000000000007687d89f5f7fffffffffffff7c9442d503 <|
  consChunk 288 0x800000000000006555a4f7d08000000000000046ea62b9777fffffffffffffd99c0afbb7 <|
  consChunk 288 0x7ffffffffffffffc3642602e7fffffffffffffbbccfb56d880000000000000112f50803d <|
  consChunk 288 0x800000000000000532c503357fffffffffffffbf1fb73eac800000000000002c4531af57 <|
  consChunk 288 0x800000000000002b1389e33a800000000000001400443a978000000000000026b0270782 <|
  consChunk 288 0x8000000009210cc4ffb32d43800000000543391385b89cc8800000000000000ca62afbd4 <|
  consChunk 288 0x8000000000eda7295ff7d0be8000000001b0f51a29ca25e680000000029797340efde33d <|
  consChunk 288 0x8000000000181ef32a7630888000000000543da2b686561b8000000000ae4b0d9ebeca5f <|
  consChunk 288 0x800000000015a57d99d8c0c9800000000021fcfa785456d880000000003e5f590a829db8 <|
  consChunk 288 0x8000000000059c2577b9b87280000000000ce388839c6bde80000000000652151ecf9000 <|
  consChunk 288 0x800000000006e073a1cac788800000000000d9b63c3d41c580000000000936345d9395ae <|
  consChunk 288 0x8000000000031f578d806497800000000002eee535d7cb7c8000000000021f2db373274d <|
  consChunk 288 0x80000000000060dd414d362e800000000003dbe7da7eb6a58000000000006d5b8c199f08 <|
  consChunk 288 0x8000000000000035703c0c0f800000000000837d191a1b54800000000001acd6455f6480 <|
  0x80000000000155599142a80f800000000000d8c0ae08e04a80000000000000004defb6de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2867` pass. -/
theorem node2867_first : firstCheck 2867 node2867 = true := by
  cega

/-- The fields `13` to `24` of the node `2867` pass. -/
theorem node2867_second : fieldsCheck 13 12 2867 node2867 = true := by
  cega

/-- The stored value of the node `2868`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2868 : ℕ :=
  consChunk 288 0x7ffffffffffffdc498efa5ed7ffffffffffffa98c54b9ac28000000000000157012679e6 <|
  consChunk 288 0x7ffffffffffffe63a998e02b8000000000000141eda7fb36800000000000027de4ffe88a <|
  consChunk 288 0x80000000000000e4b42a642b7fffffffffffff373468836180000000000000a61e846daf <|
  consChunk 288 0x7fffffffffffff8bc5a71e6180000000000000770eb8b1cf7fffffffffffff7b4775f615 <|
  consChunk 288 0x8000000000000066110004e68000000000000047ca8bcbe57fffffffffffffd99b7ab4bc <|
  consChunk 288 0x7ffffffffffffffbf08254b37fffffffffffffbae65017708000000000000011e6a19a8b <|
  consChunk 288 0x8000000000000004d690d97a7fffffffffffffbeb03ba70a800000000000002ccb46def4 <|
  consChunk 288 0x800000000000002b583458d48000000000000014889df59c80000000000000272e546f4c <|
  consChunk 288 0x80000000094181037a42ea30800000000551b7160a746e06800000000000000cf39b4ed6 <|
  consChunk 288 0x8000000000f179bee86f44248000000001b6a53a9e82a0ac8000000002a2036f6d30e7ff <|
  consChunk 288 0x800000000018679b4527921f800000000055a948052d7ff98000000000b08b03895c34ad <|
  consChunk 288 0x800000000015eb5beb3f435f8000000000228c47b2b5b89180000000003f2f7c3bc2d4fd <|
  consChunk 288 0x800000000005b064bc81f8aa80000000000d22659b75c0988000000000066d3ffd1697a9 <|
  consChunk 288 0x800000000006fd93bda4e39d800000000000e0155792486c8000000000094d179e44b502 <|
  consChunk 288 0x800000000003258feff8b10f800000000002f94a881bf3128000000000022a8de073f762 <|
  consChunk 288 0x8000000000006421d01a5cc6800000000003ed5509ac054980000000000070bb35c2982e <|
  consChunk 288 0x8000000000000036a6dad59a8000000000008770729efc8a800000000001b08d220bdf95 <|
  0x80000000000156ed31c6617f800000000000dae3544f39bb80000000000000004e2570b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2868` pass. -/
theorem node2868_first : firstCheck 2868 node2868 = true := by
  cega

/-- The fields `13` to `24` of the node `2868` pass. -/
theorem node2868_second : fieldsCheck 13 12 2868 node2868 = true := by
  cega

/-- The stored value of the node `2869`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2869 : ℕ :=
  consChunk 288 0x7ffffffffffffdc0dcefa8707ffffffffffffa8a87d9c74b80000000000001586ff1130c <|
  consChunk 288 0x7ffffffffffffe5f517241e28000000000000143e9b438f48000000000000284c86c31bf <|
  consChunk 288 0x80000000000000e6c3cd4f177fffffffffffff3470fb6abf80000000000000a6f736fb5f <|
  consChunk 288 0x7fffffffffffff8992098e7980000000000000778d4c71527fffffffffffff79fc88852f <|
  consChunk 288 0x8000000000000066c82385998000000000000048ac9239ff7fffffffffffffd99fe1e3ac <|
  consChunk 288 0x7ffffffffffffffba81a5e077fffffffffffffb9fde1ec1f8000000000000012a37e1642 <|
  consChunk 288 0x80000000000000047588055c7fffffffffffffbe4452b824800000000000002d52c34906 <|
  consChunk 288 0x800000000000002b9aaf29d48000000000000015153b9d5c8000000000000027ad985737 <|
  consChunk 288 0x8000000009627c66a7a923418000000005606c02d0646a4c800000000000000d42c506c5 <|
  consChunk 288 0x8000000000f55eb5a47d5a4c8000000001bc6951ba47684c8000000002aca26bebd01720 <|
  consChunk 288 0x800000000018b0e3094e3e548000000000571bada3be23fd8000000000b2d2503abfd70c <|
  consChunk 288 0x8000000000163233533a9dbc8000000000231ded5bef6012800000000040023b58f739b6 <|
  consChunk 288 0x800000000005c4fa4104775280000000000d6275ef90756280000000000688c41625673e <|
  consChunk 288 0x8000000000071b2beeff60fe800000000000e6aa303adefc80000000000964205ab55b85 <|
  consChunk 288 0x8000000000032bc7c095acbc80000000000303dab36e27a88000000000023621db2c6f19 <|
  consChunk 288 0x80000000000067848466ed68800000000003ff0fa84c538b800000000000744372373f47 <|
  consChunk 288 0x8000000000000037e58fef2c8000000000008b81c616da26800000000001b44c736bb0ec <|
  0x80000000000158852d60cccb800000000000dd0ec87ad09680000000000000004e5b0999

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2869` pass. -/
theorem node2869_first : firstCheck 2869 node2869 = true := by
  cega

/-- The fields `13` to `24` of the node `2869` pass. -/
theorem node2869_second : fieldsCheck 13 12 2869 node2869 = true := by
  cega

/-- The stored value of the node `2870`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2870 : ℕ :=
  consChunk 288 0x7ffffffffffffdbd3b517dba7ffffffffffffa7c491b23738000000000000159bf2d56e8 <|
  consChunk 288 0x7ffffffffffffe5af85520ee8000000000000145d48fd4f1800000000000028bb02a3bb3 <|
  consChunk 288 0x80000000000000e8cf83371c7fffffffffffff31a65180cc80000000000000a7c4acc69b <|
  consChunk 288 0x7fffffffffffff87540b4b2a80000000000000780325327a7fffffffffffff78b3a92de3 <|
  consChunk 288 0x80000000000000677ac63ae18000000000000049906d33787fffffffffffffd9a969c85f <|
  consChunk 288 0x7ffffffffffffffb5d041a087fffffffffffffb913b4d06c800000000000001366163b78 <|
  consChunk 288 0x80000000000000040f735bb47fffffffffffffbddc3684c5800000000000002ddba8ba57 <|
  consChunk 288 0x800000000000002bdad6efbf8000000000000015a638804880000000000000282df4a30f <|
  consChunk 288 0x80000000098402d7fddb04ab80000000056f597b3b7c4e57800000000000000d93b4a770 <|
  consChunk 288 0x8000000000f956bc5033793b8000000001c24211152f6f998000000002b775efd1b7e1a5 <|
  consChunk 288 0x800000000018face1feb70058000000000589518747ad6558000000000b52142b47ebdc2 <|
  consChunk 288 0x8000000000167a14e7fa3b58800000000023b2052de00ce4800000000040d7ba191f5b9f <|
  consChunk 288 0x800000000005d9e7ba0bfecb80000000000da3c619de419d800000000006a4a41a862510 <|
  consChunk 288 0x8000000000073940388fdf64800000000000ed763987ed0f8000000000097b540d058c40 <|
  consChunk 288 0x8000000000033200f289c1078000000000030e96936fc00d80000000000241ebcf2ff9e7 <|
  consChunk 288 0x8000000000006b063fba7edf800000000004111a203a81f580000000000077f5d74e0546 <|
  consChunk 288 0x80000000000000392c98d7b28000000000008fb1ea56e8b3800000000001b81507a4652a <|
  0x8000000000015a215089564e800000000000df42b261913f80000000000000004e90b018

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2870` pass. -/
theorem node2870_first : firstCheck 2870 node2870 = true := by
  cega

/-- The fields `13` to `24` of the node `2870` pass. -/
theorem node2870_second : fieldsCheck 13 12 2870 node2870 = true := by
  cega

/-- The stored value of the node `2871`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2871 : ℕ :=
  consChunk 288 0x7ffffffffffffdb9b55565dd7ffffffffffffa6e0a76ff7f800000000000015aed8bb7ce <|
  consChunk 288 0x7ffffffffffffe569e55e8f48000000000000147ad9778ec80000000000002929c064849 <|
  consChunk 288 0x80000000000000ead7372f8c7fffffffffffff2ed454391f80000000000000a886aa2968 <|
  consChunk 288 0x7fffffffffffff850b4d33d28000000000000078700a99f97fffffffffffff776cc1e1eb <|
  consChunk 288 0x800000000000006828c69284800000000000004a76107f687fffffffffffffd9b80bf173 <|
  consChunk 288 0x7ffffffffffffffb0f59045f7fffffffffffffb827b6651380000000000000142eaee26a <|
  consChunk 288 0x8000000000000003a4090e307fffffffffffffbd7806719f800000000000002e65f64fba <|
  consChunk 288 0x800000000000002c188d695380000000000000163b9edefc8000000000000028af7af173 <|
  consChunk 288 0x8000000009a619f7259e4e1380000000057e81d3fa8bfbfb800000000000000de685b5b5 <|
  consChunk 288 0x8000000000fd62f1f56af6c98000000001c830cd89313de58000000002c280a63a688bb4 <|
  consChunk 288 0x800000000019456903ef3ff680000000005a160554feac568000000000b77883d57ca815 <|
  consChunk 288 0x800000000016c324610a548e80000000002448c61cee78db800000000041b048fc237e4e <|
  consChunk 288 0x800000000005ef2e975fda7780000000000de66e7b9d1402800000000006c0e7eb7d2a1d <|
  consChunk 288 0x80000000000757d8daa6356b800000000000f47a760098f580000000000992c0f8936080 <|
  consChunk 288 0x8000000000033840e8f8cd9d800000000003197ed7c31a898000000000024df071ee845d <|
  consChunk 288 0x8000000000006ea79433d41e8000000000042378f647c3cd8000000000007bd39f4245e9 <|
  consChunk 288 0x800000000000003a7c351ea8800000000000940199faa08b800000000001bbe85c1c6f6c <|
  0x8000000000015bc1a05007c8800000000000e17f58242b5480000000000000004ec65a7d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2871` pass. -/
theorem node2871_first : firstCheck 2871 node2871 = true := by
  cega

/-- The fields `13` to `24` of the node `2871` pass. -/
theorem node2871_second : fieldsCheck 13 12 2871 node2871 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
