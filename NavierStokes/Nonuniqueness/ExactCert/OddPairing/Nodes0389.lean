/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0377
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3112` to `3119` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3112` to `3119`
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

* `node3112` to `node3119`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3112_first`, `_second` to `node3119_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3112`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3112 : ℕ :=
  consChunk 288 0x80000000000bb032ad2127248000000000180605dec168137fffffffffec9b7e3384ac42 <|
  consChunk 288 0x800000000004c166ea85cad77ffffffffff7b72cf14806cf7ffffffffff837e51ec0469b <|
  consChunk 288 0x7ffffffffffcb91a5d2d54b78000000000017c5755efcd607ffffffffffb2ada47b794d5 <|
  consChunk 288 0x800000000000480fbf1ddc017ffffffffffd890d8e3b10be80000000000294ed9d3d0a78 <|
  consChunk 288 0x7ffffffffffe5be0accced647fffffffffff188b6f6260788000000000017b344a8e5944 <|
  consChunk 288 0x7fffffffffffb5594b10056c800000000001180b5da65f9a8000000000005fe4df1f18c2 <|
  consChunk 288 0x7fffffffffff98a57046537b8000000000010930dd6a1c167fffffffffff76b8480fcb6d <|
  consChunk 288 0x7fffffffffff7441129873337ffffffffffff02f0659ad547fffffffffff33b848bbf5ef <|
  consChunk 288 0x800000ec6c78f80d9702bf0080000062ca14b6a1980949508000000000000fd73df51625 <|
  consChunk 288 0x80000020e8e4fe44aff347d08000002344347c6027b6dcc080000058bbcc37ed80ce5a20 <|
  consChunk 288 0x80000001b462e4cfb47859f88000000a4f6127b7bd66fe128000000ff9067be9644b3fa4 <|
  consChunk 288 0x800000028b79fc282db97acf8000000395373d9573b2d30680000006c8727048c9d514b1 <|
  consChunk 288 0x800000009cd261cf2fc71fcd800000011f39fcd371d443a480000000836473f818c0c1cd <|
  consChunk 288 0x80000000dc533e0569e48942800000000478719b13c5cf6a800000010ac795c2f0f8dc0e <|
  consChunk 288 0x800000005b4e72dc5d97d5e680000000466bc94c7428a2018000000016cde86629231cbc <|
  consChunk 288 0x80000000027482961609ac62800000006cfe2f12d3f8f5098000000006d253dcc9eebd32 <|
  consChunk 288 0x80000000000047ebe045dde38000000000a4c51072c83784800000002c1e7186dd3c002d <|
  0x800000000098b9c79255cf4880000000009b554c82a5a2bb80000000000000081ce16e61

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3112` pass. -/
theorem node3112_first : firstCheck 3112 node3112 = true := by
  cega

/-- The fields `13` to `24` of the node `3112` pass. -/
theorem node3112_second : fieldsCheck 13 12 3112 node3112 = true := by
  cega

/-- The stored value of the node `3113`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3113 : ℕ :=
  consChunk 288 0x80000000000c9f537d16b3f580000000001979a7058253c67fffffffffebc7420e38aeb2 <|
  consChunk 288 0x800000000005297d6f6184a87ffffffffff72b0ca67a94637ffffffffff7a0f3213e65f7 <|
  consChunk 288 0x7ffffffffffc75b619154b6b800000000001a0de25abb30a7ffffffffffadef3a0126b33 <|
  consChunk 288 0x8000000000005edc467666007ffffffffffd624acde4982a800000000002c2d3024a07c3 <|
  consChunk 288 0x7ffffffffffe43cbb5990b7a7fffffffffff03c1809f071880000000000193502745de68 <|
  consChunk 288 0x7fffffffffffae2d7a540e0f80000000000131715bfc34a38000000000005f4f900f4dc5 <|
  consChunk 288 0x7fffffffffff97bfca0b9f5e800000000001155146c011037fffffffffff68c7bf7029a1 <|
  consChunk 288 0x7fffffffffff6ba85ce797397fffffffffffec60191b6fc67fffffffffff21266dc136cb <|
  consChunk 288 0x800000eb96f27eac51ae010080000062a6dfc7a9309a1a3080000000000010af4d2dc720 <|
  consChunk 288 0x80000020ccd6f1565fbb59f8800000231ff2a973ede611588000005870be0c6166c07d80 <|
  consChunk 288 0x80000001b24117921fd586888000000a451ffdb4cb08cebc8000000fea6c8bec91e25f38 <|
  consChunk 288 0x800000028a0684f3564b41748000000390d38dcfc62a0d0980000006c395f26d817a1ba1 <|
  consChunk 288 0x800000009c3d0d9ae59848c1800000011deb1473fc9415e78000000082b31967b3718dc8 <|
  consChunk 288 0x80000000dbaa45189e9d36bd800000000460e9bb026a8b508000000109d6c609aad4cf99 <|
  consChunk 288 0x800000005ac1ade5e6281093800000004624f15b95ca61bc8000000016c6f7493e9e742d <|
  consChunk 288 0x8000000002680a314dc71e58800000006cc3d29838643b228000000006be166c4deec109 <|
  consChunk 288 0x8000000000004657b587ca018000000000a706f2aabc320d800000002bdc69ebbda92b7b <|
  0x80000000009899d2d0aca5ef80000000009b2fd2acc76929800000000000000805d216de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3113` pass. -/
theorem node3113_first : firstCheck 3113 node3113 = true := by
  cega

/-- The fields `13` to `24` of the node `3113` pass. -/
theorem node3113_second : fieldsCheck 13 12 3113 node3113 = true := by
  cega

/-- The stored value of the node `3114`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3114 : ℕ :=
  consChunk 288 0x80000000000d817db832aafe80000000001ad5e6fda89d407fffffffffeb0362ea15ee79 <|
  consChunk 288 0x8000000000058c2c79d7d84c7ffffffffff6a75825b54e477ffffffffff7126790b4c55a <|
  consChunk 288 0x7ffffffffffc35e939b6960e800000000001c39ffd1477e67ffffffffffa97ddb367ee80 <|
  consChunk 288 0x80000000000074fc241c448a7ffffffffffd3dfcc4ec42a4800000000002ee03208a72d0 <|
  consChunk 288 0x7ffffffffffe2d5f224ef2b37ffffffffffef002ca809bb5800000000001a9f5b0d9fee8 <|
  consChunk 288 0x7fffffffffffa74894b81d82800000000001499a15905c8e8000000000005e83a0d1c67d <|
  consChunk 288 0x7fffffffffff971722f62c1f80000000000120724916a12d7fffffffffff5b8033bed99d <|
  consChunk 288 0x7fffffffffff6398f0537edb7fffffffffffe8c5aa56d56b7fffffffffff0f7cb012c074 <|
  consChunk 288 0x800000eac5b9e3cb4e1e62408000006283cfd9e5790a971080000000000011871eb33aca <|
  consChunk 288 0x80000020b0f8dee1a027054080000022fc2d9f2e21c5df208000005825eaa240adfd4880 <|
  consChunk 288 0x80000001b03858d22c789f1d8000000a3ad185fc7cc41dac8000000fdc0a93a57b7cd6b4 <|
  consChunk 288 0x800000028893231119f278df800000038c7100d3c5d2025f80000006bed2e48ce3865788 <|
  consChunk 288 0x800000009baad83e6edb26fa800000011c9992283409460e800000008206ca3c78b014cb <|
  consChunk 288 0x80000000db09be4037b02a7d80000000044859ddd86c2fa28000000108e1e850198e2582 <|
  consChunk 288 0x800000005a303649fff7e75c8000000045de86b86e8254f88000000016c027cbb6818287 <|
  consChunk 288 0x80000000025c3de41238ef21800000006c8f4ce323deb0628000000006a91655d9cc4f43 <|
  consChunk 288 0x80000000000044c26d8abfff8000000000a94550c5cb2bf8800000002b9930221f91d893 <|
  0x8000000000985d16462e0a3180000000009aed02945753db8000000000000007ee6ac992

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3114` pass. -/
theorem node3114_first : firstCheck 3114 node3114 = true := by
  cega

/-- The fields `13` to `24` of the node `3114` pass. -/
theorem node3114_second : fieldsCheck 13 12 3114 node3114 = true := by
  cega

/-- The stored value of the node `3115`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3115 : ℕ :=
  consChunk 288 0x80000000000e56673ed4a18480000000001c1a6f8be9026e7fffffffffea4ff1d9284a4a <|
  consChunk 288 0x800000000005e950c90a81247ffffffffff62c32e9a0161e7ffffffffff68c705f625788 <|
  consChunk 288 0x7ffffffffffbf9c98abd9f11800000000001e48e135129bf7ffffffffffa55a8ee420f34 <|
  consChunk 288 0x8000000000008a61105e8e807ffffffffffd1c2c114e80a88000000000031672069f7a2a <|
  consChunk 288 0x7ffffffffffe189f1af703487ffffffffffedd570a536cfa800000000001bf202ccb8af8 <|
  consChunk 288 0x7fffffffffffa0ad5c5f4f12800000000001607b749a83968000000000005d84fda04ed8 <|
  consChunk 288 0x7fffffffffff96a871251c938000000000012a94918fcd3f7fffffffffff4ee74c9c2cef <|
  consChunk 288 0x7fffffffffff5c1350c313087fffffffffffe561a4946f567ffffffffffefec33add7307 <|
  consChunk 288 0x800000e9f717831a1feeb4c0800000625fb5c2d06bcb61d0800000000000125da2749a66 <|
  consChunk 288 0x800000209516370e3bdc4dd880000022d8bf1ef47c358fa080000057daf713a038c34ea0 <|
  consChunk 288 0x80000001ae480b703f6550248000000a3063f7c102e8b6188000000fcdd4815214bbc9c8 <|
  consChunk 288 0x80000002871a275e89311ce080000003880b88eeb81013ab80000006ba221f0e353875b1 <|
  consChunk 288 0x800000009b1b67c036b4caa8800000011b4474f6d49542ac800000008161026a0929d4cc <|
  consChunk 288 0x80000000da7125ad856d5ad480000000042ed618ab4412f88000000107e648e1192af10e <|
  consChunk 288 0x80000000599940b0007fedbd80000000459882b2472ca8b98000000016b991f79270d115 <|
  consChunk 288 0x800000000251168d21581f09800000006c60278c726fa1708000000006935b91b8541f85 <|
  consChunk 288 0x800000000000432ce046485e8000000000ab7e854538f87e800000002b54be01fbbfeb0b <|
  0x800000000098042f9441559080000000009a8d7fb16acc278000000000000007d6b204d6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3115` pass. -/
theorem node3115_first : firstCheck 3115 node3115 = true := by
  cega

/-- The fields `13` to `24` of the node `3115` pass. -/
theorem node3115_second : fieldsCheck 13 12 3115 node3115 = true := by
  cega

/-- The stored value of the node `3116`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3116 : ℕ :=
  consChunk 288 0x80000000000f1dd774c80b1180000000001d47080e374e9d7fffffffffe9aced207fca3e <|
  consChunk 288 0x80000000000640cea0f93e517ffffffffff5b9b59b62bdaa7ffffffffff60f3033b281c5 <|
  consChunk 288 0x7ffffffffffbc167ee78fada800000000002039c438a46077ffffffffffa185fbb91e1cd <|
  consChunk 288 0x8000000000009efe2b12ea6b7ffffffffffcfcde3b73874c8000000000033c1744e73f05 <|
  consChunk 288 0x7ffffffffffe058db970cf9f7ffffffffffecbc47dafea7d800000000001d2cca4f13fee <|
  consChunk 288 0x7fffffffffff9a5e3a6db79e800000000001760d30a8406c8000000000005c5797348087 <|
  consChunk 288 0x7fffffffffff96709d09fef380000000000133b9e85c3ee97fffffffffff4301b53d4572 <|
  consChunk 288 0x7fffffffffff55176c80e8bc7fffffffffffe235870b957b7ffffffffffeef00ddae6d1e <|
  consChunk 288 0x800000e92918c873bfa8a400800000623956289593a5d1608000000000001331c42777cb <|
  consChunk 288 0x8000002078f2c8e8bbe93ec880000022b576cb1cc304bdc8800000578f71a39230524f50 <|
  consChunk 288 0x80000001ac6ed1e076f14be38000000a25c37c63ceefb0e28000000fbfb97b04080f3460 <|
  consChunk 288 0x800000028595650ca6ac67a380000003839e3af2613f18d680000006b57a8feb959b9c72 <|
  consChunk 288 0x800000009a8e2c548f852a518000000119ea8a15d2196ff48000000080c2f1b9b85d2c61 <|
  consChunk 288 0x80000000d9dfa27f2c7686e680000000041474790f9da9f68000000106e10c78c4e54eda <|
  consChunk 288 0x8000000058fc040f08fda947800000004552c62edaa0bf8f8000000016b348f0b9a56b2f <|
  consChunk 288 0x8000000002468a139b24f49b800000006c35b984449baa2380000000067cefd54bc6dd78 <|
  consChunk 288 0x8000000000004197dbc91c638000000000adb0e0b72d356b800000002b0f09db448a805b <|
  0x8000000000978fc9db1ea6ef80000000009a11fb0e1bedf58000000000000007beae24eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3116` pass. -/
theorem node3116_first : firstCheck 3116 node3116 = true := by
  cega

/-- The fields `13` to `24` of the node `3116` pass. -/
theorem node3116_second : fieldsCheck 13 12 3116 node3116 = true := by
  cega

/-- The stored value of the node `3117`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3117 : ℕ :=
  consChunk 288 0x80000000000fd7a6ac23ccf680000000001e5b944f24c15c7fffffffffe91a4134b0b9e8 <|
  consChunk 288 0x80000000000692918f9987a57ffffffffff54fee7dc7cf607ffffffffff59abec8c1100f <|
  consChunk 288 0x7ffffffffffb8cd0873d860a80000000000220c0fb7625977ffffffffff9e006c46a66aa <|
  consChunk 288 0x800000000000b2c7fbec75f17ffffffffffce015d82433948000000000035eedcbde68cb <|
  consChunk 288 0x7ffffffffffdf42b221f803b7ffffffffffebb4fec95fd6a800000000001e4f9d422c495 <|
  consChunk 288 0x7fffffffffff945d4082d72d8000000000018a48c2fad9658000000000005aff5cd1df6b <|
  consChunk 288 0x7fffffffffff966c86e8eef78000000000013be51e9bd5a77fffffffffff37d321fddc68 <|
  consChunk 288 0x7fffffffffff4ea4a4d5b8b97fffffffffffdf42689b0c9f7ffffffffffee03b13c97c85 <|
  consChunk 288 0x800000e8599b2d633bd264c0800000620f6e9bc449bc80d080000000000014026e007a0e <|
  consChunk 288 0x800000205c4c23434c0ff65880000022921b8fe8e32372688000005742d507c04514f5e0 <|
  consChunk 288 0x80000001aaaaa0653aa450318000000a1ada9e0bf214035a8000000fb1a473a3be3a4ec4 <|
  consChunk 288 0x8000000283fe4e7879aee887800000037f237224dee2233b80000006b0d17b910dd57621 <|
  consChunk 288 0x800000009a0266393a907b4e80000001188a761ca677bba680000000802d7ce31769a48b <|
  consChunk 288 0x80000000d9540ed3242827c88000000003f94cb447150fcd8000000105cf3d881dfb908c <|
  consChunk 288 0x800000005857bd7b37bce7d680000000450d1bf27bed6e438000000016ad5b05381a49d6 <|
  consChunk 288 0x80000000023c8bde47d832a4800000006c0f2bb4e9247d9f800000000665de693a019082 <|
  consChunk 288 0x800000000000400423cfec348000000000afdaa344a3a959800000002ac8076ea4739c81 <|
  0x8000000000970097a93574f48000000000997b2d233600718000000000000007a66563bb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3117` pass. -/
theorem node3117_first : firstCheck 3117 node3117 = true := by
  cega

/-- The fields `13` to `24` of the node `3117` pass. -/
theorem node3117_second : fieldsCheck 13 12 3117 node3117 = true := by
  cega

/-- The stored value of the node `3118`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3118 : ℕ :=
  consChunk 288 0x80000000001083bd7cdfe85580000000001f58133f1967047fffffffffe897c9c6044a30 <|
  consChunk 288 0x800000000006de8c29f7c4707ffffffffff4eee1e2c949547ffffffffff52f295986c38b <|
  consChunk 288 0x7ffffffffffb5c0ae63c8b668000000000023bf526af95dd7ffffffffff9ac9d345a9222 <|
  consChunk 288 0x800000000000c5b4706d9c8e7ffffffffffcc5d2ad83b1e08000000000037ef3c81c69cc <|
  consChunk 288 0x7ffffffffffde4759e19547e7ffffffffffeabfcb55a27b0800000000001f5a8120cc398 <|
  consChunk 288 0x7fffffffffff8eac2a79d6d38000000000019d295889e989800000000000598036ccafe4 <|
  consChunk 288 0x7fffffffffff96990c05e0f78000000000014319fc3186117fffffffffff2d5e57261035 <|
  consChunk 288 0x7fffffffffff48b9d68ea8c27fffffffffffdc88fb424cc47ffffffffffed2760d922f10 <|
  consChunk 288 0x800000e78657537cf1375b8080000061e0ba57177273426080000000000014ce8af77cd0 <|
  consChunk 288 0x800000203edaef6d2944d8b8800000226e6d19704eb05c5080000056f48bab98246e7d90 <|
  consChunk 288 0x80000001a8f8cf80b78dc4d58000000a0f92b640bb6818d08000000fa37cc377a132cdb0 <|
  consChunk 288 0x80000002824e10242bbc4f7f800000037a94f59e6ea31cb380000006ac1abcbcf168da2b <|
  consChunk 288 0x8000000099772bd6b56180bd800000011722be97b4dd410a800000007fa13f3e9c61dc72 <|
  consChunk 288 0x80000000d8ccffe87d4f52de8000000003dd77de965020d58000000104add8e83d2fe3b8 <|
  consChunk 288 0x8000000057abb3da0f89c2238000000044c73b21de3349e08000000016a7d1bda3ec4b59 <|
  consChunk 288 0x8000000002330d55c51098f7800000006beb7da1771d4c1b80000000064e3400f9829316 <|
  consChunk 288 0x8000000000003e72717130988000000000b1f9f036c4919b800000002a7fa9066eecf166 <|
  0x80000000009657550363a145800000000098c9d7e618cddd80000000000000078dfd0f46

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3118` pass. -/
theorem node3118_first : firstCheck 3118 node3118 = true := by
  cega

/-- The fields `13` to `24` of the node `3118` pass. -/
theorem node3118_second : fieldsCheck 13 12 3118 node3118 = true := by
  cega

/-- The stored value of the node `3119`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3119 : ℕ :=
  consChunk 288 0x80000000001122140c2a8f918000000000203c9d975ae5267fffffffffe82552d897b9c7 <|
  consChunk 288 0x80000000000724b7c28970b07ffffffffff4968aa99922497ffffffffff4cc7315338d84 <|
  consChunk 288 0x7ffffffffffb2f1a3ed8f912800000000002553417597e947ffffffffff97e1d0170a62c <|
  consChunk 288 0x800000000000d7bad7b1e41d7ffffffffffcae11da4951e88000000000039c2a7c5cfca7 <|
  consChunk 288 0x7ffffffffffdd669b661167a7ffffffffffe9dccda3493aa80000000000204d93e5abc46 <|
  consChunk 288 0x7fffffffffff894c60688f0a800000000001aeabc2045dec80000000000057de01775bd8 <|
  consChunk 288 0x7fffffffffff96f30b90a84c800000000001495d2db6ba787fffffffffff23a530cd4dde <|
  consChunk 288 0x7fffffffffff4355627721e07fffffffffffda09901260d17ffffffffffec5b4bbb4d8e9 <|
  consChunk 288 0x800000e6acec16bf6d51098080000061abf69f2f17eaf370800000000000159508a00ce9 <|
  consChunk 288 0x800000202054437241bcd5e0800000224a25519d68cbf29080000056a3f2e52ce55f0700 <|
  consChunk 288 0x80000001a7562e62d5176fec8000000a03d45be5ab7147388000000f9526c26c1e6ed7e4 <|
  consChunk 288 0x80000002807da9f8c84c3ae08000000375ec1ebbf62549b480000006a7490302365be4cc <|
  consChunk 288 0x8000000098eb7009d44890758000000115b1d3dce60a0d33800000007f1e8d01496b81d5 <|
  consChunk 288 0x80000000d848ce3bb5f00cf98000000003c11028185bb2f9800000010379da0f91a1431d <|
  consChunk 288 0x8000000056f73b7ed5a687ec800000004480c9efc79eb1288000000016a2b1ec137d966b <|
  consChunk 288 0x800000000229fe6f44297bef800000006bc989fa215a3ccc800000000635fe90a84b3ea4 <|
  consChunk 288 0x8000000000003ce372dd3e4e8000000000b40cbb764f01c6800000002a35e0a60f3f9f2f <|
  0x80000000009594c5a21d8a60800000000097fec4fac999e6800000000000000775d12935

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3119` pass. -/
theorem node3119_first : firstCheck 3119 node3119 = true := by
  cega

/-- The fields `13` to `24` of the node `3119` pass. -/
theorem node3119_second : fieldsCheck 13 12 3119 node3119 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
