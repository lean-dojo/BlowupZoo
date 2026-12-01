/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0020
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `256` to `263` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `256` to `263`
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

* `node0256` to `node0263`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0256_first`, `_second` to `node0263_first`, `_second`: the two tests of a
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

/-- The stored value of the node `256`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0256 : ℕ :=
  consChunk 288 0x800000000000001a9c5dc5fb800000000000003880c59ff57fffffffffffffbc707e9bd1 <|
  consChunk 288 0x7fffffffffffffed417df2f3800000000000000db4b6b1df7ffffffffffffffe932f5585 <|
  consChunk 288 0x8000000000000006072b714f7ffffffffffffffb2327150a800000000000000eb1d02422 <|
  consChunk 288 0x80000000000000067953c27a7ffffffffffffff832c2ce44800000000000000306337d81 <|
  consChunk 288 0x7ffffffffffffff7ab3e6bec7ffffffffffffffbb6f78962800000000000000925643fbc <|
  consChunk 288 0x7ffffffffffffffeaf9830d28000000000000003302175298000000000000000b379a801 <|
  consChunk 288 0x800000000000000047e3079e7ffffffffffffffc1cea70308000000000000001242610cb <|
  consChunk 288 0x8000000000000006ee9819637ffffffffffffffde6beb2ba80000000000000083a8885d0 <|
  consChunk 288 0x8000000002838dc8fc782dc88000000003b1fd681c26493280000000000000023eea7cd2 <|
  consChunk 288 0x80000000005882cd3875dabc8000000000140a36671bf961800000000087bd84396b78e8 <|
  consChunk 288 0x8000000000074710fb39ce6280000000003b1268e38d026e800000000075ccdb49c67f5d <|
  consChunk 288 0x80000000001cdd2a74c2048980000000000ffca1a1e3003380000000000a6e295209ca11 <|
  consChunk 288 0x80000000001d73084e3bd460800000000019c3c2fd922903800000000018a11189983a9a <|
  consChunk 288 0x8000000000080a28808aba8480000000000cdaa84ac15ed88000000000169563f933e0d0 <|
  consChunk 288 0x80000000000c05b397aaa216800000000013a41065ce662c800000000005e7392b2240bd <|
  consChunk 288 0x80000000000ac365a1b854e080000000001866ca405873fb800000000007144502a48746 <|
  consChunk 288 0x800000000000000020739a09800000000006d5fd785d32f2800000000012956e4d27d4ec <|
  0x8000000000005ad774a1d8918000000000005b61683ac5088000000000000000020b52ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `256` pass. -/
theorem node0256_first : firstCheck 256 node0256 = true := by
  cega

/-- The fields `13` to `24` of the node `256` pass. -/
theorem node0256_second : fieldsCheck 13 12 256 node0256 = true := by
  cega

/-- The stored value of the node `257`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0257 : ℕ :=
  consChunk 288 0x800000000000001a43a79eaf80000000000000384155032b7fffffffffffffbc959b9eb1 <|
  consChunk 288 0x7fffffffffffffed415efd84800000000000000de66756c97ffffffffffffffee4974855 <|
  consChunk 288 0x8000000000000005b8383d4d7ffffffffffffffb3adff58e800000000000000e82fe2147 <|
  consChunk 288 0x80000000000000067ec016317ffffffffffffff80dca477380000000000000034e229029 <|
  consChunk 288 0x7ffffffffffffff7e113bcd17ffffffffffffffbb2d306e4800000000000000917f328d8 <|
  consChunk 288 0x7ffffffffffffffee871202a8000000000000002f3119ad78000000000000000bdd3bb6a <|
  consChunk 288 0x80000000000000003687b74e7ffffffffffffffbde1f870480000000000000013fdc5088 <|
  consChunk 288 0x8000000000000006c7157e117ffffffffffffffde1063c9f80000000000000084b5c0b67 <|
  consChunk 288 0x80000000028226240bb0d03b8000000003b49def3875b22980000000000000023446d601 <|
  consChunk 288 0x80000000005a715445d6e95b8000000000147ab61fafeb59800000000084e929f8458186 <|
  consChunk 288 0x8000000000070999420d57d6800000000039b677e0fc24898000000000760f130a933a2d <|
  consChunk 288 0x80000000001da28e35fbd27c800000000010fefac8a705b2800000000009c83415f758d6 <|
  consChunk 288 0x80000000001d46ba0062d33d800000000019596822815139800000000018ba41bbc8c851 <|
  consChunk 288 0x8000000000078b01e71a1c9d80000000000d4fdde3f444b080000000001576dbb7a8239e <|
  consChunk 288 0x80000000000d01980f9a416780000000001387149445ceb380000000000604a2b1c33676 <|
  consChunk 288 0x80000000000a9c21c752ee67800000000018e6652e126305800000000006fb286727ca58 <|
  consChunk 288 0x800000000000000020845fa9800000000006b5b7226be9ef800000000011f9395d133ef6 <|
  0x8000000000005b1f1637d1e28000000000005ba8038c6b088000000000000000020ec518

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `257` pass. -/
theorem node0257_first : firstCheck 257 node0257 = true := by
  cega

/-- The fields `13` to `24` of the node `257` pass. -/
theorem node0257_second : fieldsCheck 13 12 257 node0257 = true := by
  cega

/-- The stored value of the node `258`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0258 : ℕ :=
  consChunk 288 0x8000000000000019e99412cc8000000000000037ff74df297fffffffffffffbcbd79466b <|
  consChunk 288 0x7fffffffffffffed4266f2c7800000000000000e175111c37fffffffffffffff36216adf <|
  consChunk 288 0x800000000000000569a36a5b7ffffffffffffffb52c6b165800000000000000e536b4cfa <|
  consChunk 288 0x8000000000000006827592a97ffffffffffffff7eb2b209d800000000000000394607381 <|
  consChunk 288 0x7ffffffffffffff818a8d7687ffffffffffffffbaf1dfdae8000000000000009080728e5 <|
  consChunk 288 0x7fffffffffffffff211e305a8000000000000002b5aaa27c8000000000000000c88117aa <|
  consChunk 288 0x8000000000000000260a2f537ffffffffffffffba132d0e780000000000000015b1f3d69 <|
  consChunk 288 0x80000000000000069d1739707ffffffffffffffddcd887cc800000000000000859285a4f <|
  consChunk 288 0x800000000280b0a44be58f848000000003b732c9c746cfc680000000000000022855e907 <|
  consChunk 288 0x80000000005c62d4e4387319800000000014f9f9f02e87ce80000000008218a79d977e10 <|
  consChunk 288 0x800000000006cc60dd09cf248000000000385728d5ec52b880000000007645d4ce669d97 <|
  consChunk 288 0x80000000001e5fe49011a7dd80000000001209f069701e1180000000000930afb4b29c89 <|
  consChunk 288 0x80000000001d1a6658befc0a800000000018e41cbd5ae78c800000000018cb1a27bfead3 <|
  consChunk 288 0x800000000007127221ed681c80000000000dc91dccf4ca6f800000000014575e7beee473 <|
  consChunk 288 0x80000000000e01cd7db9d529800000000013696f3c5d330f8000000000062c6ce30cd5d4 <|
  consChunk 288 0x80000000000a71d6e4ebb3e680000000001957c217822b0d800000000006e0e824750d1a <|
  consChunk 288 0x80000000000000002095005d80000000000696bfc5ac969180000000001153a3afa43a3c <|
  0x8000000000005b65df89a7f58000000000005bedc1ba11af80000000000000000212362c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `258` pass. -/
theorem node0258_first : firstCheck 258 node0258 = true := by
  cega

/-- The fields `13` to `24` of the node `258` pass. -/
theorem node0258_second : fieldsCheck 13 12 258 node0258 = true := by
  cega

/-- The stored value of the node `259`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0259 : ℕ :=
  consChunk 288 0x80000000000000198e73ebe68000000000000037bb74ee117fffffffffffffbce7ce0cee <|
  consChunk 288 0x7fffffffffffffed44c7d49d800000000000000e4735fe417fffffffffffffff87861c81 <|
  consChunk 288 0x80000000000000051b5496167ffffffffffffffb6ae650ae800000000000000e22f4f3b1 <|
  consChunk 288 0x8000000000000006848606697ffffffffffffff7cacf7b038000000000000003d9017cc1 <|
  consChunk 288 0x7ffffffffffffff851d558d17ffffffffffffffbabd66dff8000000000000008f5c0da2f <|
  consChunk 288 0x7fffffffffffffff597b63188000000000000002780d0b348000000000000000d3720e5f <|
  consChunk 288 0x800000000000000016749b5d7ffffffffffffffb6647a3f1800000000000000175e7c4b8 <|
  consChunk 288 0x800000000000000670afe0217ffffffffffffffdda36d51d800000000000000863e37132 <|
  consChunk 288 0x80000000027f3196edb96c988000000003b9c10be77632ce80000000000000021b220f39 <|
  consChunk 288 0x80000000005e54de00ebf0a980000000001586e3b19f068480000000007f4d7688d8e6ff <|
  consChunk 288 0x8000000000068f58e50fd176800000000036f3e408c456e58000000000766f02773eb7f5 <|
  consChunk 288 0x80000000001f154527033c2d8000000000131d824acf111a800000000008a7ce4206e666 <|
  consChunk 288 0x80000000001cee1c139e112580000000001864d91404ba23800000000018d3f2c82997df <|
  consChunk 288 0x800000000006a0e41a97cd4f80000000000e463d5ae6a3d5800000000013384dfa0b083d <|
  consChunk 288 0x80000000000f04cc11a7846e8000000000134b219f43732c8000000000065e4e1aec2f9e <|
  consChunk 288 0x80000000000a44b22e1b2ee2800000000019ba1aaffbff82800000000006c570f1efb70f <|
  consChunk 288 0x800000000000000020a57e1a8000000000067969afcd6029800000000010a5a9e8613044 <|
  0x8000000000005bac5d270ea88000000000005c332f50799580000000000000000215a618

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `259` pass. -/
theorem node0259_first : firstCheck 259 node0259 = true := by
  cega

/-- The fields `13` to `24` of the node `259` pass. -/
theorem node0259_second : fieldsCheck 13 12 259 node0259 = true := by
  cega

/-- The stored value of the node `260`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0260 : ℕ :=
  consChunk 288 0x800000000000001932bf70af800000000000003775ceec7d7fffffffffffffbd1427e150 <|
  consChunk 288 0x7fffffffffffffed48cd15fa800000000000000e75bb5bda7fffffffffffffffd85c7571 <|
  consChunk 288 0x8000000000000004cd20b1207ffffffffffffffb83512574800000000000000df1634f4e <|
  consChunk 288 0x8000000000000006850ae4967ffffffffffffff7ac94f4ab80000000000000041c29dbcc <|
  consChunk 288 0x7ffffffffffffff88c67d2fe7ffffffffffffffba8f7d9548000000000000008e14b45d9 <|
  consChunk 288 0x7fffffffffffffff916029ac80000000000000023a5fcccf8000000000000000de956561 <|
  consChunk 288 0x800000000000000007d134617ffffffffffffffb2d863b5d8000000000000001902bfdad <|
  consChunk 288 0x800000000000000641ef14ce7ffffffffffffffdd922807d80000000000000086b7f7813 <|
  consChunk 288 0x80000000027dad6cd4b45bb28000000003bc4e105475d78680000000000000020cb5745d <|
  consChunk 288 0x80000000006044ac51e1cf248000000000162000d64d702f80000000007c88e3b222d095 <|
  consChunk 288 0x8000000000065271e364cef78000000000358c0fe2738dc0800000000076884e8eb34e61 <|
  consChunk 288 0x80000000001fc2e4af2f7ed180000000001439d406c2e0dd8000000000082dda445f033e <|
  consChunk 288 0x80000000001cc1eacdec1fef800000000017dca18ad7df23800000000018d5358f42a102 <|
  consChunk 288 0x80000000000636b56b64ad6980000000000ec7087a4975098000000000121b060b0520e0 <|
  consChunk 288 0x80000000001008f9a041120c8000000000132c2c4cddc25580000000000699e41ac1832e <|
  consChunk 288 0x80000000000a14e5f3539ebe80000000001a0cbbd62ac9e7800000000006a8b1071cc775 <|
  consChunk 288 0x800000000000000020b5dae78000000000065e056ba07b3a80000000000ff0569e151e0f <|
  0x8000000000005bf3209331518000000000005c78ddcbcde98000000000000000021914cb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `260` pass. -/
theorem node0260_first : firstCheck 260 node0260 = true := by
  cega

/-- The fields `13` to `24` of the node `260` pass. -/
theorem node0260_second : fieldsCheck 13 12 260 node0260 = true := by
  cega

/-- The stored value of the node `261`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0261 : ℕ :=
  consChunk 288 0x8000000000000018d6fdb78380000000000000372f0ca60f7fffffffffffffbd420524d1 <|
  consChunk 288 0x7fffffffffffffed4ecac0dd800000000000000ea27c447a8000000000000000282f690c <|
  consChunk 288 0x80000000000000047ed6b2337ffffffffffffffb9c1bd721800000000000000dbe77be6b <|
  consChunk 288 0x8000000000000006842022217ffffffffffffff7905507a380000000000000045e02de47 <|
  consChunk 288 0x7ffffffffffffff8c82becb07ffffffffffffffba67c5e128000000000000008cad4e8da <|
  consChunk 288 0x7fffffffffffffffc8a344168000000000000001fccc19dc8000000000000000e9d9f683 <|
  consChunk 288 0x7ffffffffffffffffa2914e47ffffffffffffffaf71773fd8000000000000001a9e0823b <|
  consChunk 288 0x800000000000000610e3d0947ffffffffffffffdd99bab8980000000000000086fee0b32 <|
  consChunk 288 0x80000000027c27c2e4a6c6418000000003bede493e1224648000000000000001fd1b2558 <|
  consChunk 288 0x8000000000622fb0eb218c2f800000000016c3d6e1bdf53e800000000079cbcfdb6f87d5 <|
  consChunk 288 0x80000000000615a3daffce818000000000341f4f72a562f38000000000768fbb1b58147b <|
  consChunk 288 0x80000000002068e8681b45718000000000155efe06bff17a800000000007c3346f37a93a <|
  consChunk 288 0x80000000001c95e25ddefcd78000000000174c68520edd34800000000018cf43ccb91175 <|
  consChunk 288 0x800000000005d430d071b42380000000000f4b488a3af68b80000000001100c4b5013c4a <|
  consChunk 288 0x8000000000110cbad43529f18000000000130c901fa3c3b4800000000006deb9b853b4d2 <|
  consChunk 288 0x800000000009e2b12569f43580000000001a4f0edfcb56e58000000000068a9dc485585e <|
  consChunk 288 0x800000000000000020c618db80000000000644e47de06f8580000000000f34c3b931ada3 <|
  0x8000000000005c3aa66c4bb58000000000005cbf49c3c5208000000000000000021c8234

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `261` pass. -/
theorem node0261_first : firstCheck 261 node0261 = true := by
  cega

/-- The fields `13` to `24` of the node `261` pass. -/
theorem node0261_second : fieldsCheck 13 12 261 node0261 = true := by
  cega

/-- The stored value of the node `262`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0262 : ℕ :=
  consChunk 288 0x80000000000000187ba8af1d8000000000000036e7aa71477fffffffffffffbd70f11cf8 <|
  consChunk 288 0x7fffffffffffffed570aa36b800000000000000ecd1eaea4800000000000000076959edb <|
  consChunk 288 0x8000000000000004304d9d377ffffffffffffffbb557e554800000000000000d89fc8f30 <|
  consChunk 288 0x800000000000000681de9e7b7ffffffffffffff775ee32f780000000000000049eaf2483 <|
  consChunk 288 0x7ffffffffffffff904f112aa7ffffffffffffffba45e22048000000000000008b2881a39 <|
  consChunk 288 0x7fffffffffffffffff1edcfa8000000000000001bf789d118000000000000000f53047e4 <|
  consChunk 288 0x7fffffffffffffffed8323de7ffffffffffffffac320234d8000000000000001c2fa228a <|
  consChunk 288 0x8000000000000005dd9f10af7ffffffffffffffddb9ff40480000000000000087123fa9f <|
  consChunk 288 0x80000000027aa29c3da378ad8000000003c17446107218fc8000000000000001ec6015cd <|
  consChunk 288 0x800000000064140e511c09908000000000177135140e8b5b800000000077168c2238ecd6 <|
  consChunk 288 0x800000000005d8f452685190800000000032adb1dcf84ebc800000000076840771605a9e <|
  consChunk 288 0x800000000021073e865fb56c8000000000168cde5c5c94c280000000000768484167877f <|
  consChunk 288 0x80000000001c6a12198dfb3f800000000016b4f6c0997bde800000000018c25f2802e98a <|
  consChunk 288 0x800000000005798bb889a3ab80000000000fd2cb6fb55b1480000000000fea99f030af23 <|
  consChunk 288 0x8000000000120e84f9526d52800000000012ec4f3a8604f78000000000072c4f067923fd <|
  consChunk 288 0x800000000009ae65571d559c80000000001a80a1b4f1c5d78000000000066b38b7f89afd <|
  consChunk 288 0x800000000000000020d63a188000000000062e5af53a92ce80000000000e741aa0bdbb6d <|
  0x8000000000005c834148e0d88000000000005d06c5cab1128000000000000000021fee43

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `262` pass. -/
theorem node0262_first : firstCheck 262 node0262 = true := by
  cega

/-- The fields `13` to `24` of the node `262` pass. -/
theorem node0262_second : fieldsCheck 13 12 262 node0262 = true := by
  cega

/-- The stored value of the node `263`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0263 : ℕ :=
  consChunk 288 0x80000000000000182113ef0980000000000000369ffc82bd7fffffffffffffbda09daddf <|
  consChunk 288 0x7fffffffffffffed61bb9930800000000000000ef5662d1e8000000000000000c346d5cd <|
  consChunk 288 0x8000000000000003e170d34f7ffffffffffffffbcf0ed2e2800000000000000d53d2f0f0 <|
  consChunk 288 0x80000000000000067e574d7f7ffffffffffffff75d4bf1218000000000000004de40571e <|
  consChunk 288 0x7ffffffffffffff9429048d27ffffffffffffffba298bc80800000000000000898847703 <|
  consChunk 288 0x800000000000000034b401348000000000000001828538c68000000000000001008bc5e6 <|
  consChunk 288 0x7fffffffffffffffe1e351697ffffffffffffffa91bd09918000000000000001db6f941b <|
  consChunk 288 0x8000000000000005a83650af7ffffffffffffffddf297e4380000000000000086f1cad70 <|
  consChunk 288 0x8000000002791df9d3ef2b748000000003c410257c48278c8000000000000001da93e198 <|
  consChunk 288 0x800000000065f0f008676003800000000018277897ab4a8480000000007468da1ce17d14 <|
  consChunk 288 0x8000000000059c791d713b2380000000003137c8ae9c8a6980000000007664f4d312dfaf <|
  consChunk 288 0x8000000000219d84ae9193e6800000000017c2f4ab0ec7208000000000071d7ad5af2056 <|
  consChunk 288 0x80000000001c3e8833d54ce280000000001616e32139029a800000000018ae9b4f0cdf50 <|
  consChunk 288 0x80000000000526e745b8f1148000000000105d693183a3a080000000000ed96232f51753 <|
  consChunk 288 0x8000000000130cec74846388800000000012cb6dd247e86d8000000000078221de332904 <|
  consChunk 288 0x8000000000097869c86bf46680000000001aa12bec852d248000000000064a92da326de5 <|
  consChunk 288 0x800000000000000020e640ce8000000000061abf5342d99e80000000000daf92be0878c7 <|
  0x8000000000005cccf02d3f9a8000000000005d4f50de3dc18000000000000000022358e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `263` pass. -/
theorem node0263_first : firstCheck 263 node0263 = true := by
  cega

/-- The fields `13` to `24` of the node `263` pass. -/
theorem node0263_second : fieldsCheck 13 12 263 node0263 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
