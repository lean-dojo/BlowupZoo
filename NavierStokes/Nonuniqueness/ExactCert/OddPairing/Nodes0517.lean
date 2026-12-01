/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0505
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4136` to `4143` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4136` to `4143`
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

* `node4136` to `node4143`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4136_first`, `_second` to `node4143_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4136`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4136 : ℕ :=
  consChunk 288 0x7ffffffffffffcfa2e27ec257ffffffffffffcaeb350fb5a800000000000034104e33d03 <|
  consChunk 288 0x7ffffffffffffe4c621fb96980000000000002082a69701a800000000000027316d300ca <|
  consChunk 288 0x800000000000011061f7da597fffffffffffff8ee419192b80000000000001511fe25ff3 <|
  consChunk 288 0x7fffffffffffffaeb616277180000000000000921885d1947fffffffffffff31befb8bd8 <|
  consChunk 288 0x800000000000005de1144f52800000000000003bfade47ab7fffffffffffff958fdbdc39 <|
  consChunk 288 0x800000000000001f63cd5fe47fffffffffffffaabe9a017a7ffffffffffffff2c1bc06a3 <|
  consChunk 288 0x8000000000000012ae4de0967fffffffffffffc9818ed299800000000000003d819ae008 <|
  consChunk 288 0x8000000000000030095158a9800000000000000cf8e8b40f800000000000003e0581a3d3 <|
  consChunk 288 0x800000043487c4423000adfd8000000406998c9e1ff498187ffffffffffffff64949ae92 <|
  consChunk 288 0x80000001a388ad29e5d3563a8000000257f485247e77b150800000038567259d1976b44b <|
  consChunk 288 0x8000000014f671b4d41ea28f80000000b8330579451a1a36800000012c0b67304887b9b9 <|
  consChunk 288 0x80000000262846cb91cbfa6a8000000049b4ce12747c73e4800000007bfa1872fdd70377 <|
  consChunk 288 0x80000000052f44418ba7ce38800000001537508b0d0d6bb5800000000c5412f5ea76d931 <|
  consChunk 288 0x800000000c342b1ef13ba5a38000000000798c166bf1ab228000000010567eb732db3f94 <|
  consChunk 288 0x8000000005e7fba36ac3f71c8000000005dc0c37c240ce2b8000000002c588788618e914 <|
  consChunk 288 0x8000000000949febf65a683f8000000006bae3db8daea3fa8000000000c2c2bf9c92794b <|
  consChunk 288 0x80000000000000000e7a7ee880000000006bc2079bd6779280000000040cc574373bb4f6 <|
  0x800000000004d98eab4695e2800000000004d9170aec900e80000000000000000138300b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4136` pass. -/
theorem node4136_first : firstCheck 4136 node4136 = true := by
  cega

/-- The fields `13` to `24` of the node `4136` pass. -/
theorem node4136_second : fieldsCheck 13 12 4136 node4136 = true := by
  cega

/-- The stored value of the node `4137`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4137 : ℕ :=
  consChunk 288 0x7ffffffffffffcf46d0ec52b7ffffffffffffca802b72c748000000000000347c637b905 <|
  consChunk 288 0x7ffffffffffffe4a155af075800000000000020b56df1a3480000000000002775dfc0a66 <|
  consChunk 288 0x800000000000011144c7dd2e7fffffffffffff8e7245fa56800000000000015294662365 <|
  consChunk 288 0x7fffffffffffffaeae4552ee80000000000000924e6058027fffffffffffff314d0b3817 <|
  consChunk 288 0x800000000000005e09ad1511800000000000003ca8f914ac7fffffffffffff957c8320af <|
  consChunk 288 0x800000000000001f3dc040977fffffffffffffaa5280b5cf7ffffffffffffff25388f0e6 <|
  consChunk 288 0x8000000000000012eb84e4827fffffffffffffc95cbd8ed4800000000000003dfcdb83f2 <|
  consChunk 288 0x8000000000000030494fa880800000000000000d18e63c67800000000000003e56fec190 <|
  consChunk 288 0x800000043fe73d99198883dd8000000411d3d491155711677ffffffffffffff63e6e4e4a <|
  consChunk 288 0x80000001a6e8a32eabd49906800000025d64f3108f8761ba800000038e5ce84791c73d07 <|
  consChunk 288 0x800000001511240b6f83720480000000b93774b3dbcae0d5800000012e1bed80070e1f43 <|
  consChunk 288 0x800000002634d7e696bb1c628000000049e2c3e5d708571b800000007c794ca0ed880ea0 <|
  consChunk 288 0x800000000545ac1aaed152da800000001537068fb889360d800000000c53c9764602f044 <|
  consChunk 288 0x800000000c459e2c5957601f80000000007d3509525aae5a80000000105a0b9e5ca6bcc2 <|
  consChunk 288 0x8000000005e8e02ebd3268ad8000000005ee5732f958801b8000000002c128445e5a0d8f <|
  consChunk 288 0x8000000000971eaece57b14e8000000006c3a4f258c2cd3d8000000000c6ea0b538e418e <|
  consChunk 288 0x80000000000000000ea8c51b80000000006d150c0dc52e2f800000000411fb1b306ad84b <|
  0x800000000004e210f785fae8800000000004e198f8e7763f8000000000000000013aed75

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4137` pass. -/
theorem node4137_first : firstCheck 4137 node4137 = true := by
  cega

/-- The fields `13` to `24` of the node `4137` pass. -/
theorem node4137_second : fieldsCheck 13 12 4137 node4137 = true := by
  cega

/-- The stored value of the node `4138`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4138 : ℕ :=
  consChunk 288 0x7ffffffffffffceeca8926e07ffffffffffffca17129a595800000000000034e6a73b577 <|
  consChunk 288 0x7ffffffffffffe47df0b266f800000000000020e6a9ebceb800000000000027b89f050df <|
  consChunk 288 0x800000000000011217c9e10c7fffffffffffff8e06da44af8000000000000153f63c69e8 <|
  consChunk 288 0x7fffffffffffffaeaaf922c980000000000000927c0e60997fffffffffffff30e73c3da4 <|
  consChunk 288 0x800000000000005e2e956c04800000000000003d5559ded57fffffffffffff956e4c8f4e <|
  consChunk 288 0x800000000000001f1781bd147fffffffffffffa9e978e37b7ffffffffffffff1e6236241 <|
  consChunk 288 0x8000000000000013263ffc017fffffffffffffc938cc1df5800000000000003e74cfec86 <|
  consChunk 288 0x800000000000003087164e32800000000000000d365975f0800000000000003ea6509e61 <|
  consChunk 288 0x800000044b38dafaca07d872800000041d03671383406b3a7ffffffffffffff635b81ee8 <|
  consChunk 288 0x80000001aa3c47424ed876dc8000000262c771a29644f85880000003974302834bb9144e <|
  consChunk 288 0x80000000152af070013a951d80000000ba34591292b8b4f5800000013021d9213c0b6679 <|
  consChunk 288 0x80000000263fb05e957cf6e9800000004a0d4380671d9b88800000007cf2e9b5bc234bed <|
  consChunk 288 0x80000000055c2677c48e717d800000001535eaae87400182800000000c52f401582e9646 <|
  consChunk 288 0x800000000c56cb18fd5bb35d800000000080f1d92204f64280000000105d18f3e2640a33 <|
  consChunk 288 0x8000000005e9b35edc0c23918000000006007f104214a3778000000002bcc73e93d81b81 <|
  consChunk 288 0x80000000009993d1904897ad8000000006cc3c21607076198000000000cb0bcd4b31fe5d <|
  consChunk 288 0x80000000000000000ed709ee80000000006e5b95de79ff4b80000000041709d5fa4c16ef <|
  0x800000000004ea8655c457e3800000000004ea0dfbbae28c8000000000000000013daab1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4138` pass. -/
theorem node4138_first : firstCheck 4138 node4138 = true := by
  cega

/-- The fields `13` to `24` of the node `4138` pass. -/
theorem node4138_second : fieldsCheck 13 12 4138 node4138 = true := by
  cega

/-- The stored value of the node `4139`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4139 : ℕ :=
  consChunk 288 0x7ffffffffffffce946bd33ee7ffffffffffffc9afed8d5558000000000000354f16583df <|
  consChunk 288 0x7ffffffffffffe45bf26ae3b800000000000021165a1e5dd800000000000027f9a99d4de <|
  consChunk 288 0x8000000000000112db26f9c07fffffffffffff8da1cac3d38000000000000155457e2ddd <|
  consChunk 288 0x7fffffffffffffaeac0d32158000000000000092a1c2db377fffffffffffff308d5b1c8c <|
  consChunk 288 0x800000000000005e4ff90a9c800000000000003dffef05bb7fffffffffffff95650438d2 <|
  consChunk 288 0x800000000000001ef139b6ad7fffffffffffffa98373638a7ffffffffffffff179ace9ec <|
  consChunk 288 0x80000000000000135e689a497fffffffffffffc915a08b25800000000000003ee968a4ba <|
  consChunk 288 0x8000000000000030c2a0a031800000000000000d513315bb800000000000003ef37ab336 <|
  consChunk 288 0x80000004567bde1a36fc4f88800000042827946504785b147ffffffffffffff62f2d74f8 <|
  consChunk 288 0x80000001ad8349d03974b38b80000002681b8e3501081dc180000003a018cd7496f7800d <|
  consChunk 288 0x800000001543d40a17acc10d80000000bb29970a509224ca80000001321cf4eadf4c71d8 <|
  consChunk 288 0x800000002648d1ca8ee7313e800000004a344a7a80cef5fc800000007d66e330e10f2ce6 <|
  consChunk 288 0x800000000572b15dedcfa7fb80000000153400445035617b800000000c5193f3008cd3e9 <|
  consChunk 288 0x800000000c67b1c69b7a897a800000000084c22eec51ea9a80000000105fa9a0285055c3 <|
  consChunk 288 0x8000000005ea76ea5b3669cc80000000061281735fc41aaf8000000002b8673a83a3bf74 <|
  consChunk 288 0x80000000009bfebcd48fe0128000000006d4a903e02292b38000000000cf273b5efb4864 <|
  consChunk 288 0x80000000000000000f054be380000000006f952f29eec1ba80000000041bf11982fad73b <|
  0x800000000004f2ee3494f63b800000000004f27581f9fd358000000000000000014067b9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4139` pass. -/
theorem node4139_first : firstCheck 4139 node4139 = true := by
  cega

/-- The fields `13` to `24` of the node `4139` pass. -/
theorem node4139_second : fieldsCheck 13 12 4139 node4139 = true := by
  cega

/-- The stored value of the node `4140`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4140 : ℕ :=
  consChunk 288 0x7ffffffffffffce3e1eb0dbb7ffffffffffffc94ac10cf61800000000000035b5ac0993f <|
  consChunk 288 0x7ffffffffffffe43b5b4a701800000000000021447cf1e5a80000000000002838fccb3f9 <|
  consChunk 288 0x80000000000001138efbefc97fffffffffffff8d4311163e800000000000015682367fad <|
  consChunk 288 0x7fffffffffffffaeb162413d8000000000000092bfa871297fffffffffffff303f3ebe00 <|
  consChunk 288 0x800000000000005e6dfcef6b800000000000003ea8a57aba7fffffffffffff95607d6d8f <|
  consChunk 288 0x800000000000001ecb0b5d107fffffffffffffa92065fc397ffffffffffffff10e4546d9 <|
  consChunk 288 0x800000000000001393ea2e2a7fffffffffffffc8f3266267800000000000003f5a94d1bc <|
  consChunk 288 0x8000000000000030fbe6ea0c800000000000000d69664874800000000000003f3e7c2754 <|
  consChunk 288 0x8000000461afe40d7fc205828000000433400082853b10287ffffffffffffff62ad280ce <|
  consChunk 288 0x80000001b0bd8ad7ae4a4538800000026d6112f4c460faa380000003a8ddf4cdad8b98e0 <|
  consChunk 288 0x80000000155bcf3a8d6d984e80000000bc172df1d266058e80000001340d321a5eda498c <|
  consChunk 288 0x800000002650459dc2020693800000004a57e46a66d517f9800000007dd5414c15140f29 <|
  consChunk 288 0x8000000005894aef9fb16bd58000000015314f59a5704f2d800000000c4fad698169321c <|
  consChunk 288 0x800000000c7853d3812620b0800000000088a584490c70e1800000001061c3d42d8f3ac3 <|
  consChunk 288 0x8000000005eb2d67af3290ea8000000006245c2f003df6038000000002b40a891ae67881 <|
  consChunk 288 0x80000000009e5e500c0a67248000000006dcec063bb00f1a8000000000d33b147b0d84d7 <|
  consChunk 288 0x80000000000000000f338981800000000070c0f747416d96800000000420b0c688d01820 <|
  0x800000000004fb48a9094ce0800000000004facfa0b64409800000000000000001432488

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4140` pass. -/
theorem node4140_first : firstCheck 4140 node4140 = true := by
  cega

/-- The fields `13` to `24` of the node `4140` pass. -/
theorem node4140_second : fieldsCheck 13 12 4140 node4140 = true := by
  cega

/-- The stored value of the node `4141`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4141 : ℕ :=
  consChunk 288 0x7ffffffffffffcde9c78171d7ffffffffffffc8e7945026d8000000000000361a6125b37 <|
  consChunk 288 0x7ffffffffffffe41c2d5137e800000000000021710f1197b8000000000000287693d5c16 <|
  consChunk 288 0x80000000000001143352e6177fffffffffffff8ceaae1dc08000000000000157ac5b8fc3 <|
  consChunk 288 0x7fffffffffffffaebae0e9ec8000000000000092d5dd2ea57fffffffffffff2ffccdef54 <|
  consChunk 288 0x800000000000005e88bc3297800000000000003f4f6882c87fffffffffffff95609668f2 <|
  consChunk 288 0x800000000000001ea512fc787fffffffffffffa8c04d60da7ffffffffffffff0a40948a1 <|
  consChunk 288 0x8000000000000013c6b30c787fffffffffffffc8d150e51a800000000000003fc841db5c <|
  consChunk 288 0x800000000000003132dd7b2d800000000000000d7ee9a993800000000000003f874e5352 <|
  consChunk 288 0x800000046cd4ea532846c36d800000043e4ca7c8f9c874eb7ffffffffffffff628a886ec <|
  consChunk 288 0x80000001b3eb1c38ce800e7080000002729809fc68cf38c180000003b1927b36cda12620 <|
  consChunk 288 0x800000001572e5bb57a76ef680000000bcfd39181937d6ff8000000135f2aa0d9f7607be <|
  consChunk 288 0x8000000026561d42eaf8952d800000004a782b3d16d63d31800000007e3e21af32c5b407 <|
  consChunk 288 0x80000000059ff17929bdf4bf80000000152de498fd93c8c6800000000c4d474728631f4e <|
  consChunk 288 0x800000000c88b4a69eaa35d980000000008c9b15ecfe014080000000106370fac0ce32d3 <|
  consChunk 288 0x8000000005ebda34dc8c40398000000006360d52891358598000000002afb3d4b7a3f821 <|
  consChunk 288 0x8000000000a0b0d0c6553d8a8000000006e5066be00908758000000000d74591a86db593 <|
  consChunk 288 0x80000000000000000f61c155800000000071dd9871406db68000000004254931b09790df <|
  0x80000000000503965bb75efa800000000005031d0085e9b480000000000000000145e117

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4141` pass. -/
theorem node4141_first : firstCheck 4141 node4141 = true := by
  cega

/-- The fields `13` to `24` of the node `4141` pass. -/
theorem node4141_second : fieldsCheck 13 12 4141 node4141 = true := by
  cega

/-- The stored value of the node `4142`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4142 : ℕ :=
  consChunk 288 0x7ffffffffffffcd976f1920a7ffffffffffffc886712d8308000000000000367d2bfaffe <|
  consChunk 288 0x7ffffffffffffe3fe6c308a08000000000000219c0b47100800000000000028b267e26ab <|
  consChunk 288 0x8000000000000114c82174e27fffffffffffff8c98aab3438000000000000158c3ccb513 <|
  consChunk 288 0x7fffffffffffffaec87a86518000000000000092e4711b8b7fffffffffffff2fc6011831 <|
  consChunk 288 0x800000000000005ea046f94b800000000000003ff421dc217fffffffffffff9565398c75 <|
  consChunk 288 0x800000000000001e7f6522f97fffffffffffffa8632db83e7ffffffffffffff03b124057 <|
  consChunk 288 0x8000000000000013f6b4f26e7fffffffffffffc8b01bc3f38000000000000040325b8ce4 <|
  consChunk 288 0x8000000000000031677486d8800000000000000d91b7c193800000000000003fcde46b14 <|
  consChunk 288 0x8000000477eb3ef30bcfec0b80000004494dd06ced175d047ffffffffffffff628ad7b17 <|
  consChunk 288 0x80000001b70c3948b62ddb108000000277c0b2a62c651d4b80000003ba36abe7e3c0d724 <|
  consChunk 288 0x8000000015891e079da4ea5280000000bddbeadc9177c1858000000137cd9762035d5e86 <|
  consChunk 288 0x80000000265a707b793787b1800000004a95447679b11377800000007ea1b38a121d45a9 <|
  consChunk 288 0x8000000005b6a3734e929481800000001529d03e51c10fe1800000000c4a6a986da24837 <|
  consChunk 288 0x800000000c98d915ed20254a800000000090a1e18459d07e800000001064bcf0c3ab46ef <|
  consChunk 288 0x8000000005ec812db6a3494c800000000647932b6ed6c1718000000002ab65e471b748bf <|
  consChunk 288 0x8000000000a2f3fbf44d8dc68000000006ecfa236a12e4a18000000000db44742e424bf8 <|
  consChunk 288 0x80000000000000000f8ff1f2800000000072e95884dec429800000000429bb11daa67742 <|
  0x8000000000050bd8626b79318000000000050b5eb735899a800000000000000001489d60

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4142` pass. -/
theorem node4142_first : firstCheck 4142 node4142 = true := by
  cega

/-- The fields `13` to `24` of the node `4142` pass. -/
theorem node4142_second : fieldsCheck 13 12 4142 node4142 = true := by
  cega

/-- The stored value of the node `4143`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4143 : ℕ :=
  consChunk 288 0x7ffffffffffffcd47205e4977ffffffffffffc82763a8999800000000000036de00bfb38 <|
  consChunk 288 0x7ffffffffffffe3e21d06347800000000000021c56ac886a800000000000028ec704fe22 <|
  consChunk 288 0x80000000000001154d4bb2e77fffffffffffff8c4d16706f8000000000000159c855f0b6 <|
  consChunk 288 0x7fffffffffffffaeda2814448000000000000092eb681a857fffffffffffff2f9adfc03c <|
  consChunk 288 0x800000000000005eb4a3cb27800000000000004096ba41a37fffffffffffff956e5bdeef <|
  consChunk 288 0x800000000000001e5a0f4f537fffffffffffffa8091187f77fffffffffffffefd37620ef <|
  consChunk 288 0x800000000000001423e503427fffffffffffffc88f8a31e8800000000000004098cca9c7 <|
  consChunk 288 0x80000000000000319998e0b0800000000000000da1ceee398000000000000040122c65ed <|
  consChunk 288 0x8000000482f35f0ec7005263800000045443ebd219a2df297ffffffffffffff62adc15fb <|
  consChunk 288 0x80000001ba213575d7454461800000027cdb6b55dbc4918280000003c2cafc7a4e0595d5 <|
  consChunk 288 0x80000000159e802d0af6cbad80000000beb382d7f89d08f180000001399e47f0a871dcb9 <|
  consChunk 288 0x80000000265d5a615f536073800000004aaf5bf5c8a7d729800000007f002feee2b40f97 <|
  consChunk 288 0x8000000005cd5f7b6003737d800000001525243fcaf9cae5800000000c4721820892155b <|
  consChunk 288 0x800000000ca8c6bb49d1a3db800000000094b8b0bfdce608800000001065b4b364f7c777 <|
  consChunk 288 0x8000000005ed2642eadb6855800000000658ec39d688fe108000000002a723570de58555 <|
  consChunk 288 0x8000000000a5253681eef7f98000000006f4c9731b15f4698000000000df352ee5b6ba53 <|
  consChunk 288 0x80000000000000000fbe19ee800000000073e241d3f92ec080000000042e0758b7c85877 <|
  0x800000000005140ffce2c7ae80000000000513960482ad078000000000000000014b595e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4143` pass. -/
theorem node4143_first : firstCheck 4143 node4143 = true := by
  cega

/-- The fields `13` to `24` of the node `4143` pass. -/
theorem node4143_second : fieldsCheck 13 12 4143 node4143 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
