/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0984
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7968` to `7975` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7968` to `7975`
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

* `node7968` to `node7975`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7968_first`, `_second` to `node7975_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7968`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7968 : ℕ :=
  consChunk 288 0x7ffffffffffffff194b15e607ffffffffffffff1e974f13c800000000000000d972b3de0 <|
  consChunk 288 0x7ffffffffffffff517c4f894800000000000000bce7741a1800000000000000cd1120030 <|
  consChunk 288 0x800000000000000807de824e7ffffffffffffffc99030a2080000000000000091e049aad <|
  consChunk 288 0x7ffffffffffffffdfe7ab6ac8000000000000004e2cde35d7ffffffffffffff99c1ba384 <|
  consChunk 288 0x80000000000000032eadc7388000000000000006c9a9bdff7ffffffffffffffc1e79bb23 <|
  consChunk 288 0x7fffffffffffffff93c8bba17ffffffffffffffb9d1b14017ffffffffffffffe4c3df213 <|
  consChunk 288 0x8000000000000002567c0b627ffffffffffffffe47e515ca8000000000000002bf370909 <|
  consChunk 288 0x8000000000000000fac3c9248000000000000001422d95ef80000000000000020b6fb95d <|
  consChunk 288 0x8000000006bc436d09c340ac800000000633b0d4da93c7ca7fffffffffffffff0e7f7755 <|
  consChunk 288 0x8000000003b548a8fe45798a8000000004a4ae79b77323be800000000635a88fdff72930 <|
  consChunk 288 0x8000000000460de699151d2b8000000002333ad8cb96c73980000000030ffe3def8fcf34 <|
  consChunk 288 0x8000000000c9ff66c66a0471800000000146da0e9ecb29ff8000000001c6ed8dac78f120 <|
  consChunk 288 0x80000000002a530e2a935b6980000000009032942757fd34800000000048ddeb12f862d3 <|
  consChunk 288 0x80000000003db8a3670a43b780000000000f68eee15987a580000000006dddaa9db2ca24 <|
  consChunk 288 0x80000000003b7e72bd729a0280000000000b619d323124938000000000318a6bdb553f42 <|
  consChunk 288 0x8000000000114a4a0466b37280000000002326e95c56015d80000000001057e792e2cbaf <|
  consChunk 288 0x8000000000000000051050de80000000000d38937dc8392280000000001293704e391b7a <|
  0x800000000000ece3e47926ac8000000000006d446e206ca580000000000000000177403c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7968` pass. -/
theorem node7968_first : firstCheck 7968 node7968 = true := by
  cega

/-- The fields `13` to `24` of the node `7968` pass. -/
theorem node7968_second : fieldsCheck 13 12 7968 node7968 = true := by
  cega

/-- The stored value of the node `7969`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7969 : ℕ :=
  consChunk 288 0x7ffffffffffffff27e8fc4dd7ffffffffffffff2d06c1c36800000000000000cbc37148d <|
  consChunk 288 0x7ffffffffffffff5cd0e460c800000000000000b0bbdeb82800000000000000bfeb9aab2 <|
  consChunk 288 0x80000000000000077bdee42a7ffffffffffffffcd0dd1951800000000000000882bcf66d <|
  consChunk 288 0x7ffffffffffffffe31902bcf8000000000000004873068177ffffffffffffffa11786715 <|
  consChunk 288 0x8000000000000002eed93b128000000000000006a6e9eb137ffffffffffffffc6af215f6 <|
  consChunk 288 0x7fffffffffffffff6f238bd07ffffffffffffffbcd91b30b7ffffffffffffffe3d0c9067 <|
  consChunk 288 0x800000000000000264722b1f7ffffffffffffffe7647ec338000000000000002b688fa75 <|
  consChunk 288 0x8000000000000000e49f618280000000000000015a0f0c1f8000000000000001ea6effce <|
  consChunk 288 0x800000000637de46d155555e8000000005ba074954aab65a7ffffffffffffffef614e182 <|
  consChunk 288 0x80000000036bfe89daa4e82a80000000044902b7774840ad8000000005bb5dccccbeff9a <|
  consChunk 288 0x800000000040aaeba065f54b800000000207bf29d4a949fc8000000002d376d7233ffc30 <|
  consChunk 288 0x8000000000ba98a77d377db080000000012dc05864748c7b8000000001a3e2dab1c69e52 <|
  consChunk 288 0x80000000002979913bc2adc58000000000855a3579819c2d8000000000435a270cb522c4 <|
  consChunk 288 0x800000000039ab1227efa01780000000000ebe8c588a3875800000000065c5a45028399f <|
  consChunk 288 0x8000000000376d97ebf6dbad80000000000b0545e19a6c3c80000000002e60d90b53fd78 <|
  consChunk 288 0x800000000010a4993581c93a800000000020e139cbe008be80000000000ff5dc4886b2ae <|
  consChunk 288 0x800000000000000004ec117580000000000cc5a84e04376a80000000001174e647a37d42 <|
  0x800000000000e7a03ee85cbc800000000000687466b5c81d800000000000000001820dfd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7969` pass. -/
theorem node7969_first : firstCheck 7969 node7969 = true := by
  cega

/-- The fields `13` to `24` of the node `7969` pass. -/
theorem node7969_second : fieldsCheck 13 12 7969 node7969 = true := by
  cega

/-- The stored value of the node `7970`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7970 : ℕ :=
  consChunk 288 0x7ffffffffffffff361acd3797ffffffffffffff3b0af5529800000000000000be78ea390 <|
  consChunk 288 0x7ffffffffffffff67d5e98a3800000000000000a4e858036800000000000000b326f70fd <|
  consChunk 288 0x8000000000000006f360d11d7ffffffffffffffd074c504e8000000000000007eb91e5a7 <|
  consChunk 288 0x7ffffffffffffffe6374ae1480000000000000042d963a027ffffffffffffffa840d3d3b <|
  consChunk 288 0x8000000000000002b02c3549800000000000000683ecc9ae7ffffffffffffffcb5e53cf4 <|
  consChunk 288 0x7fffffffffffffff4b7439ea7ffffffffffffffbfd914b557ffffffffffffffe2e8d6da5 <|
  consChunk 288 0x800000000000000271ba33ee7ffffffffffffffea3df03768000000000000002ad9b314a <|
  consChunk 288 0x8000000000000000cee7ad39800000000000000171385d4e8000000000000001c9defdf2 <|
  consChunk 288 0x8000000005bb702bd83cbafa800000000547ae08650994697ffffffffffffffede594b68 <|
  consChunk 288 0x8000000003270da46de254fd8000000003f2d01eb83b08f280000000054867335de84e41 <|
  consChunk 288 0x80000000003b97a1ecff46808000000001deced753f6d7f880000000029a7fe9dabb3c4a <|
  consChunk 288 0x8000000000ac1190e7b3d62980000000011618a3cf265072800000000182e02595120da4 <|
  consChunk 288 0x800000000028a2138ba3ffd780000000007b1b7b32a768da80000000003e28c5140d713b <|
  consChunk 288 0x800000000035cb6fd92c9ce480000000000e21ff9b5d1c2180000000005e1cc2ac146a5b <|
  consChunk 288 0x8000000000338ef649ca374580000000000aadf92270237580000000002b67c6dc00c186 <|
  consChunk 288 0x800000000010099b715fd5f880000000001eb38566f29f0680000000000f9cf6ddf9f515 <|
  consChunk 288 0x800000000000000004c8303280000000000c59c18c8a73c68000000000106130f09224c7 <|
  0x800000000000e25a925bedcc80000000000063be4cbb31d48000000000000000018d8207

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7970` pass. -/
theorem node7970_first : firstCheck 7970 node7970 = true := by
  cega

/-- The fields `13` to `24` of the node `7970` pass. -/
theorem node7970_second : fieldsCheck 13 12 7970 node7970 = true := by
  cega

/-- The stored value of the node `7971`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7971 : ℕ :=
  consChunk 288 0x7ffffffffffffff43ddddecb7ffffffffffffff48a13ebe1800000000000000b195a229f <|
  consChunk 288 0x7ffffffffffffff7288c1fb0800000000000000996f618a1800000000000000a6c5b5924 <|
  consChunk 288 0x80000000000000066e8fabfc7ffffffffffffffd3c41455b800000000000000758ac99c1 <|
  consChunk 288 0x7ffffffffffffffe94101fc18000000000000003d624a8417ffffffffffffffaf3afaef7 <|
  consChunk 288 0x800000000000000272c703a6800000000000000660b5921b7ffffffffffffffcff2f8bea <|
  consChunk 288 0x7fffffffffffffff28d4b25e7ffffffffffffffc2d0597017ffffffffffffffe20ced3e6 <|
  consChunk 288 0x80000000000000027e43dd547ffffffffffffffed08fb3528000000000000002a46c0864 <|
  consChunk 288 0x8000000000000000b9a61a9580000000000000018795c5b18000000000000001a9cf6855 <|
  consChunk 288 0x800000000546a0238a226c998000000004dc52dd4c0272bd7ffffffffffffffec75fa24d <|
  consChunk 288 0x8000000002e649134ea3108f8000000003a1dc5aae941bf68000000004dc749dad7c7e74 <|
  consChunk 288 0x800000000036d124c00c3a018000000001b8517f4039b647800000000264f5f598108a27 <|
  consChunk 288 0x80000000009e6320fdbe0ba78000000000ffd675ca4f8e75800000000163d2e96564ff65 <|
  consChunk 288 0x800000000027cc46972ae4dc8000000000717238fa2aa09c800000000039472e88f61d93 <|
  consChunk 288 0x80000000003218d00bf143ff80000000000d92d0729a1e57800000000056e0563f03a6d8 <|
  consChunk 288 0x80000000002fe233724bd00d80000000000a5b53ad81d5e88000000000289e4a0396626d <|
  consChunk 288 0x80000000000f799248a6fa5e80000000001c9da13c01106580000000000f4d17cd50e2c1 <|
  consChunk 288 0x800000000000000004a4aed480000000000bf53d5f15cf4d80000000000f584c39583367 <|
  0x800000000000dd12b49f631b8000000000005f221bca73fd80000000000000000199abcf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7971` pass. -/
theorem node7971_first : firstCheck 7971 node7971 = true := by
  cega

/-- The fields `13` to `24` of the node `7971` pass. -/
theorem node7971_second : fieldsCheck 13 12 7971 node7971 = true := by
  cega

/-- The stored value of the node `7972`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7972 : ℕ :=
  consChunk 288 0x7ffffffffffffff512efaab07ffffffffffffff55c65ec78800000000000000a51cae603 <|
  consChunk 288 0x7ffffffffffffff7ce67fbb58000000000000008e53dba2f8000000000000009acac6e7f <|
  consChunk 288 0x8000000000000005ed9a43357ffffffffffffffd6fab2db48000000000000006ca3a4d8d <|
  consChunk 288 0x7ffffffffffffffec3491f718000000000000003810320147ffffffffffffffb6032805a <|
  consChunk 288 0x800000000000000236cb9e9380000000000000063d4852157ffffffffffffffd46ab9cd5 <|
  consChunk 288 0x7fffffffffffffff075fae107ffffffffffffffc5bd8c8537ffffffffffffffe13df0b2c <|
  consChunk 288 0x800000000000000289ff07947ffffffffffffffefc3e101880000000000000029afad670 <|
  consChunk 288 0x8000000000000000a4e5298980000000000000019d138e5a80000000000000018a514fe0 <|
  consChunk 288 0x8000000004d90237216269e480000000047791d85532a38d7ffffffffffffffeb13abc3f <|
  consChunk 288 0x8000000002a97a98a3ba5d15800000000355e111c99ec796800000000477252c25b4f884 <|
  consChunk 288 0x80000000003253d87e0c5fd8800000000194290974c999f0800000000232adc4399a0f83 <|
  consChunk 288 0x80000000009183aa9c9623d68000000000eae96bc16b707f800000000146a3b2d3508e86 <|
  consChunk 288 0x800000000026f7cb52cb821980000000006858117e30e2d1800000000034b1bd49be6383 <|
  consChunk 288 0x80000000002e915f3aea611580000000000d104a2d37a8b88000000000500bd731a83be0 <|
  consChunk 288 0x80000000002c65bfa60f324e80000000000a0cd6beda31b88000000000260278cc4f1fb8 <|
  consChunk 288 0x80000000000ef461ead1545480000000001a9eb6e3f32a2d80000000000f05da0d488946 <|
  consChunk 288 0x800000000000000004818f1d80000000000b9831e7f4c99380000000000e59da822eb992 <|
  0x800000000000d7c877a147438000000000005a9fcfc4d024800000000000000001a69cc9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7972` pass. -/
theorem node7972_first : firstCheck 7972 node7972 = true := by
  cega

/-- The fields `13` to `24` of the node `7972` pass. -/
theorem node7972_second : fieldsCheck 13 12 7972 node7972 = true := by
  cega

/-- The stored value of the node `7973`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7973 : ℕ :=
  consChunk 288 0x7ffffffffffffff5e0af4a927ffffffffffffff62771650b8000000000000009911273b6 <|
  consChunk 288 0x7ffffffffffffff86ec47b05800000000000000839897cdd8000000000000008f3911778 <|
  consChunk 288 0x800000000000000570adfe617ffffffffffffffda179babe80000000000000064066f213 <|
  consChunk 288 0x7ffffffffffffffef1070c2280000000000000032e57eba67ffffffffffffffbc969d24c <|
  consChunk 288 0x8000000000000001fc5b439a800000000000000619a99e3b7ffffffffffffffd8c350689 <|
  consChunk 288 0x7ffffffffffffffee72f18a37ffffffffffffffc89f51e8b7ffffffffffffffe07cb989a <|
  consChunk 288 0x800000000000000294dc57c27fffffffffffffff26ce9aae800000000000000291478e57 <|
  consChunk 288 0x800000000000000090af97b88000000000000001b19ebb6c80000000000000016b75e8a5 <|
  consChunk 288 0x8000000004722207373eb00e800000000418ff304b70c8957ffffffffffffffe9bfcc70f <|
  consChunk 288 0x80000000027067be4943e99580000000030e928ba8c6a99a8000000004181090cb02c619 <|
  consChunk 288 0x80000000002e1bcae232c29a80000000017234b28b1bbf2c8000000002037896cfa0a3b9 <|
  consChunk 288 0x80000000008568246d9d69a58000000000d73f35626c00f480000000012b38b0b724f114 <|
  consChunk 288 0x800000000026243d63afe65a80000000005fc57ccdec4fe2800000000030643f75757094 <|
  consChunk 288 0x80000000002b32cc0790c7e580000000000c9995f8c0be9880000000004999bc644af3c9 <|
  consChunk 288 0x8000000000291754943624fd800000000009c1f7ba71e9d780000000002391d5ed41aa6f <|
  consChunk 288 0x80000000000e79af554609ba800000000018b58de0cb42d080000000000ec6abfb347ef9 <|
  consChunk 288 0x8000000000000000045ed2cb80000000000b42826917b71c80000000000d654b11209d8a <|
  0x800000000000d27bb487869880000000000056376e59329e800000000000000001b46879

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7973` pass. -/
theorem node7973_first : firstCheck 7973 node7973 = true := by
  cega

/-- The fields `13` to `24` of the node `7973` pass. -/
theorem node7973_second : fieldsCheck 13 12 7973 node7973 = true := by
  cega

/-- The stored value of the node `7974`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7974 : ℕ :=
  consChunk 288 0x7ffffffffffffff6a6f2f0057ffffffffffffff6eb0ba19a8000000000000008d7599b36 <|
  consChunk 288 0x7ffffffffffffff9097b2fa2800000000000000793fed1b58000000000000008412f851a <|
  consChunk 288 0x8000000000000004f7f2384c7ffffffffffffffdd19ee7e58000000000000005bb580476 <|
  consChunk 288 0x7fffffffffffffff1d33f0298000000000000002de4516717ffffffffffffffc2f2f1892 <|
  consChunk 288 0x8000000000000001c3942b608000000000000005f5de35757ffffffffffffffdcfaaf909 <|
  consChunk 288 0x7ffffffffffffffec85a92bd7ffffffffffffffcb74673d47ffffffffffffffdfca09576 <|
  consChunk 288 0x80000000000000029ecdbcab7fffffffffffffff5027de9980000000000000028752500b <|
  consChunk 288 0x80000000000000007d0f85438000000000000001c525a4dc80000000000000014d4d50ad <|
  consChunk 288 0x8000000004118ed75c4dbbe18000000003c03283956d7b827ffffffffffffffe87b6c8a5 <|
  consChunk 288 0x80000000023ad7a388ce1d8a8000000002cba73c21c709f88000000003bed1a0267f41d3 <|
  consChunk 288 0x80000000002a251fc0648664800000000152547b327f53fd8000000001d728ddaf6f7ae9 <|
  consChunk 288 0x80000000007a05a7ab3e9c2d8000000000c4c5d281c8122a800000000111789a47c2e169 <|
  consChunk 288 0x800000000025513f81426725800000000057b2f8259f82b780000000002c5a8e2210a0b2 <|
  consChunk 288 0x800000000027fac4793fc7c680000000000c2dd8dff6fe9980000000004384777a9ddda6 <|
  consChunk 288 0x800000000025f48f979db0378000000000097a31e050eaf880000000002149cf7a0283cf <|
  consChunk 288 0x80000000000e0906e7f59b95800000000016e0e560bc085680000000000e8eedb4f2066a <|
  consChunk 288 0x8000000000000000043c7ba180000000000af3fb6130b3a180000000000c7a096eb09f8d <|
  0x800000000000cd2c589928e580000000000051e910a26c71800000000000000001c32499

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7974` pass. -/
theorem node7974_first : firstCheck 7974 node7974 = true := by
  cega

/-- The fields `13` to `24` of the node `7974` pass. -/
theorem node7974_second : fieldsCheck 13 12 7974 node7974 = true := by
  cega

/-- The stored value of the node `7975`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7975 : ℕ :=
  consChunk 288 0x7ffffffffffffff765a0b8c27ffffffffffffff7a71a569b800000000000000824b98547 <|
  consChunk 288 0x7ffffffffffffff99e718a338000000000000006f4b6628a8000000000000007959fe4fd <|
  consChunk 288 0x80000000000000048384c76d7ffffffffffffffe001054be80000000000000053b28acb2 <|
  consChunk 288 0x7fffffffffffffff47bdea21800000000000000290e621fb7ffffffffffffffc9164096e <|
  consChunk 288 0x80000000000000018c8fd7728000000000000005d1eaab7d7ffffffffffffffe10f2295e <|
  consChunk 288 0x7ffffffffffffffeaaf65f757ffffffffffffffce3bb6f397ffffffffffffffdf2684022 <|
  consChunk 288 0x8000000000000002a7c6c35b7fffffffffffffff7833a79780000000000000027d1b037c <|
  consChunk 288 0x80000000000000006a0dc1018000000000000001d7985caf80000000000000012fe5990f <|
  consChunk 288 0x8000000003b6e687dcbb21c280000000036cd11a589f1b517ffffffffffffffe74784867 <|
  consChunk 288 0x80000000020898454974846780000000028cdea1e934513c80000000036b0ff2242b0b17 <|
  consChunk 288 0x8000000000266c73fe59d31b8000000001346c477a0832be8000000001ad968320816619 <|
  consChunk 288 0x80000000006f52cf16b20c3c8000000000b36d9e994a6dc28000000000f94d5267d5db6d <|
  consChunk 288 0x8000000000247e8653f7eac58000000000501a1f2438419780000000002891179985a11d <|
  consChunk 288 0x800000000024e76c0106f72380000000000bcc4f3628d57c80000000003dc7601547446e <|
  consChunk 288 0x800000000022fb85911b8efc80000000000935163252baf080000000001f2836a8873bc8 <|
  consChunk 288 0x80000000000da202ae737c8b8000000000151fca6bd7af0c80000000000e5e0e42b2d800 <|
  consChunk 288 0x8000000000000000041a8b6280000000000aac6f24c5d0a280000000000b97aafd7dc184 <|
  0x800000000000c7da781065d88000000000004db4efc4ff0c800000000000000001d2e911

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7975` pass. -/
theorem node7975_first : firstCheck 7975 node7975 = true := by
  cega

/-- The fields `13` to `24` of the node `7975` pass. -/
theorem node7975_second : fieldsCheck 13 12 7975 node7975 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
