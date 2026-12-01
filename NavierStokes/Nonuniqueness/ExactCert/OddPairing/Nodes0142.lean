/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0130
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1136` to `1143` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1136` to `1143`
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

* `node1136` to `node1143`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1136_first`, `_second` to `node1143_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1136`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1136 : ℕ :=
  consChunk 288 0x800000000000009b76e5caa28000000000000289563a967a7ffffffffffffd567f09cb63 <|
  consChunk 288 0x800000000000005233d88d937fffffffffffff5d55892bff7fffffffffffff561d316102 <|
  consChunk 288 0x7fffffffffffffd31b37e6d28000000000000023fd2513137fffffffffffff96be8a9381 <|
  consChunk 288 0x8000000000000020988ff0b57ffffffffffffff772cda161800000000000004b8249ac87 <|
  consChunk 288 0x8000000000000000137bc6037fffffffffffffe78084c617800000000000002fbb0dd698 <|
  consChunk 288 0x7fffffffffffffec8655ee688000000000000025cf83f4c57ffffffffffffffdef68f29e <|
  consChunk 288 0x8000000000000004e61300e97ffffffffffffffd3e8b9fc67fffffffffffffefaf17dc96 <|
  consChunk 288 0x7fffffffffffffffac6b68507ffffffffffffffb7d5e59b77fffffffffffffe2b559d492 <|
  consChunk 288 0x80000000000114ddd59470da800000000001ee3bb52003d18000000000000005de23b61c <|
  consChunk 288 0x800000000000411c18f4bc738000000000004ce4310b39bb8000000000006e2e8f790963 <|
  consChunk 288 0x80000000000043142ac636b9800000000000536d4afa14c48000000000003a771b1a2c4b <|
  consChunk 288 0x8000000000003d8819c33b268000000000002e8847b4fe7f8000000000001cd978fea916 <|
  consChunk 288 0x80000000000000e0fe7c6b9d800000000000419723138d238000000000000ba2c817ab6e <|
  consChunk 288 0x80000000000012f8502f301780000000000002c9da6815168000000000004fec31ed86f2 <|
  consChunk 288 0x8000000000003a43ad44adef80000000000002005485981d800000000000223c5c194142 <|
  consChunk 288 0x80000000000001d9ce8af56a8000000000001c24a5a12f788000000000000a8897313f35 <|
  consChunk 288 0x8000000000000047f7fa87d58000000000000e4895dee5a9800000000000166fbb91eb18 <|
  0x8000000000003e74f71a842a80000000000030a0267bbe3280000000000000019a35e83e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1136` pass. -/
theorem node1136_first : firstCheck 1136 node1136 = true := by
  cega

/-- The fields `13` to `24` of the node `1136` pass. -/
theorem node1136_second : fieldsCheck 13 12 1136 node1136 = true := by
  cega

/-- The stored value of the node `1137`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1137 : ℕ :=
  consChunk 288 0x8000000000000097994a825c800000000000027ad40784d17ffffffffffffd66d7afc19a <|
  consChunk 288 0x800000000000005083da2d647fffffffffffff614a7cd4127fffffffffffff59c7cc1134 <|
  consChunk 288 0x7fffffffffffffd3fec3fef780000000000000234da765167fffffffffffff99608fce4a <|
  consChunk 288 0x800000000000001fd76a76137ffffffffffffff778cd934380000000000000499e1afbe4 <|
  consChunk 288 0x7fffffffffffffffe8f428707fffffffffffffe813cb3532800000000000002e79d354a2 <|
  consChunk 288 0x7fffffffffffffed14616eb28000000000000024e0f480f67ffffffffffffffdf603af72 <|
  consChunk 288 0x8000000000000004c4a0803c7ffffffffffffffd6d83bf0e7ffffffffffffff01311533c <|
  consChunk 288 0x7fffffffffffffff9c8e59dd7ffffffffffffffb933dcb257fffffffffffffe3756e9f26 <|
  consChunk 288 0x80000000000109750907ffad800000000001d95159ba577e8000000000000005b2a042c2 <|
  consChunk 288 0x8000000000003e6d77abeb8980000000000049ca43322c7d800000000000698dce335f2b <|
  consChunk 288 0x800000000000408990690146800000000000502c3973f5ef800000000000382d02d593f9 <|
  consChunk 288 0x8000000000003b4d30d9ac768000000000002cbe19a04a608000000000001bba96d8ea08 <|
  consChunk 288 0x80000000000000d8f171c2aa8000000000003f0e08bc81a98000000000000afd2bcf1523 <|
  consChunk 288 0x800000000000125e39a1444580000000000002a2edebb6a18000000000004d286cef4467 <|
  consChunk 288 0x800000000000383d2656ea0880000000000001ede2a8dc6a80000000000020d4e32aec6c <|
  consChunk 288 0x80000000000001bb291ea9f98000000000001b2f2bd01c7d8000000000000a3b671f315d <|
  consChunk 288 0x80000000000000464e85dbc78000000000000daabfa91fd880000000000015aa823e9900 <|
  0x8000000000003dd445d128b58000000000002ff31ec20ce180000000000000019a962406

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1137` pass. -/
theorem node1137_first : firstCheck 1137 node1137 = true := by
  cega

/-- The fields `13` to `24` of the node `1137` pass. -/
theorem node1137_second : fieldsCheck 13 12 1137 node1137 = true := by
  cega

/-- The stored value of the node `1138`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1138 : ℕ :=
  consChunk 288 0x8000000000000093d67b8cfd800000000000026cb4d209297ffffffffffffd76c1d59b92 <|
  consChunk 288 0x800000000000004edfec71507fffffffffffff65242afafc7fffffffffffff5d58f88cfd <|
  consChunk 288 0x7fffffffffffffd4dbab82858000000000000022a32b25207fffffffffffff9bf07e651b <|
  consChunk 288 0x800000000000001f1ab40fd37ffffffffffffff77d8ea9538000000000000047c6c2636f <|
  consChunk 288 0x7fffffffffffffffbe8fe0147fffffffffffffe8a36c0375800000000000002d4133f12d <|
  consChunk 288 0x7fffffffffffffed9e6b89118000000000000023f8201eb67ffffffffffffffdfcf8799b <|
  consChunk 288 0x8000000000000004a380695e7ffffffffffffffd9bfc57637ffffffffffffff0747e1943 <|
  consChunk 288 0x7fffffffffffffff8ca2b5447ffffffffffffffba90f5bd67fffffffffffffe430dbcfb1 <|
  consChunk 288 0x800000000000fe688ab29929800000000001c50ec029a53e800000000000000587fe6965 <|
  consChunk 288 0x8000000000003bd41b9a044f80000000000046c9ef0657fb8000000000006512e27ceb6d <|
  consChunk 288 0x8000000000003e12bab2c7f48000000000004d032b94d06880000000000035f5304c8bf9 <|
  consChunk 288 0x800000000000392038f786b68000000000002b00045bab8f8000000000001aa470663ea4 <|
  consChunk 288 0x80000000000000d117aa1bf58000000000003c98559f29708000000000000a5ec15f9bd3 <|
  consChunk 288 0x80000000000011c67b139157800000000000027dd5836ae68000000000004a757af508df <|
  consChunk 288 0x800000000000364359347bab80000000000001dbef0e6c558000000000001f797fe029d2 <|
  consChunk 288 0x800000000000019e70e380f68000000000001a3f16d0cc6f80000000000009ef08e69bf0 <|
  consChunk 288 0x8000000000000044b04b7aeb8000000000000d130e7f509380000000000014e9b4452edf <|
  0x8000000000003d325ab07ced8000000000002f48b58162ef80000000000000019afa0532

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1138` pass. -/
theorem node1138_first : firstCheck 1138 node1138 = true := by
  cega

/-- The fields `13` to `24` of the node `1138` pass. -/
theorem node1138_second : fieldsCheck 13 12 1138 node1138 = true := by
  cega

/-- The stored value of the node `1139`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1139 : ℕ :=
  consChunk 288 0x80000000000000902c89862c800000000000025ef47bd1757ffffffffffffd8641d64639 <|
  consChunk 288 0x800000000000004d46cb18737fffffffffffff68e45582c27fffffffffffff60d27c9c0a <|
  consChunk 288 0x7fffffffffffffd5b2e68f098000000000000021fd4053dd7fffffffffffff9e6fa660ac <|
  consChunk 288 0x800000000000001e61febf077ffffffffffffff781b027fa8000000000000045fb3e8fd3 <|
  consChunk 288 0x7fffffffffffffff94bae5607fffffffffffffe92f7be791800000000000002c107f79ae <|
  consChunk 288 0x7fffffffffffffee24dc0fc8800000000000002314aa69a47ffffffffffffffe046e1972 <|
  consChunk 288 0x8000000000000004828c4b827ffffffffffffffdc9b026dd7ffffffffffffff0d36c9cb6 <|
  consChunk 288 0x7fffffffffffffff7cbccb937ffffffffffffffbbea785f87fffffffffffffe4e7e673f3 <|
  consChunk 288 0x800000000000f3af32004f0d800000000001b1777b7f655480000000000000055e59636b <|
  consChunk 288 0x8000000000003951e0bda90f80000000000043df70d89c3580000000000060c0786b79a2 <|
  consChunk 288 0x8000000000003bae8d64e24380000000000049f3cf6dce3080000000000033ccf2ad6b07 <|
  consChunk 288 0x80000000000036ffb1b1b858800000000000294f4c7e66c9800000000000199586e1f76c <|
  consChunk 288 0x80000000000000c96f2cd7548000000000003a3691f8974980000000000009c7809af3db <|
  consChunk 288 0x8000000000001131685f0001800000000000025a88d45f6780000000000047d219780fd7 <|
  consChunk 288 0x800000000000345581e43b0a80000000000001ca75a5febb8000000000001e2a3e096ad6 <|
  consChunk 288 0x80000000000001838243934d80000000000019548b5fbb4380000000000009a3a3a34392 <|
  consChunk 288 0x80000000000000431cf554b78000000000000c812e904efb800000000000142d2d5c50c7 <|
  0x8000000000003c8ff23db4628000000000002ea0c5fc23a580000000000000019b6266b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1139` pass. -/
theorem node1139_first : firstCheck 1139 node1139 = true := by
  cega

/-- The fields `13` to `24` of the node `1139` pass. -/
theorem node1139_second : fieldsCheck 13 12 1139 node1139 = true := by
  cega

/-- The stored value of the node `1140`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1140 : ℕ :=
  consChunk 288 0x800000000000008c99b27bbd80000000000002518f1b25e47ffffffffffffd955bc761c7 <|
  consChunk 288 0x800000000000004bb75054b57fffffffffffff6c8c9955a57fffffffffffff6435fbc33f <|
  consChunk 288 0x7fffffffffffffd68552a75d80000000000000215b7ed8087fffffffffffffa0df3b6f4f <|
  consChunk 288 0x800000000000001dace8d7887ffffffffffffff785bf2a7880000000000000443aa3c849 <|
  consChunk 288 0x7fffffffffffffff6bd537607fffffffffffffe9b80f3bb2800000000000002ae714ba96 <|
  consChunk 288 0x7fffffffffffffeea81062bf8000000000000022363f5d067ffffffffffffffe0c8500fe <|
  consChunk 288 0x800000000000000461a380407ffffffffffffffdf660d61b7ffffffffffffff12feae9f0 <|
  consChunk 288 0x7fffffffffffffff6cefa8ab7ffffffffffffffbd3e041797fffffffffffffe59acd4b96 <|
  consChunk 288 0x800000000000e94212765f638000000000019e8d3fb394f1800000000000000535c9233b <|
  consChunk 288 0x80000000000036e7fcc847118000000000004107e36706268000000000005c983f76f9fb <|
  consChunk 288 0x800000000000395c1bf155ca80000000000046ff41ea1ccf80000000000031b2274258d6 <|
  consChunk 288 0x80000000000034ea69fd024b80000000000027acd7b3c69c800000000000188ca527fd12 <|
  consChunk 288 0x80000000000000c1f58f003180000000000037e90cdcc31e80000000000009375340df08 <|
  consChunk 288 0x800000000000109f421e662d8000000000000238fd9f880e800000000000453d443a82c5 <|
  consChunk 288 0x8000000000003273000c8c7780000000000001b9731d08c58000000000001ce717e3f44a <|
  consChunk 288 0x800000000000016a3b8ec57b800000000000186fa1d42036800000000000095959cb7d1e <|
  consChunk 288 0x800000000000004194303dbb8000000000000bf4d3d898998000000000001374d1d11dfb <|
  0x8000000000003befdf27e1d58000000000002dfbf84015e680000000000000019bc90908

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1140` pass. -/
theorem node1140_first : firstCheck 1140 node1140 = true := by
  cega

/-- The fields `13` to `24` of the node `1140` pass. -/
theorem node1140_second : fieldsCheck 13 12 1140 node1140 = true := by
  cega

/-- The stored value of the node `1141`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1141 : ℕ :=
  consChunk 288 0x80000000000000891c98a4d08000000000000244813201a77ffffffffffffda41346000f <|
  consChunk 288 0x800000000000004a309fd1957fffffffffffff701e4072f67fffffffffffff6784c65d3c <|
  consChunk 288 0x7fffffffffffffd7538eb40a8000000000000020bd949adb7fffffffffffffa3402e940d <|
  consChunk 288 0x800000000000001cfb2cb3b87ffffffffffffff78a1c7cf48000000000000042843b8653 <|
  consChunk 288 0x7fffffffffffffff441fd9dc7fffffffffffffea3d3b02c48000000000000029c47744b2 <|
  consChunk 288 0x7fffffffffffffef284d7c1080000000000000215c9db2a17ffffffffffffffe154ebe6c <|
  consChunk 288 0x800000000000000440b2c5017ffffffffffffffe21e3d5e47ffffffffffffff18a07a4fd <|
  consChunk 288 0x7fffffffffffffff5d4a16987ffffffffffffffbe8a096b97fffffffffffffe649c19953 <|
  consChunk 288 0x800000000000df1d686ee8f18000000000018c4ed48a3ba680000000000000050e5c213a <|
  consChunk 288 0x8000000000003496ae95dfd98000000000003e41b70be560800000000000589a6ec5e3ab <|
  consChunk 288 0x800000000000371abe1c24a28000000000004425bf0555c18000000000002fa39613adaa <|
  consChunk 288 0x80000000000032dfb91ba4fe8000000000002618f79d1b9e800000000000178919490874 <|
  consChunk 288 0x80000000000000baa854dc0480000000000035afb464737d80000000000008ae0d92e6eb <|
  consChunk 288 0x80000000000010102aeb2b9c8000000000000219259d77b880000000000042b6602444e6 <|
  consChunk 288 0x800000000000309b6eaf65e880000000000001a8e50e253c8000000000001bafe5a3a399 <|
  consChunk 288 0x80000000000001527e41d28080000000000017905ec3cd86800000000000091043484374 <|
  consChunk 288 0x800000000000004015abd3f18000000000000b6dbe936e0980000000000012c0921edc2b <|
  0x8000000000003b4ed635f7218000000000002d59780672b180000000000000019c34cfc6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1141` pass. -/
theorem node1141_first : firstCheck 1141 node1141 = true := by
  cega

/-- The fields `13` to `24` of the node `1141` pass. -/
theorem node1141_second : fieldsCheck 13 12 1141 node1141 = true := by
  cega

/-- The stored value of the node `1142`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1142 : ℕ :=
  consChunk 288 0x8000000000000085b4645c538000000000000237c7d2c9497ffffffffffffdb26b5817cb <|
  consChunk 288 0x8000000000000048b242242d7fffffffffffff739a24e4bb7fffffffffffff6abfb9bb82 <|
  consChunk 288 0x7fffffffffffffd81de4789a8000000000000020234f08247fffffffffffffa59315ac1e <|
  consChunk 288 0x800000000000001c4caa5c297ffffffffffffff78eec1a808000000000000040d798e308 <|
  consChunk 288 0x7fffffffffffffff1db0979f7fffffffffffffeabf1599fc8000000000000028a85d7509 <|
  consChunk 288 0x7fffffffffffffefa5b737d38000000000000020879d55087ffffffffffffffe1ec8ca7c <|
  consChunk 288 0x80000000000000041fb8d53f7ffffffffffffffe4c2aeb367ffffffffffffff1e1d2bdd4 <|
  consChunk 288 0x7fffffffffffffff4dd47f9d7ffffffffffffffbfce150737fffffffffffffe6f4e2c2e1 <|
  consChunk 288 0x800000000000d540c6354e8d8000000000017ab7b0c1a5f78000000000000004e8134273 <|
  consChunk 288 0x800000000000325d24deff3b8000000000003b8cd6b7abd280000000000054c599c144d2 <|
  consChunk 288 0x80000000000034ea15e8a1eb800000000000416686f364778000000000002da117b36e80 <|
  consChunk 288 0x80000000000030df987505638000000000002493581e838a800000000000168ad05544c1 <|
  consChunk 288 0x80000000000000b385427d1d800000000000338a05dc28bf800000000000082b6cc16577 <|
  consChunk 288 0x8000000000000f842333505180000000000001faedcf4bcb800000000000403d4e137773 <|
  consChunk 288 0x8000000000002eceae403b2c8000000000000198c9e0d4138000000000001a8455e4bb53 <|
  consChunk 288 0x800000000000013c3027bbee80000000000016b6affa9f9880000000000008c86a4e4888 <|
  consChunk 288 0x800000000000003ea11a64298000000000000aebbd5ccf1a80000000000012106b85cfb4 <|
  0x8000000000003aadddc55b898000000000002cb929d6d21980000000000000019ca663a4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1142` pass. -/
theorem node1142_first : firstCheck 1142 node1142 = true := by
  cega

/-- The fields `13` to `24` of the node `1142` pass. -/
theorem node1142_second : fieldsCheck 13 12 1142 node1142 = true := by
  cega

/-- The stored value of the node `1143`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1143 : ℕ :=
  consChunk 288 0x800000000000008260ca5aa9800000000000022b60aac6a17ffffffffffffdc066691908 <|
  consChunk 288 0x80000000000000473c2af60a7fffffffffffff7700aaa64e7fffffffffffff6de737f7ad <|
  consChunk 288 0x7fffffffffffffd8e4442280800000000000001f8c9df79c7fffffffffffffa7d825e2cd <|
  consChunk 288 0x800000000000001ba16927d07ffffffffffffff79411b4d0800000000000003f349d9859 <|
  consChunk 288 0x7ffffffffffffffef86f103b7fffffffffffffeb3db6f336800000000000002792b3d291 <|
  consChunk 288 0x7ffffffffffffff0204ea48b800000000000001fb73090967ffffffffffffffe28dbc207 <|
  consChunk 288 0x8000000000000003fec7145b7ffffffffffffffe7546a2707ffffffffffffff2375dbb19 <|
  consChunk 288 0x7fffffffffffffff3e9022227ffffffffffffffc10add6f67fffffffffffffe79c3da5ba <|
  consChunk 288 0x800000000000cbae80e0f81f80000000000169c04c28726e8000000000000004c2e0b42a <|
  consChunk 288 0x80000000000030399b10287d80000000000038ea73a784378000000000005116d8f2bae2 <|
  consChunk 288 0x80000000000032ca058ff7cb8000000000003ebff710f3e28000000000002bab7a0b93e0 <|
  consChunk 288 0x8000000000002eea9777978e800000000000231b0f67fbe580000000000015924b515f1e <|
  consChunk 288 0x80000000000000ac8a9bcd6f800000000000317716207d8780000000000007af1a321eab <|
  consChunk 288 0x8000000000000efb0c19602b80000000000001de3ee69cdf8000000000003dd261296d99 <|
  consChunk 288 0x8000000000002d0cded13c448000000000000189207de4c38000000000001963ef2cc4c8 <|
  consChunk 288 0x80000000000001273bb5101680000000000015e26e44247e8000000000000881cb233008 <|
  consChunk 288 0x800000000000003d3630d0828000000000000a6eac6298aa800000000000116465bbc6ae <|
  0x8000000000003a0d854e1a228000000000002c1b20e65a6680000000000000019d1cc440

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1143` pass. -/
theorem node1143_first : firstCheck 1143 node1143 = true := by
  cega

/-- The fields `13` to `24` of the node `1143` pass. -/
theorem node1143_second : fieldsCheck 13 12 1143 node1143 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
