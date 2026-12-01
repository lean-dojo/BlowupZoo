/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0117
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1032` to `1039` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1032` to `1039`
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

* `node1032` to `node1039`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1032_first`, `_second` to `node1039_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1032`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1032 : ℕ :=
  consChunk 288 0x8000000000000dfe8fd1ffef800000000000363ce633760d7fffffffffffc567e6ac7387 <|
  consChunk 288 0x80000000000006a1283580757ffffffffffff1a631ffcdbe7ffffffffffff2440029b2c3 <|
  consChunk 288 0x7ffffffffffffc2de70418b980000000000003050d8d2c887ffffffffffff6dcd32745ad <|
  consChunk 288 0x800000000000019cb5a2dabc7ffffffffffffe6a7a734e7880000000000006268392636c <|
  consChunk 288 0x7fffffffffffff15732103d47ffffffffffffe32cecc3cf380000000000003ef3b9eacd4 <|
  consChunk 288 0x7ffffffffffffe6de362a18c800000000000025c60a0070f8000000000000088ee5dde69 <|
  consChunk 288 0x7fffffffffffff966474697680000000000000afd1ff5da47ffffffffffffec19916b2ba <|
  consChunk 288 0x7fffffffffffff33eafed0458000000000000012103aaf287ffffffffffffe5277af2704 <|
  consChunk 288 0x800000000028e336f56e8cb780000000003fb11c95ce794e800000000000002f35b7bdbc <|
  consChunk 288 0x80000000000a7842fbad962e80000000000d5441f3074d0a8000000000127dac99787a5b <|
  consChunk 288 0x800000000007756d4516dd83800000000009c33f198a9d3f8000000000083c6ae6aa683a <|
  consChunk 288 0x8000000000020d3bbbc37ba28000000000032a9e21e21795800000000002dbe1c4c16caa <|
  consChunk 288 0x800000000000377f75147b26800000000006b250094fc2ef80000000000634b80c1f053f <|
  consChunk 288 0x80000000000018e1d29496cd8000000000027bfe9bfda2cd80000000000256b9efb56624 <|
  consChunk 288 0x80000000000134c1ef718c188000000000002216b10a516b800000000003bf1ce30857fb <|
  consChunk 288 0x8000000000032f98fae88f918000000000004c1f43ec6eb880000000000172b48b7da722 <|
  consChunk 288 0x800000000000061c7931fd0e8000000000039a0cb471dc2180000000000031725fa119b4 <|
  0x800000000000591af180c84180000000000126c7783f918c8000000000000001cb723f76

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1032` pass. -/
theorem node1032_first : firstCheck 1032 node1032 = true := by
  cega

/-- The fields `13` to `24` of the node `1032` pass. -/
theorem node1032_second : fieldsCheck 13 12 1032 node1032 = true := by
  cega

/-- The stored value of the node `1033`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1033 : ℕ :=
  consChunk 288 0x8000000000000d76dc025ea2800000000000342cf463257e7fffffffffffc79cbf93bb23 <|
  consChunk 288 0x800000000000065feaf0b6687ffffffffffff23140b8a23e7ffffffffffff2c91485705c <|
  consChunk 288 0x7ffffffffffffc54e0400f8580000000000002e589c48e767ffffffffffff7335e3a9cf9 <|
  consChunk 288 0x8000000000000191466273bd7ffffffffffffe7fd165e6f780000000000005ee4cad3f85 <|
  consChunk 288 0x7fffffffffffff24ca91a2477ffffffffffffe4326bc85f880000000000003cca486c200 <|
  consChunk 288 0x7ffffffffffffe79cb1f9d0280000000000002496eeca4358000000000000082078c57f3 <|
  consChunk 288 0x7fffffffffffff9dacd47ce580000000000000a2ebfedf4b7ffffffffffffecc989b7521 <|
  consChunk 288 0x7fffffffffffff40478fcbc78000000000000010b676ac687ffffffffffffe5de8c6412b <|
  consChunk 288 0x80000000002759a973c82c2f80000000003d73eb524a07f9800000000000002f6533b650 <|
  consChunk 288 0x80000000000a0c9efa9ba7b680000000000cc8568c771cb1800000000011bf36308c635e <|
  consChunk 288 0x80000000000739b5a2e0e5068000000000096e82f6b88585800000000007ed62c7a7ac62 <|
  consChunk 288 0x8000000000020b8c610a50e280000000000319f17fdcf26b800000000002c6abfaff0025 <|
  consChunk 288 0x800000000000343cbb5852cf800000000006847ea7bbf62b800000000005e2e3eba5705e <|
  consChunk 288 0x8000000000001983731c1abc8000000000025acabbf92d168000000000025a28b483de28 <|
  consChunk 288 0x8000000000013ccd3d80f930800000000000208df454340f800000000003a9de9fea7147 <|
  consChunk 288 0x80000000000304f1542f13d380000000000050ab27804305800000000001595cd43558e2 <|
  consChunk 288 0x80000000000005e12a991cb6800000000003765010c87d638000000000003532df87cbb1 <|
  0x80000000000059438ae1d95d800000000001202a697e06738000000000000001c11359cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1033` pass. -/
theorem node1033_first : firstCheck 1033 node1033 = true := by
  cega

/-- The fields `13` to `24` of the node `1033` pass. -/
theorem node1033_second : fieldsCheck 13 12 1033 node1033 = true := by
  cega

/-- The stored value of the node `1034`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1034 : ℕ :=
  consChunk 288 0x8000000000000cf5155a80ca800000000000323420f925fe7fffffffffffc9b900523f44 <|
  consChunk 288 0x80000000000006218bf242197ffffffffffff2b63d713a627ffffffffffff3485fe8f3f5 <|
  consChunk 288 0x7ffffffffffffc7a13fd2e3e80000000000002c77c8c05e07ffffffffffff78638fd30da <|
  consChunk 288 0x800000000000018630335ddd7ffffffffffffe93fda1f59080000000000005b8630450de <|
  consChunk 288 0x7fffffffffffff33346889367ffffffffffffe52d2074c2580000000000003ab63e4d0e9 <|
  consChunk 288 0x7ffffffffffffe855bafa11480000000000002372d2b0270800000000000007b783e5d4a <|
  consChunk 288 0x7fffffffffffffa487fdee128000000000000096d86cad777ffffffffffffed729f2e122 <|
  consChunk 288 0x7fffffffffffff4bea9e3fde800000000000000f67af94887ffffffffffffe690bded551 <|
  consChunk 288 0x800000000025e0d0d7c29f2180000000003b4ee47be82d1e800000000000002f7c909e33 <|
  consChunk 288 0x800000000009a61c73683eaf80000000000c42c53e38d32c80000000001109d5914ff09a <|
  consChunk 288 0x800000000007000766f16a618000000000091d1d569f0788800000000007a1952920c1e4 <|
  consChunk 288 0x8000000000020988d21eed1580000000000309834661f77a800000000002b20393c2a6c6 <|
  consChunk 288 0x800000000000313008da3bde80000000000657bcc0ff5f6e80000000000595ac12ee4d20 <|
  consChunk 288 0x8000000000001a4ceeae2bcf8000000000023b5ff71f05698000000000025cc650dba7c8 <|
  consChunk 288 0x8000000000014432810e43378000000000001f24de8ce52f80000000000394c95cc408a3 <|
  consChunk 288 0x800000000002dc80d437398f8000000000005511b9e8635a80000000000141e5cb60380c <|
  consChunk 288 0x80000000000005a8745a88cb80000000000353f080b7e92d80000000000038e3baf4e608 <|
  0x800000000000596b804bdfe480000000000119be958195ea8000000000000001b7029609

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1034` pass. -/
theorem node1034_first : firstCheck 1034 node1034 = true := by
  cega

/-- The fields `13` to `24` of the node `1034` pass. -/
theorem node1034_second : fieldsCheck 13 12 1034 node1034 = true := by
  cega

/-- The stored value of the node `1035`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1035 : ℕ :=
  consChunk 288 0x8000000000000c78f3006fe7800000000000305152679be07fffffffffffcbbdd5911a0c <|
  consChunk 288 0x80000000000005e5e8d18c797ffffffffffff33572b5ad027ffffffffffff3c227b71c64 <|
  consChunk 288 0x7ffffffffffffc9d983a890a80000000000002aad3a190517ffffffffffff7d58fe3df77 <|
  consChunk 288 0x800000000000017b70ed42ad7ffffffffffffea71010d9dd8000000000000584ac3d21a7 <|
  consChunk 288 0x7fffffffffffff40befc0d257ffffffffffffe61d86a383c800000000000038b6b7d31a6 <|
  consChunk 288 0x7ffffffffffffe90969a913380000000000002259483459f80000000000000753beedc80 <|
  consChunk 288 0x7fffffffffffffaafbfeef30800000000000008b8a165b7e7ffffffffffffee151b3acf2 <|
  consChunk 288 0x7fffffffffffff56df0c12b1800000000000000e2455a2c57ffffffffffffe73e272601c <|
  consChunk 288 0x80000000002477d663ceb90580000000003940e2bfa5d408800000000000002f7e619109 <|
  consChunk 288 0x8000000000094478870601d280000000000bc3379167ad248000000000105d13769c344d <|
  consChunk 288 0x800000000006c84c696994e4800000000008ceeb990879b880000000000758d9cfa721a9 <|
  consChunk 288 0x800000000002073267a8431a800000000002f957151d34528000000000029de4c8940cc8 <|
  consChunk 288 0x8000000000002e55ac436dd18000000000062c0a9818aeae8000000000054cc8c930053e <|
  consChunk 288 0x8000000000001b380978a2f98000000000021da5749fc2ea8000000000025e9d1c34ff3e <|
  consChunk 288 0x8000000000014af3b5a6c67e8000000000001dd87132d7268000000000037fe517d3fd36 <|
  consChunk 288 0x800000000002b62bfcc48951800000000000594ecba406718000000000012c2ce041e8e6 <|
  consChunk 288 0x800000000000057236b913b080000000000332e3e90588fc8000000000003c7f27cc9373 <|
  0x8000000000005992e036374c80000000000113825354b9788000000000000001ad3d37a9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1035` pass. -/
theorem node1035_first : firstCheck 1035 node1035 = true := by
  cega

/-- The fields `13` to `24` of the node `1035` pass. -/
theorem node1035_second : fieldsCheck 13 12 1035 node1035 = true := by
  cega

/-- The stored value of the node `1036`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1036 : ℕ :=
  consChunk 288 0x8000000000000c0230d1de518000000000002e837c81dca47fffffffffffcdac5c9716df <|
  consChunk 288 0x80000000000005ace163457a7ffffffffffff3af269b86567ffffffffffff436ad9318b4 <|
  consChunk 288 0x7ffffffffffffcbf813d505d800000000000028f7dd194557ffffffffffff8218ca2fabe <|
  consChunk 288 0x800000000000017106a974dd7ffffffffffffeb9181cb7a580000000000005530f9c76c8 <|
  consChunk 288 0x7fffffffffffff4d7766db407ffffffffffffe704154032f800000000000036cadeef3c0 <|
  consChunk 288 0x7ffffffffffffe9b7d4bbb3780000000000002149e8a863d800000000000006f4e1ee582 <|
  consChunk 288 0x7fffffffffffffb10ec632b68000000000000080f4cfc88e7ffffffffffffeeb144bce7e <|
  consChunk 288 0x7fffffffffffff612f16b0d9800000000000000cecdca9457ffffffffffffe7e6de245b4 <|
  consChunk 288 0x8000000000231e0c1dc4b7e980000000003748b7d802a971800000000000002f6ceb65b1 <|
  consChunk 288 0x800000000008e76a1700bbc480000000000b49697440ace480000000000fb86fdfa2238e <|
  consChunk 288 0x8000000000069271ccb09ed680000000000883c413673aa880000000000713130fe2ea7a <|
  consChunk 288 0x800000000002048def5d06c0800000000002e96baaea4a728000000000028a4fee8d467c <|
  consChunk 288 0x8000000000002baa365e68758000000000060164777a57c980000000000507f704339afd <|
  consChunk 288 0x8000000000001c3edc0127fd80000000000201839542602b8000000000025fb940458305 <|
  consChunk 288 0x80000000000151147c3699828000000000001ca5f94638b68000000000036b37ce745018 <|
  consChunk 288 0x80000000000291d820f805798000000000005d5edb353b01800000000001181190f0c651 <|
  consChunk 288 0x800000000000053e536d0550800000000003131fdc92511d8000000000004000595f6b08 <|
  0x80000000000059b9c72dff178000000000010d7413b8bd0c8000000000000001a3c09b09

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1036` pass. -/
theorem node1036_first : firstCheck 1036 node1036 = true := by
  cega

/-- The fields `13` to `24` of the node `1036` pass. -/
theorem node1036_second : fieldsCheck 13 12 1036 node1036 = true := by
  cega

/-- The stored value of the node `1037`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1037 : ℕ :=
  consChunk 288 0x8000000000000b908ec4968a8000000000002cc9a00b4edf7fffffffffffcf85a44dad06 <|
  consChunk 288 0x8000000000000576576875de7ffffffffffff4239b3704b37ffffffffffff4a62faafdcf <|
  consChunk 288 0x7ffffffffffffcdfe1e2016080000000000002756ade24bb7ffffffffffff86a56786737 <|
  consChunk 288 0x8000000000000166efa4cba17ffffffffffffeca23f1d24e800000000000052375d868ba <|
  consChunk 288 0x7fffffffffffff5969b4a3107ffffffffffffe7e13e5814a800000000000034f1e9889b7 <|
  consChunk 288 0x7ffffffffffffea611243ff98000000000000204452e44048000000000000069aa68a0a3 <|
  consChunk 288 0x7fffffffffffffb6c614f0e780000000000000770d591a0f7ffffffffffffef47600c07f <|
  consChunk 288 0x7fffffffffffff6ae45efea7800000000000000bc1ae72b17ffffffffffffe88af85738f <|
  consChunk 288 0x800000000021d2e2f0eddfb2800000000035653155b5d89c800000000000002f4a2b2d99 <|
  consChunk 288 0x8000000000088ea485f9b61c80000000000ad524db38aa7080000000000f1b65fe7fd335 <|
  consChunk 288 0x8000000000065e675758f85a8000000000083b786efd1a30800000000006d02b5817b951 <|
  consChunk 288 0x80000000000201a2ecf8549e800000000002d9bc1011dfa980000000000277486901fc76 <|
  consChunk 288 0x800000000000292a764aa6b3800000000005d7c395206602800000000004c6f7fd1a953c <|
  consChunk 288 0x8000000000001d5bcb59bc78800000000001e6e3e1532f2d8000000000026028415efc6c <|
  consChunk 288 0x8000000000015699d3a4380d8000000000001b8b07ec481b80000000000356c5c715c809 <|
  consChunk 288 0x8000000000026f6b7a653561800000000000613efd33bf9d800000000001057550966cf3 <|
  consChunk 288 0x800000000000050cad9a798c800000000002f499c1b66d4580000000000043636946808a <|
  0x80000000000059e020fc728f8000000000010792348ced5880000000000000019a8a34f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1037` pass. -/
theorem node1037_first : firstCheck 1037 node1037 = true := by
  cega

/-- The fields `13` to `24` of the node `1037` pass. -/
theorem node1037_second : fieldsCheck 13 12 1037 node1037 = true := by
  cega

/-- The stored value of the node `1038`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1038 : ℕ :=
  consChunk 288 0x8000000000000b23d0287e9c8000000000002b22ca1b5cdd7fffffffffffd14aae6a272d <|
  consChunk 288 0x80000000000005422e26b9f17ffffffffffff4930f2c3a097ffffffffffff510e91f2fb3 <|
  consChunk 288 0x7ffffffffffffcfecbffc420800000000000025c8b5c85147ffffffffffff8b0128cd9ed <|
  consChunk 288 0x800000000000015d2a18c8eb7ffffffffffffeda40cd574880000000000004f5c8d75018 <|
  consChunk 288 0x7fffffffffffff64a11938677ffffffffffffe8b56f289e88000000000000332b1702a03 <|
  consChunk 288 0x7ffffffffffffeb0539446f180000000000001f48299b93580000000000000644c9738c6 <|
  consChunk 288 0x7fffffffffffffbc276bfb17800000000000006dc93d7e8d7ffffffffffffefd7aef7067 <|
  consChunk 288 0x7fffffffffffff7407f29ad2800000000000000aa31a5ed57ffffffffffffe92a8ba6099 <|
  consChunk 288 0x80000000002095dd2b02608c80000000003395213d61747d800000000000002f17e05144 <|
  consChunk 288 0x80000000000839dbc0abcccf80000000000a663b9dbfdc2880000000000e85724a27494a <|
  consChunk 288 0x8000000000062c1e7dd41ba8800000000007f5d9293d405180000000000690117ec1fd02 <|
  consChunk 288 0x800000000001fe7a55a61cb4800000000002ca4162c9867a80000000000264d2f81b74aa <|
  consChunk 288 0x80000000000026d375ae6797800000000005af1f66ebdf7d8000000000048990cd64b254 <|
  consChunk 288 0x8000000000001e8994bde51e800000000001cdb0f8e6029d8000000000025ff82a34a75b <|
  consChunk 288 0x8000000000015b89a84757d68000000000001a856ac23539800000000003429204475845 <|
  consChunk 288 0x8000000000024ecd388370b880000000000064ecd1c36b95800000000000f43b787977f4 <|
  consChunk 288 0x80000000000004dd29c68236800000000002d746f18aa49b80000000000046a53d9f47f5 <|
  0x8000000000005a05fcb2d26080000000000101db385016a980000000000000019197922f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1038` pass. -/
theorem node1038_first : firstCheck 1038 node1038 = true := by
  cega

/-- The fields `13` to `24` of the node `1038` pass. -/
theorem node1038_second : fieldsCheck 13 12 1038 node1038 = true := by
  cega

/-- The stored value of the node `1039`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1039 : ℕ :=
  consChunk 288 0x8000000000000abbbaec6ec1800000000000298e136884217fffffffffffd2fc70926e22 <|
  consChunk 288 0x800000000000051049fe0f477ffffffffffff4fdbe438f087ffffffffffff5771273896e <|
  consChunk 288 0x7ffffffffffffd1c50cac8928000000000000244d08fb3007ffffffffffff8f2e45b113d <|
  consChunk 288 0x8000000000000153b41573cd7ffffffffffffee97b4bc44780000000000004c9f3684e16 <|
  consChunk 288 0x7fffffffffffff6f28291bd07ffffffffffffe981102b70780000000000003175ad82c2e <|
  consChunk 288 0x7ffffffffffffeba463493c380000000000001e5511af268800000000000005f30be3c11 <|
  consChunk 288 0x7fffffffffffffc137f8700b80000000000000651eaf63257fffffffffffff06270bd300 <|
  consChunk 288 0x7fffffffffffff7ca255fb208000000000000009914638727ffffffffffffe9c5af8d207 <|
  consChunk 288 0x80000000001f66803c90006a800000000031d76856b6aa9b800000000000002ed798f848 <|
  consChunk 288 0x800000000007e8c8a2265f3c800000000009fc80e5936bb280000000000df61941454530 <|
  consChunk 288 0x800000000005fb89502dd11d800000000007b2b97137ee7380000000000652b4ac8207c6 <|
  consChunk 288 0x800000000001fb1d0e180352800000000002baf4e4ff31c180000000000252f3cb6446b7 <|
  consChunk 288 0x80000000000024a274c73074800000000005876f24b300a28000000000044f8a1c43d906 <|
  consChunk 288 0x8000000000001fc36706bbf8800000000001b5d68877a6d08000000000025f368a209c1b <|
  consChunk 288 0x8000000000015fea4c5e22d5800000000000199324460c848000000000032e9eccd5b4c3 <|
  consChunk 288 0x8000000000022fe58a4678ff8000000000006866846f8baf800000000000e44941ff6574 <|
  consChunk 288 0x80000000000004afadcb5c1c800000000002bb1ccedb30f880000000000049c36cc7578c <|
  0x8000000000005a2b5134df37800000000000fc4da1ef735780000000000000018ea81261

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1039` pass. -/
theorem node1039_first : firstCheck 1039 node1039 = true := by
  cega

/-- The fields `13` to `24` of the node `1039` pass. -/
theorem node1039_second : fieldsCheck 13 12 1039 node1039 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
