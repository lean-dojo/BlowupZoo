/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0986
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7984` to `7991` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7984` to `7991`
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

* `node7984` to `node7991`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7984_first`, `_second` to `node7991_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7984`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7984 : ℕ :=
  consChunk 288 0x7ffffffffffffffcce1e0b6b7ffffffffffffffcfa8a2f1b8000000000000003125ff5fd <|
  consChunk 288 0x7ffffffffffffffdda5be76380000000000000026fe302ba8000000000000002b90ad566 <|
  consChunk 288 0x80000000000000013179c2a17fffffffffffffff5499f91e800000000000000195b61e6b <|
  consChunk 288 0x800000000000000077e84a5380000000000000005982b01f7fffffffffffffff5e80c5ce <|
  consChunk 288 0x7ffffffffffffffff57a9950800000000000000489aed5967ffffffffffffffff170b7b3 <|
  consChunk 288 0x7ffffffffffffffdeae3c5977ffffffffffffffe46a941877ffffffffffffffdc4eb9486 <|
  consChunk 288 0x8000000000000002c755124680000000000000009d18495a800000000000000214d74156 <|
  consChunk 288 0x7fffffffffffffffddebfd2080000000000000024596fa2a80000000000000004e8b2024 <|
  consChunk 288 0x800000000174a4c3e753d5608000000001582d87ee5eca377ffffffffffffffdfd1b6225 <|
  consChunk 288 0x8000000000c998821355e60e8000000000fdc2a92b0b424780000000015589b33f226f28 <|
  consChunk 288 0x80000000000ec7fe58f965cf800000000077018d20e37fb88000000000a5e5ddbd09495e <|
  consChunk 288 0x80000000002b9fd2616c6cc4800000000045d78deaaf71678000000000605157a30dfc03 <|
  consChunk 288 0x80000000001d18a1371e993380000000001fea73492e5253800000000010f0360a4c7c46 <|
  consChunk 288 0x80000000000fbb287df00b4e800000000009e8c95ee1972b8000000000190bba898b3553 <|
  consChunk 288 0x80000000000fbdd97f0230108000000000072a2f7cd41d2480000000001271a88b9782af <|
  consChunk 288 0x80000000000bb5518d1bb7718000000000090c498df4683080000000000db46a2edca45d <|
  consChunk 288 0x800000000000000002fc561080000000000970f57ea7c0ea80000000000566bc5e9a4efd <|
  0x80000000000097b00dd5ab698000000000002cae064bc85d800000000000000002a602bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7984` pass. -/
theorem node7984_first : firstCheck 7984 node7984 = true := by
  cega

/-- The fields `13` to `24` of the node `7984` pass. -/
theorem node7984_second : fieldsCheck 13 12 7984 node7984 = true := by
  cega

/-- The stored value of the node `7985`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7985 : ℕ :=
  consChunk 288 0x7ffffffffffffffd446771a57ffffffffffffffd6ed6d5b18000000000000002a329c9bc <|
  consChunk 288 0x7ffffffffffffffe36bb388480000000000000020d53c74180000000000000024efc9e12 <|
  consChunk 288 0x8000000000000000e936742a7fffffffffffffff71d2fd8c8000000000000001465568f5 <|
  consChunk 288 0x8000000000000000908834618000000000000000296928d97fffffffffffffff9b2d85e3 <|
  consChunk 288 0x7fffffffffffffffd2da0947800000000000000464fe14ab80000000000000001a2608da <|
  consChunk 288 0x7ffffffffffffffdde4b90217ffffffffffffffe686f6d1e7ffffffffffffffdc55a1128 <|
  consChunk 288 0x8000000000000002c4e3bd3b8000000000000000b54a9bf6800000000000000207dbc7e3 <|
  consChunk 288 0x7fffffffffffffffd212245280000000000000024ae873a480000000000000003a6509de <|
  consChunk 288 0x80000000014c169109c2dc35800000000132beebae23698f7ffffffffffffffdf680f288 <|
  consChunk 288 0x8000000000b35aa1bfad68198000000000e1defd820068078000000001302840c68203ee <|
  consChunk 288 0x80000000000d23927af14eb3800000000069e6330c164f078000000000938f9d8b4a9e0b <|
  consChunk 288 0x80000000002706eaa0c3611e80000000003e5dee822ccd66800000000055c9bedf370da5 <|
  consChunk 288 0x80000000001c466ffb0f66ee80000000001caaf1f32b240580000000000f615270bdda66 <|
  consChunk 288 0x80000000000e1d3b04a96c61800000000009d635b3b4df478000000000168dc74e69d818 <|
  consChunk 288 0x80000000000e734155769a85800000000006f9a3edff0958800000000011b4bef03ac05d <|
  consChunk 288 0x80000000000bab9ee57faf00800000000008269c8dcd208780000000000db90486dc9eb4 <|
  consChunk 288 0x800000000000000002decd0280000000000970ecd8ab34d6800000000004eedfcdc52558 <|
  0x800000000000924eda10a2b7800000000000298dbd4eb919800000000000000002c926a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7985` pass. -/
theorem node7985_first : firstCheck 7985 node7985 = true := by
  cega

/-- The fields `13` to `24` of the node `7985` pass. -/
theorem node7985_second : fieldsCheck 13 12 7985 node7985 = true := by
  cega

/-- The stored value of the node `7986`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7986 : ℕ :=
  consChunk 288 0x7ffffffffffffffdb390ba987ffffffffffffffddc13b09280000000000000023a96d185 <|
  consChunk 288 0x7ffffffffffffffe8d6b8d2b8000000000000001b0cd575e8000000000000001eb65b805 <|
  consChunk 288 0x8000000000000000a58895a67fffffffffffffff8d47584b8000000000000000fbed1828 <|
  consChunk 288 0x8000000000000000a73494bc7ffffffffffffffffc7aa63d7fffffffffffffffd3e06a3a <|
  consChunk 288 0x7fffffffffffffffb28b2b8380000000000000044057f7328000000000000000401f7871 <|
  consChunk 288 0x7ffffffffffffffdd398156e7ffffffffffffffe88e9e2537ffffffffffffffdc6ef4575 <|
  consChunk 288 0x8000000000000002c12eef968000000000000000cba281c38000000000000001fa9fbb2e <|
  consChunk 288 0x7fffffffffffffffc70976e080000000000000024ebc58e98000000000000000275a47c3 <|
  consChunk 288 0x8000000001273e083f7a4fad800000000110b84ece4b41117ffffffffffffffdf156fb61 <|
  consChunk 288 0x80000000009f30c7f056d73d8000000000c89108d307e4c080000000010e3627ff6fb824 <|
  consChunk 288 0x80000000000ba725577c026180000000005e0bd3a2e214ff800000000082f41062044c7b <|
  consChunk 288 0x800000000022e4bba81fbcbf800000000037a29936e9fbc580000000004c4814d60874b7 <|
  consChunk 288 0x80000000001b73f2503e044d800000000019c14a4d582b2b80000000000dfcfd665e332c <|
  consChunk 288 0x80000000000c9f78a8c9a7de800000000009c74fd33f44f78000000000145118a10edffe <|
  consChunk 288 0x80000000000d4c0980d007b0800000000006ca129658db87800000000011112cb24c9136 <|
  consChunk 288 0x80000000000ba789e3511237800000000007548b56c2a30d80000000000dbf10301163ce <|
  consChunk 288 0x800000000000000002c1be7d800000000009755bc33d731380000000000480d9b9a9e5d6 <|
  0x8000000000008ceab05dc81f8000000000002688c5ae3463800000000000000002eff413

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7986` pass. -/
theorem node7986_first : firstCheck 7986 node7986 = true := by
  cega

/-- The fields `13` to `24` of the node `7986` pass. -/
theorem node7986_second : fieldsCheck 13 12 7986 node7986 = true := by
  cega

/-- The stored value of the node `7987`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7987 : ℕ :=
  consChunk 288 0x7ffffffffffffffe1b9662e17ffffffffffffffe423bd9658000000000000001d8acaabc <|
  consChunk 288 0x7ffffffffffffffede6932ad80000000000000015a52448e80000000000000018e4887d0 <|
  consChunk 288 0x800000000000000066775e227fffffffffffffffa6f4c5c88000000000000000b682318e <|
  consChunk 288 0x8000000000000000bbe7ade27fffffffffffffffd2c04a1b80000000000000000890bc4f <|
  consChunk 288 0x7fffffffffffffff9498bbd980000000000000041bc41ba180000000000000006352c1a0 <|
  consChunk 288 0x7ffffffffffffffdcacfa42f7ffffffffffffffea80e20fa7ffffffffffffffdc9ac0ab7 <|
  consChunk 288 0x8000000000000002bc3523e48000000000000000e0161e8b8000000000000001ed2717bc <|
  consChunk 288 0x7fffffffffffffffbcd6b4a78000000000000002510ef88180000000000000001572f5a7 <|
  consChunk 288 0x800000000105bc4317ce84608000000000f1c23d40d803907ffffffffffffffdeda12c05 <|
  consChunk 288 0x80000000008ce87e4f21c7378000000000b1990a3aa843298000000000ef5d3e8708c885 <|
  consChunk 288 0x80000000000a4effcb2799cc800000000053543104d7d1bb800000000073e99c167692fd <|
  consChunk 288 0x80000000001f2d5f1b20959180000000003192e85704644b800000000043b3646fc4808d <|
  consChunk 288 0x80000000001aa105a659abf5800000000017248ec7f748be80000000000cbe8e00dcdec2 <|
  consChunk 288 0x80000000000b3f0d8884a819800000000009bae9a88952a18000000000124ebaaf80612b <|
  consChunk 288 0x80000000000c442a69c315e68000000000069b1d28b7eb1c800000000010830caf6dea4f <|
  consChunk 288 0x80000000000ba78e76b34ff080000000000694243608dd5380000000000dc54c6279b0b3 <|
  consChunk 288 0x800000000000000002a52c4a8000000000097d10186247298000000000041bae34b036cb <|
  0x8000000000008816eaf26873800000000000243167a977d78000000000000000030e7309

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7987` pass. -/
theorem node7987_first : firstCheck 7987 node7987 = true := by
  cega

/-- The fields `13` to `24` of the node `7987` pass. -/
theorem node7987_second : fieldsCheck 13 12 7987 node7987 = true := by
  cega

/-- The stored value of the node `7988`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7988 : ℕ :=
  consChunk 288 0x7ffffffffffffffe7c81371c7ffffffffffffffea15708f480000000000000017d64f1cf <|
  consChunk 288 0x7fffffffffffffff29b9fbb1800000000000000109db09598000000000000001379c8303 <|
  consChunk 288 0x80000000000000002c0207237fffffffffffffffbedc03dd800000000000000076114654 <|
  consChunk 288 0x8000000000000000ce9f79b17fffffffffffffffac3d624c8000000000000000393cea27 <|
  consChunk 288 0x7fffffffffffffff7908f24f8000000000000003f74a290e800000000000000083bac4d4 <|
  consChunk 288 0x7ffffffffffffffdc3f4feae7ffffffffffffffec5d44e187ffffffffffffffdcd8f36cf <|
  consChunk 288 0x8000000000000002b5f6e0978000000000000000f29f0dbe8000000000000001df75ed86 <|
  consChunk 288 0x7fffffffffffffffb37d3526800000000000000251dee938800000000000000004b50a64 <|
  consChunk 288 0x8000000000e73ca93b8bd1db8000000000d58edac7d8ac607ffffffffffffffdeb6120ae <|
  consChunk 288 0x80000000007c544e124fecd180000000009cbdc37010d1ac8000000000d3506f5cf76a77 <|
  consChunk 288 0x80000000000917c473d23158800000000049a3efd3a183cd8000000000664aacedc0bc22 <|
  consChunk 288 0x80000000001bd613ce8b81f080000000002c1dfe1aaeeea380000000003bf51769a1737f <|
  consChunk 288 0x800000000019cd957020e775800000000014ccaef19139d980000000000ba1d03423a876 <|
  consChunk 288 0x800000000009f975c703c31b800000000009aff0c6b50071800000000010806a77914309 <|
  consChunk 288 0x80000000000b57fc4cf96dae8000000000066c74f949de0180000000001006d5b7c4ef8a <|
  consChunk 288 0x80000000000baa3f3dcb2fdb800000000005e3ab25ee2c7380000000000dca90eac2fd38 <|
  consChunk 288 0x80000000000000000289183280000000000986e5059cbbd8800000000003be7c71fdaaac <|
  0x8000000000008421185869e7800000000000221dfb4d88a98000000000000000032ad839

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7988` pass. -/
theorem node7988_first : firstCheck 7988 node7988 = true := by
  cega

/-- The fields `13` to `24` of the node `7988` pass. -/
theorem node7988_second : fieldsCheck 13 12 7988 node7988 = true := by
  cega

/-- The stored value of the node `7989`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7989 : ℕ :=
  consChunk 288 0x7ffffffffffffffed668c8337ffffffffffffffef97c35f3800000000000000128aab083 <|
  consChunk 288 0x7fffffffffffffff6f6ecd228000000000000000bf54445b8000000000000000e74c23c1 <|
  consChunk 288 0x7ffffffffffffffff61eb0d97fffffffffffffffd501426c80000000000000003a8d2d52 <|
  consChunk 288 0x8000000000000000df5e16d47fffffffffffffff88eeb3e7800000000000000065eb7127 <|
  consChunk 288 0x7fffffffffffffff5fdcfafb8000000000000003d2f1a0128000000000000000a1581d8e <|
  consChunk 288 0x7ffffffffffffffdbf070e647ffffffffffffffee237a1637ffffffffffffffdd2958a5d <|
  consChunk 288 0x8000000000000002ae76c1b88000000000000001033ac76b8000000000000001d19029a7 <|
  consChunk 288 0x7fffffffffffffffaafe9a2b8000000000000002512d1d067ffffffffffffffff523f81b <|
  consChunk 288 0x8000000000cb7b0ba55b43cd8000000000bbdf96248ac3ff7ffffffffffffffdea965154 <|
  consChunk 288 0x80000000006d4eb8a531abad800000000089d0530753b1488000000000b9d11bdd11ebc6 <|
  consChunk 288 0x800000000007fea7876b36ac800000000040e459c2de0b15800000000059f8209fae13e3 <|
  consChunk 288 0x800000000018d60552f39e2880000000002735ec96f7c448800000000034fa73361d19f5 <|
  consChunk 288 0x800000000018f9a05b6c89e4800000000012b319a39fe93680000000000aa353b858edee <|
  consChunk 288 0x800000000008ccc2af6a4f21800000000009a57e6b94a26080000000000ee11f4164388f <|
  consChunk 288 0x80000000000a849314ef8d9f8000000000063de31ac27e0180000000000f99a37ed403ad <|
  consChunk 288 0x80000000000bae60544e7b3180000000000541cf46c3ad1180000000000dcde15db71953 <|
  consChunk 288 0x8000000000000000026d83ff80000000000991d87f50a0e0800000000003689ba356d149 <|
  0x800000000000801fcc3076dc8000000000002014827c8d9f80000000000000000349f039

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7989` pass. -/
theorem node7989_first : firstCheck 7989 node7989 = true := by
  cega

/-- The fields `13` to `24` of the node `7989` pass. -/
theorem node7989_second : fieldsCheck 13 12 7989 node7989 = true := by
  cega

/-- The stored value of the node `7990`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7990 : ℕ :=
  consChunk 288 0x7fffffffffffffff297307207fffffffffffffff4ad13ae38000000000000000da5aa8ba <|
  consChunk 288 0x7fffffffffffffffafa32c4080000000000000007a9f252980000000000000009d355139 <|
  consChunk 288 0x7fffffffffffffffc4bacfa67fffffffffffffffe96bfb9b800000000000000003df7089 <|
  consChunk 288 0x8000000000000000ee2993247fffffffffffffff68cace3f80000000000000008eaa78d4 <|
  consChunk 288 0x7fffffffffffffff49112e8e8000000000000003aec1c5268000000000000000bc30daea <|
  consChunk 288 0x7ffffffffffffffdbc0116cf7ffffffffffffffefd3653797ffffffffffffffdd8b9da63 <|
  consChunk 288 0x8000000000000002a5b953e6800000000000000111ea7f208000000000000001c3797f6b <|
  consChunk 288 0x7fffffffffffffffa35ac4a580000000000000024efcc0267fffffffffffffffe6c0ae20 <|
  consChunk 288 0x8000000000b2464014bf683d8000000000a487970408fd077ffffffffffffffdeb3e2b01 <|
  consChunk 288 0x80000000005fbb83a0d122b0800000000078addfcb66c35c8000000000a2b16c119cf51b <|
  consChunk 288 0x8000000000070187873c2ede8000000000390423db844bb080000000004eda55ef3d9136 <|
  consChunk 288 0x80000000001626a479be5f00800000000022d03869666ec380000000002eb540f447ac94 <|
  consChunk 288 0x800000000018253a02acca22800000000010d305b89f1988800000000009c08ec8cd817e <|
  consChunk 288 0x800000000007b7ba52fd5d2c8000000000099ade427b4a4580000000000d6d48ba29eb7d <|
  consChunk 288 0x800000000009c7e98c0b8b998000000000060f4b6d5f0f9f80000000000f3957e55c4bad <|
  consChunk 288 0x80000000000bb2f4ca4ceb2a800000000004adc3d5606fa780000000000dce76191c77de <|
  consChunk 288 0x80000000000000000252717b8000000000099d1683178e2480000000000319a879ca6ccd <|
  0x8000000000007c0efe5a2bbf8000000000001e1392da12e98000000000000000036c51e0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7990` pass. -/
theorem node7990_first : firstCheck 7990 node7990 = true := by
  cega

/-- The fields `13` to `24` of the node `7990` pass. -/
theorem node7990_second : fieldsCheck 13 12 7990 node7990 = true := by
  cega

/-- The stored value of the node `7991`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7991 : ℕ :=
  consChunk 288 0x7fffffffffffffff75d14d817fffffffffffffff9587c893800000000000000092463b62 <|
  consChunk 288 0x7fffffffffffffffea7b07c980000000000000003b93cee88000000000000000592bfd48 <|
  consChunk 288 0x7fffffffffffffff97bcf15e7ffffffffffffffffc2646557fffffffffffffffd1ea39ed <|
  consChunk 288 0x8000000000000000fb0b29d87fffffffffffffff4bc341ab8000000000000000b38e4a01 <|
  consChunk 288 0x7fffffffffffffff349df13980000000000000038ac1a73f8000000000000000d44f79ec <|
  consChunk 288 0x7ffffffffffffffdbadb529e7fffffffffffffff16d11a307ffffffffffffffddff567ec <|
  consChunk 288 0x80000000000000029bc4ccad80000000000000011eb28e978000000000000001b535738d <|
  consChunk 288 0x7fffffffffffffff9c90087180000000000000024b52f0597fffffffffffffffd989f431 <|
  consChunk 288 0x80000000009b7e8f38d1abe880000000008f6a4687cc15f57ffffffffffffffded544a10 <|
  consChunk 288 0x80000000005386fc686b782d8000000000693ea156d2dad580000000008dd2f15e69b180 <|
  consChunk 288 0x8000000000061edff07949b4800000000031f700fdaede98800000000044e09508546ad2 <|
  consChunk 288 0x800000000013c379e5bbaca380000000001ee592f833675c8000000000291b7224cb1b90 <|
  consChunk 288 0x8000000000175088cae8652d80000000000f294f7d14f3a1800000000008f7cbd9b5e679 <|
  consChunk 288 0x800000000006b9caa3fae8e48000000000098f8a54bfebaa80000000000c22b3242efb2c <|
  consChunk 288 0x80000000000920d2b66a869f800000000005e0aa11bfdf7180000000000ee48d358fba41 <|
  consChunk 288 0x80000000000bb73c382a1d4580000000000427377749d54880000000000dcbb95476de2d <|
  consChunk 288 0x80000000000000000237e271800000000009a7f818750cef800000000002d18097366af4 <|
  0x80000000000077eeaf6677938000000000001c1be9c4db3a8000000000000000039279d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7991` pass. -/
theorem node7991_first : firstCheck 7991 node7991 = true := by
  cega

/-- The fields `13` to `24` of the node `7991` pass. -/
theorem node7991_second : fieldsCheck 13 12 7991 node7991 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
