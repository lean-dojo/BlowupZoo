/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0051
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `504` to `511` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `504` to `511`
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

* `node0504` to `node0511`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0504_first`, `_second` to `node0511_first`, `_second`: the two tests of a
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

/-- The stored value of the node `504`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0504 : ℕ :=
  consChunk 288 0x80000000000000842368e1e17fffffffffffffeb4d5cadc880000000000000dcb502b9d9 <|
  consChunk 288 0x7fffffffffffffcc3e8fd1e580000000000000418db3dac27fffffffffffffd77398e5ad <|
  consChunk 288 0x7fffffffffffffcba68f23d58000000000000014dc41d67e7fffffffffffffdbe4254689 <|
  consChunk 288 0x7ffffffffffffff00952a2bf800000000000002c434e05097ffffffffffffff502d391cb <|
  consChunk 288 0x7fffffffffffffdc7da0ab178000000000000007e1809e667ffffffffffffffad9cbe2af <|
  consChunk 288 0x7ffffffffffffff1a680415380000000000000180c4bd8577ffffffffffffffae9d8fdcc <|
  consChunk 288 0x7ffffffffffffff4bfa068e77fffffffffffffe8ce5ed75b80000000000000085ccac083 <|
  consChunk 288 0x7fffffffffffffeea8dab2d37ffffffffffffff2efb7513580000000000000161e21214b <|
  consChunk 288 0x8000000000200157e675a446800000000456a4b114d9f6b97ffffffffffffff9f6981390 <|
  consChunk 288 0x800000000068f74ac727563180000000001f4bd295e18a1a80000000015d851924ed9af3 <|
  consChunk 288 0x8000000000098f22e7ebef2d80000000001da55463d5445f800000000040543ff92d0b98 <|
  consChunk 288 0x80000000002d0ca7576b0b8480000000000767f6095c80ce8000000000394b35fb248d04 <|
  consChunk 288 0x800000000008b672b4c7bdbf8000000000019a9c1b4416b980000000000872157000c55b <|
  consChunk 288 0x800000000014cecbb947e51280000000000784d88d7d43f480000000001d2c069e5cc75a <|
  consChunk 288 0x800000000010e6b1b069a520800000000002cf031dc2ada280000000000466e2a6932329 <|
  consChunk 288 0x800000000004e463f32ef7e48000000000120d38975d4969800000000008f6697d47273f <|
  consChunk 288 0x8000000000000001ae2f9c3480000000000261fe9383794b80000000000d47069bbc1581 <|
  0x80000000000090343b2e66d48000000000008bf23e326483800000000000000008be0adc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `504` pass. -/
theorem node0504_first : firstCheck 504 node0504 = true := by
  cega

/-- The fields `13` to `24` of the node `504` pass. -/
theorem node0504_second : fieldsCheck 13 12 504 node0504 = true := by
  cega

/-- The stored value of the node `505`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0505 : ℕ :=
  consChunk 288 0x8000000000000085f56603d87fffffffffffffebe929ff3880000000000000df1d928e6b <|
  consChunk 288 0x7fffffffffffffcc7df29ce08000000000000042ea563a7a7fffffffffffffd7edb91a3e <|
  consChunk 288 0x7fffffffffffffcb9bdbb93c8000000000000015514144fa7fffffffffffffda713f2379 <|
  consChunk 288 0x7ffffffffffffff06545d1a9800000000000002cd38c983f7ffffffffffffff3a913769a <|
  consChunk 288 0x7fffffffffffffdb8078736d800000000000000801170f137ffffffffffffffbfb2702e1 <|
  consChunk 288 0x7ffffffffffffff26c6400158000000000000017c53409697ffffffffffffffae70c52fe <|
  consChunk 288 0x7ffffffffffffff47e3b0c7e7fffffffffffffe7947ba5b8800000000000000884163081 <|
  consChunk 288 0x7fffffffffffffed986d12e67ffffffffffffff379aea0c48000000000000015ab0e6fe3 <|
  consChunk 288 0x80000000001eee919e8307f3800000000455cb42f4d8f8027ffffffffffffff92fadaff5 <|
  consChunk 288 0x80000000006ab9e0f68654a580000000001dddd0c99577c080000000015eb13e7aac19a7 <|
  consChunk 288 0x800000000009b91e100250e580000000001f1bc8e684bbd180000000003e7bf48667b816 <|
  consChunk 288 0x80000000002d19c39e3b7a2280000000000820ffd70b38a98000000000380619e2313ef2 <|
  consChunk 288 0x800000000008af3c11f0273b8000000000016aec0405c5838000000000081757280ffe3c <|
  consChunk 288 0x8000000000142387b9b21d9f800000000007a1b33196a50880000000001deef0a51d3eb1 <|
  consChunk 288 0x800000000011d8a55458ad90800000000002c82b4a3613fe800000000003fce56fe667a9 <|
  consChunk 288 0x80000000000498ddc156d54e8000000000112af052626e8d8000000000091f250886527c <|
  consChunk 288 0x8000000000000001b62aca60800000000002a0851e5fad0680000000000e00013fb24a77 <|
  0x8000000000009057f2eaabda8000000000008c0ad615e38f800000000000000008d5a3ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `505` pass. -/
theorem node0505_first : firstCheck 505 node0505 = true := by
  cega

/-- The fields `13` to `24` of the node `505` pass. -/
theorem node0505_second : fieldsCheck 13 12 505 node0505 = true := by
  cega

/-- The stored value of the node `506`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0506 : ℕ :=
  consChunk 288 0x8000000000000087cb8f67ab7fffffffffffffec8b6bd80a80000000000000e188041547 <|
  consChunk 288 0x7fffffffffffffccc5c891d4800000000000004447bfd9857fffffffffffffd86c6c780d <|
  consChunk 288 0x7fffffffffffffcb98f3b5348000000000000015c658bf6c7fffffffffffffd8f9a5bbf1 <|
  consChunk 288 0x7ffffffffffffff0c92c9a7f800000000000002d5c4251e87ffffffffffffff24abfcd63 <|
  consChunk 288 0x7fffffffffffffda87a691e980000000000000082098958d7ffffffffffffffd243b1568 <|
  consChunk 288 0x7ffffffffffffff33bbf49e780000000000000177631049d7ffffffffffffffae9a52767 <|
  consChunk 288 0x7ffffffffffffff4435a4dfd7fffffffffffffe65d4c4c348000000000000008ab2dce6c <|
  consChunk 288 0x7fffffffffffffec88f4c5247ffffffffffffff40c5515d080000000000000152ad65e4f <|
  consChunk 288 0x80000000001de0ab9e58b9d5800000000454eab5fac7286c7ffffffffffffff86a5c41b7 <|
  consChunk 288 0x80000000006c75a60c611b9f80000000001c79b54e32e14580000000015fd74b34d2eaa8 <|
  consChunk 288 0x800000000009e1e0586b3d628000000000209861488c07f080000000003ca2e6788ad441 <|
  consChunk 288 0x80000000002d16b6459aa673800000000008e83a513bfd99800000000036b8c80a2316cc <|
  consChunk 288 0x800000000008a7af7c5f4e028000000000014a1cdbd9eadf800000000007bd156d5ce634 <|
  consChunk 288 0x80000000001375ef59c620da800000000007be0b8b118f6880000000001ea770a9c17b2a <|
  consChunk 288 0x800000000012c980636e008c800000000002c1eecd69905c8000000000039b57461b0d9f <|
  consChunk 288 0x80000000000450a3f86b574a80000000001045ca2e31baf980000000000944a6dcedea45 <|
  consChunk 288 0x8000000000000001be4c2a13800000000002e256b776f14380000000000ebae29b2dabae <|
  0x800000000000907b0aadcab48000000000008c22bb986b2e800000000000000008eecbd4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `506` pass. -/
theorem node0506_first : firstCheck 506 node0506 = true := by
  cega

/-- The fields `13` to `24` of the node `506` pass. -/
theorem node0506_second : fieldsCheck 13 12 506 node0506 = true := by
  cega

/-- The stored value of the node `507`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0507 : ℕ :=
  consChunk 288 0x8000000000000089a551d90d7fffffffffffffed339bbe8580000000000000e3f4e6b3d7 <|
  consChunk 288 0x7fffffffffffffcd15cc1a4e8000000000000045a64744757fffffffffffffd8f03e344b <|
  consChunk 288 0x7fffffffffffffcb9e512f3180000000000000163b5868c97fffffffffffffd77dcda25e <|
  consChunk 288 0x7ffffffffffffff134fee086800000000000002ddd58fc437ffffffffffffff0e7c8bbe9 <|
  consChunk 288 0x7fffffffffffffd993b8ec4480000000000000083fff9b227ffffffffffffffe54a908a9 <|
  consChunk 288 0x7ffffffffffffff41487b96480000000000000171f1835867ffffffffffffffaf1d98b09 <|
  consChunk 288 0x7ffffffffffffff40f380e1e7fffffffffffffe5294e1e698000000000000008d217c768 <|
  consChunk 288 0x7fffffffffffffeb7b18f5ff7ffffffffffffff4a771ae1b80000000000000149d72c4d3 <|
  consChunk 288 0x80000000001cd7656cde974e8000000004540097840f88ef7ffffffffffffff7a730b5f2 <|
  consChunk 288 0x80000000006e2988d7f11e1180000000001b1feda022d06a800000000160f8c8da84da18 <|
  consChunk 288 0x80000000000a096be9609a278000000000221ae6be8e744680000000003ac91d738ae06a <|
  consChunk 288 0x80000000002d0345246dd380800000000009bcfd285ee2598000000000356445ee019ea6 <|
  consChunk 288 0x8000000000089fc9d38253f5800000000001383881b834e780000000000763a959a90f19 <|
  consChunk 288 0x800000000012c6a574636b24800000000007d9faaf518cd180000000001f54da7d0f91de <|
  consChunk 288 0x800000000013b7c53ece6475800000000002bc4d4317ad1080000000000342d94ab286e3 <|
  consChunk 288 0x8000000000040c3d98afba4480000000000f5eff474f9f6f80000000000966d15ed14abb <|
  consChunk 288 0x8000000000000001c6946eeb80000000000326d93e8d2fa080000000000f76743e861a96 <|
  0x800000000000909d437f90038000000000008c39afb0ce29800000000000000009082ae3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `507` pass. -/
theorem node0507_first : firstCheck 507 node0507 = true := by
  cega

/-- The fields `13` to `24` of the node `507` pass. -/
theorem node0507_second : fieldsCheck 13 12 507 node0507 = true := by
  cega

/-- The stored value of the node `508`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0508 : ℕ :=
  consChunk 288 0x800000000000008b81ee2adf7fffffffffffffede106900e80000000000000e664f50386 <|
  consChunk 288 0x7fffffffffffffcd6d9633c4800000000000004706660e2f7fffffffffffffd979e03974 <|
  consChunk 288 0x7fffffffffffffcbac884c988000000000000016b005e1157fffffffffffffd5fe495c57 <|
  consChunk 288 0x7ffffffffffffff1a8a72526800000000000002e56cd631d7fffffffffffffef80090bfb <|
  consChunk 288 0x7fffffffffffffd8a54b3ccc80000000000000085f4695197fffffffffffffff8bfe9777 <|
  consChunk 288 0x7ffffffffffffff4f6b7e4f28000000000000016bfb9b7da7ffffffffffffffaffe3f51e <|
  consChunk 288 0x7ffffffffffffff3e2072af57fffffffffffffe3f8f705e38000000000000008f8dae4b0 <|
  consChunk 288 0x7fffffffffffffea6f86c44a7ffffffffffffff54ac09d06800000000000001402e91144 <|
  consChunk 288 0x80000000001bd2bf75e947f68000000004530c2377faac6e7ffffffffffffff6e6bd12da <|
  consChunk 288 0x80000000006fd4ec8fb111c5800000000019d0a5693e9d1e800000000162163fb15d28e5 <|
  consChunk 288 0x80000000000a2fb90b9d6045800000000023a2f2cc0006ec800000000038eef919ddb8a4 <|
  consChunk 288 0x80000000002cdf6b81880a4280000000000a9ea2bef6ebef80000000003409571236a708 <|
  consChunk 288 0x8000000000089787b498dddd800000000001353f84c38a3a8000000000070b7814cfecfa <|
  consChunk 288 0x8000000000121643dc1f3591800000000007f599a738425c80000000001ff6789ce2ef1a <|
  consChunk 288 0x800000000014a201fa9e0e74800000000002b74615410981800000000002f3f8ad4ffe98 <|
  consChunk 288 0x800000000003cc2be473c77b80000000000e77d219c406e08000000000098592e2367481 <|
  consChunk 288 0x8000000000000001cf04500e8000000000036d6e87199ac08000000000103179511daf7b <|
  0x80000000000090be98829f238000000000008c4fad70fb2880000000000000000921c168

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `508` pass. -/
theorem node0508_first : firstCheck 508 node0508 = true := by
  cega

/-- The fields `13` to `24` of the node `508` pass. -/
theorem node0508_second : fieldsCheck 13 12 508 node0508 = true := by
  cega

/-- The stored value of the node `509`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0509 : ℕ :=
  consChunk 288 0x800000000000008d60a162c67fffffffffffffee92f6be7a80000000000000e8d8ed1c5e <|
  consChunk 288 0x7fffffffffffffcdccbb08f680000000000000486899906c7fffffffffffffda0a081d43 <|
  consChunk 288 0x7fffffffffffffcbc43113ff80000000000000172424cfec7fffffffffffffd47bb0e9e5 <|
  consChunk 288 0x7ffffffffffffff2240bae20800000000000002ec8a083c17fffffffffffffee1359327f <|
  consChunk 288 0x7fffffffffffffd7bcfc107180000000000000087e66c8a98000000000000000c9c2e0c6 <|
  consChunk 288 0x7ffffffffffffff5e24812af800000000000001657e76f277ffffffffffffffb13ffb2f2 <|
  consChunk 288 0x7ffffffffffffff3bbf613967fffffffffffffe2ccbcd20a80000000000000091f7cfc22 <|
  consChunk 288 0x7fffffffffffffe966ed6b787ffffffffffffff5f5f651c980000000000000135b452d29 <|
  consChunk 288 0x80000000001ad2f80c0c7a198000000004520e6ef6dc470a7ffffffffffffff62995ad0e <|
  consChunk 288 0x80000000007177bb8825c3af8000000000188bc94d1491ba8000000001632f171eae69aa <|
  consChunk 288 0x80000000000a54b45d7d33448000000000252fe43bf09c52800000000037153402e5f4c4 <|
  consChunk 288 0x80000000002cab5e0c31f10780000000000b8c90be82af92800000000032a879797f934c <|
  consChunk 288 0x8000000000088ee5978215ff8000000000014124a0b11a31800000000006b4f282e2bbda <|
  consChunk 288 0x800000000011655ad84f94b080000000000811008040db118000000000208b8a1cd238c9 <|
  consChunk 288 0x80000000001586d5027bdd60800000000002b2d86b478059800000000002af300a0852dd <|
  consChunk 288 0x80000000000390e8c63af83c80000000000d918beced2557800000000009a0e69a3d47b3 <|
  consChunk 288 0x8000000000000001d79c884a800000000003b574c1394688800000000010eab06603c042 <|
  0x80000000000090df2e82307c8000000000008c64d993bf7a8000000000000000093b8fe7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `509` pass. -/
theorem node0509_first : firstCheck 509 node0509 = true := by
  cega

/-- The fields `13` to `24` of the node `509` pass. -/
theorem node0509_second : fieldsCheck 13 12 509 node0509 = true := by
  cega

/-- The stored value of the node `510`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0510 : ℕ :=
  consChunk 288 0x800000000000008f40cdd8307fffffffffffffef48df443680000000000000eb5167febb <|
  consChunk 288 0x7fffffffffffffce32e7a7b28000000000000049cd429f017fffffffffffffdaa14b233e <|
  consChunk 288 0x7fffffffffffffcbe5d021d78000000000000017977fd82e7fffffffffffffd2f68835b4 <|
  consChunk 288 0x7ffffffffffffff2a7184886800000000000002f32c7dcea7fffffffffffffeca1a3669c <|
  consChunk 288 0x7fffffffffffffd6db611f8580000000000000089d57478380000000000000020d83cc47 <|
  consChunk 288 0x7ffffffffffffff6d72651798000000000000015e77c5a407ffffffffffffffb2e64d8ad <|
  consChunk 288 0x7ffffffffffffff39d31d3697fffffffffffffe1a51cf4d3800000000000000946019dad <|
  consChunk 288 0x7fffffffffffffe861fa7a8e7ffffffffffffff6a8c2ef1e8000000000000012a6944cac <|
  consChunk 288 0x800000000019d87b26b329518000000004510a2affcf1e0c7ffffffffffffff5704e0230 <|
  consChunk 288 0x800000000073125c4e050752800000000017511785e4ae4280000000016441b64d150da9 <|
  consChunk 288 0x80000000000a783fc64a7c34800000000026c0e0f8d3e9128000000000353cd289b63b75 <|
  consChunk 288 0x80000000002c6784809b11be80000000000c863c2c8c34c080000000003141f28637d9bf <|
  consChunk 288 0x80000000000885dffc0189bf8000000000015bc82979219e80000000000660923c3ea705 <|
  consChunk 288 0x800000000010b472d88957e08000000000082c464de4937f800000000021134613accfd1 <|
  consChunk 288 0x80000000001664eef1993c23800000000002af03221b9fc280000000000274e9fb329997 <|
  consChunk 288 0x8000000000035ae49dd3b4e180000000000cad78ff1703a9800000000009b8d443559801 <|
  consChunk 288 0x8000000000000001e05dd628800000000003fe47850fd5bf800000000011a0d5e11b70d2 <|
  0x80000000000090ff429bf4998000000000008c797126af528000000000000000095596e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `510` pass. -/
theorem node0510_first : firstCheck 510 node0510 = true := by
  cega

/-- The fields `13` to `24` of the node `510` pass. -/
theorem node0510_second : fieldsCheck 13 12 510 node0510 = true := by
  cega

/-- The stored value of the node `511`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0511 : ℕ :=
  consChunk 288 0x8000000000000091221c61057ffffffffffffff0027e030780000000000000edceb8e34d <|
  consChunk 288 0x7fffffffffffffce9ffa6491800000000000004b348b2afd7fffffffffffffdb400115ae <|
  consChunk 288 0x7fffffffffffffcc11c3464e800000000000001809f0057d7fffffffffffffd16f29f5d9 <|
  consChunk 288 0x7ffffffffffffff331c6895f800000000000002f952047dd7fffffffffffffeb2af46ff4 <|
  consChunk 288 0x7fffffffffffffd600fd7eaf8000000000000008bc0c5de2800000000000000356e156f0 <|
  consChunk 288 0x7ffffffffffffff7d52fab1e80000000000000156e62909e7ffffffffffffffb4f448ffb <|
  consChunk 288 0x7ffffffffffffff385e8e33b7fffffffffffffe082a2f24980000000000000096c6946e1 <|
  consChunk 288 0x7fffffffffffffe76156d7f87ffffffffffffff762d5755c8000000000000011e4e0cebf <|
  consChunk 288 0x800000000018e3c8ae4fa7e8800000000450030cb981bfe27ffffffffffffff4bb75d50a <|
  consChunk 288 0x800000000074a58b161b669580000000001620397a4569468000000001654bdd4c47c186 <|
  consChunk 288 0x80000000000a9a35f37f975680000000002854e4c8a64e998000000000336701c9fa8675 <|
  consChunk 288 0x80000000002c146a6510dcac80000000000d8b277ca4d4fd80000000002fd5e8b8a3d0d9 <|
  consChunk 288 0x8000000000087c739d9fdb3d80000000000184f4d35dc8a28000000000060ed491befc95 <|
  consChunk 288 0x800000000010040fb9eceb7c800000000008478207a6bd7e8000000000218ce4072ac2ee <|
  consChunk 288 0x8000000000173b117fa216fa800000000002abc4cf2f6fbd8000000000024583e0431552 <|
  consChunk 288 0x8000000000032a83dd741cb880000000000bcce3f258605c800000000009cd6e9a4207d6 <|
  consChunk 288 0x8000000000000001e948fc068000000000044741a2ebadec80000000001252a6ec83b55b <|
  0x800000000000911f2ac17a398000000000008c8dca0b83098000000000000000096fd6e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `511` pass. -/
theorem node0511_first : firstCheck 511 node0511 = true := by
  cega

/-- The fields `13` to `24` of the node `511` pass. -/
theorem node0511_second : fieldsCheck 13 12 511 node0511 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
