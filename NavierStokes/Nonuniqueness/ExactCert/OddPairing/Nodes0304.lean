/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0292
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2432` to `2439` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2432` to `2439`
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

* `node2432` to `node2439`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2432_first`, `_second` to `node2439_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2432`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2432 : ℕ :=
  consChunk 288 0x7ffffffffffffffde8fee8d87ffffffffffffffc355c5ab9800000000000000121479df5 <|
  consChunk 288 0x7ffffffffffffffee2ef8d84800000000000000133ffaaa68000000000000001bb37f393 <|
  consChunk 288 0x8000000000000000ab8e86f67fffffffffffffffa3d0b7b78000000000000000b4fbbc7a <|
  consChunk 288 0x7fffffffffffffffd53fa845800000000000000067430b9b7fffffffffffffff8d311bdc <|
  consChunk 288 0x8000000000000000456227518000000000000000318598c17fffffffffffffffc04529ac <|
  consChunk 288 0x800000000000000014238fa27fffffffffffffffccc7c0ef7ffffffffffffffff75b0ac6 <|
  consChunk 288 0x800000000000000009febdd47fffffffffffffffd7891417800000000000000024749436 <|
  consChunk 288 0x80000000000000001e3076248000000000000000053e49d9800000000000000024911bde <|
  consChunk 288 0x800000000007da7e59669d338000000000339084a350874f7ffffffffffffffffefc5fdd <|
  consChunk 288 0x800000000000ad699c590cf98000000000015d87205455a2800000000001faf837515707 <|
  consChunk 288 0x800000000000148e3b5b03f48000000000003ab934a7a5f98000000000008cc5b7951edb <|
  consChunk 288 0x800000000000122565a0e2cb8000000000001822943ced9880000000000032f5512fd57a <|
  consChunk 288 0x800000000000045c441430e9800000000000075bbd3e5ae4800000000000036b9be77511 <|
  consChunk 288 0x80000000000004c4c640b6298000000000000020317b084c800000000000083abce14491 <|
  consChunk 288 0x80000000000002d50af965a08000000000000254103f874e80000000000000baa9c70198 <|
  consChunk 288 0x800000000000000de4f9e152800000000000026897efe9ea800000000000002f93aba7fe <|
  consChunk 288 0x80000000000000000a401c748000000000000000f32121d78000000000000194b7baaba1 <|
  0x8000000000006fdecf97d60a80000000000017a143fd2db68000000000000000113d6dbc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2432` pass. -/
theorem node2432_first : firstCheck 2432 node2432 = true := by
  cega

/-- The fields `13` to `24` of the node `2432` pass. -/
theorem node2432_second : fieldsCheck 13 12 2432 node2432 = true := by
  cega

/-- The stored value of the node `2433`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2433 : ℕ :=
  consChunk 288 0x7ffffffffffffffde07392c77ffffffffffffffc25bb82d78000000000000001261e2327 <|
  consChunk 288 0x7ffffffffffffffede6ac824800000000000000138df01ce8000000000000001c24aebcf <|
  consChunk 288 0x8000000000000000ae3e5e6d7fffffffffffffffa25602378000000000000000b7cdd3aa <|
  consChunk 288 0x7fffffffffffffffd498ab5e800000000000000068de42927fffffffffffffff8b6be1b1 <|
  consChunk 288 0x80000000000000004676375780000000000000003254b7e97fffffffffffffffbf4e1786 <|
  consChunk 288 0x8000000000000000146b7c357fffffffffffffffcbfa75a97ffffffffffffffff730a6e3 <|
  consChunk 288 0x80000000000000000a2edcc47fffffffffffffffd6e92f9d8000000000000000250cb7e5 <|
  consChunk 288 0x80000000000000001eac369180000000000000000559efc1800000000000000025239f39 <|
  consChunk 288 0x800000000007f7d65df8adbe800000000033e929f64e356f7ffffffffffffffffef38bbb <|
  consChunk 288 0x800000000000b0100b851d9880000000000162edfcd9497a80000000000202c30cf75e9b <|
  consChunk 288 0x80000000000014d5ded5a2fe8000000000003b9a7ebd40bb8000000000008eeda70c7afa <|
  consChunk 288 0x8000000000001269d9997fb9800000000000187cbeef799280000000000033b81b69bc6e <|
  consChunk 288 0x800000000000046e82625b548000000000000776808b392e80000000000003780461491a <|
  consChunk 288 0x80000000000004d72cbb71508000000000000020e78d92938000000000000859ac5ee960 <|
  consChunk 288 0x80000000000002df85f09978800000000000025dc4dad8e480000000000000bced57ebc6 <|
  consChunk 288 0x800000000000000e3863935f8000000000000271e9fcb098800000000000003086c95421 <|
  consChunk 288 0x80000000000000000a6bead18000000000000000fa1b9cd0800000000000019b083ff293 <|
  0x800000000000701b291aa8bb80000000000017b9fcaddf428000000000000000114fef40

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2433` pass. -/
theorem node2433_first : firstCheck 2433 node2433 = true := by
  cega

/-- The fields `13` to `24` of the node `2433` pass. -/
theorem node2433_second : fieldsCheck 13 12 2433 node2433 = true := by
  cega

/-- The stored value of the node `2434`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2434 : ℕ :=
  consChunk 288 0x7ffffffffffffffdd7acd6de7ffffffffffffffc15c42c4880000000000000012b2205c8 <|
  consChunk 288 0x7ffffffffffffffed9bf3c8a80000000000000013de787a68000000000000001c9913373 <|
  consChunk 288 0x8000000000000000b10a78077fffffffffffffffa0ced6768000000000000000babdbc74 <|
  consChunk 288 0x7fffffffffffffffd3e7161780000000000000006a8c74a87fffffffffffffff899006df <|
  consChunk 288 0x80000000000000004797cd62800000000000000033266d557fffffffffffffffbe4860e2 <|
  consChunk 288 0x800000000000000014bb95c07fffffffffffffffcb25006e7ffffffffffffffff709fe68 <|
  consChunk 288 0x80000000000000000a5bde6a7fffffffffffffffd6407415800000000000000025a6b557 <|
  consChunk 288 0x80000000000000001f2b7490800000000000000005721fbb800000000000000025bbbfb4 <|
  consChunk 288 0x80000000000815f40bf03d7a800000000034427dd3d312927ffffffffffffffffeedc18b <|
  consChunk 288 0x800000000000b2d86665c337800000000001688d9b66d8658000000000020adb788c4214 <|
  consChunk 288 0x8000000000001520b04339118000000000003c8ae439679c800000000000913236940551 <|
  consChunk 288 0x80000000000012b3ae9b9afd80000000000018de7e0db0278000000000003488073995bf <|
  consChunk 288 0x8000000000000480f277af2380000000000007940cc14aa08000000000000385ccea72cc <|
  consChunk 288 0x80000000000004eabec829f680000000000000218107305d800000000000087b379663ff <|
  consChunk 288 0x80000000000002eb05fb179a800000000000026792abe6ed80000000000000bfb5a0830c <|
  consChunk 288 0x800000000000000e7b0ad193800000000000027bcda3518b80000000000000315cfcae05 <|
  consChunk 288 0x80000000000000000a9864578000000000000000fe87b6c980000000000001a19b860308 <|
  0x8000000000007057d227cd3080000000000017d2e4795ea280000000000000001162681f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2434` pass. -/
theorem node2434_first : firstCheck 2434 node2434 = true := by
  cega

/-- The fields `13` to `24` of the node `2434` pass. -/
theorem node2434_second : fieldsCheck 13 12 2434 node2434 = true := by
  cega

/-- The stored value of the node `2435`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2435 : ℕ :=
  consChunk 288 0x7ffffffffffffffdcea63a5a7ffffffffffffffc057161cd800000000000000130575ee9 <|
  consChunk 288 0x7ffffffffffffffed4e9745c8000000000000001431ce3cd8000000000000001d10ed42e <|
  consChunk 288 0x8000000000000000b3f5a9457fffffffffffffff9f3a1c5b8000000000000000bdce7b4e <|
  consChunk 288 0x7fffffffffffffffd329ace680000000000000006c4fa4f97fffffffffffffff879b116d <|
  consChunk 288 0x800000000000000048c86006800000000000000033fab0877fffffffffffffffbd32523d <|
  consChunk 288 0x80000000000000001514f12b7fffffffffffffffca4692927ffffffffffffffff6e7b4d8 <|
  consChunk 288 0x80000000000000000a85321a7fffffffffffffffd58de2a6800000000000000026428437 <|
  consChunk 288 0x80000000000000001fae73dc80000000000000000586478b8000000000000000265a096b <|
  consChunk 288 0x80000000000834e6931a60168000000000349c912860aa5b7ffffffffffffffffeeb7b3c <|
  consChunk 288 0x800000000000b5c6985e61108000000000016e6bd6f9af698000000000021349a5477df5 <|
  consChunk 288 0x800000000000156f10905e2d8000000000003d8c42e1b7578000000000009396a4ae96d4 <|
  consChunk 288 0x8000000000001303922ceb838000000000001948ceef84408000000000003566aca703d9 <|
  consChunk 288 0x800000000000049392420c9480000000000007b4c1f417a8800000000000039523f8dc7b <|
  consChunk 288 0x80000000000004ffa0d4a0528000000000000021f88d70d0800000000000089fb3a7a043 <|
  consChunk 288 0x80000000000002f7ad0499818000000000000271785ec5bf80000000000000c315922807 <|
  consChunk 288 0x800000000000000ea9fedfba80000000000002865464aec4800000000000003210e4d99a <|
  consChunk 288 0x80000000000000000ac58b738000000000000000ffda87fa80000000000001a8782f5d4f <|
  0x8000000000007094c3b1903080000000000017ebf7d7dbf280000000000000001174dafb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2435` pass. -/
theorem node2435_first : firstCheck 2435 node2435 = true := by
  cega

/-- The fields `13` to `24` of the node `2435` pass. -/
theorem node2435_second : fieldsCheck 13 12 2435 node2435 = true := by
  cega

/-- The stored value of the node `2436`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2436 : ℕ :=
  consChunk 288 0x7ffffffffffffffdc562039e7ffffffffffffffbf4c51194800000000000000135bbd817 <|
  consChunk 288 0x7ffffffffffffffecfeb54de8000000000000001487d17658000000000000001d8c1bfb7 <|
  consChunk 288 0x8000000000000000b6fe50947fffffffffffffff9d98688b8000000000000000c0fe54cc <|
  consChunk 288 0x7fffffffffffffffd261323680000000000000006e26a8397fffffffffffffff858e76f7 <|
  consChunk 288 0x80000000000000004a071396800000000000000034d194987fffffffffffffffbc0cf062 <|
  consChunk 288 0x80000000000000001576e1d87fffffffffffffffc95fa2817ffffffffffffffff6c95d1a <|
  consChunk 288 0x80000000000000000aab37e97fffffffffffffffd4d2134b800000000000000026e03306 <|
  consChunk 288 0x800000000000000020350f7480000000000000000596c780800000000000000026fe2d24 <|
  consChunk 288 0x80000000000854a6667eb84f800000000034f769fd5166bf7ffffffffffffffffeec6bf2 <|
  consChunk 288 0x800000000000b8d8a9025182800000000001748591e887398000000000021c09c08b480d <|
  consChunk 288 0x80000000000015c0d68e5afb8000000000003e9d98949ccb80000000000096192ba659ae <|
  consChunk 288 0x800000000000135922837d7980000000000019bb2a5ad9cc800000000000365324a15513 <|
  consChunk 288 0x80000000000004a66425e43080000000000007d86c6f3e8d80000000000003a5eed2a746 <|
  consChunk 288 0x8000000000000515bf2d822f8000000000000022510cfc2380000000000008c6f075f482 <|
  consChunk 288 0x800000000000030567aa8122800000000000027b774e860880000000000000c702f04956 <|
  consChunk 288 0x800000000000000ec7243a46800000000000029174d1b1d08000000000000032a5916602 <|
  consChunk 288 0x80000000000000000af3629d8000000000000000fe77d4f980000000000001af9a6869b0 <|
  0x80000000000070d1ccc75c6480000000000018052128bfe58000000000000000118757b6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2436` pass. -/
theorem node2436_first : firstCheck 2436 node2436 = true := by
  cega

/-- The fields `13` to `24` of the node `2436` pass. -/
theorem node2436_second : fieldsCheck 13 12 2436 node2436 = true := by
  cega

/-- The stored value of the node `2437`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2437 : ℕ :=
  consChunk 288 0x7ffffffffffffffdbbe8bdf57ffffffffffffffbe3c790a680000000000000013b4723a1 <|
  consChunk 288 0x7ffffffffffffffecacbbd6680000000000000014e00e3d08000000000000001e0a23e8b <|
  consChunk 288 0x8000000000000000ba1ea6637fffffffffffffff9bebde318000000000000000c447236e <|
  consChunk 288 0x7fffffffffffffffd19041eb8000000000000000700d5e037fffffffffffffff836f55b5 <|
  consChunk 288 0x80000000000000004b50e40a800000000000000035ab46b87fffffffffffffffbadbc79e <|
  consChunk 288 0x800000000000000015df191b7fffffffffffffffc871d4aa7ffffffffffffffff6ad8c9e <|
  consChunk 288 0x80000000000000000acf2fea7fffffffffffffffd40f18198000000000000000277fe5ea <|
  consChunk 288 0x800000000000000020bec176800000000000000005a4e177800000000000000027a70fc3 <|
  consChunk 288 0x8000000000087516da74f8e580000000003553023f2ae8367ffffffffffffffffeef8da6 <|
  consChunk 288 0x800000000000bc071c137a6d8000000000017acf527582bf800000000002250cbb1a52c3 <|
  consChunk 288 0x8000000000001615568fc88f8000000000003fbb32c2cfc080000000000098b3577d5fe2 <|
  consChunk 288 0x80000000000013b2ffe7bd4c8000000000001a339c71e8ff800000000000374a3341fce9 <|
  consChunk 288 0x80000000000004b96eca148480000000000007fe4d8fc0d680000000000003b7ce2c58c8 <|
  consChunk 288 0x800000000000052cd1b9b8298000000000000022950c1e9480000000000008f0412a5a35 <|
  consChunk 288 0x8000000000000313f0a4c975800000000000028593722dae80000000000000cb57cdc8ef <|
  consChunk 288 0x800000000000000ed8ba9386800000000000029d0c6ab239800000000000003325d5b6f9 <|
  consChunk 288 0x80000000000000000b21ec568000000000000000fb87952c80000000000001b6f4c55e35 <|
  0x800000000000710edc8d2e40800000000000181e599a698380000000000000001199e363

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2437` pass. -/
theorem node2437_first : firstCheck 2437 node2437 = true := by
  cega

/-- The fields `13` to `24` of the node `2437` pass. -/
theorem node2437_second : fieldsCheck 13 12 2437 node2437 = true := by
  cega

/-- The stored value of the node `2438`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2438 : ℕ :=
  consChunk 288 0x7ffffffffffffffdb24759b07ffffffffffffffbd285b2e2800000000000000140ecc73b <|
  consChunk 288 0x7ffffffffffffffec5950b908000000000000001539d5b238000000000000001e8a49fcb <|
  consChunk 288 0x8000000000000000bd4df97b7fffffffffffffff9a37b87d8000000000000000c79fa7b5 <|
  consChunk 288 0x7fffffffffffffffd0bac405800000000000000071fd91d17fffffffffffffff81455e23 <|
  consChunk 288 0x80000000000000004ca149348000000000000000368806fa7fffffffffffffffb9a42b8a <|
  consChunk 288 0x8000000000000000164a22487fffffffffffffffc77fa1907ffffffffffffffff69226b1 <|
  consChunk 288 0x80000000000000000af2f7f17fffffffffffffffd3480cc980000000000000002821d0c4 <|
  consChunk 288 0x8000000000000000214ac076800000000000000005b275f18000000000000000285306f5 <|
  consChunk 288 0x800000000008960c550ef401800000000035af49146a2ed67ffffffffffffffffef357c1 <|
  consChunk 288 0x800000000000bf467af04d4e8000000000018137a670d71f8000000000022e3b6de3f777 <|
  consChunk 288 0x800000000000166b85c2ae9d80000000000040df6d1d23dc8000000000009b5b58a2d335 <|
  consChunk 288 0x800000000000140f12d0b1db8000000000001aaf27c113028000000000003846ee9e510c <|
  consChunk 288 0x80000000000004ccbbe31e46800000000000082540e5ce0a80000000000003ca30a1218b <|
  consChunk 288 0x80000000000005446a8c6a7b8000000000000022d40eea52800000000000091a9e79ba6a <|
  consChunk 288 0x8000000000000322de5a1e37800000000000028fd2a03a5280000000000000cfd94cd887 <|
  consChunk 288 0x800000000000000ee7ba6af080000000000002a8e69ad5d68000000000000033a1b5aa62 <|
  consChunk 288 0x80000000000000000b512b2e8000000000000000f87ec25380000000000001be730b9c12 <|
  0x800000000000714bef8b357f80000000000018379fc5dd86800000000000000011ac7f2a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2438` pass. -/
theorem node2438_first : firstCheck 2438 node2438 = true := by
  cega

/-- The fields `13` to `24` of the node `2438` pass. -/
theorem node2438_second : fieldsCheck 13 12 2438 node2438 = true := by
  cega

/-- The stored value of the node `2439`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2439 : ℕ :=
  consChunk 288 0x7ffffffffffffffda88c4c7b7ffffffffffffffbc10ddd248000000000000001469ed98c <|
  consChunk 288 0x7ffffffffffffffec052d4358000000000000001594646e98000000000000001f0bbd059 <|
  consChunk 288 0x8000000000000000c08294b07fffffffffffffff987f94838000000000000000cafd8c99 <|
  consChunk 288 0x7fffffffffffffffcfe513d7800000000000000073f054d37fffffffffffffff7f192724 <|
  consChunk 288 0x80000000000000004df3331d800000000000000037681ce07fffffffffffffffb86c0f81 <|
  consChunk 288 0x800000000000000016b421797fffffffffffffffc68bcb9b7ffffffffffffffff674d02c <|
  consChunk 288 0x80000000000000000b18a5737fffffffffffffffd28069ed800000000000000028c62db7 <|
  consChunk 288 0x800000000000000021d82c30800000000000000005c19d24800000000000000029003656 <|
  consChunk 288 0x800000000008b755d7acb3c18000000000360c268fa010b27ffffffffffffffffef6135f <|
  consChunk 288 0x800000000000c289c041d3b380000000000187aadb2a1223800000000002377b8aa33221 <|
  consChunk 288 0x80000000000016c232dc24498000000000004203df2affbc8000000000009e061669bcc9 <|
  consChunk 288 0x800000000000146afb62c6bf8000000000001b2a63d1aa7d8000000000003943c5e7ab7f <|
  consChunk 288 0x80000000000004e0563f7950800000000000084bf8444a8580000000000003dc7072319c <|
  consChunk 288 0x800000000000055c0ccea6a880000000000000231ef134cb8000000000000944dd474e97 <|
  consChunk 288 0x8000000000000331b89ae331800000000000029a3b51a17580000000000000d443324e78 <|
  consChunk 288 0x800000000000000efda7ea2a80000000000002b4c79b9f5c80000000000000342ab9efdb <|
  consChunk 288 0x80000000000000000b8121bf8000000000000000f6a3c0f980000000000001c5fe628f9f <|
  0x80000000000071890bdf86ed8000000000001850f66b05a1800000000000000011bf2936

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2439` pass. -/
theorem node2439_first : firstCheck 2439 node2439 = true := by
  cega

/-- The fields `13` to `24` of the node `2439` pass. -/
theorem node2439_second : fieldsCheck 13 12 2439 node2439 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
