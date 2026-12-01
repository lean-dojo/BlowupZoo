/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0293
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2440` to `2447` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2440` to `2447`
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

* `node2440` to `node2447`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2440_first`, `_second` to `node2447_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2440`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2440 : ℕ :=
  consChunk 288 0x7ffffffffffffffd9ec44fb57ffffffffffffffbaf6cb25d80000000000000014c511c2a <|
  consChunk 288 0x7ffffffffffffffebb0f4e3980000000000000015ef0e1708000000000000001f8dc4b07 <|
  consChunk 288 0x8000000000000000c3b3e5de7fffffffffffffff96c6a2858000000000000000ce57b195 <|
  consChunk 288 0x7fffffffffffffffcf130a4a800000000000000075df867f7fffffffffffffff7cf24864 <|
  consChunk 288 0x80000000000000004f4228788000000000000000384bca157fffffffffffffffb738b702 <|
  consChunk 288 0x80000000000000001719ac2e7fffffffffffffffc598c26f7ffffffffffffffff65372d1 <|
  consChunk 288 0x80000000000000000b4211907fffffffffffffffd1bb40e48000000000000000296d3232 <|
  consChunk 288 0x800000000000000022663ffc800000000000000005d4321f800000000000000029acf935 <|
  consChunk 288 0x800000000008d8c7efe6a46180000000003669810ab24bf97ffffffffffffffffef63b16 <|
  consChunk 288 0x800000000000c5c52f5ed4b78000000000018e174f4ff7d480000000000240b560b18549 <|
  consChunk 288 0x80000000000017184908158b8000000000004322c1042c6d800000000000a0a99b8a02a3 <|
  consChunk 288 0x80000000000014c495de022d8000000000001ba23ac1c9588000000000003a3bb7d5c3d4 <|
  consChunk 288 0x80000000000004f4478db17380000000000008714452dfef80000000000003edf77e9d53 <|
  consChunk 288 0x800000000000057347cff19a80000000000000238443a557800000000000096defc0fe87 <|
  consChunk 288 0x800000000000034012b8b16e80000000000002a4d33ac71680000000000000d856b523e9 <|
  consChunk 288 0x800000000000000f2288217180000000000002c079532eec8000000000000034d028d84e <|
  consChunk 288 0x80000000000000000bb1d2b08000000000000000f6cce95280000000000001cd82345784 <|
  0x80000000000071c64ec389be800000000000186a6a051f58800000000000000011d1d86d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2440` pass. -/
theorem node2440_first : firstCheck 2440 node2440 = true := by
  cega

/-- The fields `13` to `24` of the node `2440` pass. -/
theorem node2440_second : fieldsCheck 13 12 2440 node2440 = true := by
  cega

/-- The stored value of the node `2441`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2441 : ℕ :=
  consChunk 288 0x7ffffffffffffffd94f772c27ffffffffffffffb9daa1542800000000000000151fbc4a8 <|
  consChunk 288 0x7ffffffffffffffeb5d0ff76800000000000000164964964800000000000000200febda1 <|
  consChunk 288 0x8000000000000000c6dc6ddd7fffffffffffffff950eebcc8000000000000000d1a83a65 <|
  consChunk 288 0x7fffffffffffffffce4720d7800000000000000077c736277fffffffffffffff7ad5a4f8 <|
  consChunk 288 0x8000000000000000508b4893800000000000000039333e467fffffffffffffffb60d8753 <|
  consChunk 288 0x800000000000000017788c817fffffffffffffffc4a815df7ffffffffffffffff62cb39a <|
  consChunk 288 0x80000000000000000b70707a7fffffffffffffffd0fa8b4280000000000000002a1704ce <|
  consChunk 288 0x800000000000000022f4800f800000000000000005eb697b80000000000000002a5841c1 <|
  consChunk 288 0x800000000008fa46bb0fda5a800000000036c7430f005abc7ffffffffffffffffef2d17b <|
  consChunk 288 0x800000000000c8f0ff30db8f800000000001947176340a4080000000000249d940775b48 <|
  consChunk 288 0x800000000000176d0ee7191680000000000044383c9abc94800000000000a33f5a34e868 <|
  consChunk 288 0x800000000000151a77f931e78000000000001c149e152c5f8000000000003b2b77039e78 <|
  consChunk 288 0x80000000000005089666d2fd80000000000008945a5e46b480000000000003fe61e9343f <|
  consChunk 288 0x8000000000000589d0a9e49880000000000000240d6f4b33800000000000099523370220 <|
  consChunk 288 0x800000000000034da482f28080000000000002af9e1cb36f80000000000000dbe966563a <|
  consChunk 288 0x800000000000000f5b63c73380000000000002cbd79a88d080000000000000359bee2336 <|
  consChunk 288 0x80000000000000000be340b48000000000000000f962cb9080000000000001d4f0d424ba <|
  0x8000000000007203f240e453800000000000188414c00caf800000000000000011e479ea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2441` pass. -/
theorem node2441_first : firstCheck 2441 node2441 = true := by
  cega

/-- The fields `13` to `24` of the node `2441` pass. -/
theorem node2441_second : fieldsCheck 13 12 2441 node2441 = true := by
  cega

/-- The stored value of the node `2442`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2442 : ℕ :=
  consChunk 288 0x7ffffffffffffffd8b2727b97ffffffffffffffb8bc728be8000000000000001579d5677 <|
  consChunk 288 0x7ffffffffffffffeb0992fd480000000000000016a35247380000000000000020921cc9e <|
  consChunk 288 0x8000000000000000c9fb0b607fffffffffffffff9358d6578000000000000000d4edef6b <|
  consChunk 288 0x7fffffffffffffffcd81de39800000000000000079a68f267fffffffffffffff78c44746 <|
  consChunk 288 0x800000000000000051cdf79980000000000000003a1e8ec17fffffffffffffffb4eb3d7b <|
  consChunk 288 0x800000000000000017d0439b7fffffffffffffffc3ba17d17ffffffffffffffff60041bc <|
  consChunk 288 0x80000000000000000ba40b7c7fffffffffffffffd03eb4f580000000000000002ac3b655 <|
  consChunk 288 0x80000000000000002382d762800000000000000006078aff80000000000000002b01d8a2 <|
  consChunk 288 0x8000000000091bccbb268b34800000000037256076cb95ce7ffffffffffffffffeeb9b0e <|
  consChunk 288 0x800000000000cc0b3aaf65db8000000000019ab6a15c9eaf80000000000252e34340381e <|
  consChunk 288 0x80000000000017c053047f6380000000000045435bd4a1ce800000000000a5c5c0fdbd84 <|
  consChunk 288 0x800000000000156c48fceccf8000000000001c81071037908000000000003c1236e4fc20 <|
  consChunk 288 0x800000000000051d450fad2d80000000000008b50628b544800000000000040d96cad556 <|
  consChunk 288 0x800000000000059f94731b078000000000000024bcf4f7e880000000000009ba4bb3295a <|
  consChunk 288 0x800000000000035a5c066bd280000000000002ba9d16d39080000000000000def01d70ee <|
  consChunk 288 0x800000000000000fa96eef5580000000000002d6d912c62c800000000000003690a4c9b1 <|
  consChunk 288 0x80000000000000000c156e8b8000000000000000fe7c980a80000000000001dc46e19770 <|
  0x8000000000007241c9760848800000000000189de37e558a800000000000000011f71bac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2442` pass. -/
theorem node2442_first : firstCheck 2442 node2442 = true := by
  cega

/-- The fields `13` to `24` of the node `2442` pass. -/
theorem node2442_second : fieldsCheck 13 12 2442 node2442 = true := by
  cega

/-- The stored value of the node `2443`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2443 : ℕ :=
  consChunk 288 0x7ffffffffffffffd814dbc6a7ffffffffffffffb79bdc3c580000000000000015d3b2163 <|
  consChunk 288 0x7ffffffffffffffeab637d3180000000000000016fd2116e8000000000000002114a8e59 <|
  consChunk 288 0x8000000000000000cd1355457fffffffffffffff91a302c38000000000000000d82c9e2b <|
  consChunk 288 0x7fffffffffffffffccc1ae8180000000000000007b8019bb7fffffffffffffff76bb10db <|
  consChunk 288 0x8000000000000000530c0dd380000000000000003b0db3c57fffffffffffffffb3cfb69a <|
  consChunk 288 0x800000000000000018222d9f7fffffffffffffffc2cdc29c7ffffffffffffffff5ceec5c <|
  consChunk 288 0x80000000000000000bdc2d907fffffffffffffffcf867bfc80000000000000002b733f75 <|
  consChunk 288 0x800000000000000024119f8780000000000000000627de3780000000000000002baa6e59 <|
  consChunk 288 0x8000000000093d6cd67ab20c80000000003783d98d64100c7ffffffffffffffffee12e79 <|
  consChunk 288 0x800000000000cf185baa8e8d800000000001a0eddcd909bd8000000000025bdc8526354e <|
  consChunk 288 0x80000000000018127a8e1f678000000000004646544ae283800000000000a840b8722e6d <|
  consChunk 288 0x80000000000015badcebdf768000000000001ce89fafa1368000000000003cf1eb0e26a6 <|
  consChunk 288 0x8000000000000532512f5a5480000000000008d3b9c8f7ab800000000000041bcfea5e6b <|
  consChunk 288 0x80000000000005b4be289d6180000000000000258ddc131780000000000009ddd174cfa1 <|
  consChunk 288 0x8000000000000366631b9e6980000000000002c5ce9356c480000000000000e182705d5b <|
  consChunk 288 0x800000000000001009c6b09380000000000002e19225f3278000000000000037a8f6c7fc <|
  consChunk 288 0x80000000000000000c485efc800000000000000105e4f93180000000000001e38c7cf433 <|
  0x800000000000727fa98249fb80000000000018b7c24ea8a980000000000000001209cc75

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2443` pass. -/
theorem node2443_first : firstCheck 2443 node2443 = true := by
  cega

/-- The fields `13` to `24` of the node `2443` pass. -/
theorem node2443_second : fieldsCheck 13 12 2443 node2443 = true := by
  cega

/-- The stored value of the node `2444`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2444 : ℕ :=
  consChunk 288 0x7ffffffffffffffd775f634b7ffffffffffffffb67817d78800000000000000162e0433d <|
  consChunk 288 0x7ffffffffffffffea626ac7c80000000000000017576cbeb800000000000000219839d67 <|
  consChunk 288 0x8000000000000000d02cec8a7fffffffffffffff8fea8d618000000000000000db6c60ad <|
  consChunk 288 0x7fffffffffffffffcc03311080000000000000007d593f847fffffffffffffff74b35345 <|
  consChunk 288 0x800000000000000054497d7380000000000000003c008c2f7fffffffffffffffb2b65956 <|
  consChunk 288 0x800000000000000018713daf7fffffffffffffffc1e0ea807ffffffffffffffff59a793a <|
  consChunk 288 0x80000000000000000c1747a07fffffffffffffffcecf2e3180000000000000002c2583bf <|
  consChunk 288 0x800000000000000024a190438000000000000000064acf2980000000000000002c5379f6 <|
  consChunk 288 0x8000000000095f4ee9728acd800000000037e2bb646c4a8f7ffffffffffffffffed4d6c7 <|
  consChunk 288 0x800000000000d2226ead713e800000000001a726990d4dfa80000000000264d96fce5df1 <|
  consChunk 288 0x80000000000018646dea8431800000000000474617ce429e800000000000aab8e14851f9 <|
  consChunk 288 0x800000000000160809de836e8000000000001d4e06b116738000000000003dcee42c099f <|
  consChunk 288 0x8000000000000547b47f96e080000000000008f17642569080000000000004298dcdf4a0 <|
  consChunk 288 0x80000000000005c9ae4d9c1180000000000000267462a5a18000000000000a009bde3a4b <|
  consChunk 288 0x800000000000037216dde64080000000000002d12ebf4bd280000000000000e3d571b828 <|
  consChunk 288 0x800000000000001075c7c08480000000000002ec31204a2b8000000000000038d86f92fe <|
  consChunk 288 0x80000000000000000c7c14d580000000000000010efc8fe480000000000001ead3d1e487 <|
  0x80000000000072bd878aa23780000000000018d1ab3385348000000000000000121c90ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2444` pass. -/
theorem node2444_first : firstCheck 2444 node2444 = true := by
  cega

/-- The fields `13` to `24` of the node `2444` pass. -/
theorem node2444_second : fieldsCheck 13 12 2444 node2444 = true := by
  cega

/-- The stored value of the node `2445`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2445 : ℕ :=
  consChunk 288 0x7ffffffffffffffd6d4c98777ffffffffffffffb55021d188000000000000001689b5e8d <|
  consChunk 288 0x7ffffffffffffffea0d68f2480000000000000017b302c6a800000000000000221daf08e <|
  consChunk 288 0x8000000000000000d351e7ee7fffffffffffffff8e2ba5bb8000000000000000deb7efb9 <|
  consChunk 288 0x7fffffffffffffffcb41ed2580000000000000007f392bc67fffffffffffffff72a43408 <|
  consChunk 288 0x8000000000000000558b809580000000000000003cf6e6db7fffffffffffffffb1990ba9 <|
  consChunk 288 0x800000000000000018c15f397fffffffffffffffc0f0b0ac7ffffffffffffffff565446c <|
  consChunk 288 0x80000000000000000c53455d7fffffffffffffffce15391580000000000000002cda595c <|
  consChunk 288 0x800000000000000025339a2c8000000000000000066e43ee80000000000000002cfeeb86 <|
  consChunk 288 0x80000000000981a796183df9800000000038421d425660877ffffffffffffffffec84d72 <|
  consChunk 288 0x800000000000d536ecf0b7f2800000000001ad75666ec8e58000000000026df56be5fe05 <|
  consChunk 288 0x80000000000018b7673df4ef800000000000484941c514f0800000000000ad39bb6ef0e2 <|
  consChunk 288 0x8000000000001656414d1bb58000000000001db4bc651d298000000000003eaee0616d32 <|
  consChunk 288 0x800000000000055d664c6f2d800000000000090f927af4f280000000000004377b0fb906 <|
  consChunk 288 0x80000000000005dee5ff8b3f8000000000000027600a45bc8000000000000a23deb226a8 <|
  consChunk 288 0x800000000000037df30f741080000000000002dcb86b1a6980000000000000e62f471803 <|
  consChunk 288 0x8000000000000010e41e5c7580000000000002f6f4239800800000000000003a0dc9eb42 <|
  consChunk 288 0x80000000000000000cb092ed800000000000000118a0e97080000000000001f235324452 <|
  0x80000000000072fb5fe4595a80000000000018eb9ca372248000000000000000122f69a6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2445` pass. -/
theorem node2445_first : firstCheck 2445 node2445 = true := by
  cega

/-- The fields `13` to `24` of the node `2445` pass. -/
theorem node2445_second : fieldsCheck 13 12 2445 node2445 = true := by
  cega

/-- The stored value of the node `2446`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2446 : ℕ :=
  consChunk 288 0x7ffffffffffffffd630561557ffffffffffffffb422eea3780000000000000016e7b81d8 <|
  consChunk 288 0x7ffffffffffffffe9b6696748000000000000001810b711980000000000000022a5eeccc <|
  consChunk 288 0x8000000000000000d68cae967fffffffffffffff8c625c938000000000000000e21a5aac <|
  consChunk 288 0x7fffffffffffffffca79470080000000000000008127442c7fffffffffffffff708490a1 <|
  consChunk 288 0x800000000000000056d77bbe80000000000000003df08fb37fffffffffffffffb071814d <|
  consChunk 288 0x800000000000000019169e247fffffffffffffffbffa1f747ffffffffffffffff531bd78 <|
  consChunk 288 0x80000000000000000c8e00c77fffffffffffffffcd54ed4680000000000000002d9193d6 <|
  consChunk 288 0x800000000000000025c8b43580000000000000000690112680000000000000002daec2b3 <|
  consChunk 288 0x800000000009a4ad1fdb38be800000000038a21bc422fa9a7ffffffffffffffffebd5b03 <|
  consChunk 288 0x800000000000d863ccfacbbf800000000001b3ef82a5e8b5800000000002774cf4fe3837 <|
  consChunk 288 0x800000000000190cae58d10c8000000000004956a3c38b26800000000000afcf24c5d69a <|
  consChunk 288 0x80000000000016a80686f1048000000000001e205ce936a08000000000003f97c8e0746c <|
  consChunk 288 0x80000000000005735d78bcf8800000000000092f6f3157db80000000000004464669064b <|
  consChunk 288 0x80000000000005f4ea8c5ce080000000000000283eef26238000000000000a48d63e8c70 <|
  consChunk 288 0x800000000000038a76a9894f80000000000002e8662c1e0f80000000000000e8d73d7959 <|
  consChunk 288 0x80000000000000114a9e3ac280000000000003021b663ccc800000000000003b368322a2 <|
  consChunk 288 0x80000000000000000ce5dc218000000000000001214d985e80000000000001f9c9afa3d1 <|
  0x800000000000733941747a7880000000000019059d375ed88000000000000000124252a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2446` pass. -/
theorem node2446_first : firstCheck 2446 node2446 = true := by
  cega

/-- The fields `13` to `24` of the node `2446` pass. -/
theorem node2446_second : fieldsCheck 13 12 2446 node2446 = true := by
  cega

/-- The stored value of the node `2447`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2447 : ℕ :=
  consChunk 288 0x7ffffffffffffffd587cb36f7ffffffffffffffb2efa26038000000000000001748cea96 <|
  consChunk 288 0x7ffffffffffffffe95cc867b8000000000000001871365348000000000000002331b5352 <|
  consChunk 288 0x8000000000000000d9e5b8487fffffffffffffff8a8b7bec8000000000000000e59ca2f4 <|
  consChunk 288 0x7fffffffffffffffc9a58096800000000000000083298e677fffffffffffffff6e4cfa0d <|
  consChunk 288 0x80000000000000005831d27c80000000000000003eed5da97fffffffffffffffaf3a9a8a <|
  consChunk 288 0x8000000000000000197444527fffffffffffffffbeface117ffffffffffffffff501de04 <|
  consChunk 288 0x80000000000000000cc5bb757fffffffffffffffcc8b4b6980000000000000002e4b0fb6 <|
  consChunk 288 0x80000000000000002661a707800000000000000006ae742780000000000000002e64a044 <|
  consChunk 288 0x800000000009c88bd250afea80000000003902d2d36a488d7ffffffffffffffffeb572d4 <|
  consChunk 288 0x800000000000dbb478988d74800000000001baa63ca081e380000000000280f76c182685 <|
  consChunk 288 0x800000000000196551a9feeb8000000000004a73c90bb10d800000000000b282c43e539f <|
  consChunk 288 0x80000000000016ff62cfeeee8000000000001e93d6f86e6b800000000000408e687d0482 <|
  consChunk 288 0x800000000000058992a76ed080000000000009522a50a53780000000000004567cb5b0ba <|
  consChunk 288 0x800000000000060c284f8292800000000000002901e06a998000000000000a70829319fb <|
  consChunk 288 0x80000000000003980839d45d80000000000002f43395f9df80000000000000ec06779de4 <|
  consChunk 288 0x8000000000000011a0a1270e800000000000030ddb165e5a800000000000003c4310a3f5 <|
  consChunk 288 0x80000000000000000d1bf35680000000000000012788bae38000000000000201a58d9c4b <|
  0x800000000000737759e11f89800000000000191fc2784ae1800000000000000012553c10

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2447` pass. -/
theorem node2447_first : firstCheck 2447 node2447 = true := by
  cega

/-- The fields `13` to `24` of the node `2447` pass. -/
theorem node2447_second : fieldsCheck 13 12 2447 node2447 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
