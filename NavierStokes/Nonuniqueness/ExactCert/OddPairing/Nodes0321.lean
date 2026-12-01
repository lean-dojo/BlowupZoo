/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0309
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2568` to `2575` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2568` to `2575`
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

* `node2568` to `node2575`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2568_first`, `_second` to `node2575_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2568`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2568 : ℕ :=
  consChunk 288 0x7ffffffffffffff08939182a7fffffffffffffe3b284d5b480000000000000093dd60d38 <|
  consChunk 288 0x7ffffffffffffff7a9b483ee8000000000000008e42f8088800000000000000cef262c92 <|
  consChunk 288 0x800000000000000500f6753b7ffffffffffffffd3574354180000000000000052e8c1be0 <|
  consChunk 288 0x7ffffffffffffffeb9625d888000000000000003048edca47ffffffffffffffcb0b9d6b8 <|
  consChunk 288 0x80000000000000020d6cf4898000000000000001702715557ffffffffffffffe31f1e712 <|
  consChunk 288 0x80000000000000008e0f6b897ffffffffffffffe85652c537fffffffffffffffc2690664 <|
  consChunk 288 0x80000000000000004dc777f27ffffffffffffffecb124c3b80000000000000010c5c5e3d <|
  consChunk 288 0x8000000000000000e3bc339380000000000000002660f8ee80000000000000010ba52794 <|
  consChunk 288 0x8000000000340af0a2723e6c80000000007f0d54f7dc28157ffffffffffffffffa9834a2 <|
  consChunk 288 0x800000000004ebd3965a6233800000000009e71838544af380000000000e363cf1216608 <|
  consChunk 288 0x80000000000084818df13c82800000000001ac368923b51080000000000406074737d29b <|
  consChunk 288 0x80000000000084c3c44996fb800000000000affeac91975a80000000000173543dfb1373 <|
  consChunk 288 0x8000000000001fe8cf668e5a80000000000035a4e8076af4800000000000197adb41f7b7 <|
  consChunk 288 0x80000000000022dde27ac54f80000000000000e90821e60a8000000000003cd4f679dd24 <|
  consChunk 288 0x8000000000001516003fcc4a80000000000010e7c802c973800000000000055b2af81e56 <|
  consChunk 288 0x80000000000000608618695d8000000000001191bbe080c480000000000001570428dcc2 <|
  consChunk 288 0x8000000000000000547957ab8000000000000006a77e944d8000000000000ba26d0533f1 <|
  0x8000000000009508fb66f3a0800000000000292f5fa1c3b180000000000000001c68a53e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2568` pass. -/
theorem node2568_first : firstCheck 2568 node2568 = true := by
  cega

/-- The fields `13` to `24` of the node `2568` pass. -/
theorem node2568_second : fieldsCheck 13 12 2568 node2568 = true := by
  cega

/-- The stored value of the node `2569`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2569 : ℕ :=
  consChunk 288 0x7ffffffffffffff0529391e87fffffffffffffe34dac57f980000000000000095fef6076 <|
  consChunk 288 0x7ffffffffffffff78bcc81d8800000000000000903adf774800000000000000d1d5b994e <|
  consChunk 288 0x800000000000000512f030e17ffffffffffffffd2b2ebf2a800000000000000540db66f3 <|
  consChunk 288 0x7ffffffffffffffeb4a96eca80000000000000030f707c167ffffffffffffffca4ea8e35 <|
  consChunk 288 0x800000000000000214e9a82580000000000000017539770b7ffffffffffffffe2b94275c <|
  consChunk 288 0x80000000000000009003d1157ffffffffffffffe80228bdd7fffffffffffffffc1a7b4c0 <|
  consChunk 288 0x80000000000000004ed747ae7ffffffffffffffec6a07829800000000000000110069333 <|
  consChunk 288 0x8000000000000000e6f0a551800000000000000026da7eb280000000000000010f53cccf <|
  consChunk 288 0x800000000034bc8daa10955680000000007fe875a20e2f3d7ffffffffffffffffa9700d4 <|
  consChunk 288 0x800000000004fd2f189bd0f980000000000a09ef320a62ae80000000000e67eb399c0419 <|
  consChunk 288 0x800000000000864c2d2cef26800000000001b22864dabdca800000000004144b3d08635f <|
  consChunk 288 0x80000000000086a0083cd850800000000000b27584f35b34800000000001787ff3164081 <|
  consChunk 288 0x8000000000002057665cebce80000000000036669efd284680000000000019d8c6f7f6cd <|
  consChunk 288 0x8000000000002359da0345ad80000000000000ebd2881d708000000000003db126347ab7 <|
  consChunk 288 0x8000000000001563243fbad58000000000001122199acc99800000000000056f7c22c1d7 <|
  consChunk 288 0x8000000000000061953a621a80000000000011d0056b0a08800000000000015b534c6dea <|
  consChunk 288 0x800000000000000055be854e8000000000000006bed22e148000000000000bcba1a139fb <|
  0x800000000000955a807e1b3b800000000000295b0df931c280000000000000001c812aa0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2569` pass. -/
theorem node2569_first : firstCheck 2569 node2569 = true := by
  cega

/-- The fields `13` to `24` of the node `2569` pass. -/
theorem node2569_second : fieldsCheck 13 12 2569 node2569 = true := by
  cega

/-- The stored value of the node `2570`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2570 : ℕ :=
  consChunk 288 0x7ffffffffffffff01afde2897fffffffffffffe2e742bd81800000000000000982b5d947 <|
  consChunk 288 0x7ffffffffffffff76d4fc2b6800000000000000923c6b237800000000000000d4c62dae7 <|
  consChunk 288 0x8000000000000005254e5b9f7ffffffffffffffd20b6418880000000000000055390faee <|
  consChunk 288 0x7ffffffffffffffeafce433180000000000000031a93627c7ffffffffffffffc98d10bd1 <|
  consChunk 288 0x80000000000000021c94e7d980000000000000017a5ba6307ffffffffffffffe2509941f <|
  consChunk 288 0x8000000000000000920e00757ffffffffffffffe7ac32f117fffffffffffffffc0edbc9c <|
  consChunk 288 0x80000000000000004fe24cb77ffffffffffffffec210f21e800000000000000113bbe31c <|
  consChunk 288 0x8000000000000000ea3396d58000000000000000274d013a800000000000000113161412 <|
  consChunk 288 0x800000000035713b5cdce1d8800000000080c59f08e089267ffffffffffffffffa9d0e6e <|
  consChunk 288 0x8000000000050efa8468f8f980000000000a2d8bb132d0da80000000000e9aaac8da5395 <|
  consChunk 288 0x8000000000008821c73e362f800000000001b848dfad4d6d80000000000422ecf4d78dcc <|
  consChunk 288 0x800000000000888c75cb2f63800000000000b502e13cf3a78000000000017dd427452e24 <|
  consChunk 288 0x80000000000020c73830d10c80000000000037305eea87ce8000000000001a3aa5b41592 <|
  consChunk 288 0x80000000000023d978bf0fbe80000000000000ee5df534ad8000000000003e951eff6b87 <|
  consChunk 288 0x80000000000015b344cb03f7800000000000115d0d5fa2b08000000000000585352e6267 <|
  consChunk 288 0x80000000000000627f30803f8000000000001210197d4cbf800000000000015f675200fc <|
  consChunk 288 0x800000000000000057088bbf8000000000000006d0df09b88000000000000bf5bef778b4 <|
  0x80000000000095ac2faac84e8000000000002986e9b0fd0e80000000000000001c99c58f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2570` pass. -/
theorem node2570_first : firstCheck 2570 node2570 = true := by
  cega

/-- The fields `13` to `24` of the node `2570` pass. -/
theorem node2570_second : fieldsCheck 13 12 2570 node2570 = true := by
  cega

/-- The stored value of the node `2571`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2571 : ℕ :=
  consChunk 288 0x7fffffffffffffefe29684717fffffffffffffe27f650b918000000000000009a60bbc8b <|
  consChunk 288 0x7ffffffffffffff74e56eb248000000000000009445fa8cf800000000000000d7c206c0b <|
  consChunk 288 0x800000000000000537fc1f867ffffffffffffffd161250d180000000000000056696a071 <|
  consChunk 288 0x7ffffffffffffffeaada4066800000000000000325e8a4897ffffffffffffffc8c7fd21e <|
  consChunk 288 0x80000000000000022463cfe280000000000000017f8e5b4a7ffffffffffffffe1e5f0f24 <|
  consChunk 288 0x8000000000000000942591687ffffffffffffffe754d00757fffffffffffffffc035f6f7 <|
  consChunk 288 0x800000000000000050ed1a2f7ffffffffffffffebd6b349e8000000000000001177cde08 <|
  consChunk 288 0x8000000000000000ed832df7800000000000000027bd1802800000000000000116e7fec0 <|
  consChunk 288 0x80000000003628922b868252800000000081a4ab1fd954a17ffffffffffffffffaa6a0b5 <|
  consChunk 288 0x800000000005211a31a8ebde80000000000a51c3a4cda39a80000000000ece441d15ef7b <|
  consChunk 288 0x80000000000089ffe1daf38c800000000001be8a4404c5b480000000000431d4abc38e47 <|
  consChunk 288 0x8000000000008a83f3d6c43f800000000000b79f7b877c998000000000018344e59897ff <|
  consChunk 288 0x80000000000021385e82504d80000000000037ff5e1274268000000000001a9f1511e8d4 <|
  consChunk 288 0x800000000000245bb3e73bb880000000000000f0cf87aacf8000000000003f7e5f1af699 <|
  consChunk 288 0x80000000000016056011c5fe8000000000001198b25f1c05800000000000059bc521fe6a <|
  consChunk 288 0x80000000000000635977ae7d8000000000001251784a8c2f800000000000016366a486f3 <|
  consChunk 288 0x800000000000000058577e1b8000000000000006e0f657048000000000000c2093d0e3f8 <|
  0x80000000000095fe01d80fc480000000000029b2eecece9780000000000000001cb2791e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2571` pass. -/
theorem node2571_first : firstCheck 2571 node2571 = true := by
  cega

/-- The fields `13` to `24` of the node `2571` pass. -/
theorem node2571_second : fieldsCheck 13 12 2571 node2571 = true := by
  cega

/-- The stored value of the node `2572`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2572 : ℕ :=
  consChunk 288 0x7fffffffffffffefa982c1567fffffffffffffe21637493d8000000000000009c9cce1ea <|
  consChunk 288 0x7ffffffffffffff72f0013ff800000000000000965591303800000000000000dac729476 <|
  consChunk 288 0x80000000000000054ae0165d7ffffffffffffffd0b4c362a800000000000000579d14319 <|
  consChunk 288 0x7ffffffffffffffea5d8d0fe8000000000000003315e103b7ffffffffffffffc800d6c82 <|
  consChunk 288 0x80000000000000022c491a0d800000000000000184d2718f7ffffffffffffffe17a4472f <|
  consChunk 288 0x800000000000000096404b747ffffffffffffffe6fc735fa7fffffffffffffffbf7a23a3 <|
  consChunk 288 0x800000000000000051fd3e207ffffffffffffffeb8b85ae880000000000000011b4a31e3 <|
  consChunk 288 0x8000000000000000f0dd2bca8000000000000000283055eb80000000000000011ac4adc3 <|
  consChunk 288 0x800000000036e2119490eb6a8000000000828562fa575ef67ffffffffffffffffaaf29ef <|
  consChunk 288 0x800000000005336bc8ad7dc680000000000a7662faeec13080000000000f027221718294 <|
  consChunk 288 0x8000000000008be36694606a800000000001c4db927551ae80000000000440e4ff30897b <|
  consChunk 288 0x8000000000008c8033ce9fed800000000000ba424defecc980000000000188c366b11be6 <|
  consChunk 288 0x80000000000021aaf80aeab780000000000038d02589d3dc8000000000001b045f69c421 <|
  consChunk 288 0x80000000000024df40e5c8c580000000000000f3548b5c208000000000004069cd3bcddf <|
  consChunk 288 0x800000000000165837921cca80000000000011d51ab2d51180000000000005b276c12e9d <|
  consChunk 288 0x80000000000000643dea91dc8000000000001293833c9f9a80000000000001677ff78936 <|
  consChunk 288 0x800000000000000059ab6fd68000000000000006f2db52898000000000000c4be395ae10 <|
  0x800000000000964ff4e4040c80000000000029df1c5fc66980000000000000001ccb4650

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2572` pass. -/
theorem node2572_first : firstCheck 2572 node2572 = true := by
  cega

/-- The fields `13` to `24` of the node `2572` pass. -/
theorem node2572_second : fieldsCheck 13 12 2572 node2572 = true := by
  cega

/-- The stored value of the node `2573`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2573 : ℕ :=
  consChunk 288 0x7fffffffffffffef6fe621457fffffffffffffe1abdbbc978000000000000009edd6dbf6 <|
  consChunk 288 0x7ffffffffffffff70f67fc6a8000000000000009869492d6800000000000000ddd3926b4 <|
  consChunk 288 0x80000000000000055de1f5887ffffffffffffffd006cd0b880000000000000058d26f7c4 <|
  consChunk 288 0x7ffffffffffffffea0d4deb380000000000000033ce2382f7ffffffffffffffc738f7210 <|
  consChunk 288 0x8000000000000002343810e880000000000000018a28c3717ffffffffffffffe10e84514 <|
  consChunk 288 0x8000000000000000985460227ffffffffffffffe6a38b5007fffffffffffffffbeb442b2 <|
  consChunk 288 0x80000000000000005318105d7ffffffffffffffeb4011c3980000000000000011f248d2e <|
  consChunk 288 0x8000000000000000f43f7163800000000000000028ac153f80000000000000011ea777b6 <|
  consChunk 288 0x8000000000379d3d5f77fce1800000000083678b56f3f9d57ffffffffffffffffab24843 <|
  consChunk 288 0x80000000000545cdc924caa580000000000a9b37213a5c5d80000000000f36f1748a4429 <|
  consChunk 288 0x8000000000008dc95134b280800000000001cb2c349ba73880000000000450015da2d6c7 <|
  consChunk 288 0x8000000000008e7b1089e780800000000000bce28778a1018000000000018e4148d5d802 <|
  consChunk 288 0x800000000000221f22d43499800000000000399f50f15b5b8000000000001b68da6fae15 <|
  consChunk 288 0x8000000000002562dd42d7f580000000000000f6189182c0800000000000415464c96a25 <|
  consChunk 288 0x80000000000016aa951117cd800000000000121257f7cdc680000000000005c8975d2d19 <|
  consChunk 288 0x80000000000000654511d30080000000000012d59f6125d5800000000000016be01e14da <|
  consChunk 288 0x80000000000000005b0474c0800000000000000709e2f1b18000000000000c77738f9596 <|
  0x80000000000096a2178025b78000000000002a0b7a66f74080000000000000001ce427f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2573` pass. -/
theorem node2573_first : firstCheck 2573 node2573 = true := by
  cega

/-- The fields `13` to `24` of the node `2573` pass. -/
theorem node2573_second : fieldsCheck 13 12 2573 node2573 = true := by
  cega

/-- The stored value of the node `2574`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2574 : ℕ :=
  consChunk 288 0x7fffffffffffffef35da1c7e7fffffffffffffe1406a67f9800000000000000a1210dcf8 <|
  consChunk 288 0x7ffffffffffffff6efa36e9c8000000000000009a7fc29c2800000000000000e0e5d0444 <|
  consChunk 288 0x800000000000000570f010737ffffffffffffffcf57a86488000000000000005a084d76f <|
  consChunk 288 0x7ffffffffffffffe9bd65fc78000000000000003486862867ffffffffffffffc6715abfd <|
  consChunk 288 0x80000000000000023c276de580000000000000018f9207037ffffffffffffffe0a3610d8 <|
  consChunk 288 0x80000000000000009a5a95e27ffffffffffffffe64a682357fffffffffffffffbddfe482 <|
  consChunk 288 0x8000000000000000544189177ffffffffffffffeaf4bd5bc8000000000000001230c8146 <|
  consChunk 288 0x8000000000000000f7a87f87800000000000000029344bec8000000000000001228cf743 <|
  consChunk 288 0x80000000003859ba673cdfb68000000000844af25959919f7ffffffffffffffffaacbc72 <|
  consChunk 288 0x80000000000558270938699180000000000ac01a697e3bc380000000000f6b8f98da54f4 <|
  consChunk 288 0x8000000000008faf5d9e6aa9800000000001d16faec38fa18000000000045f146beaf749 <|
  consChunk 288 0x800000000000906fecbb80e2800000000000bf7982198cb380000000000193b3c4cbc19b <|
  consChunk 288 0x8000000000002294f68534788000000000003a6a4f8a654c8000000000001bcb461d483f <|
  consChunk 288 0x80000000000025e5966ae39a80000000000000f93c2e70fd800000000000423be1fab1cf <|
  consChunk 288 0x80000000000016fb8fa9546f800000000000125077d86e5e80000000000005dd9ec12124 <|
  consChunk 288 0x800000000000006680fc1c94800000000000131757d09d428000000000000170a877f0a1 <|
  consChunk 288 0x80000000000000005c62a1008000000000000007285fba538000000000000ca318062ecb <|
  0x80000000000096f483b0188e8000000000002a381948f7c380000000000000001cfd132a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2574` pass. -/
theorem node2574_first : firstCheck 2574 node2574 = true := by
  cega

/-- The fields `13` to `24` of the node `2574` pass. -/
theorem node2574_second : fieldsCheck 13 12 2574 node2574 = true := by
  cega

/-- The stored value of the node `2575`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2575 : ℕ :=
  consChunk 288 0x7fffffffffffffeefb67e31a7fffffffffffffe0d3eaa5f2800000000000000a36719c6f <|
  consChunk 288 0x7ffffffffffffff6cfba4add8000000000000009c9877186800000000000000e3fd5c16f <|
  consChunk 288 0x800000000000000584037baf7ffffffffffffffcea77b7258000000000000005b3e3658a <|
  consChunk 288 0x7ffffffffffffffe96e08130800000000000000353eb7e417ffffffffffffffc5aa67055 <|
  consChunk 288 0x8000000000000002441381508000000000000001950eb1f97ffffffffffffffe03922b6e <|
  consChunk 288 0x80000000000000009c4fe9c17ffffffffffffffe5f12951a7fffffffffffffffbcfb26b2 <|
  consChunk 288 0x8000000000000000557b60757ffffffffffffffeaa9b1148800000000000000127026ab8 <|
  consChunk 288 0x8000000000000000fb17d52c800000000000000029caa9a580000000000000012673d63e <|
  consChunk 288 0x8000000000391764a96ad48e8000000000852f7b7780d0607ffffffffffffffffa9d245c <|
  consChunk 288 0x8000000000056a6c88cff3d780000000000ae4fcd4d285ab80000000000fa036be94bcf3 <|
  consChunk 288 0x80000000000091948eeeaa56800000000001d7a080411fd58000000000046e14f7675bbf <|
  consChunk 288 0x800000000000925cc340a226800000000000c2044ac0490e80000000000199162a4aba55 <|
  consChunk 288 0x800000000000230c801452738000000000003b2ffb96e3df8000000000001c2b16b28a16 <|
  consChunk 288 0x8000000000002667019b8a4780000000000000fcce2bd0eb800000000000431f4796bfd4 <|
  consChunk 288 0x800000000000174ac1930273800000000000128f817f147f80000000000005f14f082aff <|
  consChunk 288 0x8000000000000067f99164b88000000000001358789f0b3d8000000000000175e7dff309 <|
  consChunk 288 0x80000000000000005dc6091480000000000000074f5b3e3c8000000000000ccebe73677e <|
  0x8000000000009747449a2f388000000000002a64ffdad3d080000000000000001d1603a4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2575` pass. -/
theorem node2575_first : firstCheck 2575 node2575 = true := by
  cega

/-- The fields `13` to `24` of the node `2575` pass. -/
theorem node2575_second : fieldsCheck 13 12 2575 node2575 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
