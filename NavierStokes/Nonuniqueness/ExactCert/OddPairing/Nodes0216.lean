/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0204
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1728` to `1735` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1728` to `1735`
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

* `node1728` to `node1735`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1728_first`, `_second` to `node1735_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1728`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1728 : ℕ :=
  consChunk 288 0x80000000000000000149e05e80000000000000000679448b7ffffffffffffffffa3a40ed <|
  consChunk 288 0x8000000000000000010d048e7ffffffffffffffffe99c5bb7ffffffffffffffffe1c24a0 <|
  consChunk 288 0x7fffffffffffffffff5e315f8000000000000000008a1f477fffffffffffffffff2914c5 <|
  consChunk 288 0x8000000000000000004cbcb97fffffffffffffffffa8240380000000000000000099bf30 <|
  consChunk 288 0x7fffffffffffffffffbd64c97fffffffffffffffffcd4fa08000000000000000005059fe <|
  consChunk 288 0x7fffffffffffffffffe68ae0800000000000000000433a437ffffffffffffffffffa23ad <|
  consChunk 288 0x7ffffffffffffffffffd59428000000000000000002d1dca7fffffffffffffffffe134d6 <|
  consChunk 288 0x7fffffffffffffffffe2ef027ffffffffffffffffffd30ac7fffffffffffffffffd532ac <|
  consChunk 288 0x80000000000000009db1639080000000000000008ee934e97ffffffffffffffffffaf302 <|
  consChunk 288 0x80000000000000005a3520a580000000000000006e683473800000000000000091157452 <|
  consChunk 288 0x800000000000000006d68dd680000000000000003996876480000000000000004c5afd09 <|
  consChunk 288 0x8000000000000000167ab6988000000000000000233758ca80000000000000002eb65311 <|
  consChunk 288 0x800000000000000000512b6380000000000000001005bb2180000000000000000883e6d6 <|
  consChunk 288 0x8000000000000000048ae5c3800000000000000001cc45ba80000000000000000be71d69 <|
  consChunk 288 0x800000000000000005b9bf508000000000000000006def7c800000000000000005d3128d <|
  consChunk 288 0x800000000000000001725b8680000000000000000284073480000000000000000156f42b <|
  consChunk 288 0x800000000000000000a7d376800000000000000000ed5f6d8000000000000000011ae9b0 <|
  0x800000000000021582fc4090800000000000003f623824a88000000000000001a167d62f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1728` pass. -/
theorem node1728_first : firstCheck 1728 node1728 = true := by
  cega

/-- The fields `13` to `24` of the node `1728` pass. -/
theorem node1728_second : fieldsCheck 13 12 1728 node1728 = true := by
  cega

/-- The stored value of the node `1729`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1729 : ℕ :=
  consChunk 288 0x80000000000000000142f5e4800000000000000006548d4f7ffffffffffffffffa5b084b <|
  consChunk 288 0x8000000000000000010762c97ffffffffffffffffea163847ffffffffffffffffe268b31 <|
  consChunk 288 0x7fffffffffffffffff6181678000000000000000008725517fffffffffffffffff2d87e5 <|
  consChunk 288 0x8000000000000000004b26f87fffffffffffffffffa9de9a8000000000000000009698eb <|
  consChunk 288 0x7fffffffffffffffffbeb5d97fffffffffffffffffce75d28000000000000000004ec351 <|
  consChunk 288 0x7fffffffffffffffffe6fb3280000000000000000041cfe07ffffffffffffffffffa32f0 <|
  consChunk 288 0x7ffffffffffffffffffd793d8000000000000000002c3b2f7fffffffffffffffffe1e7a1 <|
  consChunk 288 0x7fffffffffffffffffe38d967ffffffffffffffffffd533a7fffffffffffffffffd6183d <|
  consChunk 288 0x80000000000000008131521d8000000000000000740320487ffffffffffffffffffb0153 <|
  consChunk 288 0x80000000000000004cc7f03b80000000000000005ca4401d800000000000000077f36007 <|
  consChunk 288 0x800000000000000006033bed8000000000000000327da404800000000000000041f1fd00 <|
  consChunk 288 0x80000000000000001460b6ef80000000000000001fa1303f800000000000000029749c94 <|
  consChunk 288 0x80000000000000000036607680000000000000000ea2b936800000000000000007c4e796 <|
  consChunk 288 0x800000000000000003dd235b800000000000000001cd61a680000000000000000acd1222 <|
  consChunk 288 0x8000000000000000052ebaff800000000000000000486fdb80000000000000000584dd5b <|
  consChunk 288 0x800000000000000001746b378000000000000000020c3cdf8000000000000000015cd385 <|
  consChunk 288 0x800000000000000000a40ceb800000000000000000ef771f800000000000000000d0ec14 <|
  0x8000000000000218e21236e3800000000000003e8ddea01a8000000000000001a22a2dea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1729` pass. -/
theorem node1729_first : firstCheck 1729 node1729 = true := by
  cega

/-- The fields `13` to `24` of the node `1729` pass. -/
theorem node1729_second : fieldsCheck 13 12 1729 node1729 = true := by
  cega

/-- The stored value of the node `1730`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1730 : ℕ :=
  consChunk 288 0x80000000000000000134cc948000000000000000062905187ffffffffffffffffa823382 <|
  consChunk 288 0x800000000000000000fc04fd7ffffffffffffffffeaf07567ffffffffffffffffe376509 <|
  consChunk 288 0x7fffffffffffffffff699e7f8000000000000000008264af7fffffffffffffffff3713f9 <|
  consChunk 288 0x800000000000000000476d147fffffffffffffffffaf07aa8000000000000000008f368c <|
  consChunk 288 0x7fffffffffffffffffc287d67fffffffffffffffffcf78f98000000000000000004a3ce9 <|
  consChunk 288 0x7fffffffffffffffffe9530a8000000000000000003f096d7ffffffffffffffffffb6a85 <|
  consChunk 288 0x7ffffffffffffffffffc92c580000000000000000029a17d7fffffffffffffffffe27ebd <|
  consChunk 288 0x7fffffffffffffffffe49bbf7ffffffffffffffffffc6d6f7fffffffffffffffffd7e924 <|
  consChunk 288 0x80000000000000003f3b395b8000000000000000383aea8e7ffffffffffffffffffbe76d <|
  consChunk 288 0x800000000000000027f3b84480000000000000002f07206980000000000000003b8c7d46 <|
  consChunk 288 0x8000000000000000033c740280000000000000001b98933a800000000000000023090155 <|
  consChunk 288 0x80000000000000000b8d1c938000000000000000119a89eb8000000000000000169cfb95 <|
  consChunk 288 0x80000000000000000011d8028000000000000000085d5c1a80000000000000000466fdcf <|
  consChunk 288 0x80000000000000000200b9dd80000000000000000120f1468000000000000000061f4964 <|
  consChunk 288 0x800000000000000002f37f5580000000000000000016858a80000000000000000344c467 <|
  consChunk 288 0x800000000000000000ed9169800000000000000000fe3a36800000000000000000dd4bc8 <|
  consChunk 288 0x800000000000000000a05936800000000000000000961e6d800000000000000000560ea8 <|
  0x80000000000001e65c3a40d0800000000000003dc69891c78000000000000001a2a33ff5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1730` pass. -/
theorem node1730_first : firstCheck 1730 node1730 = true := by
  cega

/-- The fields `13` to `24` of the node `1730` pass. -/
theorem node1730_second : fieldsCheck 13 12 1730 node1730 = true := by
  cega

/-- The stored value of the node `1731`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1731 : ℕ :=
  consChunk 288 0x80000000000000000121362f800000000000000005f881cb7ffffffffffffffffaae085f <|
  consChunk 288 0x800000000000000000ec5ba07ffffffffffffffffec12c407ffffffffffffffffe4d100e <|
  consChunk 288 0x7fffffffffffffffff7555308000000000000000007c50887fffffffffffffffff44724a <|
  consChunk 288 0x8000000000000000004218c17fffffffffffffffffb6c45480000000000000000084a6d7 <|
  consChunk 288 0x7fffffffffffffffffc83b187fffffffffffffffffd0606f8000000000000000004381c8 <|
  consChunk 288 0x7fffffffffffffffffed19828000000000000000003b3e6f7ffffffffffffffffffd80af <|
  consChunk 288 0x7ffffffffffffffffffae6de80000000000000000025bde87fffffffffffffffffe30047 <|
  consChunk 288 0x7fffffffffffffffffe5fd6a7ffffffffffffffffffac09a7fffffffffffffffffda6a64 <|
  consChunk 288 0x80000000000000000dc89d5280000000000000000c7958117ffffffffffffffffffd6ff7 <|
  consChunk 288 0x800000000000000009c6dba880000000000000000add490e80000000000000000d4a804c <|
  consChunk 288 0x800000000000000000ca2ae4800000000000000007884803800000000000000008d7c884 <|
  consChunk 288 0x800000000000000003318dfd8000000000000000049975d78000000000000000059fc76a <|
  consChunk 288 0x800000000000000000018ce68000000000000000025274cf8000000000000000012aea31 <|
  consChunk 288 0x8000000000000000007aeb49800000000000000000543ce4800000000000000001ae6d2b <|
  consChunk 288 0x800000000000000000d8af7c8000000000000000000115b7800000000000000000e9b60e <|
  consChunk 288 0x8000000000000000004bb03180000000000000000036e18180000000000000000040f98e <|
  consChunk 288 0x8000000000000000009cb8068000000000000000002ad1d78000000000000000000e921c <|
  0x80000000000001dbdd0aeeca800000000000003d23ffea9a8000000000000001a22e2cab

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1731` pass. -/
theorem node1731_first : firstCheck 1731 node1731 = true := by
  cega

/-- The fields `13` to `24` of the node `1731` pass. -/
theorem node1731_second : fieldsCheck 13 12 1731 node1731 = true := by
  cega

/-- The stored value of the node `1732`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1732 : ℕ :=
  consChunk 288 0x8000000000000000010b2d8d800000000000000005c609487ffffffffffffffffadbb1ec <|
  consChunk 288 0x800000000000000000dac27d7ffffffffffffffffed554c87ffffffffffffffffe64ddfc <|
  consChunk 288 0x7fffffffffffffffff82ae4180000000000000000075a5f87fffffffffffffffff538b57 <|
  consChunk 288 0x8000000000000000003c0af77fffffffffffffffffbfae4080000000000000000078a599 <|
  consChunk 288 0x7fffffffffffffffffceca227fffffffffffffffffd1382a8000000000000000003bc47b <|
  consChunk 288 0x7ffffffffffffffffff188b880000000000000000036fe467ffffffffffffffffffffd33 <|
  consChunk 288 0x7ffffffffffffffffff8df9d80000000000000000021436b7fffffffffffffffffe37628 <|
  consChunk 288 0x7fffffffffffffffffe784707ffffffffffffffffff8b76d7fffffffffffffffffdd3b41 <|
  consChunk 288 0x800000000000000015308be58000000000000000146b5c657fffffffffffffffffff439f <|
  consChunk 288 0x80000000000000000acbae0180000000000000000da2c5ee800000000000000012e7be7d <|
  consChunk 288 0x800000000000000000aea46580000000000000000690376b800000000000000008aaf9b0 <|
  consChunk 288 0x80000000000000000219c6778000000000000000033922ae80000000000000000463e4f2 <|
  consChunk 288 0x80000000000000000012ce338000000000000000016c8d98800000000000000000b4be27 <|
  consChunk 288 0x80000000000000000089419f8000000000000000000ef51f800000000000000001176e7c <|
  consChunk 288 0x8000000000000000009352468000000000000000001991af8000000000000000006035a9 <|
  consChunk 288 0x80000000000000000012ad5f80000000000000000058bce8800000000000000000081422 <|
  consChunk 288 0x80000000000000000099290e80000000000000000005cffc800000000000000000345317 <|
  0x80000000000001dd9ec7c0e5800000000000003c85d518548000000000000001a1a2556f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1732` pass. -/
theorem node1732_first : firstCheck 1732 node1732 = true := by
  cega

/-- The fields `13` to `24` of the node `1732` pass. -/
theorem node1732_second : fieldsCheck 13 12 1732 node1732 = true := by
  cega

/-- The stored value of the node `1733`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1733 : ℕ :=
  consChunk 288 0x800000000000000000f62aa080000000000000000595225b7ffffffffffffffffb07e45d <|
  consChunk 288 0x800000000000000000c9f8917ffffffffffffffffee89aa97ffffffffffffffffe7baf2f <|
  consChunk 288 0x7fffffffffffffffff8f601c8000000000000000006f41677fffffffffffffffff61ef90 <|
  consChunk 288 0x8000000000000000003649457fffffffffffffffffc824688000000000000000006d379e <|
  consChunk 288 0x7fffffffffffffffffd5049a7fffffffffffffffffd20e088000000000000000003469fc <|
  consChunk 288 0x7ffffffffffffffffff5ba6680000000000000000032efd480000000000000000002546b <|
  consChunk 288 0x7ffffffffffffffffff6f8418000000000000000001d02727fffffffffffffffffe3ebd3 <|
  consChunk 288 0x7fffffffffffffffffe8fafe7ffffffffffffffffff6cdf97fffffffffffffffffdfeb10 <|
  consChunk 288 0x80000000000000004efecd37800000000000000049308a6a80000000000000000000fccc <|
  consChunk 288 0x800000000000000029def6fb800000000000000034c6683c8000000000000000476bea23 <|
  consChunk 288 0x800000000000000002febca38000000000000000193be12880000000000000002263dc0a <|
  consChunk 288 0x80000000000000000915999d80000000000000000e807202800000000000000013d50b91 <|
  consChunk 288 0x800000000000000000375531800000000000000006593b858000000000000000035f88f7 <|
  consChunk 288 0x8000000000000000021c8ee080000000000000000089018d800000000000000004cb22c8 <|
  consChunk 288 0x80000000000000000255d8b38000000000000000004badd980000000000000000214f061 <|
  consChunk 288 0x8000000000000000006fe6a7800000000000000001466a1580000000000000000060b8d3 <|
  consChunk 288 0x80000000000000000095ac01800000000000000000454c9a800000000000000000a761f0 <|
  0x80000000000001dfab66e40c800000000000003be307cfb88000000000000001a13e3046

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1733` pass. -/
theorem node1733_first : firstCheck 1733 node1733 = true := by
  cega

/-- The fields `13` to `24` of the node `1733` pass. -/
theorem node1733_second : fieldsCheck 13 12 1733 node1733 = true := by
  cega

/-- The stored value of the node `1734`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1734 : ℕ :=
  consChunk 288 0x800000000000000000e55f52800000000000000005690dc07ffffffffffffffffb2f96f8 <|
  consChunk 288 0x800000000000000000bc858d7ffffffffffffffffef852017ffffffffffffffffe8ea27d <|
  consChunk 288 0x7fffffffffffffffff994f8080000000000000000069ee107fffffffffffffffff6d605d <|
  consChunk 288 0x80000000000000000031c4537fffffffffffffffffcea6af800000000000000000643920 <|
  consChunk 288 0x7fffffffffffffffffd9d21f7fffffffffffffffffd2eed28000000000000000002ebb47 <|
  consChunk 288 0x7ffffffffffffffffff8da798000000000000000002facd28000000000000000000405f0 <|
  consChunk 288 0x7ffffffffffffffffff5a22a80000000000000000019bb0c7fffffffffffffffffe46bcf <|
  consChunk 288 0x7fffffffffffffffffea2f6d7ffffffffffffffffff5766e7fffffffffffffffffe211fd <|
  consChunk 288 0x80000000000000008b50754b80000000000000007f10a63f800000000000000000023de8 <|
  consChunk 288 0x80000000000000004d2c034280000000000000005fd16a2480000000000000007f4ffe53 <|
  consChunk 288 0x800000000000000005d0cacd80000000000000002ff7417b8000000000000000409ca768 <|
  consChunk 288 0x80000000000000001251a75980000000000000001d0dbd9d80000000000000002724bc1e <|
  consChunk 288 0x80000000000000000051067d80000000000000000cfcd761800000000000000006f350c3 <|
  consChunk 288 0x800000000000000003e5f0948000000000000000015ca291800000000000000009b34992 <|
  consChunk 288 0x800000000000000004a7c2548000000000000000006e19d38000000000000000049bf715 <|
  consChunk 288 0x800000000000000001151d428000000000000000023b00d5800000000000000001010b50 <|
  consChunk 288 0x80000000000000000092408f800000000000000000b49626800000000000000001086fee <|
  0x80000000000001fad1974a47800000000000003b38dc29838000000000000001a1162061

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1734` pass. -/
theorem node1734_first : firstCheck 1734 node1734 = true := by
  cega

/-- The fields `13` to `24` of the node `1734` pass. -/
theorem node1734_second : fieldsCheck 13 12 1734 node1734 = true := by
  cega

/-- The stored value of the node `1735`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1735 : ℕ :=
  consChunk 288 0x800000000000000000db07ed8000000000000000054412d77ffffffffffffffffb50ab3c <|
  consChunk 288 0x800000000000000000b42ec97fffffffffffffffff029c237ffffffffffffffffe9bb385 <|
  consChunk 288 0x7fffffffffffffffff9f0334800000000000000000663a577fffffffffffffffff744b79 <|
  consChunk 288 0x8000000000000000002f243d7fffffffffffffffffd228538000000000000000005ef78f <|
  consChunk 288 0x7fffffffffffffffffdc6e797fffffffffffffffffd3e37a8000000000000000002b9ebe <|
  consChunk 288 0x7ffffffffffffffffffa548c8000000000000000002da0cf80000000000000000004b826 <|
  consChunk 288 0x7ffffffffffffffffff52c8080000000000000000017f3b97fffffffffffffffffe4fd70 <|
  consChunk 288 0x7fffffffffffffffffeafee77ffffffffffffffffff5009e7fffffffffffffffffe36753 <|
  consChunk 288 0x8000000000000000984e5e3f80000000000000008986d9b180000000000000000002c579 <|
  consChunk 288 0x8000000000000000577f070280000000000000006b2ebd5680000000000000008c62d0bd <|
  consChunk 288 0x800000000000000006d06c2b800000000000000037eed8b080000000000000004a53a774 <|
  consChunk 288 0x800000000000000016286595800000000000000022d6cba280000000000000002e5c1a9e <|
  consChunk 288 0x8000000000000000004ab36d80000000000000000fd810b88000000000000000087a5e0f <|
  consChunk 288 0x8000000000000000046b29bb800000000000000001dab07480000000000000000bbfdb0c <|
  consChunk 288 0x8000000000000000059d083c8000000000000000006478ed800000000000000005ddbeda <|
  consChunk 288 0x800000000000000001795d468000000000000000026c6762800000000000000001645ff4 <|
  consChunk 288 0x8000000000000000008ee66d800000000000000000f7ab788000000000000000010751f0 <|
  0x800000000000021aec346534800000000000003a86c953658000000000000001a12fdc14

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1735` pass. -/
theorem node1735_first : firstCheck 1735 node1735 = true := by
  cega

/-- The fields `13` to `24` of the node `1735` pass. -/
theorem node1735_second : fieldsCheck 13 12 1735 node1735 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
