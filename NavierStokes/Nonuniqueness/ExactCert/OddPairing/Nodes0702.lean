/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0690
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5616` to `5623` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5616` to `5623`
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

* `node5616` to `node5623`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5616_first`, `_second` to `node5623_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5616`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5616 : ℕ :=
  consChunk 288 0x800000000000000011a6865080000000000000003a0a469b7fffffffffffffff45404ff9 <|
  consChunk 288 0x80000000000000000a26688e7fffffffffffffffef6a71cc7fffffffffffffffed8864d9 <|
  consChunk 288 0x7ffffffffffffffffa63e89a80000000000000000834d1a07ffffffffffffffff77d2b16 <|
  consChunk 288 0x8000000000000000031b7aa47ffffffffffffffffd23b2c78000000000000000066babc3 <|
  consChunk 288 0x7ffffffffffffffffda773967ffffffffffffffffd9e1def8000000000000000030efd17 <|
  consChunk 288 0x7fffffffffffffffff4c066c800000000000000002d35ff280000000000000000017b566 <|
  consChunk 288 0x7fffffffffffffffff7be4fa800000000000000001a447737ffffffffffffffffea60244 <|
  consChunk 288 0x7ffffffffffffffffed36da47fffffffffffffffffa50fd07ffffffffffffffffe355f82 <|
  consChunk 288 0x800000000000fa2b9794dc4e80000000002d9d4dde2eab337fffffffffffffffffefa1f6 <|
  consChunk 288 0x80000000000001c37ebf542d80000000000004d4ef7a71ed8000000000000de71141e2d4 <|
  consChunk 288 0x80000000000003ffbd39b0468000000000000003ec9ae2de80000000000000a213840d41 <|
  consChunk 288 0x80000000000000152b3cf875800000000000001bfa115af7800000000000006707e69791 <|
  consChunk 288 0x80000000000000001d252d278000000000000002089bd2798000000000000001d5056fca <|
  consChunk 288 0x800000000000000078a52f7d8000000000000000b701c5e48000000000000001ca3abb57 <|
  consChunk 288 0x8000000000000000058084508000000000000002cd7ec0f7800000000000000018939b39 <|
  consChunk 288 0x8000000000000000b6de635d8000000000000000386c39e38000000000000003098109a9 <|
  consChunk 288 0x800000000000000007d6cc9d800000000000000076eaa5878000000000000000f85a8d31 <|
  0x800000000000679b31fbd0c380000000000015b58986995180000000000000001072d1a7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5616` pass. -/
theorem node5616_first : firstCheck 5616 node5616 = true := by
  cega

/-- The fields `13` to `24` of the node `5616` pass. -/
theorem node5616_second : fieldsCheck 13 12 5616 node5616 = true := by
  cega

/-- The stored value of the node `5617`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5617 : ℕ :=
  consChunk 288 0x8000000000000000113617dc800000000000000038e806847fffffffffffffff48788d5b <|
  consChunk 288 0x800000000000000009dd44d07fffffffffffffffefd0a7537fffffffffffffffedf9b203 <|
  consChunk 288 0x7ffffffffffffffffa94956b8000000000000000080883507ffffffffffffffff7bbda06 <|
  consChunk 288 0x800000000000000003033d2c7ffffffffffffffffd4170c28000000000000000063a796e <|
  consChunk 288 0x7ffffffffffffffffdbe428b7ffffffffffffffffda7cb83800000000000000002f2ebbe <|
  consChunk 288 0x7fffffffffffffffff58a6d2800000000000000002c03e8b8000000000000000001d1c8a <|
  consChunk 288 0x7fffffffffffffffff78fb328000000000000000019483177ffffffffffffffffeab5bc1 <|
  consChunk 288 0x7ffffffffffffffffedabd667fffffffffffffffffa171487ffffffffffffffffe41cced <|
  consChunk 288 0x800000000000f87aa2bb2f3880000000002d500016f81d1c7ffffffffffffffffff426e2 <|
  consChunk 288 0x80000000000001c0ba0e254e80000000000004cc767b0ee08000000000000dd0ab2e9427 <|
  consChunk 288 0x80000000000003f90653345d8000000000000003f8924a1e80000000000000a109b01abb <|
  consChunk 288 0x800000000000001510c7f558800000000000001bd4f230288000000000000066694bf84e <|
  consChunk 288 0x80000000000000001cac928b80000000000000020a5c07268000000000000001d47fc0b1 <|
  consChunk 288 0x8000000000000000793d6c698000000000000000b72560918000000000000001cbe41759 <|
  consChunk 288 0x8000000000000000077c166a8000000000000002c7c7d7cb80000000000000001a9d30aa <|
  consChunk 288 0x8000000000000000b5dc6e9f800000000000000038bdabde800000000000000305fd3487 <|
  consChunk 288 0x800000000000000007b5032580000000000000007649a7268000000000000000f6a1380d <|
  0x8000000000006769a30c7dd6800000000000159fe46203d08000000000000000105f931c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5617` pass. -/
theorem node5617_first : firstCheck 5617 node5617 = true := by
  cega

/-- The fields `13` to `24` of the node `5617` pass. -/
theorem node5617_second : fieldsCheck 13 12 5617 node5617 = true := by
  cega

/-- The stored value of the node `5618`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5618 : ℕ :=
  consChunk 288 0x800000000000000010ded1a8800000000000000037e227a67fffffffffffffff4b8e4705 <|
  consChunk 288 0x800000000000000009a7d51f7ffffffffffffffff021aec07fffffffffffffffee54222c <|
  consChunk 288 0x7ffffffffffffffffab503fb800000000000000007e2b2a87ffffffffffffffff7e916ac <|
  consChunk 288 0x800000000000000002f24a7e7ffffffffffffffffd53ae9b80000000000000000617b0d0 <|
  consChunk 288 0x7ffffffffffffffffdcca9b77ffffffffffffffffdb1b394800000000000000002e0b880 <|
  consChunk 288 0x7fffffffffffffffff5efd6f800000000000000002b1d1c48000000000000000001eb9a1 <|
  consChunk 288 0x7fffffffffffffffff7962d88000000000000000018a7f137ffffffffffffffffeb0f11f <|
  consChunk 288 0x7ffffffffffffffffee087ff7fffffffffffffffffa12ae17ffffffffffffffffe4b0f32 <|
  consChunk 288 0x800000000000f6cbb8594c0080000000002d031ea8390e6c7ffffffffffffffffff5e7a2 <|
  consChunk 288 0x80000000000001bdddbaa72980000000000004c3e218a9e08000000000000dba35d88d3f <|
  consChunk 288 0x80000000000003f254b2cf8d8000000000000003f2d3b685800000000000009fe8c89dda <|
  consChunk 288 0x8000000000000014ef75e68d800000000000001ba5543c3a8000000000000065bc676333 <|
  consChunk 288 0x80000000000000001c139c7b8000000000000002076642278000000000000001d1632593 <|
  consChunk 288 0x800000000000000078611fa58000000000000000b6d130ad8000000000000001c9f7c6f9 <|
  consChunk 288 0x800000000000000007c7e0458000000000000002c1e924b280000000000000001af9fdfb <|
  consChunk 288 0x8000000000000000b47785f08000000000000000383776e2800000000000000302270819 <|
  consChunk 288 0x80000000000000000793be068000000000000000756cdc668000000000000000f4853b95 <|
  0x8000000000006738108b5758800000000000158a4a2964778000000000000000104c64f3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5618` pass. -/
theorem node5618_first : firstCheck 5618 node5618 = true := by
  cega

/-- The fields `13` to `24` of the node `5618` pass. -/
theorem node5618_second : fieldsCheck 13 12 5618 node5618 = true := by
  cega

/-- The stored value of the node `5619`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5619 : ℕ :=
  consChunk 288 0x800000000000000010a2dd53800000000000000036fae1827fffffffffffffff4e7f8d43 <|
  consChunk 288 0x80000000000000000987d14b7ffffffffffffffff05bb8817fffffffffffffffee95bcfc <|
  consChunk 288 0x7ffffffffffffffffac3c895800000000000000007c3ea7b7ffffffffffffffff8035a5a <|
  consChunk 288 0x800000000000000002e9427b7ffffffffffffffffd5968a78000000000000000060495dd <|
  consChunk 288 0x7ffffffffffffffffdd1eb287ffffffffffffffffdbbdeb2800000000000000002d94391 <|
  consChunk 288 0x7fffffffffffffffff5e7b16800000000000000002a881a68000000000000000001c3858 <|
  consChunk 288 0x7fffffffffffffffff7d66af80000000000000000186be617ffffffffffffffffeb6c906 <|
  consChunk 288 0x7ffffffffffffffffee4aabe7fffffffffffffffffa488eb7ffffffffffffffffe50df73 <|
  consChunk 288 0x800000000000f51e432319bc80000000002cb6b1b9781b857ffffffffffffffffff4a52a <|
  consChunk 288 0x80000000000001baf8ef7b6780000000000004bb20d4272f8000000000000da3e3b2fa74 <|
  consChunk 288 0x80000000000003ebae52f84c8000000000000003da5b191f800000000000009eaa89bdf1 <|
  consChunk 288 0x8000000000000014c4d58448800000000000001b6c73dbf38000000000000064fb9e2379 <|
  consChunk 288 0x80000000000000001b71bebd8000000000000001ff6721c58000000000000001cb9892bd <|
  consChunk 288 0x8000000000000000764c08308000000000000000b5a7d7b38000000000000001c3a8ee4d <|
  consChunk 288 0x80000000000000000632ee2d8000000000000002bc0846128000000000000000193577f2 <|
  consChunk 288 0x8000000000000000b28c4d2080000000000000003715b19f8000000000000002fd9b0eb8 <|
  consChunk 288 0x80000000000000000772fb578000000000000000743b30f28000000000000000f22fa271 <|
  0x8000000000006706aa017c7b8000000000001574ce33e227800000000000000010393863

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5619` pass. -/
theorem node5619_first : firstCheck 5619 node5619 = true := by
  cega

/-- The fields `13` to `24` of the node `5619` pass. -/
theorem node5619_second : fieldsCheck 13 12 5619 node5619 = true := by
  cega

/-- The stored value of the node `5620`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5620 : ℕ :=
  consChunk 288 0x8000000000000000107eaf558000000000000000362e98427fffffffffffffff514fe003 <|
  consChunk 288 0x8000000000000000097a6b677ffffffffffffffff081bbad7fffffffffffffffeec1afb3 <|
  consChunk 288 0x7ffffffffffffffffac33c03800000000000000007ab4a687ffffffffffffffff80d21ae <|
  consChunk 288 0x800000000000000002e716d77ffffffffffffffffd544aaf800000000000000005ff194b <|
  consChunk 288 0x7ffffffffffffffffdcf3e897ffffffffffffffffdc63e3c800000000000000002db2109 <|
  consChunk 288 0x7fffffffffffffffff580be4800000000000000002a3a35a800000000000000000162a46 <|
  consChunk 288 0x7fffffffffffffffff848668800000000000000001886c9f7ffffffffffffffffebcd6bf <|
  consChunk 288 0x7ffffffffffffffffee75b0e7fffffffffffffffffab0b557ffffffffffffffffe53b080 <|
  consChunk 288 0x800000000000f3720a4cb91880000000002c6abfe2af24687ffffffffffffffffff0c82a <|
  consChunk 288 0x80000000000001b82d17bc2b80000000000004b241dca1c58000000000000d8dfc83a5c7 <|
  consChunk 288 0x80000000000003e519eba61a8000000000000003bd0bf640800000000000009d5dc2365d <|
  consChunk 288 0x8000000000000014952d4334800000000000001b34b495ce80000000000000642f5df443 <|
  consChunk 288 0x80000000000000001ae781738000000000000001f67847c58000000000000001c5683765 <|
  consChunk 288 0x8000000000000000744cd4838000000000000000b3f17d3c8000000000000001bb949d24 <|
  consChunk 288 0x8000000000000000041ba0ac8000000000000002b65655a6800000000000000016a5e308 <|
  consChunk 288 0x8000000000000000b07216918000000000000000361d3abd8000000000000002f87a6e66 <|
  consChunk 288 0x80000000000000000752b938800000000000000072ecfdd48000000000000000eff88642 <|
  0x80000000000066d5aa23dc82800000000000155f878dd1b380000000000000001025fc07

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5620` pass. -/
theorem node5620_first : firstCheck 5620 node5620 = true := by
  cega

/-- The fields `13` to `24` of the node `5620` pass. -/
theorem node5620_second : fieldsCheck 13 12 5620 node5620 = true := by
  cega

/-- The stored value of the node `5621`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5621 : ℕ :=
  consChunk 288 0x80000000000000001069e30b80000000000000003574ba977fffffffffffffff54075e18 <|
  consChunk 288 0x80000000000000000978fe0f7ffffffffffffffff09abe077fffffffffffffffeedf87fc <|
  consChunk 288 0x7ffffffffffffffffab8e9a080000000000000000796bd217ffffffffffffffff80c51f9 <|
  consChunk 288 0x800000000000000002e94ca67ffffffffffffffffd4847fa8000000000000000060258b0 <|
  consChunk 288 0x7ffffffffffffffffdc7855e7ffffffffffffffffdd0b011800000000000000002e2f15e <|
  consChunk 288 0x7fffffffffffffffff4dddd1800000000000000002a1a29d8000000000000000000de384 <|
  consChunk 288 0x7fffffffffffffffff8d95d98000000000000000018d91b77ffffffffffffffffec2fd5c <|
  consChunk 288 0x7ffffffffffffffffee919807fffffffffffffffffb384d87ffffffffffffffffe5492f7 <|
  consChunk 288 0x800000000000f1c71dd9d70f80000000002c1f4c8e67d2757fffffffffffffffffeb4799 <|
  consChunk 288 0x80000000000001b5978583f880000000000004a95e3329d08000000000000d78b4662a8b <|
  consChunk 288 0x80000000000003de9c6eab748000000000000003ab8dc65e800000000000009c1671c3ba <|
  consChunk 288 0x8000000000000014672c5af0800000000000001b09fb29a2800000000000006364c927b5 <|
  consChunk 288 0x80000000000000001a84b3728000000000000001f1e243c38000000000000001c1b5ca0b <|
  consChunk 288 0x800000000000000073b70e6b8000000000000000b254a8968000000000000001b56841c7 <|
  consChunk 288 0x8000000000000000034a7fa88000000000000002b0eb798e80000000000000001555673b <|
  consChunk 288 0x8000000000000000aebddedb800000000000000035fb45018000000000000002f33b8e34 <|
  consChunk 288 0x80000000000000000732f5ce800000000000000071e37abe8000000000000000ee196df6 <|
  0x80000000000066a4ab7b86da800000000000154a4d19bdd080000000000000001012cec3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5621` pass. -/
theorem node5621_first : firstCheck 5621 node5621 = true := by
  cega

/-- The fields `13` to `24` of the node `5621` pass. -/
theorem node5621_second : fieldsCheck 13 12 5621 node5621 = true := by
  cega

/-- The stored value of the node `5622`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5622 : ℕ :=
  consChunk 288 0x80000000000000001059200a800000000000000034c1aefe7fffffffffffffff56b0f796 <|
  consChunk 288 0x8000000000000000097a8ce17ffffffffffffffff0b03e0e7fffffffffffffffeef97f4e <|
  consChunk 288 0x7ffffffffffffffffaac4e888000000000000000078370ad7ffffffffffffffff808e42a <|
  consChunk 288 0x800000000000000002ec8bd27ffffffffffffffffd3ab69f80000000000000000607b916 <|
  consChunk 288 0x7ffffffffffffffffdbea4437ffffffffffffffffddb0663800000000000000002ec24a0 <|
  consChunk 288 0x7fffffffffffffffff42e27b800000000000000002a05d15800000000000000000052dcc <|
  consChunk 288 0x7fffffffffffffffff9700e28000000000000000019383d67ffffffffffffffffec91657 <|
  consChunk 288 0x7ffffffffffffffffeea94bc7fffffffffffffffffbc5f217ffffffffffffffffe54f7a5 <|
  consChunk 288 0x800000000000f01db5a4879c80000000002bd4570eff79907fffffffffffffffffe570cf <|
  consChunk 288 0x80000000000001b33b542c5780000000000004a07fcaba028000000000000d64086eb42a <|
  consChunk 288 0x80000000000003d836b59e858000000000000003ab2ba1ba800000000000009adb921c52 <|
  consChunk 288 0x80000000000000143e0fb973800000000000001af046e61b8000000000000062a1cdb1ca <|
  consChunk 288 0x80000000000000001a3c20788000000000000001f3cd9c218000000000000001c1ad1836 <|
  consChunk 288 0x800000000000000074cbcf0a8000000000000000b1463c898000000000000001b2bfb875 <|
  consChunk 288 0x80000000000000000475d0c48000000000000002abb60a878000000000000000165411ef <|
  consChunk 288 0x8000000000000000adcdd0cc800000000000000036b5fa778000000000000002ee3d9b87 <|
  consChunk 288 0x80000000000000000713af488000000000000000715af1a68000000000000000ec7aceb9 <|
  0x8000000000006673938469fb8000000000001535141bc31280000000000000000fffb8b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5622` pass. -/
theorem node5622_first : firstCheck 5622 node5622 = true := by
  cega

/-- The fields `13` to `24` of the node `5622` pass. -/
theorem node5622_second : fieldsCheck 13 12 5622 node5622 = true := by
  cega

/-- The stored value of the node `5623`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5623 : ℕ :=
  consChunk 288 0x800000000000000010409b0e8000000000000000340960ff7fffffffffffffff59580b7c <|
  consChunk 288 0x80000000000000000975c04d7ffffffffffffffff0cc1ab67fffffffffffffffef1a3967 <|
  consChunk 288 0x7ffffffffffffffffaa532458000000000000000076e759a7ffffffffffffffff80b2238 <|
  consChunk 288 0x800000000000000002ed5c157ffffffffffffffffd3121d4800000000000000006085c5c <|
  consChunk 288 0x7ffffffffffffffffdb8a6d67ffffffffffffffffde511f7800000000000000002f1fc6e <|
  consChunk 288 0x7fffffffffffffffff3a28ae8000000000000000029d9ae37ffffffffffffffffffde356 <|
  consChunk 288 0x7fffffffffffffffff9f24b8800000000000000001977e0b7ffffffffffffffffecefa1d <|
  consChunk 288 0x7ffffffffffffffffeec82fa7fffffffffffffffffc3f49c7ffffffffffffffffe565e25 <|
  consChunk 288 0x800000000000ee7620561d9f80000000002b89daaa391b1b7fffffffffffffffffe09de9 <|
  consChunk 288 0x80000000000001b0fd5fcc1680000000000004979bd8661f8000000000000d4fbca9b6ef <|
  consChunk 288 0x80000000000003d1e4f0fec48000000000000003b16d62d18000000000000099a1daac5f <|
  consChunk 288 0x8000000000000014171de32d800000000000001ae036660e8000000000000061e0a8c66e <|
  consChunk 288 0x800000000000000019eeb9098000000000000001f96ddc4c8000000000000001c3c6dd16 <|
  consChunk 288 0x8000000000000000767f32ec8000000000000000b0a8acd78000000000000001b1d49918 <|
  consChunk 288 0x800000000000000006a83d618000000000000002a68a7c69800000000000000018d536ca <|
  consChunk 288 0x8000000000000000ad7c2c19800000000000000037a4627b8000000000000002e97a7b5a <|
  consChunk 288 0x800000000000000006f4e3e08000000000000000713777cb8000000000000000eac6c389 <|
  0x80000000000066425833de0a800000000000151fd8aa614680000000000000000fecbca9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5623` pass. -/
theorem node5623_first : firstCheck 5623 node5623 = true := by
  cega

/-- The fields `13` to `24` of the node `5623` pass. -/
theorem node5623_second : fieldsCheck 13 12 5623 node5623 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
