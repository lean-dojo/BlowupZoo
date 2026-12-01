/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0720
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5856` to `5863` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5856` to `5863`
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

* `node5856` to `node5863`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5856_first`, `_second` to `node5863_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5856`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5856 : ℕ :=
  consChunk 288 0x8000000000000000000b7d088000000000000000002d56287fffffffffffffffff51d225 <|
  consChunk 288 0x8000000000000000000578fc7ffffffffffffffffff4c65b7ffffffffffffffffff3eb4d <|
  consChunk 288 0x7ffffffffffffffffffe2ed48000000000000000000652bb7ffffffffffffffffffb5fff <|
  consChunk 288 0x8000000000000000000170bd7fffffffffffffffffff81f7800000000000000000032341 <|
  consChunk 288 0x7fffffffffffffffffff68537ffffffffffffffffffdd18080000000000000000000fe67 <|
  consChunk 288 0x80000000000000000000887d80000000000000000001aaf380000000000000000000cca5 <|
  consChunk 288 0x7ffffffffffffffffffee63b800000000000000000007b5e7ffffffffffffffffffec051 <|
  consChunk 288 0x7fffffffffffffffffff3bae7fffffffffffffffffff1b0c7ffffffffffffffffffeffb7 <|
  consChunk 288 0x8000000000001f6e8aba50e4800000000005d8206b4df399800000000000000000007a27 <|
  consChunk 288 0x800000000000003e5cf258cb80000000000000945e4cf45d80000000000001ddf6794be6 <|
  consChunk 288 0x8000000000000084fb09cfb38000000000000000642d986180000000000000128023f18e <|
  consChunk 288 0x80000000000000026ecfbbca80000000000000040f5097a5800000000000000c1cbc43d3 <|
  consChunk 288 0x800000000000000001703d0380000000000000005a59886d800000000000000049dd4ea7 <|
  consChunk 288 0x800000000000000017c749fe8000000000000000195e5de2800000000000000030e9bc5a <|
  consChunk 288 0x800000000000000003e65a95800000000000000051e6b081800000000000000006f15e44 <|
  consChunk 288 0x8000000000000000176b6e3880000000000000000b829464800000000000000066b79602 <|
  consChunk 288 0x8000000000000000000700e180000000000000000f8f8a5680000000000000001b7dfa5c <|
  0x8000000000003badd892ac6b80000000000007000f42565780000000000000000309d218

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5856` pass. -/
theorem node5856_first : firstCheck 5856 node5856 = true := by
  cega

/-- The fields `13` to `24` of the node `5856` pass. -/
theorem node5856_second : fieldsCheck 13 12 5856 node5856 = true := by
  cega

/-- The stored value of the node `5857`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5857 : ℕ :=
  consChunk 288 0x80000000000000000009447780000000000000000029d2577fffffffffffffffff599c15 <|
  consChunk 288 0x80000000000000000003d7477ffffffffffffffffff6b0c17ffffffffffffffffff5fea5 <|
  consChunk 288 0x7fffffffffffffffffff71f480000000000000000005a5937ffffffffffffffffffccf86 <|
  consChunk 288 0x80000000000000000000db57800000000000000000005fc980000000000000000001f87a <|
  consChunk 288 0x800000000000000000000c6b7ffffffffffffffffffdde86800000000000000000003b14 <|
  consChunk 288 0x80000000000000000000fba180000000000000000001446f800000000000000000010dc8 <|
  consChunk 288 0x7ffffffffffffffffffeb04b800000000000000000000a657ffffffffffffffffffec611 <|
  consChunk 288 0x7fffffffffffffffffff5f0c7ffffffffffffffffffee2fd7fffffffffffffffffff43f6 <|
  consChunk 288 0x8000000000001f09214f7ef6800000000005c55c18b155b180000000000000000000aacc <|
  consChunk 288 0x800000000000003dbe5adaaa8000000000000092962ff65480000000000001d84c8d0dd7 <|
  consChunk 288 0x800000000000008357765e2d800000000000000076baabf380000000000000125a639afc <|
  consChunk 288 0x80000000000000026e4a60228000000000000004112f0155800000000000000c03b822dd <|
  consChunk 288 0x8000000000000000018220ec80000000000000005f8fc9cc80000000000000004c697a93 <|
  consChunk 288 0x80000000000000001925983a800000000000000019b97b028000000000000000348304f9 <|
  consChunk 288 0x800000000000000005f67f66800000000000000050fe425d80000000000000000933b6eb <|
  consChunk 288 0x800000000000000017cb943580000000000000000c3f2e9e800000000000000065d85ee2 <|
  consChunk 288 0x80000000000000000006c08080000000000000000fcf607180000000000000001b6ca921 <|
  0x8000000000003b7c7ed3617780000000000006f45c4fdbf680000000000000000300dc4d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5857` pass. -/
theorem node5857_first : firstCheck 5857 node5857 = true := by
  cega

/-- The fields `13` to `24` of the node `5857` pass. -/
theorem node5857_second : fieldsCheck 13 12 5857 node5857 = true := by
  cega

/-- The stored value of the node `5858`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5858 : ℕ :=
  consChunk 288 0x80000000000000000008923e80000000000000000027e6057fffffffffffffffff5fc647 <|
  consChunk 288 0x8000000000000000000369787ffffffffffffffffff754817ffffffffffffffffff6b1e5 <|
  consChunk 288 0x7fffffffffffffffffffb56d800000000000000000055a387ffffffffffffffffffd2e26 <|
  consChunk 288 0x80000000000000000000b8548000000000000000000087eb80000000000000000001afab <|
  consChunk 288 0x800000000000000000002bd67ffffffffffffffffffdf0d6800000000000000000001373 <|
  consChunk 288 0x800000000000000000010ab180000000000000000001271f80000000000000000001125e <|
  consChunk 288 0x7ffffffffffffffffffeafa77ffffffffffffffffffff44b7ffffffffffffffffffed054 <|
  consChunk 288 0x7fffffffffffffffffff6aa97ffffffffffffffffffee0a07fffffffffffffffffff56d2 <|
  consChunk 288 0x8000000000001ea4e185a9c2800000000005b2b3b4d7759180000000000000000000af68 <|
  consChunk 288 0x800000000000003cf3fe60078000000000000090bfddcb4280000000000001d24b36b079 <|
  consChunk 288 0x8000000000000081adda492b80000000000000007689273f80000000000000122172ecac <|
  consChunk 288 0x800000000000000267b9c543800000000000000404b4f7cf800000000000000bdf507110 <|
  consChunk 288 0x80000000000000000172e07180000000000000005efc1d0080000000000000004bc0912e <|
  consChunk 288 0x800000000000000018cdee8a8000000000000000199ea7478000000000000000346a0563 <|
  consChunk 288 0x8000000000000000061c666580000000000000004fe83de68000000000000000097c307f <|
  consChunk 288 0x800000000000000017a47d3780000000000000000c052c9c800000000000000064bec5af <|
  consChunk 288 0x80000000000000000006821580000000000000000fb637cf80000000000000001afcee2d <|
  0x8000000000003b4ad6b5bd2880000000000006e8a2dd7ae4800000000000000002f7f7f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5858` pass. -/
theorem node5858_first : firstCheck 5858 node5858 = true := by
  cega

/-- The fields `13` to `24` of the node `5858` pass. -/
theorem node5858_second : fieldsCheck 13 12 5858 node5858 = true := by
  cega

/-- The stored value of the node `5859`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5859 : ℕ :=
  consChunk 288 0x800000000000000000095f57800000000000000000278a357fffffffffffffffff64585d <|
  consChunk 288 0x800000000000000000042a157ffffffffffffffffff6b7677ffffffffffffffffff60b2e <|
  consChunk 288 0x7ffffffffffffffffffefddf800000000000000000056efe7ffffffffffffffffffc80ae <|
  consChunk 288 0x8000000000000000000105917ffffffffffffffffffffd9d8000000000000000000244db <|
  consChunk 288 0x7fffffffffffffffffffc8f17ffffffffffffffffffe085d8000000000000000000084cb <|
  consChunk 288 0x80000000000000000000b7788000000000000000000151b380000000000000000000db90 <|
  consChunk 288 0x7ffffffffffffffffffee34f8000000000000000000037787ffffffffffffffffffedf05 <|
  consChunk 288 0x7fffffffffffffffffff5eec7fffffffffffffffffff12fa7fffffffffffffffffff392a <|
  consChunk 288 0x8000000000001e41d7ef1103800000000005a02b57fe67188000000000000000000088c3 <|
  consChunk 288 0x800000000000003bffd0c5b7800000000000008edbed4f7280000000000001cbfa474d8f <|
  consChunk 288 0x800000000000007ffeecfe6f80000000000000006339b2fd8000000000000011d4fbb777 <|
  consChunk 288 0x80000000000000025a7ca1158000000000000003e9680481800000000000000bae9b1d4b <|
  consChunk 288 0x8000000000000000014bfbab8000000000000000583608e6800000000000000047ad7836 <|
  consChunk 288 0x800000000000000016cd8d5b800000000000000018e7260c800000000000000030504cd2 <|
  consChunk 288 0x80000000000000000437e29480000000000000004eb27f39800000000000000007840ac0 <|
  consChunk 288 0x800000000000000016d93bbb80000000000000000ae960f58000000000000000634a4c25 <|
  consChunk 288 0x80000000000000000006459380000000000000000f30830880000000000000001a443e6d <|
  0x8000000000003b18f5d4c95180000000000006dce6e37b2f800000000000000002ef2312

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5859` pass. -/
theorem node5859_first : firstCheck 5859 node5859 = true := by
  cega

/-- The fields `13` to `24` of the node `5859` pass. -/
theorem node5859_second : fieldsCheck 13 12 5859 node5859 = true := by
  cega

/-- The stored value of the node `5860`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5860 : ℕ :=
  consChunk 288 0x8000000000000000000b534a8000000000000000002864d27fffffffffffffffff67a79e <|
  consChunk 288 0x80000000000000000005d32d7ffffffffffffffffff523577ffffffffffffffffff45a04 <|
  consChunk 288 0x7ffffffffffffffffffd859280000000000000000005cdfc7ffffffffffffffffffb0517 <|
  consChunk 288 0x80000000000000000001a8f47ffffffffffffffffffeea528000000000000000000384b2 <|
  consChunk 288 0x7fffffffffffffffffff01fa7ffffffffffffffffffe23c6800000000000000000016bac <|
  consChunk 288 0x8000000000000000000018d580000000000000000001b38d80000000000000000000774b <|
  consChunk 288 0x7fffffffffffffffffff3f0080000000000000000000bf3a7ffffffffffffffffffef108 <|
  consChunk 288 0x7fffffffffffffffffff41337fffffffffffffffffff6db67ffffffffffffffffffef630 <|
  consChunk 288 0x8000000000001de016f9a7858000000000058dc7c09f329d8000000000000000000040ef <|
  consChunk 288 0x800000000000003afffb8751800000000000008d05b718ae80000000000001c592ff3d96 <|
  consChunk 288 0x800000000000007e4eb3db0480000000000000004cb5ea8480000000000000118921e911 <|
  consChunk 288 0x80000000000000024c525db48000000000000003c9c6a50a800000000000000b7db117dc <|
  consChunk 288 0x8000000000000000012a0f4480000000000000004fb564898000000000000000429f6300 <|
  consChunk 288 0x800000000000000014821d1f800000000000000017fe07e280000000000000002b627f87 <|
  consChunk 288 0x800000000000000001d6798880000000000000004d84eab9800000000000000004d88d5d <|
  consChunk 288 0x800000000000000015c7e837800000000000000009b48e94800000000000000061c33c94 <|
  consChunk 288 0x800000000000000000060aec80000000000000000e7ce7b18000000000000000199c7030 <|
  0x8000000000003ae756d981fd80000000000006d1446fba8c800000000000000002e651cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5860` pass. -/
theorem node5860_first : firstCheck 5860 node5860 = true := by
  cega

/-- The fields `13` to `24` of the node `5860` pass. -/
theorem node5860_second : fieldsCheck 13 12 5860 node5860 = true := by
  cega

/-- The stored value of the node `5861`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5861 : ℕ :=
  consChunk 288 0x8000000000000000000dda2c80000000000000000029df0e7fffffffffffffffff6a4201 <|
  consChunk 288 0x80000000000000000007efc07ffffffffffffffffff313e67ffffffffffffffffff2238b <|
  consChunk 288 0x7ffffffffffffffffffbadf48000000000000000000652837ffffffffffffffffff9231b <|
  consChunk 288 0x8000000000000000000276eb7ffffffffffffffffffd935e800000000000000000051940 <|
  consChunk 288 0x7ffffffffffffffffffe09897ffffffffffffffffffe40d6800000000000000000028cc3 <|
  consChunk 288 0x7fffffffffffffffffff550d8000000000000000000230e47ffffffffffffffffffffcc6 <|
  consChunk 288 0x7fffffffffffffffffffae408000000000000000000168ec7fffffffffffffffffff0484 <|
  consChunk 288 0x7fffffffffffffffffff1a7c7fffffffffffffffffffdc387ffffffffffffffffffea0a4 <|
  consChunk 288 0x8000000000001d7f95aaed928000000000057b8d2849f89b7fffffffffffffffffffe8c8 <|
  consChunk 288 0x800000000000003a183eec3f800000000000008b595e001180000000000001bf58daef4f <|
  consChunk 288 0x800000000000007ca26b48ae800000000000000045e91e07800000000000001154c1c7f4 <|
  consChunk 288 0x8000000000000002445efb628000000000000003b303ce5c800000000000000b5af20533 <|
  consChunk 288 0x80000000000000000125515a80000000000000004b340ed880000000000000003fb50c0c <|
  consChunk 288 0x8000000000000000137db29b8000000000000000178348718000000000000000299ca2a1 <|
  consChunk 288 0x800000000000000000eb8d7a80000000000000004c81173c80000000000000000395214f <|
  consChunk 288 0x800000000000000014ff37408000000000000000093fb99180000000000000006097ddf5 <|
  consChunk 288 0x80000000000000000005d21580000000000000000dfa694380000000000000001957fc96 <|
  0x8000000000003ab61de3019880000000000006c5c3b2d8e3800000000000000002dd80db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5861` pass. -/
theorem node5861_first : firstCheck 5861 node5861 = true := by
  cega

/-- The fields `13` to `24` of the node `5861` pass. -/
theorem node5861_second : fieldsCheck 13 12 5861 node5861 = true := by
  cega

/-- The stored value of the node `5862`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5862 : ℕ :=
  consChunk 288 0x8000000000000000001046b48000000000000000002b48117fffffffffffffffff6ccdb6 <|
  consChunk 288 0x80000000000000000009f6b57ffffffffffffffffff119e97ffffffffffffffffff003d9 <|
  consChunk 288 0x7ffffffffffffffffff9e92980000000000000000006d18f7ffffffffffffffffff7544c <|
  consChunk 288 0x800000000000000000033c7a7ffffffffffffffffffc49fa800000000000000000069dc8 <|
  consChunk 288 0x7ffffffffffffffffffd1aea7ffffffffffffffffffe5ced80000000000000000003a281 <|
  consChunk 288 0x7ffffffffffffffffffe98f380000000000000000002a92c7fffffffffffffffffff872f <|
  consChunk 288 0x800000000000000000001918800000000000000000020bf47fffffffffffffffffff1750 <|
  consChunk 288 0x7ffffffffffffffffffef5528000000000000000000046617ffffffffffffffffffe4e80 <|
  consChunk 288 0x8000000000001d2011ba038f800000000005697e34f927787fffffffffffffffffff940d <|
  consChunk 288 0x800000000000003957cf023a8000000000000089d738236d80000000000001b96d8f3966 <|
  consChunk 288 0x800000000000007afdef7dde800000000000000054e9e26b80000000000000113cd2e08f <|
  consChunk 288 0x800000000000000244e8e0a28000000000000003aab9c18c800000000000000b4a00ed43 <|
  consChunk 288 0x8000000000000000013dc09380000000000000004d0f36488000000000000000403df788 <|
  consChunk 288 0x800000000000000014419ab5800000000000000017c0cb9080000000000000002c6c78e5 <|
  consChunk 288 0x80000000000000000234aad380000000000000004ba76820800000000000000004a955fc <|
  consChunk 288 0x800000000000000014cdfd04800000000000000009c3fe7480000000000000005ff5e390 <|
  consChunk 288 0x800000000000000000059b0080000000000000000ddd191a8000000000000000197b05ba <|
  0x8000000000003a8483206f7a80000000000006ba36a6dd68800000000000000002d4c3d5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5862` pass. -/
theorem node5862_first : firstCheck 5862 node5862 = true := by
  cega

/-- The fields `13` to `24` of the node `5862` pass. -/
theorem node5862_second : fieldsCheck 13 12 5862 node5862 = true := by
  cega

/-- The stored value of the node `5863`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5863 : ℕ :=
  consChunk 288 0x80000000000000000011f88c8000000000000000002bfc0c7fffffffffffffffff6fe4a5 <|
  consChunk 288 0x8000000000000000000b69287fffffffffffffffffefbb6b7fffffffffffffffffee8b72 <|
  consChunk 288 0x7ffffffffffffffffff8a0c68000000000000000000723457ffffffffffffffffff60932 <|
  consChunk 288 0x80000000000000000003ca7a7ffffffffffffffffffb595180000000000000000007b50d <|
  consChunk 288 0x7ffffffffffffffffffc6cfa7ffffffffffffffffffe759a800000000000000000046c83 <|
  consChunk 288 0x7ffffffffffffffffffe0e0680000000000000000002fe457fffffffffffffffffff2fa1 <|
  consChunk 288 0x8000000000000000000069618000000000000000000282b97fffffffffffffffffff276c <|
  consChunk 288 0x7ffffffffffffffffffedb778000000000000000000095de7ffffffffffffffffffe141b <|
  consChunk 288 0x8000000000001cc115aefa1b800000000005579b593abb227fffffffffffffffffff5508 <|
  consChunk 288 0x8000000000000038b07e632d80000000000000885d5677f880000000000001b3c1f240d2 <|
  consChunk 288 0x80000000000000796266c91880000000000000006db1655180000000000000112e518a54 <|
  consChunk 288 0x8000000000000002490ef57d8000000000000003aaf2f6c8800000000000000b3f764eed <|
  consChunk 288 0x8000000000000000015b4b72800000000000000052723b37800000000000000042bc57d8 <|
  consChunk 288 0x800000000000000015daae1b800000000000000018658afe8000000000000000316d3816 <|
  consChunk 288 0x8000000000000000049d923280000000000000004ad78c0480000000000000000716f022 <|
  consChunk 288 0x8000000000000000150859e580000000000000000aae85fb80000000000000005f975393 <|
  consChunk 288 0x8000000000000000000565a380000000000000000e06cf81800000000000000019b43bf6 <|
  0x8000000000003a526d65529680000000000006ae97d5cbf7800000000000000002cc1cc9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5863` pass. -/
theorem node5863_first : firstCheck 5863 node5863 = true := by
  cega

/-- The fields `13` to `24` of the node `5863` pass. -/
theorem node5863_second : fieldsCheck 13 12 5863 node5863 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
