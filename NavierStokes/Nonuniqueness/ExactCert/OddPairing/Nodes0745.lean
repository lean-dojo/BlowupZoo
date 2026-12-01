/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0733
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5960` to `5967` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5960` to `5967`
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

* `node5960` to `node5967`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5960_first`, `_second` to `node5967_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5960`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5960 : ℕ :=
  consChunk 288 0x8000000000000000000042198000000000000000000001847ffffffffffffffffffd7190 <|
  consChunk 288 0x8000000000000000000022c77fffffffffffffffffffcdde7fffffffffffffffffffdc05 <|
  consChunk 288 0x7fffffffffffffffffffe6ca8000000000000000000017327fffffffffffffffffffdd2f <|
  consChunk 288 0x800000000000000000000de47fffffffffffffffffffebfc800000000000000000001ca3 <|
  consChunk 288 0x7ffffffffffffffffffff0c07fffffffffffffffffffff63800000000000000000001303 <|
  consChunk 288 0x7ffffffffffffffffffff51580000000000000000000094d7ffffffffffffffffffffa0f <|
  consChunk 288 0x8000000000000000000004ae800000000000000000000b26800000000000000000000036 <|
  consChunk 288 0x7ffffffffffffffffffffd278000000000000000000006137ffffffffffffffffffffa04 <|
  consChunk 288 0x800000000000045c6b499171800000000000cf54877b9fa77ffffffffffffffffffffb72 <|
  consChunk 288 0x8000000000000008923e5d4b8000000000000014c2b5c1578000000000000041f8bc968f <|
  consChunk 288 0x8000000000000012640e414b8000000000000000157d591a8000000000000002a56c4962 <|
  consChunk 288 0x80000000000000005bf8738280000000000000008f4a03748000000000000001bba620dd <|
  consChunk 288 0x8000000000000000002faf7f80000000000000000d8d7d0980000000000000000aa37937 <|
  consChunk 288 0x8000000000000000037b650b8000000000000000040a333a800000000000000008cd5a89 <|
  consChunk 288 0x8000000000000000012de5cf80000000000000000b511da5800000000000000001a90987 <|
  consChunk 288 0x8000000000000000034f5b54800000000000000001aa227280000000000000000edb5f48 <|
  consChunk 288 0x8000000000000000000004ee80000000000000000235e00b800000000000000003f22257 <|
  0x8000000000002428c2c11a97800000000000028e29710e178000000000000000007a5ece

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5960` pass. -/
theorem node5960_first : firstCheck 5960 node5960 = true := by
  cega

/-- The fields `13` to `24` of the node `5960` pass. -/
theorem node5960_second : fieldsCheck 13 12 5960 node5960 = true := by
  cega

/-- The stored value of the node `5961`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5961 : ℕ :=
  consChunk 288 0x8000000000000000000013a17fffffffffffffffffffd1bf7ffffffffffffffffffdb1e4 <|
  consChunk 288 0x7ffffffffffffffffffffe717ffffffffffffffffffff4c4800000000000000000000586 <|
  consChunk 288 0x8000000000000000000004c6800000000000000000000b5d7ffffffffffffffffffffd87 <|
  consChunk 288 0x8000000000000000000000638000000000000000000001648000000000000000000001ed <|
  consChunk 288 0x8000000000000000000000667ffffffffffffffffffffed080000000000000000000009d <|
  consChunk 288 0x8000000000000000000000da8000000000000000000000a5800000000000000000000129 <|
  consChunk 288 0x7ffffffffffffffffffffe728000000000000000000000677fffffffffffffffffffffb3 <|
  consChunk 288 0x7ffffffffffffffffffffff57fffffffffffffffffffffbf7fffffffffffffffffffffd6 <|
  consChunk 288 0x8000000000000438dffcef90800000000000c8e07acd252b80000000000000000000009c <|
  consChunk 288 0x80000000000000084d4ae4528000000000000013fa495dbb80000000000000400017a8c5 <|
  consChunk 288 0x8000000000000011d5e4760d80000000000000000b7c59c180000000000000027efaa201 <|
  consChunk 288 0x8000000000000000541adfed8000000000000000874178518000000000000001a24d572a <|
  consChunk 288 0x8000000000000000002ade8880000000000000000ad51eaa8000000000000000092898eb <|
  consChunk 288 0x800000000000000002d69d418000000000000000036f22508000000000000000064b1188 <|
  consChunk 288 0x80000000000000000039ae4f80000000000000000af4949c800000000000000000939dcd <|
  consChunk 288 0x800000000000000002fad6ea8000000000000000015a023e80000000000000000dee7f83 <|
  consChunk 288 0x800000000000000000000479800000000000000001fccf41800000000000000003b01e1c <|
  0x80000000000023dfb837be4b8000000000000283dc11431c80000000000000000076ea04

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5961` pass. -/
theorem node5961_first : firstCheck 5961 node5961 = true := by
  cega

/-- The fields `13` to `24` of the node `5961` pass. -/
theorem node5961_second : fieldsCheck 13 12 5961 node5961 = true := by
  cega

/-- The stored value of the node `5962`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5962 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffeb237fffffffffffffffffffa8467ffffffffffffffffffdec11 <|
  consChunk 288 0x7fffffffffffffffffffded48000000000000000000016a88000000000000000000029a3 <|
  consChunk 288 0x800000000000000000001ed48000000000000000000001068000000000000000000019af <|
  consChunk 288 0x7ffffffffffffffffffff4a58000000000000000000014037fffffffffffffffffffeaac <|
  consChunk 288 0x800000000000000000000e027ffffffffffffffffffffe527ffffffffffffffffffff09a <|
  consChunk 288 0x800000000000000000000b167ffffffffffffffffffff91d800000000000000000000753 <|
  consChunk 288 0x7ffffffffffffffffffff9097ffffffffffffffffffff70c7fffffffffffffffffffff41 <|
  consChunk 288 0x8000000000000000000002677ffffffffffffffffffffa3f8000000000000000000004e6 <|
  consChunk 288 0x8000000000000415ff4bfb90800000000000c27f5ba43391800000000000000000000518 <|
  consChunk 288 0x80000000000000082b5b619b80000000000000135fb776e7800000000000003e43894390 <|
  consChunk 288 0x80000000000000114bc84596800000000000000017955f24800000000000000276afdf63 <|
  consChunk 288 0x8000000000000000550e152480000000000000008cf1a0ef80000000000000019bc32459 <|
  consChunk 288 0x80000000000000000044c04080000000000000000e52c17880000000000000000b02a04c <|
  consChunk 288 0x800000000000000003f447be8000000000000000038dcd0f8000000000000000086cd431 <|
  consChunk 288 0x80000000000000000177d31e80000000000000000ac2a56a800000000000000001ca5940 <|
  consChunk 288 0x80000000000000000336187a80000000000000000203104680000000000000000d8e5984 <|
  consChunk 288 0x80000000000000000000040d80000000000000000223ec82800000000000000003d9ef2c <|
  0x8000000000002396cc457ef38000000000000279a7aa0ffb800000000000000000737f8a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5962` pass. -/
theorem node5962_first : firstCheck 5962 node5962 = true := by
  cega

/-- The fields `13` to `24` of the node `5962` pass. -/
theorem node5962_second : fieldsCheck 13 12 5962 node5962 = true := by
  cega

/-- The stored value of the node `5963`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5963 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffd0517fffffffffffffffffff8ceb7ffffffffffffffffffe18b8 <|
  consChunk 288 0x7fffffffffffffffffffca0b800000000000000000002d1b80000000000000000000416a <|
  consChunk 288 0x800000000000000000002fe17ffffffffffffffffffffa16800000000000000000002c3f <|
  consChunk 288 0x7fffffffffffffffffffecf18000000000000000000020387fffffffffffffffffffdb60 <|
  consChunk 288 0x8000000000000000000016f17ffffffffffffffffffffe077fffffffffffffffffffe613 <|
  consChunk 288 0x8000000000000000000011c87ffffffffffffffffffff426800000000000000000000b57 <|
  consChunk 288 0x7ffffffffffffffffffff5857ffffffffffffffffffff0e57ffffffffffffffffffffefb <|
  consChunk 288 0x8000000000000000000004047ffffffffffffffffffff6a780000000000000000000083c <|
  consChunk 288 0x80000000000003f3d21f10e2800000000000bc31a93ef10b800000000000000000000806 <|
  consChunk 288 0x800000000000000817c057c28000000000000012e0741b43800000000000003c9c15d697 <|
  consChunk 288 0x8000000000000010c34d075980000000000000002f065c6480000000000000027edcf7d0 <|
  consChunk 288 0x80000000000000005b0ca3bb8000000000000000995ecadf80000000000000019ffabb29 <|
  consChunk 288 0x800000000000000000674a10800000000000000015170d9680000000000000000e985a5a <|
  consChunk 288 0x800000000000000005e377b7800000000000000004271d1180000000000000000d1c2daa <|
  consChunk 288 0x800000000000000003e1a39e80000000000000000a9cb61880000000000000000450a4e1 <|
  consChunk 288 0x800000000000000003c8366580000000000000000317223c80000000000000000d92f167 <|
  consChunk 288 0x8000000000000000000003aa8000000000000000028511b18000000000000000042d60eb <|
  0x800000000000234d5a4966f3800000000000026f75c4f7598000000000000000007023ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5963` pass. -/
theorem node5963_first : firstCheck 5963 node5963 = true := by
  cega

/-- The fields `13` to `24` of the node `5963` pass. -/
theorem node5963_second : fieldsCheck 13 12 5963 node5963 = true := by
  cega

/-- The stored value of the node `5964`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5964 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffc74c7fffffffffffffffffff83df7ffffffffffffffffffe33ce <|
  consChunk 288 0x7fffffffffffffffffffc3588000000000000000000034a9800000000000000000004925 <|
  consChunk 288 0x8000000000000000000035347ffffffffffffffffffff795800000000000000000003250 <|
  consChunk 288 0x7fffffffffffffffffffea7b8000000000000000000024167fffffffffffffffffffd66d <|
  consChunk 288 0x8000000000000000000019c97ffffffffffffffffffffe027fffffffffffffffffffe2b3 <|
  consChunk 288 0x8000000000000000000013df7ffffffffffffffffffff288800000000000000000000c8f <|
  consChunk 288 0x7ffffffffffffffffffff4787fffffffffffffffffffeeea7ffffffffffffffffffffeef <|
  consChunk 288 0x80000000000000000000048d7ffffffffffffffffffff58a800000000000000000000951 <|
  consChunk 288 0x80000000000003d2487a43f5800000000000b5f97c7d9cd38000000000000000000008ec <|
  consChunk 288 0x8000000000000007f10877048000000000000012588252ad800000000000003ad103f444 <|
  consChunk 288 0x80000000000000103967de1e80000000000000003df80f7380000000000000027d9e79f6 <|
  consChunk 288 0x80000000000000005e72b85680000000000000009fc8cb8c80000000000000019ee94166 <|
  consChunk 288 0x800000000000000000755a2e8000000000000000197b01aa800000000000000010dc6de0 <|
  consChunk 288 0x8000000000000000070504318000000000000000049c2e0d8000000000000000103a9d12 <|
  consChunk 288 0x8000000000000000057d07bf80000000000000000a5b18bf80000000000000000616f448 <|
  consChunk 288 0x8000000000000000042f52ae800000000000000003af38ee80000000000000000d899861 <|
  consChunk 288 0x80000000000000000000034f800000000000000002c9430c8000000000000000044837e3 <|
  0x800000000000230324deb64480000000000002653e6224e38000000000000000006cd81c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5964` pass. -/
theorem node5964_first : firstCheck 5964 node5964 = true := by
  cega

/-- The fields `13` to `24` of the node `5964` pass. -/
theorem node5964_second : fieldsCheck 13 12 5964 node5964 = true := by
  cega

/-- The stored value of the node `5965`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5965 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffd0177fffffffffffffffffff8d1c7ffffffffffffffffffe3d2a <|
  consChunk 288 0x7fffffffffffffffffffcabc800000000000000000002d508000000000000000000040d2 <|
  consChunk 288 0x800000000000000000002ed07ffffffffffffffffffff985800000000000000000002be2 <|
  consChunk 288 0x7fffffffffffffffffffed42800000000000000000001f9c7fffffffffffffffffffdbd6 <|
  consChunk 288 0x80000000000000000000168a7ffffffffffffffffffffe407fffffffffffffffffffe677 <|
  consChunk 288 0x80000000000000000000115b7ffffffffffffffffffff442800000000000000000000afd <|
  consChunk 288 0x7ffffffffffffffffffff5e07ffffffffffffffffffff11c7fffffffffffffffffffff1c <|
  consChunk 288 0x8000000000000000000004017ffffffffffffffffffff6e7800000000000000000000824 <|
  consChunk 288 0x80000000000003b15f38cc95800000000000afda2aa7451d8000000000000000000007cb <|
  consChunk 288 0x8000000000000007a37755e08000000000000011b20d6a0c8000000000000038c3560766 <|
  consChunk 288 0x800000000000000fac91b097800000000000000037dd01d1800000000000000262bbd60f <|
  consChunk 288 0x80000000000000005a23e40f800000000000000097f471fb80000000000000018e193927 <|
  consChunk 288 0x800000000000000000629cf7800000000000000017bb520680000000000000000fc8bd14 <|
  consChunk 288 0x8000000000000000065eae938000000000000000047302e480000000000000000f0a2c09 <|
  consChunk 288 0x800000000000000004fbddc9800000000000000009ed81d9800000000000000005aac5bb <|
  consChunk 288 0x8000000000000000040943278000000000000000034870b780000000000000000d173c6f <|
  consChunk 288 0x8000000000000000000002fc800000000000000002aee86a800000000000000003fa2d2b <|
  0x80000000000022b8015d2cd2800000000000025afc2ecb58800000000000000000699ce7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5965` pass. -/
theorem node5965_first : firstCheck 5965 node5965 = true := by
  cega

/-- The fields `13` to `24` of the node `5965` pass. -/
theorem node5965_second : fieldsCheck 13 12 5965 node5965 = true := by
  cega

/-- The stored value of the node `5966`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5966 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffe6f07fffffffffffffffffffa4c67ffffffffffffffffffe383c <|
  consChunk 288 0x7fffffffffffffffffffdd3b800000000000000000001a36800000000000000000002bd6 <|
  consChunk 288 0x800000000000000000001f337ffffffffffffffffffffef6800000000000000000001b9a <|
  consChunk 288 0x7ffffffffffffffffffff4298000000000000000000014917fffffffffffffffffffe966 <|
  consChunk 288 0x800000000000000000000e7f7ffffffffffffffffffffeb37fffffffffffffffffffefdd <|
  consChunk 288 0x800000000000000000000b397ffffffffffffffffffff8a080000000000000000000073c <|
  consChunk 288 0x7ffffffffffffffffffff9357ffffffffffffffffffff6977fffffffffffffffffffff73 <|
  consChunk 288 0x8000000000000000000002997ffffffffffffffffffffa3680000000000000000000052f <|
  consChunk 288 0x80000000000003913498967c800000000000a9d794a5a9f4800000000000000000000513 <|
  consChunk 288 0x800000000000000738d9600a8000000000000010f83de6cf800000000000003686754084 <|
  consChunk 288 0x800000000000000f1e066b01800000000000000021bc8f898000000000000002352e21d5 <|
  consChunk 288 0x80000000000000004fc5c110800000000000000084d676668000000000000001716535fe <|
  consChunk 288 0x8000000000000000003da1f580000000000000001108957b80000000000000000c0402bd <|
  consChunk 288 0x800000000000000004675ace800000000000000003bb248380000000000000000a6e08b0 <|
  consChunk 288 0x800000000000000002ccf1548000000000000000096863a3800000000000000003651ab3 <|
  consChunk 288 0x80000000000000000362e4b48000000000000000022eeb6c80000000000000000c44b810 <|
  consChunk 288 0x8000000000000000000002af8000000000000000023eecbf8000000000000000036d1b01 <|
  0x800000000000226bcdc7a7eb8000000000000250abd98f468000000000000000006672b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5966` pass. -/
theorem node5966_first : firstCheck 5966 node5966 = true := by
  cega

/-- The fields `13` to `24` of the node `5966` pass. -/
theorem node5966_second : fieldsCheck 13 12 5966 node5966 = true := by
  cega

/-- The stored value of the node `5967`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5967 : ℕ :=
  consChunk 288 0x8000000000000000000005697fffffffffffffffffffc44a7ffffffffffffffffffe2b0d <|
  consChunk 288 0x7ffffffffffffffffffff5bc8000000000000000000000bc800000000000000000000ffb <|
  consChunk 288 0x800000000000000000000a9a8000000000000000000006508000000000000000000005fd <|
  consChunk 288 0x7ffffffffffffffffffffd498000000000000000000005fb7ffffffffffffffffffffb60 <|
  consChunk 288 0x8000000000000000000003dd7fffffffffffffffffffff407ffffffffffffffffffffc4e <|
  consChunk 288 0x8000000000000000000003227ffffffffffffffffffffe6b80000000000000000000024d <|
  consChunk 288 0x7ffffffffffffffffffffd947ffffffffffffffffffffdd97fffffffffffffffffffffe1 <|
  consChunk 288 0x8000000000000000000000b97ffffffffffffffffffffe91800000000000000000000142 <|
  consChunk 288 0x8000000000000371f710a763800000000000a3f53d2e4d7280000000000000000000017e <|
  consChunk 288 0x8000000000000006d0ca511480000000000000104dafb29f800000000000003451eaf783 <|
  consChunk 288 0x800000000000000e911959ae80000000000000000dfb285780000000000000020d2f022e <|
  consChunk 288 0x8000000000000000465706318000000000000000722d1011800000000000000157ac56f8 <|
  consChunk 288 0x80000000000000000023d9b180000000000000000a8af10d80000000000000000858e17a <|
  consChunk 288 0x800000000000000002a525ba800000000000000002ffb4fd8000000000000000062ab1c7 <|
  consChunk 288 0x800000000000000000bf2479800000000000000008f4344f8000000000000000011ff769 <|
  consChunk 288 0x800000000000000002ad606e8000000000000000013f1edf80000000000000000b76623c <|
  consChunk 288 0x800000000000000000000269800000000000000001c565a0800000000000000003024796 <|
  0x800000000000221eff71023280000000000002465e1df2508000000000000000006356de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5967` pass. -/
theorem node5967_first : firstCheck 5967 node5967 = true := by
  cega

/-- The fields `13` to `24` of the node `5967` pass. -/
theorem node5967_second : fieldsCheck 13 12 5967 node5967 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
