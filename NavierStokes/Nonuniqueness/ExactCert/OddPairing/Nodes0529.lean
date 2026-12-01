/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0517
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4232` to `4239` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4232` to `4239`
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

* `node4232` to `node4239`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4232_first`, `_second` to `node4239_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4232`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4232 : ℕ :=
  consChunk 288 0x7ffffffffffffd75ae0b2df57ffffffffffffcf901e5d2c5800000000000031a917c56c9 <|
  consChunk 288 0x7fffffffffffff004be394e080000000000001593cc7dfb380000000000001d715ce7fbd <|
  consChunk 288 0x8000000000000085557748a27fffffffffffffc6dac0beac80000000000000b0245f34fc <|
  consChunk 288 0x7fffffffffffffd69a3ccd28800000000000004dad6a40aa7fffffffffffff9be99143a9 <|
  consChunk 288 0x80000000000000408bf5e5ee800000000000004004723cf17fffffffffffffbee199775e <|
  consChunk 288 0x80000000000000170798c16b7fffffffffffffc231604d877ffffffffffffff24d282340 <|
  consChunk 288 0x8000000000000004ea745d7c7fffffffffffffda22d001a28000000000000022f086939e <|
  consChunk 288 0x800000000000001445eda61a80000000000000015bb4ad8a8000000000000021156bf451 <|
  consChunk 288 0x80000007299645b42c1d8c76800000072767915cc24fb6a27ffffffffffffffed0510801 <|
  consChunk 288 0x8000000211ab82f65b6fa59b8000000352141ce325157dd6800000058b7c5209dfa55788 <|
  consChunk 288 0x80000000140b6516bd04031a80000000b7d24bdb5314dd238000000150db726c0c4fb22a <|
  consChunk 288 0x8000000020f36713abc446b2800000003ed8bf3a083f85b4800000007076ef64a757672f <|
  consChunk 288 0x800000000b9bb6cc50b52d4680000000134cd075ae172c84800000000a0aaee60b2f790e <|
  consChunk 288 0x800000000fe068bbb43d20a6800000000133efe064a51951800000001105f0400fd06405 <|
  consChunk 288 0x80000000065fc91c7181b78c8000000007bd4c31cc73cee180000000020cd1c82ad300c6 <|
  consChunk 288 0x80000000002f4e11c545031280000000070d531878ea86d7800000000079718729b2cdc5 <|
  consChunk 288 0x80000000000000001d1f457e8000000000248f62cf309d35800000000378cf08fafc2289 <|
  0x8000000000073eeaae9dc53e8000000000073e81ba5316e38000000000000000022cc4c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4232` pass. -/
theorem node4232_first : firstCheck 4232 node4232 = true := by
  cega

/-- The fields `13` to `24` of the node `4232` pass. -/
theorem node4232_second : fieldsCheck 13 12 4232 node4232 = true := by
  cega

/-- The stored value of the node `4233`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4233 : ℕ :=
  consChunk 288 0x7ffffffffffffd7e3de6e8ce7ffffffffffffd01d47bcb4e80000000000003124851a34c <|
  consChunk 288 0x7fffffffffffff0592d82d608000000000000152ed7654fd80000000000001cfba365f12 <|
  consChunk 288 0x80000000000000826d354a6b7fffffffffffffc823b72d4280000000000000ac34f64a7a <|
  consChunk 288 0x7fffffffffffffd7463b8f2d800000000000004c6f2d9b9b7fffffffffffff9ddf8e3973 <|
  consChunk 288 0x800000000000003fa6c528a3800000000000003f48a7c2a07fffffffffffffbfbd0548e4 <|
  consChunk 288 0x8000000000000016bc1b22a67fffffffffffffc342a03a807ffffffffffffff2a6b18e0d <|
  consChunk 288 0x8000000000000004b4d753807fffffffffffffdae8d1ef2d80000000000000220903c428 <|
  consChunk 288 0x8000000000000013a724cad380000000000000014e95ddea80000000000000202ae02ca6 <|
  consChunk 288 0x800000072d5bfa51263878f4800000072c337de27baf642c7ffffffffffffffed0184475 <|
  consChunk 288 0x8000000210ddcbf9facfc8c88000000351df877fbd1b0810800000058cf9250bac256a5e <|
  consChunk 288 0x8000000013f99d1a59aee38f80000000b736d6075539ec1b800000014ffcfc013d432b5a <|
  consChunk 288 0x8000000020ea4a9effe0d4a9800000003eb0efe955703e5d800000007019d216aad612e4 <|
  consChunk 288 0x800000000ba16a67aa5c8d4c80000000134e7d24005fbc45800000000a07f4be80cb43cf <|
  consChunk 288 0x800000000fe0470630ddc293800000000131298f5e788712800000001109d2a8711a2794 <|
  consChunk 288 0x80000000065f3af49b2815c48000000007b3ddd08730fe1480000000020cc992893b1f60 <|
  consChunk 288 0x80000000002ef7c4755cd272800000000704817948dd72a6800000000076fd79c2de13c5 <|
  consChunk 288 0x80000000000000001d39e274800000000024cf100e032970800000000371cd4e57cbb68e <|
  0x80000000000743126815a1e080000000000742aa1e4148e78000000000000000022eeafe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4233` pass. -/
theorem node4233_first : firstCheck 4233 node4233 = true := by
  cega

/-- The fields `13` to `24` of the node `4233` pass. -/
theorem node4233_second : fieldsCheck 13 12 4233 node4233 = true := by
  cega

/-- The stored value of the node `4234`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4234 : ℕ :=
  consChunk 288 0x7ffffffffffffd86ecf656067ffffffffffffd0acbec24228000000000000309d9e03490 <|
  consChunk 288 0x7fffffffffffff0ae33f4a03800000000000014c8f09112080000000000001c84869f032 <|
  consChunk 288 0x800000000000007f829f25bb7fffffffffffffc96df8d19e80000000000000a840cc5d84 <|
  consChunk 288 0x7fffffffffffffd7f39dd2fb800000000000004b2ee74f317fffffffffffff9fd71a7c68 <|
  consChunk 288 0x800000000000003ebd515cb0800000000000003e8949f2b07fffffffffffffc09ba120da <|
  consChunk 288 0x80000000000000166e1697a97fffffffffffffc457fdbce17ffffffffffffff30085093b <|
  consChunk 288 0x8000000000000004802333c17fffffffffffffdbb1bb2706800000000000002120415995 <|
  consChunk 288 0x8000000000000013098b9ba080000000000000014224d9bb800000000000001f3fa18962 <|
  consChunk 288 0x800000073109df710cad1c248000000730ea27a1d5cbb3a47ffffffffffffffecfc7565f <|
  consChunk 288 0x800000021007fcf13f95bbd780000003519d5e155d1bf80f800000058e60e42fe804b0a3 <|
  consChunk 288 0x8000000013e7bea0c15b054380000000b69a1d445f66562f800000014f1a650153a5d988 <|
  consChunk 288 0x8000000020e161021e9fe189800000003e897b3d909d4d89800000006fbcba71e7fc7318 <|
  consChunk 288 0x800000000ba6d78266c246628000000013502bfe021c64e4800000000a05485ef2a75585 <|
  consChunk 288 0x800000000fdfcd1fa2be438e80000000012e582ae68a5d4280000000110d93a5ed5ffccf <|
  consChunk 288 0x80000000065e880ecb44aaa88000000007aa3df7fff48e6580000000020cce3b54ad9075 <|
  consChunk 288 0x80000000002eaf410fde85e28000000006fb7b0db6c26ae98000000000749fb270bd68b2 <|
  consChunk 288 0x80000000000000001d5432208000000000250b6c17b494c680000000036ac7bffa286e6d <|
  0x800000000007472d1d036d3e80000000000746c580310976800000000000000002310dc9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4234` pass. -/
theorem node4234_first : firstCheck 4234 node4234 = true := by
  cega

/-- The fields `13` to `24` of the node `4234` pass. -/
theorem node4234_second : fieldsCheck 13 12 4234 node4234 = true := by
  cega

/-- The stored value of the node `4235`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4235 : ℕ :=
  consChunk 288 0x7ffffffffffffd8fbb0c5e427ffffffffffffd13e8161c928000000000000301463e346b <|
  consChunk 288 0x7fffffffffffff103cef9056800000000000014621b1a0a080000000000001c0c09b84bb <|
  consChunk 288 0x800000000000007c95b7df017fffffffffffffcab97f793280000000000000a447f989e6 <|
  consChunk 288 0x7fffffffffffffd8a274c6118000000000000049ec7fc1117fffffffffffffa1d045b2b7 <|
  consChunk 288 0x800000000000003dcf8d099c800000000000003dc661181f7fffffffffffffc17d857afb <|
  consChunk 288 0x80000000000000161d8720f27fffffffffffffc571716f2f7ffffffffffffff35a9397d5 <|
  consChunk 288 0x80000000000000044c56d5227fffffffffffffdc7d7af7f7800000000000002036501063 <|
  consChunk 288 0x80000000000000126d3185e580000000000000013657acfc800000000000001e53ca701c <|
  consChunk 288 0x8000000734a0ad8e45ec726080000007358c34399da040e87ffffffffffffffecf68c58a <|
  consChunk 288 0x800000020f2a7fcd28c4280f80000003514e26cd85ed49cf800000058fb43d7ae28f9480 <|
  consChunk 288 0x8000000013d5cf43159b934f80000000b5fc53b93716ec6d800000014e33febea871bf4d <|
  consChunk 288 0x8000000020d8afacc0de7e71800000003e626fbb2001d269800000006f5fc70ae99b879c <|
  consChunk 288 0x800000000babfe9f67c63a07800000001351df118c90026e800000000a02ab306b033e8b <|
  consChunk 288 0x800000000fdefd0f08b3900380000000012b7bbc29e154ce800000001111354748c10420 <|
  consChunk 288 0x80000000065db12839ed93858000000007a06e547bb5efba80000000020ce01508d7f9b1 <|
  consChunk 288 0x80000000002e734cf27494938000000006f2426edb10dc7d80000000007257ba71fe9b15 <|
  consChunk 288 0x80000000000000001d6e34cd80000000002543ab1c840184800000000363c0f5e23123cb <|
  0x8000000000074b3b763e8a418000000000074ad488f82dcf800000000000000002332d15

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4235` pass. -/
theorem node4235_first : firstCheck 4235 node4235 = true := by
  cega

/-- The fields `13` to `24` of the node `4235` pass. -/
theorem node4235_second : fieldsCheck 13 12 4235 node4235 = true := by
  cega

/-- The stored value of the node `4236`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4236 : ℕ :=
  consChunk 288 0x7ffffffffffffd98a82e419d7ffffffffffffd1d290da89180000000000002f88d4f2e3c <|
  consChunk 288 0x7fffffffffffff159fe36db8800000000000013fa57a83f280000000000001b922d1e5f3 <|
  consChunk 288 0x8000000000000079a666a3a57fffffffffffffcc064fb28480000000000000a04a7730d3 <|
  consChunk 288 0x7fffffffffffffd952dc8f618000000000000048a7cd39c57fffffffffffffa3cb3714fe <|
  consChunk 288 0x800000000000003cdd5e82d4800000000000003cfff39ab17fffffffffffffc262d954fe <|
  consChunk 288 0x8000000000000015ca61422c7fffffffffffffc68efc09e07ffffffffffffff3b4cae456 <|
  consChunk 288 0x8000000000000004197363237fffffffffffffdd4c08fe0a800000000000001f4b3e03c3 <|
  consChunk 288 0x8000000000000011d2202b2f80000000000000012b2765ca800000000000001d676e337b <|
  consChunk 288 0x80000007382154959a2beb36800000073a1a7c728ae6fa527ffffffffffffffecf044760 <|
  consChunk 288 0x800000020e45d7b97a9a7da58000000350f28a69590a455e8000000590f410062424ed87 <|
  consChunk 288 0x8000000013c3d5d96bcf8c2380000000b55db6a91e812b88800000014d4a2ce27db87aa6 <|
  consChunk 288 0x8000000020d03debc0d8fae9800000003e3bdfbdf42b2ae2800000006f031d84f43244a1 <|
  consChunk 288 0x800000000bb0e071b612352680000000135399806255de29800000000a001f2ff758b5e4 <|
  consChunk 288 0x800000000fddd9d25336b74a8000000001289410d713b6fe800000001114bab12d6d8028 <|
  consChunk 288 0x80000000065cb7aabe5897db80000000079670c2a5afb5cd80000000020cff963a473ae8 <|
  consChunk 288 0x80000000002e42c04b0b0fba8000000006e8dada088e0c2c800000000070250bb4395ca2 <|
  consChunk 288 0x80000000000000001d87ead38000000000257727dd3583c080000000035cbbd5772c28cf <|
  0x8000000000074f3e309253a48000000000074ed7f56089fa8000000000000000023548d7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4236` pass. -/
theorem node4236_first : firstCheck 4236 node4236 = true := by
  cega

/-- The fields `13` to `24` of the node `4236` pass. -/
theorem node4236_second : fieldsCheck 13 12 4236 node4236 = true := by
  cega

/-- The stored value of the node `4237`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4237 : ℕ :=
  consChunk 288 0x7ffffffffffffda1b47e0d447ffffffffffffd268f04be8680000000000002efaed9f3a6 <|
  consChunk 288 0x7fffffffffffff1b0c2a83b080000000000001391a576b3c80000000000001b16efaba33 <|
  consChunk 288 0x8000000000000076b481b8177fffffffffffffcd54748833800000000000009c482c3bb9 <|
  consChunk 288 0x7fffffffffffffda04f7eb5e8000000000000047609b120d7fffffffffffffa5c824343d <|
  consChunk 288 0x800000000000003be6a51d1e800000000000003c36070c1b7fffffffffffffc34bcc399b <|
  consChunk 288 0x80000000000000157495346f7fffffffffffffc7b0a2be0b7ffffffffffffff40f168ab8 <|
  consChunk 288 0x8000000000000003e77b7e477fffffffffffffde1d619287800000000000001e5f17ec06 <|
  consChunk 288 0x8000000000000011385d69cd8000000000000001208f0ba5800000000000001c7a9be537 <|
  consChunk 288 0x800000073b8cc9ccc9fa955c800000073e95ddca77dff7847ffffffffffffffece9f9642 <|
  consChunk 288 0x800000020d5a8a52635ac54f80000003508b353a5759a9788000000592213ff034e96da8 <|
  consChunk 288 0x8000000013b1d946f442e5f980000000b4be83e1d66d1149800000014c5d54879ce71147 <|
  consChunk 288 0x8000000020c812e7a84c2eaa800000003e15dd6fef824f5f800000006ea6e38639608fd8 <|
  consChunk 288 0x800000000bb57dce2893cd398000000013555e673df314c18000000009fda64fce9e0bb3 <|
  consChunk 288 0x800000000fdc66900159359c800000000125a1020bc4766a800000001118271a7f95c1e8 <|
  consChunk 288 0x80000000065b9d2096b39ee380000000078c473dbfd3a02180000000020d2d3e782a0d7e <|
  consChunk 288 0x80000000002e1c88f3f5cc788000000006df47bb7c6418b880000000006e072a0d4317f6 <|
  consChunk 288 0x80000000000000001da15492800000000025a55949180e7c800000000355bb5cc0a1763a <|
  0x8000000000075335f2cf01d380000000000752d06c38c9f4800000000000000002376100

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4237` pass. -/
theorem node4237_first : firstCheck 4237 node4237 = true := by
  cega

/-- The fields `13` to `24` of the node `4237` pass. -/
theorem node4237_second : fieldsCheck 13 12 4237 node4237 = true := by
  cega

/-- The stored value of the node `4238`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4238 : ℕ :=
  consChunk 288 0x7ffffffffffffdaae01e55457ffffffffffffd301a2d98f380000000000002e6aaa5413e <|
  consChunk 288 0x7fffffffffffff2081d65d408000000000000132803aa1f280000000000001a9a502bae6 <|
  consChunk 288 0x8000000000000073bfdd05aa7fffffffffffffcea3f9d5a2800000000000009840fd62f4 <|
  consChunk 288 0x7fffffffffffffdab8ea48e3800000000000004616b34d2f7fffffffffffffa7c744a8ab <|
  consChunk 288 0x800000000000003aeb40282f800000000000003b68a16f537fffffffffffffc4388e43e7 <|
  consChunk 288 0x80000000000000151c1342817fffffffffffffc8d66a65f77ffffffffffffff46961edac <|
  consChunk 288 0x8000000000000003b671ef7e7fffffffffffffdef181023b800000000000001d71eaa710 <|
  consChunk 288 0x80000000000000109fee01288000000000000001168a1e13800000000000001b8d620d43 <|
  consChunk 288 0x800000073ee3d4b2d33dff6c8000000742ff0b155b65e60a7ffffffffffffffece3fac32 <|
  consChunk 288 0x800000020c69086b554885e4800000035018b77562f3cbf580000005933c895c17da2cb4 <|
  consChunk 288 0x80000000139fdf44eb662f8d80000000b41eef15ef65b153800000014b6dcb163ed25745 <|
  consChunk 288 0x8000000020c033acac8c726d800000003df076ce303ced9c800000006e4b37b224e8a23b <|
  consChunk 288 0x800000000bb9d796dbbed1098000000013572fc59466fdc08000000009fb41db717c54c2 <|
  consChunk 288 0x800000000fdaa5c0ae73ae6b800000000122a2b73bf8430380000000111b7cc252122802 <|
  consChunk 288 0x80000000065a629e0e68e128800000000781f3c7969463fd80000000020d697261d0060b <|
  consChunk 288 0x80000000002dffa62973e44a8000000006d58c339f8ccdc280000000006bfdb4b1ebe0f9 <|
  consChunk 288 0x80000000000000001dba7274800000000025cdc439d0bb5980000000034ec26aad326446 <|
  0x80000000000757232d4751f080000000000756be5dd20cfe800000000000000002397584

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4238` pass. -/
theorem node4238_first : firstCheck 4238 node4238 = true := by
  cega

/-- The fields `13` to `24` of the node `4238` pass. -/
theorem node4238_second : fieldsCheck 13 12 4238 node4238 = true := by
  cega

/-- The stored value of the node `4239`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4239 : ℕ :=
  consChunk 288 0x7ffffffffffffdb42b15646b7ffffffffffffd39ca9c6fd380000000000002dd8094dd3b <|
  consChunk 288 0x7fffffffffffff2600e6a849800000000000012bd72af80980000000000001a1c4ee6c81 <|
  consChunk 288 0x8000000000000070c85917cc7fffffffffffffcff4e67399800000000000009434dde6c1 <|
  consChunk 288 0x7fffffffffffffdb6ed1b0618000000000000044c9e886c57fffffffffffffa9c8c55b73 <|
  consChunk 288 0x8000000000000039eb16259e800000000000003a97ca728b7fffffffffffffc52947d9fa <|
  consChunk 288 0x8000000000000014c0d059547fffffffffffffca005299d57ffffffffffffff4c39a3008 <|
  consChunk 288 0x80000000000000038658395e7fffffffffffffdfc85e9935800000000000001c83c4b4bd <|
  consChunk 288 0x800000000000001008d83c1c80000000000000010d12f1d8800000000000001a9fd272ff <|
  consChunk 288 0x800000074226e60e984c5bb48000000747566697033815c87ffffffffffffffecdea1982 <|
  consChunk 288 0x800000020b719b7af98fda3f800000034f9b6bceb7bb4e5f8000000594465c5bfdbf699c <|
  consChunk 288 0x80000000138deb6fb8b24d5e80000000b37f1976162611e7800000014a7bc89fbb0e2e9a <|
  consChunk 288 0x8000000020b8a1a988c1ca36800000003dcbb29aba185bd8800000006df02c3162e9fe84 <|
  consChunk 288 0x800000000bbdeea4eb416e168000000013590da2df751bf18000000009f8f20087df390f <|
  consChunk 288 0x800000000fd8987fa8cf582480000000011f99d63fe3e22480000000111ebc1996870da0 <|
  consChunk 288 0x80000000065908429537b920800000000777784f6b90543980000000020db456f3a9297f <|
  consChunk 288 0x80000000002deb1ed22563368000000006cbaab1ef40cfd180000000006a086c8a08f1da <|
  consChunk 288 0x80000000000000001dd344e7800000000025efecfb369aaf800000000347d3905b1a109f <|
  0x8000000000075b05f0d951098000000000075aa1db08a7a18000000000000000023b8655

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4239` pass. -/
theorem node4239_first : firstCheck 4239 node4239 = true := by
  cega

/-- The fields `13` to `24` of the node `4239` pass. -/
theorem node4239_second : fieldsCheck 13 12 4239 node4239 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
