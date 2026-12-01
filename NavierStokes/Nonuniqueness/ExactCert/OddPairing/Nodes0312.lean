/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0300
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2496` to `2503` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2496` to `2503`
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

* `node2496` to `node2503`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2496_first`, `_second` to `node2503_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2496`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2496 : ℕ :=
  consChunk 288 0x7ffffffffffffffa66a605bb7ffffffffffffff5d481ba0e800000000000000332af50b1 <|
  consChunk 288 0x7ffffffffffffffd015a278a800000000000000338fd67748000000000000004a67a5a7c <|
  consChunk 288 0x8000000000000001cd2a3a657fffffffffffffff04ca5c238000000000000001e3915c75 <|
  consChunk 288 0x7fffffffffffffff8c049abd800000000000000115e6780e7ffffffffffffffecc50e631 <|
  consChunk 288 0x8000000000000000bb88a673800000000000000084abd2297fffffffffffffff561a1197 <|
  consChunk 288 0x800000000000000035632b1b7fffffffffffffff76c41b387fffffffffffffffe954812d <|
  consChunk 288 0x80000000000000001b0f22b27fffffffffffffff92478c3f800000000000000061547949 <|
  consChunk 288 0x8000000000000000515ca0c680000000000000000dc55b88800000000000000061a6b182 <|
  consChunk 288 0x800000000013ad747c732ac880000000004edc6dad8713907ffffffffffffffffdad16f7 <|
  consChunk 288 0x800000000001cdb109628bac800000000003a03add47e0748000000000053a5babcd497b <|
  consChunk 288 0x800000000000325aca522bec8000000000009d02b71a986f80000000000178218d0c95ac <|
  consChunk 288 0x80000000000030919db648ab800000000000408cbfdb12ef80000000000087fb69b8fcab <|
  consChunk 288 0x8000000000000ba1295fb73780000000000013b6234ea6da800000000000093b603650ec <|
  consChunk 288 0x8000000000000cc27c57dfea800000000000005396b4ac268000000000001621fe9f8c4e <|
  consChunk 288 0x80000000000007a4b813fef4800000000000062f85ac2dcb80000000000001f812504fa0 <|
  consChunk 288 0x80000000000000231a9ff02180000000000006701f31a04e800000000000007b160f71a7 <|
  consChunk 288 0x80000000000000001c70810480000000000000020196906d800000000000043b4754617f <|
  0x8000000000007fff9cc784e88000000000001eac816206388000000000000000161ba517

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2496` pass. -/
theorem node2496_first : firstCheck 2496 node2496 = true := by
  cega

/-- The fields `13` to `24` of the node `2496` pass. -/
theorem node2496_second : fieldsCheck 13 12 2496 node2496 = true := by
  cega

/-- The stored value of the node `2497`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2497 : ℕ :=
  consChunk 288 0x7ffffffffffffffa51d4b55c7ffffffffffffff5ae3ad7d880000000000000033f085fc6 <|
  consChunk 288 0x7ffffffffffffffcf64274e9800000000000000344dc46998000000000000004b7d0bde2 <|
  consChunk 288 0x8000000000000001d3c16b157fffffffffffffff0116d5538000000000000001ea69cb01 <|
  consChunk 288 0x7fffffffffffffff8a64b901800000000000000119d8ce4d7ffffffffffffffec7ffe101 <|
  consChunk 288 0x8000000000000000be33d463800000000000000086a52b997fffffffffffffff53c561a8 <|
  consChunk 288 0x8000000000000000360e91cc7fffffffffffffff74cf8d437fffffffffffffffe8f004b2 <|
  consChunk 288 0x80000000000000001b864f147fffffffffffffff90b9bfd3800000000000000062c5a811 <|
  consChunk 288 0x8000000000000000528d759280000000000000000e07812e80000000000000006309e7af <|
  consChunk 288 0x800000000013f2b2dd182eac80000000004f615fdaddb6a77ffffffffffffffffd99e0f7 <|
  consChunk 288 0x800000000001d41de2d92e3e800000000003ad4df282f3ec8000000000054d2d352de94b <|
  consChunk 288 0x8000000000003304d2119ed08000000000009f256c8f42398000000000017d5e938fdd27 <|
  consChunk 288 0x8000000000003138540a4b5b80000000000041684abfc24680000000000089d48b8ab56c <|
  consChunk 288 0x8000000000000bcd42fabf7680000000000013f75890128e800000000000095a04756ee5 <|
  consChunk 288 0x8000000000000cef340b25cc8000000000000055417d2f79800000000000166dc8b04f2f <|
  consChunk 288 0x80000000000007be8943a3a68000000000000646e82f1c5880000000000001fdad203231 <|
  consChunk 288 0x8000000000000023dc6ce7e58000000000000686bd06d345800000000000007d59222ad8 <|
  consChunk 288 0x80000000000000001ce1baef8000000000000002117336cf800000000000044aa558a658 <|
  0x8000000000008044a1bb19408000000000001ecc9234e1e58000000000000000163047db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2497` pass. -/
theorem node2497_first : firstCheck 2497 node2497 = true := by
  cega

/-- The fields `13` to `24` of the node `2497` pass. -/
theorem node2497_second : fieldsCheck 13 12 2497 node2497 = true := by
  cega

/-- The stored value of the node `2498`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2498 : ℕ :=
  consChunk 288 0x7ffffffffffffffa3cc30f587ffffffffffffff58776314780000000000000034b86f04e <|
  consChunk 288 0x7ffffffffffffffceb0a212e800000000000000350dda9e28000000000000004c95ca6f9 <|
  consChunk 288 0x8000000000000001da6a72557ffffffffffffffefd57f73b8000000000000001f15433e0 <|
  consChunk 288 0x7fffffffffffffff88c1560480000000000000011dd537a07ffffffffffffffec3a48bfe <|
  consChunk 288 0x8000000000000000c0e5ba26800000000000000088a58c777fffffffffffffff516bf803 <|
  consChunk 288 0x800000000000000036ba1ca57fffffffffffffff72d5b39c7fffffffffffffffe888f632 <|
  consChunk 288 0x80000000000000001c00462c7fffffffffffffff8f2845908000000000000000643bf551 <|
  consChunk 288 0x800000000000000053c20cac80000000000000000e4ba8fc80000000000000006470e102 <|
  consChunk 288 0x80000000001438bcf61e9d2e80000000004fe70b43bc33b07ffffffffffffffffd858050 <|
  consChunk 288 0x800000000001da988c1dd5e3800000000003ba81f5b8c669800000000005602e1cbbac06 <|
  consChunk 288 0x80000000000033b052b3fce8800000000000a14b811a279880000000000182a6f0a59eea <|
  consChunk 288 0x80000000000031dfddfafae38000000000004244ae0b6e188000000000008bb0b73bd12c <|
  consChunk 288 0x8000000000000bf9f978197580000000000014389fa25dfd8000000000000978b349fc26 <|
  consChunk 288 0x8000000000000d1c382fd2678000000000000056fd734ad680000000000016b9e85c46e1 <|
  consChunk 288 0x80000000000007d86dcc3f1b800000000000065e9db47f04800000000000020331ff89ab <|
  consChunk 288 0x8000000000000024a6e6756c800000000000069d829e1261800000000000007faf4c59e6 <|
  consChunk 288 0x80000000000000001d54a03b800000000000000222bdae15800000000000045a2a87ee5d <|
  0x8000000000008089ad8534698000000000001eecb409d67f800000000000000016450151

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2498` pass. -/
theorem node2498_first : firstCheck 2498 node2498 = true := by
  cega

/-- The fields `13` to `24` of the node `2498` pass. -/
theorem node2498_second : fieldsCheck 13 12 2498 node2498 = true := by
  cega

/-- The stored value of the node `2499`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2499 : ℕ :=
  consChunk 288 0x7ffffffffffffffa27587a117ffffffffffffff56019d8bd8000000000000003584225b3 <|
  consChunk 288 0x7ffffffffffffffcdf9ddd9580000000000000035d15e8e28000000000000004db3441ea <|
  consChunk 288 0x8000000000000001e13548ed7ffffffffffffffef987b4948000000000000001f8618d2b <|
  consChunk 288 0x7fffffffffffffff87136225800000000000000121e70e647ffffffffffffffebf30e7c5 <|
  consChunk 288 0x8000000000000000c3a69e6680000000000000008aaca9237fffffffffffffff4f043001 <|
  consChunk 288 0x8000000000000000376bfc427fffffffffffffff70d204117fffffffffffffffe8230e4a <|
  consChunk 288 0x80000000000000001c79c06f7fffffffffffffff8d8d7665800000000000000065b71fb0 <|
  consChunk 288 0x800000000000000054fbe27780000000000000000e8e81f5800000000000000065deae50 <|
  consChunk 288 0x8000000000147fe6ceae23a78000000000506d97c6ab11787ffffffffffffffffd72af9c <|
  consChunk 288 0x800000000001e1366e8da3be800000000003c7f79a381740800000000005738a0b08a47d <|
  consChunk 288 0x800000000000345f3f62363a800000000000a37f6ee4700f800000000001880ce4c6abfa <|
  consChunk 288 0x800000000000328c19a0ba5f8000000000004327745f4c908000000000008d99057b1d3c <|
  consChunk 288 0x8000000000000c273f2778bd800000000000147c16d1ab288000000000000998792c1b46 <|
  consChunk 288 0x8000000000000d4a556472148000000000000058afa1a58580000000000017084438ab3a <|
  consChunk 288 0x80000000000007f328f53f2280000000000006769e0a1b9480000000000002090f12496e <|
  consChunk 288 0x80000000000000256ab629f280000000000006b4d27db4ee8000000000000081fca7f6eb <|
  consChunk 288 0x80000000000000001dc9371d8000000000000002334bf4b38000000000000469fd651d5e <|
  0x80000000000080cec62d3cdf8000000000001f0cea20242b80000000000000001659cf5e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2499` pass. -/
theorem node2499_first : firstCheck 2499 node2499 = true := by
  cega

/-- The fields `13` to `24` of the node `2499` pass. -/
theorem node2499_second : fieldsCheck 13 12 2499 node2499 = true := by
  cega

/-- The stored value of the node `2500`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2500 : ℕ :=
  consChunk 288 0x7ffffffffffffffa117f37617ffffffffffffff5380ec0838000000000000003654e6231 <|
  consChunk 288 0x7ffffffffffffffcd3ec9c1b80000000000000036996fb9a8000000000000004ed6b2be0 <|
  consChunk 288 0x8000000000000001e83007be7ffffffffffffffef5a0b2fe8000000000000001ffa0d056 <|
  consChunk 288 0x7fffffffffffffff8554a5048000000000000001261858f87ffffffffffffffeba9899c8 <|
  consChunk 288 0x8000000000000000c67dcf5a80000000000000008cba3fb97fffffffffffffff4c8586f5 <|
  consChunk 288 0x80000000000000003829a6287fffffffffffffff6ec07ce07fffffffffffffffe7c193ed <|
  consChunk 288 0x80000000000000001cefd9c57fffffffffffffff8be455a380000000000000006736ed76 <|
  consChunk 288 0x8000000000000000563c456180000000000000000ecd2005800000000000000067560498 <|
  consChunk 288 0x800000000014c87b0d97f4f0800000000050f52e023ee80d7ffffffffffffffffd63d7ec <|
  consChunk 288 0x800000000001e80a9aa9b960800000000003d5cbe8b9df318000000000058767fcd9a866 <|
  consChunk 288 0x800000000000351356fc8986800000000000a5ca8176031e8000000000018da09f034ddf <|
  consChunk 288 0x8000000000003340728ff80780000000000044158740560d8000000000008f95827a8417 <|
  consChunk 288 0x8000000000000c5508013d0080000000000014c39e41839780000000000009ba428579ed <|
  consChunk 288 0x8000000000000d7a41304f1f800000000000005a3f58e9bb800000000000175a8a2b0c72 <|
  consChunk 288 0x800000000000080f66fac948800000000000068ee1f7ebd5800000000000020fa523694f <|
  consChunk 288 0x800000000000002619d0721b80000000000006cd04232c63800000000000008427ec0595 <|
  consChunk 288 0x80000000000000001e3f85dc800000000000000240e4b3f5800000000000047a3ffe7182 <|
  0x800000000000811406e40cb28000000000001f2d41e011ad8000000000000000166ea88a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2500` pass. -/
theorem node2500_first : firstCheck 2500 node2500 = true := by
  cega

/-- The fields `13` to `24` of the node `2500` pass. -/
theorem node2500_second : fieldsCheck 13 12 2500 node2500 = true := by
  cega

/-- The stored value of the node `2501`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2501 : ℕ :=
  consChunk 288 0x7ffffffffffffff9fb2901d07ffffffffffffff50f45736f800000000000000372b8e3f8 <|
  consChunk 288 0x7ffffffffffffffcc7eb3a168000000000000003766c9d048000000000000005000e473e <|
  consChunk 288 0x8000000000000001ef63d9377ffffffffffffffef19f70528000000000000002071bb9c1 <|
  consChunk 288 0x7fffffffffffffff838119dc80000000000000012a6f9b707ffffffffffffffeb5d39e1b <|
  consChunk 288 0x8000000000000000c9700b9580000000000000008ece2b9e7fffffffffffffff49ea793c <|
  consChunk 288 0x800000000000000038f6a0ae7fffffffffffffff6c9e83157fffffffffffffffe766a1b0 <|
  consChunk 288 0x80000000000000001d60b6b77fffffffffffffff8a29a794800000000000000068bb3cd7 <|
  consChunk 288 0x800000000000000057840ee580000000000000000f05a259800000000000000068d8a6e5 <|
  consChunk 288 0x80000000001512ab1e00a9248000000000517deecd4c101f7ffffffffffffffffd5a8804 <|
  consChunk 288 0x800000000001ef21a618e131800000000003e411f8cbf7208000000000059be1d76892e9 <|
  consChunk 288 0x80000000000035cdc38f7c7c800000000000a832d1877146800000000001936cbb09e8d6 <|
  consChunk 288 0x80000000000033ff24506fd480000000000045121ee129ae80000000000091ab6f541f68 <|
  consChunk 288 0x8000000000000c834cb32d188000000000001510704cd52280000000000009dea8bceb8d <|
  consChunk 288 0x8000000000000dac72964a10800000000000005b9c08603d80000000000017b1d26b365b <|
  consChunk 288 0x800000000000082d97d888a480000000000006a76506082680000000000002173331f979 <|
  consChunk 288 0x8000000000000026aadd8ec580000000000006e650f68daf80000000000000862055d6c6 <|
  consChunk 288 0x80000000000000001eb792d5800000000000000249f0224c800000000000048b0880c4d7 <|
  0x8000000000008159985a36638000000000001f4dd2fee925800000000000000016837beb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2501` pass. -/
theorem node2501_first : firstCheck 2501 node2501 = true := by
  cega

/-- The fields `13` to `24` of the node `2501` pass. -/
theorem node2501_second : fieldsCheck 13 12 2501 node2501 = true := by
  cega

/-- The stored value of the node `2502`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2502 : ℕ :=
  consChunk 288 0x7ffffffffffffff9e452167d7ffffffffffffff4e5b9331280000000000000038084e3ae <|
  consChunk 288 0x7ffffffffffffffcbb96eb7e80000000000000038399be2b80000000000000051320fafa <|
  consChunk 288 0x8000000000000001f6d2f4ab7ffffffffffffffeed83046880000000000000020ed4a2c0 <|
  consChunk 288 0x7fffffffffffffff8197d53280000000000000012eee66687ffffffffffffffeb0e00f66 <|
  consChunk 288 0x8000000000000000cc7e74dc800000000000000090e873017fffffffffffffff4731bdd0 <|
  consChunk 288 0x800000000000000039d3b7157fffffffffffffff6a6b754a7fffffffffffffffe712aa3d <|
  consChunk 288 0x80000000000000001dcbf1f77fffffffffffffff885ca99280000000000000006a440f4f <|
  consChunk 288 0x800000000000000058d3753780000000000000000f37a17780000000000000006a670321 <|
  consChunk 288 0x8000000000155e84b721af4480000000005207ec5d6238067ffffffffffffffffd57197a <|
  consChunk 288 0x800000000001f67eefe4b7e8800000000003f2cecdfb4a46800000000005b0fecea6340c <|
  consChunk 288 0x800000000000368ed9b10be2800000000000aab9f21eba748000000000019973f2d4db1a <|
  consChunk 288 0x80000000000034c8be64c71a800000000000461e0fc6408a80000000000093dc1dcb7010 <|
  consChunk 288 0x8000000000000cb20cc33e2a8000000000001562ddd837fe8000000000000a05d1531235 <|
  consChunk 288 0x8000000000000de10848d169800000000000005cc16b99c1800000000000180e62dbde0a <|
  consChunk 288 0x800000000000084dd72c322280000000000006c026c82137800000000000021fc962fc34 <|
  consChunk 288 0x80000000000000271babae3f8000000000000700c7e452578000000000000087e1cbd311 <|
  consChunk 288 0x80000000000000001f31647f80000000000000024e0b0202800000000000049c5c7c2a37 <|
  0x800000000000819f6e9f8da68000000000001f6e956624aa800000000000000016984f9e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2502` pass. -/
theorem node2502_first : firstCheck 2502 node2502 = true := by
  cega

/-- The fields `13` to `24` of the node `2502` pass. -/
theorem node2502_second : fieldsCheck 13 12 2502 node2502 = true := by
  cega

/-- The stored value of the node `2503`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2503 : ℕ :=
  consChunk 288 0x7ffffffffffffff9cd01fad67ffffffffffffff4bb70c5fd80000000000000038eaadc0a <|
  consChunk 288 0x7ffffffffffffffcaef5da2180000000000000039117de218000000000000005269c7d5f <|
  consChunk 288 0x8000000000000001fe78190a7ffffffffffffffee94d5359800000000000000216c5f310 <|
  consChunk 288 0x7fffffffffffffff7f9b3f8880000000000000013390f6e57ffffffffffffffeabc29d56 <|
  consChunk 288 0x8000000000000000cfa64a3f800000000000000093094b387fffffffffffffff445e98ac <|
  consChunk 288 0x80000000000000003abec4377fffffffffffffff6828d1797fffffffffffffffe6c4581d <|
  consChunk 288 0x80000000000000001e32b95c7fffffffffffffff867f41b680000000000000006bd18d78 <|
  consChunk 288 0x80000000000000005a2a002e80000000000000000f644c2680000000000000006c00186d <|
  consChunk 288 0x800000000015abef12307b2e80000000005293268fb3c7297ffffffffffffffffd589871 <|
  consChunk 288 0x800000000001fe1bdca5e83880000000000401f8395ce31f800000000005c6b1ce597e96 <|
  consChunk 288 0x8000000000003756055d493e800000000000ad5c93550fca8000000000019fb07ec2fb27 <|
  consChunk 288 0x800000000000359c027fdf0a80000000000047379935d0588000000000009624a17b67d5 <|
  consChunk 288 0x8000000000000ce14f4451ba80000000000015ba3b66305a8000000000000a2f65292d0c <|
  consChunk 288 0x8000000000000e17c1b0beb5800000000000005db8c61017800000000000186f9e9f73e0 <|
  consChunk 288 0x800000000000086fe5c6dea980000000000006d92b58a9988000000000000229455221c4 <|
  consChunk 288 0x800000000000002771d9c61f800000000000071c4a1563f7800000000000008976093287 <|
  consChunk 288 0x80000000000000001fad016780000000000000024e2dd6bc80000000000004ae2fcc3a94 <|
  0x80000000000081e5633470a48000000000001f8f766cd0aa800000000000000016ad3143

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2503` pass. -/
theorem node2503_first : firstCheck 2503 node2503 = true := by
  cega

/-- The fields `13` to `24` of the node `2503` pass. -/
theorem node2503_second : fieldsCheck 13 12 2503 node2503 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
