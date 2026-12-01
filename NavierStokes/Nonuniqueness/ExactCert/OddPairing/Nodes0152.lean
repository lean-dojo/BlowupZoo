/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0140
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1216` to `1223` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1216` to `1223`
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

* `node1216` to `node1223`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1216_first`, `_second` to `node1223_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1216`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1216 : ℕ :=
  consChunk 288 0x8000000000000017fa680d4d80000000000000837036b32c7fffffffffffff8ab46ad7ec <|
  consChunk 288 0x80000000000000136bd8c4907fffffffffffffe55d2a61ae7fffffffffffffdb643b7b5f <|
  consChunk 288 0x7ffffffffffffff4c72b40c8800000000000000a75a7fc8b7ffffffffffffff0a96a79d1 <|
  consChunk 288 0x80000000000000055f38eed97ffffffffffffffa589ed9e6800000000000000ace463975 <|
  consChunk 288 0x7ffffffffffffffbb0f7c6e77ffffffffffffffbd3ad31ae80000000000000055afd4d16 <|
  consChunk 288 0x7ffffffffffffffeaba6b81b8000000000000004f09c01ae7ffffffffffffffffb330512 <|
  consChunk 288 0x7fffffffffffffff66e966a88000000000000002e271b0967ffffffffffffffd736bf3c1 <|
  consChunk 288 0x7ffffffffffffffdd97061087fffffffffffffff551c39567ffffffffffffffcda08b9a0 <|
  consChunk 288 0x800000000000001042b661de800000000000001f1d7b78fd7ffffffffffffffff072a599 <|
  consChunk 288 0x8000000000000005395e60d980000000000000050eaa4e8d8000000000000007ec2d67ec <|
  consChunk 288 0x8000000000000002649ce7bf8000000000000005561c4f0a8000000000000003e5524501 <|
  consChunk 288 0x8000000000000004d5de0077800000000000000417583c0380000000000000027cc81a3e <|
  consChunk 288 0x80000000000000000f86651f80000000000000046b71a29e800000000000000079a7d95f <|
  consChunk 288 0x80000000000000017b64074180000000000000000ccd8d1d8000000000000005a653111f <|
  consChunk 288 0x800000000000000419eed96380000000000000001de226bf800000000000000237410cf6 <|
  consChunk 288 0x80000000000000000566804f80000000000000023805eaf08000000000000000bf68a7dc <|
  consChunk 288 0x800000000000000d9c9a39aa8000000000000000d602bea08000000000000001e01fc96b <|
  0x80000000000004fc7039843d80000000000012ce429ec6688000000000000001a91c0c07

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1216` pass. -/
theorem node1216_first : firstCheck 1216 node1216 = true := by
  cega

/-- The fields `13` to `24` of the node `1216` pass. -/
theorem node1216_second : fieldsCheck 13 12 1216 node1216 = true := by
  cega

/-- The stored value of the node `1217`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1217 : ℕ :=
  consChunk 288 0x8000000000000017888294c38000000000000081061a275d7fffffffffffff8ce3c9448c <|
  consChunk 288 0x80000000000000131354de757fffffffffffffe5db94666d7fffffffffffffdc0df8ec1c <|
  consChunk 288 0x7ffffffffffffff4f9ab3809800000000000000a47322a3a7ffffffffffffff0f30f5be8 <|
  consChunk 288 0x80000000000000054660c2d27ffffffffffffffa705ca4a1800000000000000a9a96bb34 <|
  consChunk 288 0x7ffffffffffffffbc1fb9e6c7ffffffffffffffbe7c55af980000000000000054034bc9f <|
  consChunk 288 0x7ffffffffffffffeb2f3196e8000000000000004d8426d537ffffffffffffffffb118331 <|
  consChunk 288 0x7fffffffffffffff68ebc2e48000000000000002d79edfb17ffffffffffffffd80072cc0 <|
  consChunk 288 0x7ffffffffffffffde21997717fffffffffffffff58c06d2e7ffffffffffffffcea4eb70b <|
  consChunk 288 0x800000000000000cde9f62fe80000000000000182ae494237fffffffffffffffef64e2f7 <|
  consChunk 288 0x8000000000000003e910dd61800000000000000406a8a7648000000000000005fa0ecd73 <|
  consChunk 288 0x80000000000000017f11324b8000000000000003be2adba3800000000000000307613c2c <|
  consChunk 288 0x8000000000000003c279b1db80000000000000030a08f30f80000000000000020217a560 <|
  consChunk 288 0x80000000000000000c38b72a80000000000000030905806980000000000000006882b6a1 <|
  consChunk 288 0x80000000000000010bc14abf8000000000000000095c899c80000000000000040515478c <|
  consChunk 288 0x8000000000000002d25f715880000000000000001387c32580000000000000018094006f <|
  consChunk 288 0x80000000000000000434355a80000000000000018881bb7380000000000000007cbef8da <|
  consChunk 288 0x800000000000000d5bf894c880000000000000008c8ddcc2800000000000000153238209 <|
  0x8000000000000456df40a605800000000000129ff8a479e28000000000000001a8f05445

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1217` pass. -/
theorem node1217_first : firstCheck 1217 node1217 = true := by
  cega

/-- The fields `13` to `24` of the node `1217` pass. -/
theorem node1217_second : fieldsCheck 13 12 1217 node1217 = true := by
  cega

/-- The stored value of the node `1218`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1218 : ℕ :=
  consChunk 288 0x80000000000000171a2b205b800000000000007ea8c09b4e7fffffffffffff8f05f8f16c <|
  consChunk 288 0x8000000000000012bccdeab67fffffffffffffe65662f3957fffffffffffffdcb3fd3ac4 <|
  consChunk 288 0x7ffffffffffffff52aeeb3fc800000000000000a19517e817ffffffffffffff13a29c0c8 <|
  consChunk 288 0x80000000000000052e3ae5377ffffffffffffffa87b418d6800000000000000a68c06aab <|
  consChunk 288 0x7ffffffffffffffbd2fa690b7ffffffffffffffbfb69c19d800000000000000526c3ea40 <|
  consChunk 288 0x7ffffffffffffffeb98ea2d18000000000000004c0d466e47ffffffffffffffffad0606e <|
  consChunk 288 0x7fffffffffffffff6b3bdf3a8000000000000002ccabef0e7ffffffffffffffd8c479933 <|
  consChunk 288 0x7ffffffffffffffdeadb83957fffffffffffffff5c639f2d7ffffffffffffffcf9cb281f <|
  consChunk 288 0x800000000000000ab3d9f7dc8000000000000012fcf030e57fffffffffffffffee860601 <|
  consChunk 288 0x8000000000000002f35c1aad800000000000000372a9619b8000000000000004919e0a1d <|
  consChunk 288 0x8000000000000000f58e393d8000000000000002a08dac4680000000000000028785f809 <|
  consChunk 288 0x80000000000000030baeb917800000000000000242082fe28000000000000001bb2ee80e <|
  consChunk 288 0x800000000000000009f7bce08000000000000002150d7d728000000000000000581f448e <|
  consChunk 288 0x8000000000000000be0b72338000000000000000065f66e38000000000000002f2f0e82f <|
  consChunk 288 0x8000000000000001fc1e551a80000000000000000d11a99c800000000000000103f2aab5 <|
  consChunk 288 0x8000000000000000037208ad8000000000000001110494728000000000000000509ac62d <|
  consChunk 288 0x800000000000000d1cad11c080000000000000005d2fe2598000000000000000f3f77bbb <|
  0x80000000000003c792330c2b8000000000001271d23f12778000000000000001a8ce9de6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1218` pass. -/
theorem node1218_first : firstCheck 1218 node1218 = true := by
  cega

/-- The fields `13` to `24` of the node `1218` pass. -/
theorem node1218_second : fieldsCheck 13 12 1218 node1218 = true := by
  cega

/-- The stored value of the node `1219`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1219 : ℕ :=
  consChunk 288 0x8000000000000016ae90b8d4800000000000007c57537d1d7fffffffffffff911c0f5e9f <|
  consChunk 288 0x800000000000001267c2fabc7fffffffffffffe6ce47bdcb7fffffffffffffdd56e38bed <|
  consChunk 288 0x7ffffffffffffff55b61dc218000000000000009ebed00cb7ffffffffffffff17f51f023 <|
  consChunk 288 0x80000000000000051691f8a27ffffffffffffffa9ee73c42800000000000000a38495a56 <|
  consChunk 288 0x7ffffffffffffffbe418c6f47ffffffffffffffc0e9bfeb580000000000000050e4d42ec <|
  consChunk 288 0x7ffffffffffffffebfb61c058000000000000004aa2218697ffffffffffffffffa8becac <|
  consChunk 288 0x7fffffffffffffff6db7279b8000000000000002c18581457ffffffffffffffd983079f3 <|
  consChunk 288 0x7ffffffffffffffdf3b337bb7fffffffffffffff5fef27637ffffffffffffffd08a5c089 <|
  consChunk 288 0x8000000000000009488b8d86800000000000000f2859d67e7fffffffffffffffeddfc176 <|
  consChunk 288 0x80000000000000024895a904800000000000000322a22d6b80000000000000039205537f <|
  consChunk 288 0x8000000000000000a80f88e08000000000000001e4d25b3d8000000000000002441bfaa2 <|
  consChunk 288 0x8000000000000002951c0ca48000000000000001b6c2daf680000000000000019786966f <|
  consChunk 288 0x80000000000000000851c8e780000000000000017592036680000000000000004af9579b <|
  consChunk 288 0x800000000000000089cd68178000000000000000049df2788000000000000002449c44ac <|
  consChunk 288 0x8000000000000001750738068000000000000000090c30ae8000000000000000b35220d6 <|
  consChunk 288 0x80000000000000000379b31b8000000000000000c22ab6408000000000000000350dc133 <|
  consChunk 288 0x800000000000000cdeafc4da80000000000000004039e9eb8000000000000000b5260613 <|
  0x800000000000034d23deecb98000000000001243bbc4f4ae8000000000000001a8b8c039

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1219` pass. -/
theorem node1219_first : firstCheck 1219 node1219 = true := by
  cega

/-- The fields `13` to `24` of the node `1219` pass. -/
theorem node1219_second : fieldsCheck 13 12 1219 node1219 = true := by
  cega

/-- The stored value of the node `1220`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1220 : ℕ :=
  consChunk 288 0x800000000000001644e6966f800000000000007a10fee4d37fffffffffffff93271b3ef5 <|
  consChunk 288 0x800000000000001213b5d83e7fffffffffffffe743f155f77fffffffffffffddf744a627 <|
  consChunk 288 0x7ffffffffffffff58b6e2a798000000000000009beecc15c7ffffffffffffff1c31e12a3 <|
  consChunk 288 0x8000000000000004ff3274917ffffffffffffffab6363eb6800000000000000a08b941d8 <|
  consChunk 288 0x7ffffffffffffffbf579ce2a7ffffffffffffffc215db0c68000000000000004f673ebda <|
  consChunk 288 0x7ffffffffffffffec5a5b50f800000000000000493fc4bdd7ffffffffffffffffa5f7300 <|
  consChunk 288 0x7fffffffffffffff703b94e08000000000000002b61943517ffffffffffffffda3c53b14 <|
  consChunk 288 0x7ffffffffffffffdfc9d79927fffffffffffffff634ceda37ffffffffffffffd1705ff72 <|
  consChunk 288 0x8000000000000008313e66fd800000000000000c4e983da37fffffffffffffffed7af2db <|
  consChunk 288 0x8000000000000001d0fec7c08000000000000002e5265f518000000000000002d544918f <|
  consChunk 288 0x80000000000000007d93994580000000000000016dc0736980000000000000021773af6c <|
  consChunk 288 0x800000000000000242f37611800000000000000159bdb784800000000000000180df5803 <|
  consChunk 288 0x800000000000000006fbb351800000000000000111deced2800000000000000041342732 <|
  consChunk 288 0x8000000000000000679d188a800000000000000004048b988000000000000001d5032360 <|
  consChunk 288 0x800000000000000120bbb9f18000000000000000066fefdb8000000000000000819e8fc6 <|
  consChunk 288 0x80000000000000000405051480000000000000008f632193800000000000000024dc9f13 <|
  consChunk 288 0x800000000000000ca1f8f6bf80000000000000002f25adb580000000000000008bedc20b <|
  0x80000000000002e618d44cdd8000000000001215d0c8276c8000000000000001a8ac55ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1220` pass. -/
theorem node1220_first : firstCheck 1220 node1220 = true := by
  cega

/-- The fields `13` to `24` of the node `1220` pass. -/
theorem node1220_second : fieldsCheck 13 12 1220 node1220 = true := by
  cega

/-- The stored value of the node `1221`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1221 : ℕ :=
  consChunk 288 0x8000000000000015dc890f998000000000000077d515352c7fffffffffffff952800a57f <|
  consChunk 288 0x8000000000000011c046d9737fffffffffffffe7b7ec32827fffffffffffffde95973453 <|
  consChunk 288 0x7ffffffffffffff5bb63128980000000000000099241e3947ffffffffffffff20607ea21 <|
  consChunk 288 0x8000000000000004e7f4fda47ffffffffffffffacdcf14d08000000000000009d9af1431 <|
  consChunk 288 0x7ffffffffffffffc0733ab167ffffffffffffffc33b108948000000000000004deeb3653 <|
  consChunk 288 0x7ffffffffffffffecb8ef5c480000000000000047e3bbe187ffffffffffffffffa5f9b70 <|
  consChunk 288 0x7fffffffffffffff72ad238e8000000000000002aa5d61997ffffffffffffffdaf09cc96 <|
  consChunk 288 0x7ffffffffffffffe059553b17fffffffffffffff666c70997ffffffffffffffd250dcfb9 <|
  consChunk 288 0x80000000000000072b22897f800000000000000a2e2b212c7fffffffffffffffed5c0446 <|
  consChunk 288 0x800000000000000178723ca08000000000000002995c53ac8000000000000002431dccc0 <|
  consChunk 288 0x800000000000000064aa9f70800000000000000120ae87ed8000000000000001e4541ef5 <|
  consChunk 288 0x8000000000000001fe58b31180000000000000011ae59415800000000000000163631e1d <|
  consChunk 288 0x800000000000000005dd3d4a8000000000000000d48941d680000000000000003985e3ad <|
  consChunk 288 0x800000000000000051a25d06800000000000000003ddcf54800000000000000187916180 <|
  consChunk 288 0x8000000000000000e9bcc026800000000000000004b0555880000000000000006389bcd9 <|
  consChunk 288 0x80000000000000000464b9a480000000000000006f41f4a180000000000000001ba41027 <|
  consChunk 288 0x800000000000000c66812303800000000000000024d52d938000000000000000707ca7f1 <|
  0x80000000000002912419fb7380000000000011e8324ea5c08000000000000001a8a660f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1221` pass. -/
theorem node1221_first : firstCheck 1221 node1221 = true := by
  cega

/-- The fields `13` to `24` of the node `1221` pass. -/
theorem node1221_second : fieldsCheck 13 12 1221 node1221 = true := by
  cega

/-- The stored value of the node `1222`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1222 : ℕ :=
  consChunk 288 0x8000000000000015751982718000000000000075a32a2b437fffffffffffff971f5e02ab <|
  consChunk 288 0x80000000000000116d49b8d87fffffffffffffe82a8b32ca7fffffffffffffdf3217cc70 <|
  consChunk 288 0x7ffffffffffffff5eb649aef800000000000000965ec86aa7ffffffffffffff24858c1db <|
  consChunk 288 0x8000000000000004d0c60f527ffffffffffffffae5c1546d8000000000000009aaf17d8e <|
  consChunk 288 0x7ffffffffffffffc19474f957ffffffffffffffc45992c3e8000000000000004c7828d90 <|
  consChunk 288 0x7ffffffffffffffed191031c800000000000000468c6be257ffffffffffffffffa96458c <|
  consChunk 288 0x7fffffffffffffff74f9fd6280000000000000029e55f6427ffffffffffffffdba02d630 <|
  consChunk 288 0x7ffffffffffffffe0e931a777fffffffffffffff694684d57ffffffffffffffd32d554b4 <|
  consChunk 288 0x800000000000000624c08fdb8000000000000008a4e0292e7fffffffffffffffed805471 <|
  consChunk 288 0x8000000000000001379363cd80000000000000023975c6f18000000000000001d9aaec3d <|
  consChunk 288 0x80000000000000005349b8878000000000000000ed64c2cf8000000000000001a06f2550 <|
  consChunk 288 0x8000000000000001ba23e45c8000000000000000eeed11308000000000000001367c3561 <|
  consChunk 288 0x800000000000000004fe40118000000000000000ae3f29d2800000000000000032f8f578 <|
  consChunk 288 0x800000000000000043dc6176800000000000000003812e1680000000000000014a0ee76d <|
  consChunk 288 0x8000000000000000c1f5b855800000000000000003974135800000000000000050d9d1fe <|
  consChunk 288 0x8000000000000000040fa2e680000000000000005b4450ed8000000000000000163720a8 <|
  consChunk 288 0x800000000000000c2c40f6b180000000000000001dd1ed2280000000000000005d9a0670 <|
  0x800000000000024e8872347280000000000011bb2131bd938000000000000001a8a0ca86

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1222` pass. -/
theorem node1222_first : firstCheck 1222 node1222 = true := by
  cega

/-- The fields `13` to `24` of the node `1222` pass. -/
theorem node1222_second : fieldsCheck 13 12 1222 node1222 = true := by
  cega

/-- The stored value of the node `1223`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1223 : ℕ :=
  consChunk 288 0x80000000000000150e8b6ea080000000000000737b1f84337fffffffffffff990d7f79e8 <|
  consChunk 288 0x80000000000000111acefb0a7fffffffffffffe89bdc7dbd7fffffffffffffdfccbddc18 <|
  consChunk 288 0x7ffffffffffffff61b639e36800000000000000939fe32347ffffffffffffff28a1fb92e <|
  consChunk 288 0x8000000000000004b9a957847ffffffffffffffafdf8f2ca80000000000000097c76dedd <|
  consChunk 288 0x7ffffffffffffffc2b9d0bcc7ffffffffffffffc571a59f98000000000000004b02b734d <|
  consChunk 288 0x7ffffffffffffffed7b4c8a480000000000000045393f71e7ffffffffffffffffb00bac8 <|
  consChunk 288 0x7fffffffffffffff771c81a88000000000000002921732197ffffffffffffffdc4b5b644 <|
  consChunk 288 0x7ffffffffffffffe178c299a7fffffffffffffff6bdf01a87ffffffffffffffd4068b3ec <|
  consChunk 288 0x80000000000000052e1c5dcb80000000000000079f7f82c87fffffffffffffffeddd3e37 <|
  consChunk 288 0x800000000000000112445b378000000000000001d55830118000000000000001a37e2b9f <|
  consChunk 288 0x8000000000000000455c19d18000000000000000cf71ba8680000000000000015463a686 <|
  consChunk 288 0x8000000000000001743bdb5a8000000000000000d20c9f288000000000000000ff6145a7 <|
  consChunk 288 0x80000000000000000463f7d9800000000000000096aadff880000000000000002df07fce <|
  consChunk 288 0x80000000000000003bcbd085800000000000000002e1938c800000000000000114488d50 <|
  consChunk 288 0x8000000000000000a208d542800000000000000003074d84800000000000000044f84dd8 <|
  consChunk 288 0x800000000000000003138a2880000000000000004f0f41f0800000000000000012cf8933 <|
  consChunk 288 0x800000000000000bf3314ed88000000000000000184cf83980000000000000004feff77f <|
  0x800000000000021cf4fd83e8800000000000118ea8377cb08000000000000001a89a5a46

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1223` pass. -/
theorem node1223_first : firstCheck 1223 node1223 = true := by
  cega

/-- The fields `13` to `24` of the node `1223` pass. -/
theorem node1223_second : fieldsCheck 13 12 1223 node1223 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
