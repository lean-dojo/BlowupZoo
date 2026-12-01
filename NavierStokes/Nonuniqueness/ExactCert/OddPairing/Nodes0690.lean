/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0678
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5520` to `5527` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5520` to `5527`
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

* `node5520` to `node5527`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5520_first`, `_second` to `node5527_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5520`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5520 : ℕ :=
  consChunk 288 0x800000000000000051c629f78000000000000001145c2eba7ffffffffffffffcc5d01f0b <|
  consChunk 288 0x8000000000000000308f8df57fffffffffffffffb257f8f67fffffffffffffffa83b644e <|
  consChunk 288 0x7fffffffffffffffe4a72d45800000000000000025b0a8e77fffffffffffffffd763f7fd <|
  consChunk 288 0x80000000000000000ee3e9997ffffffffffffffff1de7a9e80000000000000001e9fb106 <|
  consChunk 288 0x7ffffffffffffffff4877f4f7ffffffffffffffff5044a0980000000000000000ed29392 <|
  consChunk 288 0x7ffffffffffffffffc49825780000000000000000d6474348000000000000000001b9c5a <|
  consChunk 288 0x7ffffffffffffffffdea8296800000000000000007fed15d7ffffffffffffffff9c031d4 <|
  consChunk 288 0x7ffffffffffffffffa72bf697ffffffffffffffffe9638f67ffffffffffffffff77ee334 <|
  consChunk 288 0x800000000001dbc2843f7dde80000000005426e733b9dd8a7fffffffffffffffff8050f6 <|
  consChunk 288 0x80000000000002e7c668c4eb80000000000009e10002c87780000000000017d754f5dcda <|
  consChunk 288 0x80000000000007397be5ee5f800000000000000eb201f23c8000000000000167616df422 <|
  consChunk 288 0x800000000000002ef54b68d9800000000000002bae267a6680000000000000da51368ba8 <|
  consChunk 288 0x8000000000000000a2fd8a948000000000000002b01640518000000000000002af8e63a2 <|
  consChunk 288 0x80000000000000008c0fc29e8000000000000001330e6ea18000000000000004fc9fb8b9 <|
  consChunk 288 0x80000000000000001d2816fd8000000000000006355846ee80000000000000001b785487 <|
  consChunk 288 0x80000000000000016397331f8000000000000000405c200380000000000000055881ee46 <|
  consChunk 288 0x8000000000000000245ab41e8000000000000000dfdfb13280000000000000024bb5ce94 <|
  0x8000000000007b61c4dda01a8000000000001f540863b8858000000000000000188d212b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5520` pass. -/
theorem node5520_first : firstCheck 5520 node5520 = true := by
  cega

/-- The fields `13` to `24` of the node `5520` pass. -/
theorem node5520_second : fieldsCheck 13 12 5520 node5520 = true := by
  cega

/-- The stored value of the node `5521`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5521 : ℕ :=
  consChunk 288 0x80000000000000005023290980000000000000010faabf807ffffffffffffffcd2273580 <|
  consChunk 288 0x80000000000000002f7cd9d77fffffffffffffffb3dd65ce7fffffffffffffffa9f362f6 <|
  consChunk 288 0x7fffffffffffffffe55991688000000000000000250678267fffffffffffffffd84d87e5 <|
  consChunk 288 0x80000000000000000e8a475a7ffffffffffffffff248a95880000000000000001dea51b3 <|
  consChunk 288 0x7ffffffffffffffff4d94c5f7ffffffffffffffff52cf59f80000000000000000e6d9c76 <|
  consChunk 288 0x7ffffffffffffffffc74226880000000000000000d1c3d1e8000000000000000002c89c9 <|
  consChunk 288 0x7ffffffffffffffffde32c3e800000000000000007c660c87ffffffffffffffff9d6ee30 <|
  consChunk 288 0x7ffffffffffffffffa8ebe6f7ffffffffffffffffe8c79cf7ffffffffffffffff7ad8fce <|
  consChunk 288 0x800000000001d8a119c97b46800000000053a15f7f94481e7fffffffffffffffff8ec5d4 <|
  consChunk 288 0x80000000000002e407152acc80000000000009ce5e9b082080000000000017b6d58816b3 <|
  consChunk 288 0x800000000000072e748fffbb800000000000000e7f90468f80000000000001647285758d <|
  consChunk 288 0x800000000000002e967ded5b800000000000002b7179918b80000000000000d8acc397a6 <|
  consChunk 288 0x80000000000000009ffdf28b8000000000000002aa5f29918000000000000002aaa28f7b <|
  consChunk 288 0x80000000000000008b5547548000000000000001318e126e8000000000000004ef35df9a <|
  consChunk 288 0x80000000000000001bd83eeb800000000000000627813864800000000000000019fd3550 <|
  consChunk 288 0x8000000000000001601cf24c8000000000000000402ca6b98000000000000005519a6653 <|
  consChunk 288 0x800000000000000023cdb7898000000000000000ddab92f38000000000000002468f6dd4 <|
  0x8000000000007b296b2eddf58000000000001f35c71f617180000000000000001874db20

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5521` pass. -/
theorem node5521_first : firstCheck 5521 node5521 = true := by
  cega

/-- The fields `13` to `24` of the node `5521` pass. -/
theorem node5521_second : fieldsCheck 13 12 5521 node5521 = true := by
  cega

/-- The stored value of the node `5522`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5522 : ℕ :=
  consChunk 288 0x80000000000000004e7d00f180000000000000010b018f367ffffffffffffffcde5c7d8d <|
  consChunk 288 0x80000000000000002e66f0967fffffffffffffffb564d8c87fffffffffffffffabad4bd7 <|
  consChunk 288 0x7fffffffffffffffe60f45838000000000000000245c603b7fffffffffffffffd93a1a56 <|
  consChunk 288 0x80000000000000000e2f5cac7ffffffffffffffff2b583a780000000000000001d324464 <|
  consChunk 288 0x7ffffffffffffffff52d00457ffffffffffffffff554ecfa80000000000000000e067227 <|
  consChunk 288 0x7ffffffffffffffffca074a880000000000000000cd35d1d8000000000000000003e8deb <|
  consChunk 288 0x7ffffffffffffffffddac34e8000000000000000078c9dd17ffffffffffffffff9ed3ecd <|
  consChunk 288 0x7ffffffffffffffffaaaeae67ffffffffffffffffe81a62f7ffffffffffffffff7dcb9fb <|
  consChunk 288 0x800000000001d587fe418b098000000000531c84b242a65c7fffffffffffffffff9e0875 <|
  consChunk 288 0x80000000000002e03e7d50bd80000000000009bc71778dcb80000000000017960e2253cf <|
  consChunk 288 0x800000000000072366e642e1800000000000000e69e37c948000000000000161ca8ba01d <|
  consChunk 288 0x800000000000002e48f7b6cb800000000000002b3adf115e80000000000000d7349e8d6b <|
  consChunk 288 0x80000000000000009d0ac0a58000000000000002a9c5185d8000000000000002a815edc8 <|
  consChunk 288 0x80000000000000008c0ee9f9800000000000000131258dde8000000000000004e881f14e <|
  consChunk 288 0x80000000000000001ce37238800000000000000619b8b61380000000000000001ac0d455 <|
  consChunk 288 0x80000000000000015cdea2c7800000000000000040bdf46980000000000000054bf2a594 <|
  consChunk 288 0x80000000000000002342c66c8000000000000000dba7d931800000000000000241ec3361 <|
  0x8000000000007af112b06e2a8000000000001f179906c2c08000000000000000185cad90

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5522` pass. -/
theorem node5522_first : firstCheck 5522 node5522 = true := by
  cega

/-- The fields `13` to `24` of the node `5522` pass. -/
theorem node5522_second : fieldsCheck 13 12 5522 node5522 = true := by
  cega

/-- The stored value of the node `5523`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5523 : ℕ :=
  consChunk 288 0x80000000000000004ced6f3d8000000000000001067abc947ffffffffffffffcea57ea41 <|
  consChunk 288 0x80000000000000002d623ba97fffffffffffffffb6d8c7507fffffffffffffffad51ea2c <|
  consChunk 288 0x7fffffffffffffffe6b7444d800000000000000023b8c4b77fffffffffffffffda17908a <|
  consChunk 288 0x80000000000000000ddabd7e7ffffffffffffffff318e3cf80000000000000001c868c6a <|
  consChunk 288 0x7ffffffffffffffff579befb7ffffffffffffffff57c9ce880000000000000000da775dd <|
  consChunk 288 0x7ffffffffffffffffcc7c65680000000000000000c8eacdc8000000000000000004d9935 <|
  consChunk 288 0x7ffffffffffffffffdd4defe80000000000000000757982a7ffffffffffffffffa037ecc <|
  consChunk 288 0x7ffffffffffffffffac5b9cc7ffffffffffffffffe795b1c7ffffffffffffffff8091abe <|
  consChunk 288 0x800000000001d274e0d2bc2280000000005298634bf5581e7fffffffffffffffffab20a6 <|
  consChunk 288 0x80000000000002dc758bd57080000000000009aad6d0ec468000000000001775428a01ee <|
  consChunk 288 0x80000000000007185ee722ce800000000000000e60518053800000000000015f40e3aa48 <|
  consChunk 288 0x800000000000002e03779d2e800000000000002b0857eb6e80000000000000d5d03d4f54 <|
  consChunk 288 0x80000000000000009a0856c68000000000000002ac27b2c98000000000000002a6f28d96 <|
  consChunk 288 0x80000000000000008d42ae538000000000000001317942f08000000000000004e5140028 <|
  consChunk 288 0x80000000000000001f2248bb80000000000000060bda332480000000000000001cfd6bb1 <|
  consChunk 288 0x800000000000000159f4b1658000000000000000416c203a8000000000000005470c2641 <|
  consChunk 288 0x800000000000000022b9d9388000000000000000d9e70a0180000000000000023d4bc07a <|
  0x8000000000007ab8b64fbd1c8000000000001ef97b9c8d8b800000000000000018449a3e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5523` pass. -/
theorem node5523_first : firstCheck 5523 node5523 = true := by
  cega

/-- The fields `13` to `24` of the node `5523` pass. -/
theorem node5523_second : fieldsCheck 13 12 5523 node5523 = true := by
  cega

/-- The stored value of the node `5524`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5524 : ℕ :=
  consChunk 288 0x80000000000000004b89d9d98000000000000001022c08c47ffffffffffffffcf6058a94 <|
  consChunk 288 0x80000000000000002c7fb3497fffffffffffffffb82748fc7fffffffffffffffaecdec3c <|
  consChunk 288 0x7fffffffffffffffe7436bee80000000000000002320f7687fffffffffffffffdad6d9dd <|
  consChunk 288 0x80000000000000000d92b1927ffffffffffffffff368b3d880000000000000001bf3a542 <|
  consChunk 288 0x7ffffffffffffffff5b82ca17ffffffffffffffff5a45e9180000000000000000d59491b <|
  consChunk 288 0x7ffffffffffffffffce487fe80000000000000000c523363800000000000000000565044 <|
  consChunk 288 0x7ffffffffffffffffdd477628000000000000000072c5a367ffffffffffffffffa19f84c <|
  consChunk 288 0x7ffffffffffffffffadde0917ffffffffffffffffe7697137ffffffffffffffff82ff822 <|
  consChunk 288 0x800000000001cf655d54f523800000000052150a63d2af677fffffffffffffffffb3980b <|
  consChunk 288 0x80000000000002d8b128015f800000000000099922b198d68000000000001754b856cedf <|
  consChunk 288 0x800000000000070d699f5479800000000000000e4c0f270d800000000000015ca4992bf9 <|
  consChunk 288 0x800000000000002db91ea528800000000000002ad3a944f980000000000000d460445d36 <|
  consChunk 288 0x800000000000000096edc1518000000000000002ad06a2208000000000000002a507046b <|
  consChunk 288 0x80000000000000008dabd111800000000000000131a83a138000000000000004dfa767a1 <|
  consChunk 288 0x8000000000000000209f7a3e8000000000000005fddf7be180000000000000001ec39996 <|
  consChunk 288 0x8000000000000001571a05ad8000000000000000418af2f6800000000000000541f711c0 <|
  consChunk 288 0x80000000000000002232e8788000000000000000d83a315380000000000000023847c037 <|
  0x8000000000007a805a2ed5ac8000000000001edb70aedb1e8000000000000000182c9f74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5524` pass. -/
theorem node5524_first : firstCheck 5524 node5524 = true := by
  cega

/-- The fields `13` to `24` of the node `5524` pass. -/
theorem node5524_second : fieldsCheck 13 12 5524 node5524 = true := by
  cega

/-- The stored value of the node `5525`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5525 : ℕ :=
  consChunk 288 0x80000000000000004a5eba4c8000000000000000fe2224ec7ffffffffffffffd0159e7fe <|
  consChunk 288 0x80000000000000002bc93ccf7fffffffffffffffb945ed9a7fffffffffffffffb0160764 <|
  consChunk 288 0x7fffffffffffffffe7ab837a8000000000000000229814107fffffffffffffffdb6f2cf2 <|
  consChunk 288 0x80000000000000000d5adcb67ffffffffffffffff39f154a80000000000000001b80d714 <|
  consChunk 288 0x7ffffffffffffffff5e4001e7ffffffffffffffff5cc64f980000000000000000d20f550 <|
  consChunk 288 0x7ffffffffffffffffcf37d8180000000000000000c20496480000000000000000056c338 <|
  consChunk 288 0x7ffffffffffffffffddb43518000000000000000070dd52a7ffffffffffffffffa30d4e7 <|
  consChunk 288 0x7ffffffffffffffffaf29bf97ffffffffffffffffe7b168d7ffffffffffffffff84fbaa1 <|
  consChunk 288 0x800000000001cc5796f4a7cf80000000005192883924c7457fffffffffffffffffb600a8 <|
  consChunk 288 0x80000000000002d500cf4987800000000000098708e45f5e8000000000001734c05bca19 <|
  consChunk 288 0x8000000000000702939da1dc800000000000000e1f55ec6a8000000000000159d45cbf99 <|
  consChunk 288 0x800000000000002d60748518800000000000002a9a595d8680000000000000d2ce03d46c <|
  consChunk 288 0x800000000000000093cff1f88000000000000002a989ce0a8000000000000002a104d8c5 <|
  consChunk 288 0x80000000000000008ccb00dc800000000000000130e2fd1e8000000000000004d486eff3 <|
  consChunk 288 0x8000000000000000201461868000000000000005efee431680000000000000001e955eda <|
  consChunk 288 0x8000000000000001540b0ed6800000000000000040f437e480000000000000053bd40923 <|
  consChunk 288 0x800000000000000021adeccd8000000000000000d6713e4f800000000000000232d07864 <|
  0x8000000000007a481494ddac8000000000001ebd8297cc4d80000000000000001814b4f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5525` pass. -/
theorem node5525_first : firstCheck 5525 node5525 = true := by
  cega

/-- The fields `13` to `24` of the node `5525` pass. -/
theorem node5525_second : fieldsCheck 13 12 5525 node5525 = true := by
  cega

/-- The stored value of the node `5526`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5526 : ℕ :=
  consChunk 288 0x8000000000000000496d086e8000000000000000fa5e078d7ffffffffffffffd0c547eb0 <|
  consChunk 288 0x80000000000000002b3f9e927fffffffffffffffba33e7027fffffffffffffffb1294fd0 <|
  consChunk 288 0x7fffffffffffffffe7eeedbd8000000000000000221e5adc7fffffffffffffffdbdfd8ee <|
  consChunk 288 0x80000000000000000d337e447ffffffffffffffff3bb974380000000000000001b2eb53c <|
  consChunk 288 0x7ffffffffffffffff5fce59e7ffffffffffffffff5f4b30180000000000000000cfee17e <|
  consChunk 288 0x7ffffffffffffffffcf468ca80000000000000000bf91ce78000000000000000004ed3b7 <|
  consChunk 288 0x7ffffffffffffffffde95e32800000000000000006fc45837ffffffffffffffffa48157e <|
  consChunk 288 0x7ffffffffffffffffb03d8b47ffffffffffffffffe86f8897ffffffffffffffff8684177 <|
  consChunk 288 0x800000000001c94a9f6003f880000000005110e6edef830f7fffffffffffffffffb2403f <|
  consChunk 288 0x80000000000002d1815fd2c48000000000000974731133218000000000001715ac47c0dc <|
  consChunk 288 0x80000000000006f7e6f15738800000000000000ddd5e65eb8000000000000156cb750a0f <|
  consChunk 288 0x800000000000002cf80877b4800000000000002a621fb55280000000000000d11503b8c1 <|
  consChunk 288 0x800000000000000090d4d4018000000000000002a3167e3380000000000000029bd62306 <|
  consChunk 288 0x80000000000000008b4eede980000000000000012ef767938000000000000004c3bd7d9a <|
  consChunk 288 0x80000000000000001dd5284b8000000000000005e243906080000000000000001ca0d9eb <|
  consChunk 288 0x800000000000000150e07c1080000000000000004025379f8000000000000005344fa623 <|
  consChunk 288 0x8000000000000000212adef58000000000000000d498dd5e80000000000000022d24ee20 <|
  0x8000000000007a102d8374658000000000001e9fd34afe18800000000000000017fcbfe2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5526` pass. -/
theorem node5526_first : firstCheck 5526 node5526 = true := by
  cega

/-- The fields `13` to `24` of the node `5526` pass. -/
theorem node5526_second : fieldsCheck 13 12 5526 node5526 = true := by
  cega

/-- The stored value of the node `5527`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5527 : ℕ :=
  consChunk 288 0x800000000000000048aa2c6e8000000000000000f6d4d60c7ffffffffffffffd16ffcd89 <|
  consChunk 288 0x80000000000000002ada74d77fffffffffffffffbafa15067fffffffffffffffb21148c6 <|
  consChunk 288 0x7fffffffffffffffe814b014800000000000000021b12bab7fffffffffffffffdc304f57 <|
  consChunk 288 0x80000000000000000d196f677ffffffffffffffff3c33b4080000000000000001af71618 <|
  consChunk 288 0x7ffffffffffffffff60682767ffffffffffffffff61d1bf980000000000000000ceecc94 <|
  consChunk 288 0x7ffffffffffffffffcea0c4380000000000000000bdaaed48000000000000000004034bc <|
  consChunk 288 0x7ffffffffffffffffdfd4821800000000000000006f52fab7ffffffffffffffffa5f92e8 <|
  consChunk 288 0x7ffffffffffffffffb12353b7ffffffffffffffffe98bdf07ffffffffffffffff87ae4a0 <|
  consChunk 288 0x800000000001c63e9001fb3a800000000050902a18145cb77fffffffffffffffffa99112 <|
  consChunk 288 0x80000000000002ce4e81defc8000000000000961793dc60980000000000016f7ad3b02f6 <|
  consChunk 288 0x80000000000006ed6895cd32800000000000000d954f86e380000000000001539bfe7619 <|
  consChunk 288 0x800000000000002c8587cc88800000000000002a359ed2f980000000000000cf40a9d953 <|
  consChunk 288 0x80000000000000008e17dcda80000000000000029e4399ac80000000000000029802f880 <|
  consChunk 288 0x80000000000000008a7eeef080000000000000012c64d5968000000000000004b0738108 <|
  consChunk 288 0x80000000000000001b70d81c8000000000000005d50b9b8680000000000000001a977106 <|
  consChunk 288 0x80000000000000014e13854580000000000000003fd35d3380000000000000052bbebae7 <|
  consChunk 288 0x800000000000000020a9b7c88000000000000000d2fe3206800000000000000227914f9a <|
  0x80000000000079d875e7b44b8000000000001e824bd44c23800000000000000017e4d20d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5527` pass. -/
theorem node5527_first : firstCheck 5527 node5527 = true := by
  cega

/-- The fields `13` to `24` of the node `5527` pass. -/
theorem node5527_second : fieldsCheck 13 12 5527 node5527 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
