/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0696
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5664` to `5671` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5664` to `5671`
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

* `node5664` to `node5671`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5664_first`, `_second` to `node5671_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5664`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5664 : ℕ :=
  consChunk 288 0x80000000000000000805e0bb8000000000000000191e242a7fffffffffffffffaea0a5f3 <|
  consChunk 288 0x800000000000000004adb3f57ffffffffffffffff887784f7ffffffffffffffff7bb455a <|
  consChunk 288 0x7ffffffffffffffffd530646800000000000000003a2cedc7ffffffffffffffffc0dca02 <|
  consChunk 288 0x80000000000000000174cf927ffffffffffffffffe933610800000000000000002fffb42 <|
  consChunk 288 0x7ffffffffffffffffed948557ffffffffffffffffefcaea78000000000000000017ba2bc <|
  consChunk 288 0x7fffffffffffffffff9684348000000000000000014a42ae7ffffffffffffffffff91f36 <|
  consChunk 288 0x7fffffffffffffffffd6585a800000000000000000cdeddb7fffffffffffffffff6d86db <|
  consChunk 288 0x7fffffffffffffffff78ddc97fffffffffffffffffe8b1337fffffffffffffffff2dd811 <|
  consChunk 288 0x800000000000b2dbc34f97a9800000000020e1575e7297c37fffffffffffffffffec7d4e <|
  consChunk 288 0x800000000000014f759e707380000000000003636a3fd0d28000000000000a37ca20ea16 <|
  consChunk 288 0x80000000000002e5fcbf3818800000000000000264747d8f800000000000006f49cbc14f <|
  consChunk 288 0x800000000000000e9124489980000000000000151e8c3b568000000000000047a8c0333e <|
  consChunk 288 0x80000000000000000dd782258000000000000001a1b7457e80000000000000016a733554 <|
  consChunk 288 0x800000000000000065d6781480000000000000008907432c80000000000000012cc1a07d <|
  consChunk 288 0x800000000000000007ae3f748000000000000001eb887a4280000000000000001769387a <|
  consChunk 288 0x8000000000000000824d20158000000000000000301a1433800000000000000239613f09 <|
  consChunk 288 0x8000000000000000035a6c85800000000000000055b425758000000000000000a78d0c6f <|
  0x8000000000005e8ca623113480000000000011f23d7b6b9380000000000000000d05672c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5664` pass. -/
theorem node5664_first : firstCheck 5664 node5664 = true := by
  cega

/-- The fields `13` to `24` of the node `5664` pass. -/
theorem node5664_second : fieldsCheck 13 12 5664 node5664 = true := by
  cega

/-- The stored value of the node `5665`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5665 : ℕ :=
  consChunk 288 0x800000000000000007e32072800000000000000018aa6e097fffffffffffffffb017d586 <|
  consChunk 288 0x80000000000000000499ea247ffffffffffffffff8a82a967ffffffffffffffff7dfa3f5 <|
  consChunk 288 0x7ffffffffffffffffd5dd3fd80000000000000000392828b7ffffffffffffffffc1e57d4 <|
  consChunk 288 0x8000000000000000016ec0817ffffffffffffffffe989d26800000000000000002f38748 <|
  consChunk 288 0x7ffffffffffffffffeddbd7c7fffffffffffffffff017a9d80000000000000000175ce58 <|
  consChunk 288 0x7fffffffffffffffff97bdf380000000000000000144b8997ffffffffffffffffff8d939 <|
  consChunk 288 0x7fffffffffffffffffd77679800000000000000000cad1087fffffffffffffffff703ee0 <|
  consChunk 288 0x7fffffffffffffffff7b2b147fffffffffffffffffe97fbb7fffffffffffffffff315848 <|
  consChunk 288 0x800000000000b191f6e193aa800000000020a659ff92d28c7fffffffffffffffffec89b6 <|
  consChunk 288 0x800000000000014d602f2650800000000000035c9073c5f18000000000000a26b2eff6f3 <|
  consChunk 288 0x80000000000002e0ec3fae2780000000000000025362e541800000000000006e46e07138 <|
  consChunk 288 0x800000000000000e6cafd8248000000000000015005b37ba8000000000000047072f9991 <|
  consChunk 288 0x80000000000000000d88e29e80000000000000019f7517948000000000000001688a52b2 <|
  consChunk 288 0x800000000000000064eadafa800000000000000087e30295800000000000000127ed3dd8 <|
  consChunk 288 0x80000000000000000726e9898000000000000001e793c44880000000000000001743b805 <|
  consChunk 288 0x800000000000000081b21ecd80000000000000002f7a23fa8000000000000002350d4b65 <|
  consChunk 288 0x8000000000000000034aa9df8000000000000000554de8638000000000000000a5bca9f9 <|
  0x8000000000005e5d0c99573780000000000011df85b5d9c880000000000000000cf43c26

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5665` pass. -/
theorem node5665_first : firstCheck 5665 node5665 = true := by
  cega

/-- The fields `13` to `24` of the node `5665` pass. -/
theorem node5665_second : fieldsCheck 13 12 5665 node5665 = true := by
  cega

/-- The stored value of the node `5666`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5666 : ℕ :=
  consChunk 288 0x800000000000000007b00aeb8000000000000000182760ff7fffffffffffffffb1991f77 <|
  consChunk 288 0x8000000000000000047910ed7ffffffffffffffff8d677187ffffffffffffffff812a617 <|
  consChunk 288 0x7ffffffffffffffffd7399d48000000000000000037e469a7ffffffffffffffffc3a805c <|
  consChunk 288 0x80000000000000000163d1c57ffffffffffffffffea5ded3800000000000000002dd703f <|
  consChunk 288 0x7ffffffffffffffffee7ebc37fffffffffffffffff05ee8f800000000000000001694614 <|
  consChunk 288 0x7fffffffffffffffff9d54948000000000000000013c184d7ffffffffffffffffffb3c15 <|
  consChunk 288 0x7fffffffffffffffffd637b3800000000000000000c3c9407fffffffffffffffff72b300 <|
  consChunk 288 0x7fffffffffffffffff7e74497fffffffffffffffffe7ee8c7fffffffffffffffff36ef3f <|
  consChunk 288 0x800000000000b04a3fe086ed8000000000206bab49fe637f7fffffffffffffffffee85ab <|
  consChunk 288 0x800000000000014b331bf6108000000000000355b1a1e2c28000000000000a1582e84323 <|
  consChunk 288 0x80000000000002dbe0708e05800000000000000233d92e36800000000000006d35247515 <|
  consChunk 288 0x800000000000000e42a16e0f8000000000000014d7a9a24380000000000000465b78cb2a <|
  consChunk 288 0x80000000000000000d37327080000000000000019853f0708000000000000001640c6273 <|
  consChunk 288 0x800000000000000062e037ff8000000000000000860dc2f380000000000000011fc6272d <|
  consChunk 288 0x800000000000000004fc855e8000000000000001e3a2444280000000000000001529319b <|
  consChunk 288 0x8000000000000000808ac3f980000000000000002e520a0a80000000000000023036c2e2 <|
  consChunk 288 0x8000000000000000033b291f80000000000000005484a6ed8000000000000000a3ca15e6 <|
  0x8000000000005e2db6cb1d2f80000000000011ccf1f53af580000000000000000ce30b84

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5666` pass. -/
theorem node5666_first : firstCheck 5666 node5666 = true := by
  cega

/-- The fields `13` to `24` of the node `5666` pass. -/
theorem node5666_second : fieldsCheck 13 12 5666 node5666 = true := by
  cega

/-- The stored value of the node `5667`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5667 : ℕ :=
  consChunk 288 0x800000000000000007704dbd80000000000000001798b1b27fffffffffffffffb3211878 <|
  consChunk 288 0x8000000000000000044e12327ffffffffffffffff90f4b097ffffffffffffffff850fe9b <|
  consChunk 288 0x7ffffffffffffffffd91e87580000000000000000367035f7ffffffffffffffffc5fae0b <|
  consChunk 288 0x800000000000000001551aa47ffffffffffffffffeb93efb800000000000000002bfda60 <|
  consChunk 288 0x7ffffffffffffffffef68f667fffffffffffffffff0a19f48000000000000000015784c0 <|
  consChunk 288 0x7fffffffffffffffffa652c48000000000000000013112fd7fffffffffffffffffffb1ab <|
  consChunk 288 0x7fffffffffffffffffd3207e800000000000000000b9b3ae7fffffffffffffffff74f032 <|
  consChunk 288 0x7fffffffffffffffff8281267fffffffffffffffffe482687fffffffffffffffff3e2596 <|
  consChunk 288 0x800000000000af051f73afdd8000000000203144cd29841d7ffffffffffffffffff204a2 <|
  consChunk 288 0x80000000000001490401d9a7800000000000034efebe478a8000000000000a04500d8426 <|
  consChunk 288 0x80000000000002d6d73981e58000000000000002187d0ecc800000000000006c316719db <|
  consChunk 288 0x800000000000000e1ad4360d8000000000000014ae270d278000000000000045b76de7f6 <|
  consChunk 288 0x80000000000000000cfed99880000000000000019102400a80000000000000015f70522a <|
  consChunk 288 0x8000000000000000612306848000000000000000841e56798000000000000001182ec14a <|
  consChunk 288 0x800000000000000002eedd728000000000000001dfd783aa800000000000000012d5d5f6 <|
  consChunk 288 0x80000000000000007f3101ca80000000000000002d73b7b780000000000000022b5c5b53 <|
  consChunk 288 0x8000000000000000032be95180000000000000005397007c8000000000000000a21d68f3 <|
  0x8000000000005dfec5eed42180000000000011ba8e7762f980000000000000000cd1cc4f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5667` pass. -/
theorem node5667_first : firstCheck 5667 node5667 = true := by
  cega

/-- The fields `13` to `24` of the node `5667` pass. -/
theorem node5667_second : fieldsCheck 13 12 5667 node5667 = true := by
  cega

/-- The stored value of the node `5668`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5668 : ℕ :=
  consChunk 288 0x8000000000000000072a62bf80000000000000001704f1e37fffffffffffffffb4a9a9e3 <|
  consChunk 288 0x8000000000000000041e0f4f7ffffffffffffffff94d3c3f7ffffffffffffffff894d999 <|
  consChunk 288 0x7ffffffffffffffffdb478658000000000000000034e538f7ffffffffffffffffc8953c7 <|
  consChunk 288 0x8000000000000000014484b47ffffffffffffffffecfb1118000000000000000029e8b2d <|
  consChunk 288 0x7fffffffffffffffff076f027fffffffffffffffff0e176a800000000000000001432578 <|
  consChunk 288 0x7fffffffffffffffffb1099080000000000000000124e0858000000000000000000533c5 <|
  consChunk 288 0x7fffffffffffffffffcf185a800000000000000000ae15cd7fffffffffffffffff770caa <|
  consChunk 288 0x7fffffffffffffffff86eded7fffffffffffffffffe023ec7fffffffffffffffff4628e1 <|
  consChunk 288 0x800000000000adc2e5cda01780000000001ff722638bdc327ffffffffffffffffff64816 <|
  consChunk 288 0x8000000000000146e4c5bf5080000000000003489b0027d780000000000009f32b5f9f49 <|
  consChunk 288 0x80000000000002d1cf395ab48000000000000002112bb3c3800000000000006b52943ae3 <|
  consChunk 288 0x800000000000000dfc726dab80000000000000148d1acb3c80000000000000452a43e3bd <|
  consChunk 288 0x80000000000000000ce7fca980000000000000018e1f973e80000000000000015d249ee3 <|
  consChunk 288 0x800000000000000060d29b22800000000000000082cc5669800000000000000114cbc0f5 <|
  consChunk 288 0x800000000000000002a5633c8000000000000001dc3b35b38000000000000000122dea28 <|
  consChunk 288 0x80000000000000007e2043ac80000000000000002d6e8802800000000000000227166949 <|
  consChunk 288 0x8000000000000000031ce983800000000000000052da9efd8000000000000000a0ea87d9 <|
  0x8000000000005dcfd6f722b080000000000011a836d4af4980000000000000000cc098e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5668` pass. -/
theorem node5668_first : firstCheck 5668 node5668 = true := by
  cega

/-- The fields `13` to `24` of the node `5668` pass. -/
theorem node5668_second : fieldsCheck 13 12 5668 node5668 = true := by
  cega

/-- The stored value of the node `5669`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5669 : ℕ :=
  consChunk 288 0x800000000000000006e61b4d8000000000000000167415137fffffffffffffffb62b7488 <|
  consChunk 288 0x800000000000000003ef39ed7ffffffffffffffff989c0e57ffffffffffffffff8d72bf1 <|
  consChunk 288 0x7ffffffffffffffffdd620238000000000000000033627c77ffffffffffffffffcb1f2c2 <|
  consChunk 288 0x800000000000000001345ddf7ffffffffffffffffee587658000000000000000027e1075 <|
  consChunk 288 0x7fffffffffffffffff17db837fffffffffffffffff1206d08000000000000000012f4dbf <|
  consChunk 288 0x7fffffffffffffffffbb712680000000000000000118f9538000000000000000000a86f2 <|
  consChunk 288 0x7fffffffffffffffffcb35d8800000000000000000a2c5e67fffffffffffffffff7922e2 <|
  consChunk 288 0x7fffffffffffffffff8b41cf7fffffffffffffffffdbeb587fffffffffffffffff4dfaf5 <|
  consChunk 288 0x800000000000ac838b95126180000000001fbd42e3e7fe587ffffffffffffffffffa6a4a <|
  consChunk 288 0x8000000000000144d1de09dc8000000000000342840d592e80000000000009e208342c1e <|
  consChunk 288 0x80000000000002ccc6dee94480000000000000021e3f2f42800000000000006a98b928b8 <|
  consChunk 288 0x800000000000000de86ed70d8000000000000014752e84e78000000000000044b541b029 <|
  consChunk 288 0x80000000000000000cdf5c2580000000000000019056826180000000000000015d79e082 <|
  consChunk 288 0x800000000000000061d0c5798000000000000000826067b28000000000000001161c1cae <|
  consChunk 288 0x8000000000000000045400388000000000000001d8b0bf92800000000000000013abfbe0 <|
  consChunk 288 0x80000000000000007d88a5e080000000000000002e1846a1800000000000000223a5f854 <|
  consChunk 288 0x8000000000000000030e28c6800000000000000052726fea8000000000000000a00a31a5 <|
  0x8000000000005da0d5a44c698000000000001195e3aa018280000000000000000caf7697

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5669` pass. -/
theorem node5669_first : firstCheck 5669 node5669 = true := by
  cega

/-- The fields `13` to `24` of the node `5669` pass. -/
theorem node5669_second : fieldsCheck 13 12 5669 node5669 = true := by
  cega

/-- The stored value of the node `5670`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5670 : ℕ :=
  consChunk 288 0x800000000000000006aae7ff800000000000000015edaf847fffffffffffffffb79f7424 <|
  consChunk 288 0x800000000000000003c7773d7ffffffffffffffff9be9fca7ffffffffffffffff9114022 <|
  consChunk 288 0x7ffffffffffffffffdf1f6b68000000000000000032059347ffffffffffffffffcd44fe9 <|
  consChunk 288 0x80000000000000000126d6ab7ffffffffffffffffef7423280000000000000000262bff7 <|
  consChunk 288 0x7fffffffffffffffff2547307fffffffffffffffff1606548000000000000000011efc62 <|
  consChunk 288 0x7fffffffffffffffffc39b1d8000000000000000010ec3988000000000000000000e7fcc <|
  consChunk 288 0x7fffffffffffffffffc8816c8000000000000000009983a87fffffffffffffffff7b4bd7 <|
  consChunk 288 0x7fffffffffffffffff8f09877fffffffffffffffffd8e2f87fffffffffffffffff54a9d3 <|
  consChunk 288 0x800000000000ab46b98d4e9180000000001f83a848327cc57ffffffffffffffffffd90cb <|
  consChunk 288 0x8000000000000142b46676d3800000000000033c95268d4680000000000009d0c3530c1d <|
  consChunk 288 0x80000000000002c7bcafa48f80000000000000023066adf08000000000000069ed8fd5e5 <|
  consChunk 288 0x800000000000000dd8d377e280000000000000145daeef4480000000000000444b0a0043 <|
  consChunk 288 0x80000000000000000cc5d0bb800000000000000193c9540f80000000000000015e574ba4 <|
  consChunk 288 0x800000000000000062da40378000000000000000827c48e580000000000000011918b7db <|
  consChunk 288 0x80000000000000000691aec68000000000000001d50d74a6800000000000000015fb3beb <|
  consChunk 288 0x80000000000000007d23c8ad80000000000000002eb03747800000000000000220c56bc2 <|
  consChunk 288 0x800000000000000002ffa62a80000000000000005231051f80000000000000009f1c8c20 <|
  0x8000000000005d71bae722758000000000001183925656fa80000000000000000c9e6728

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5670` pass. -/
theorem node5670_first : firstCheck 5670 node5670 = true := by
  cega

/-- The fields `13` to `24` of the node `5670` pass. -/
theorem node5670_second : fieldsCheck 13 12 5670 node5670 = true := by
  cega

/-- The stored value of the node `5671`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5671 : ℕ :=
  consChunk 288 0x8000000000000000067e3d6580000000000000001577521d7fffffffffffffffb9008753 <|
  consChunk 288 0x800000000000000003ab1a327ffffffffffffffff9e748717ffffffffffffffff93e2938 <|
  consChunk 288 0x7ffffffffffffffffe0462ee8000000000000000030e43427ffffffffffffffffcec94e7 <|
  consChunk 288 0x8000000000000000011d89497fffffffffffffffff0250dc8000000000000000024fc7d3 <|
  consChunk 288 0x7fffffffffffffffff2dd2bb7fffffffffffffffff1a2c02800000000000000001146400 <|
  consChunk 288 0x7fffffffffffffffffc81d138000000000000000010745f480000000000000000010438f <|
  consChunk 288 0x7fffffffffffffffffc7bc6c80000000000000000093978e7fffffffffffffffff7d99ad <|
  consChunk 288 0x7fffffffffffffffff91f03f7fffffffffffffffffd7cdc37fffffffffffffffff5983e6 <|
  consChunk 288 0x800000000000aa0bf7e571eb80000000001f4a573e34af0f7fffffffffffffffffff1b88 <|
  consChunk 288 0x8000000000000140767268508000000000000336a288383e80000000000009bf4499f12e <|
  consChunk 288 0x80000000000002c2b0b4b79e8000000000000002352eabc080000000000000693606d8d8 <|
  consChunk 288 0x800000000000000dc57502c680000000000000143beb6ffd8000000000000043da08f321 <|
  consChunk 288 0x80000000000000000c89bc5a8000000000000001934d038b80000000000000015cf97f3c <|
  consChunk 288 0x800000000000000062941eee8000000000000000826802aa800000000000000119aa2b98 <|
  consChunk 288 0x80000000000000000782ee718000000000000001d13b8058800000000000000017120cc1 <|
  consChunk 288 0x80000000000000007c6f89ce80000000000000002e7f576c80000000000000021de07bb2 <|
  consChunk 288 0x800000000000000002f160c2800000000000000051bfac0780000000000000009dd85ac1 <|
  0x8000000000005d428c4b0236800000000000117144be78c480000000000000000c8d6938

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5671` pass. -/
theorem node5671_first : firstCheck 5671 node5671 = true := by
  cega

/-- The fields `13` to `24` of the node `5671` pass. -/
theorem node5671_second : fieldsCheck 13 12 5671 node5671 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
