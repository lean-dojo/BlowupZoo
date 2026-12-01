/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0485
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3976` to `3983` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3976` to `3983`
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

* `node3976` to `node3983`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3976_first`, `_second` to `node3983_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3976`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3976 : ℕ :=
  consChunk 288 0x7fffffffffffff77497bc2ea7fffffffffffff6cb0fde286800000000000008f129663b5 <|
  consChunk 288 0x7fffffffffffffab543c4b2980000000000000615fbc7dc78000000000000071bc037644 <|
  consChunk 288 0x800000000000003a932ab5c37fffffffffffffe88a2bcd6180000000000000449da122c3 <|
  consChunk 288 0x7fffffffffffffeb34d2fe618000000000000023304392dc7fffffffffffffd0d4bf59e1 <|
  consChunk 288 0x8000000000000017ffa0dec980000000000000081f7af4a27fffffffffffffe47ea354b1 <|
  consChunk 288 0x800000000000000be7df789f7fffffffffffffed742d4d1d80000000000000024a5cf06a <|
  consChunk 288 0x80000000000000002772a0807ffffffffffffff102ab3b67800000000000000a173fb677 <|
  consChunk 288 0x800000000000000aa36d91797fffffffffffffff9c3fe8e6800000000000000e1486408e <|
  consChunk 288 0x80000000a12d1d222360dd508000000098000ab79588ed45800000000000000003bdeab1 <|
  consChunk 288 0x80000000467c3b7e4440ea59800000006019b8d3d97459c5800000008ac135316414209c <|
  consChunk 288 0x80000000041a451de828db2d80000000231136103f60165e8000000035565c9d28176a8f <|
  consChunk 288 0x80000000094695aa52a16b6c8000000010a1a9ce2f905ec6800000001997fee7f2483c34 <|
  consChunk 288 0x80000000007d11374cb37d1a8000000005b0c87ec756b68080000000033f617f85c9bf52 <|
  consChunk 288 0x80000000029238b14179d09080000000000e324beb8987e0800000000455f5c7567be9f6 <|
  consChunk 288 0x8000000001b72206d2c998d58000000000c0fb3102b4b0cc800000000119ba6609f40ad0 <|
  consChunk 288 0x80000000000655041cf0f96880000000017e097ea9430635800000000004bfebae171aa2 <|
  consChunk 288 0x8000000000000000021dd8ab800000000005188e206046988000000000da6cbbf504bdab <|
  0x800000000001d78ad52d473b800000000001b20f10cc09e68000000000000000005f2f84

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3976` pass. -/
theorem node3976_first : firstCheck 3976 node3976 = true := by
  cega

/-- The fields `13` to `24` of the node `3976` pass. -/
theorem node3976_second : fieldsCheck 13 12 3976 node3976 = true := by
  cega

/-- The stored value of the node `3977`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3977 : ℕ :=
  consChunk 288 0x7fffffffffffff7d694e086f7fffffffffffff7351d4355a80000000000000889f037eff <|
  consChunk 288 0x7fffffffffffffaf0b49d4bb800000000000005d11678b67800000000000006cab83657b <|
  consChunk 288 0x80000000000000380e15a62a7fffffffffffffe98e4728c48000000000000041a1eed052 <|
  consChunk 288 0x7fffffffffffffec12bde6998000000000000021b4d219de7fffffffffffffd2d64da07c <|
  consChunk 288 0x8000000000000016ff40e2178000000000000007ba010f587fffffffffffffe5a36d59ef <|
  consChunk 288 0x800000000000000b718871697fffffffffffffee4223751b80000000000000023ebf5e49 <|
  consChunk 288 0x8000000000000000195981227ffffffffffffff1a11dd64480000000000000099cba4b7f <|
  consChunk 288 0x800000000000000a29c2b05c7fffffffffffffff95c2a8af800000000000000d773979cc <|
  consChunk 288 0x800000009a30bdf0628a344a8000000091628f146bb3e30c80000000000000000b6d89a7 <|
  consChunk 288 0x800000004387b004ef91bdf3800000005c04853f6b0371138000000084cab25e2bc24ff5 <|
  consChunk 288 0x8000000003efed2b85c84cc28000000021a4aad2efa7c0048000000033224c6d41791fe5 <|
  consChunk 288 0x8000000008eb6a70bb194107800000000ffb8706f66fccd08000000018931099a6de14aa <|
  consChunk 288 0x800000000076b9a1a53c4b57800000000579ebb90ff6f80280000000031fff270dddab53 <|
  consChunk 288 0x8000000002776ef500f57f9380000000000dc2d848438aaa80000000042bc18e743625ef <|
  consChunk 288 0x8000000001a65140e4d9e8ad8000000000b7b77b09b4800880000000010fe10f324429a9 <|
  consChunk 288 0x800000000005acfd54d0d52e80000000016e154e8f906cb08000000000042aabb8beb9b9 <|
  consChunk 288 0x8000000000000000020455f48000000000048193b7de8c188000000000d0d56129686d77 <|
  0x800000000001d1b0222fb11a800000000001a7590ad3c8648000000000000000005cd348

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3977` pass. -/
theorem node3977_first : firstCheck 3977 node3977 = true := by
  cega

/-- The fields `13` to `24` of the node `3977` pass. -/
theorem node3977_second : fieldsCheck 13 12 3977 node3977 = true := by
  cega

/-- The stored value of the node `3978`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3978 : ℕ :=
  consChunk 288 0x7fffffffffffff836fcc05327fffffffffffff79d6877aab8000000000000082472a9d08 <|
  consChunk 288 0x7fffffffffffffb2b4dc388e8000000000000058d38491e68000000000000067af369071 <|
  consChunk 288 0x800000000000003590f1e3377fffffffffffffea8f04a011800000000000003eb0664d42 <|
  consChunk 288 0x7fffffffffffffecee94c4e680000000000000203d4dfb0b7fffffffffffffd4d2166ec0 <|
  consChunk 288 0x800000000000001601563187800000000000000756efdb1a7fffffffffffffe6c587ff67 <|
  consChunk 288 0x800000000000000afb7f5b8e7fffffffffffffef0d5caf5e80000000000000023201f372 <|
  consChunk 288 0x80000000000000000c89c40e7ffffffffffffff23e2d8112800000000000000924c73df0 <|
  consChunk 288 0x8000000000000009b201e63e7fffffffffffffff904c2d48800000000000000cdc18deb6 <|
  consChunk 288 0x80000000934c4a37111a055e800000008adc5e7feb2ad187800000000000000012582e77 <|
  consChunk 288 0x80000000409af676f852fa208000000057fb609db277831d800000007ee7669ac330aa3f <|
  consChunk 288 0x8000000003c5df8f1602c4df80000000203ada3aa8d661898000000030f3509c7c55fc82 <|
  consChunk 288 0x80000000089081439670a49c800000000f5612463bed324280000000178fa5e0456bbe6d <|
  consChunk 288 0x8000000000708dd91bf90ff8800000000543240ec23eb402800000000300a8bc2ddacd70 <|
  consChunk 288 0x80000000025cde600c15299180000000000d56fab9e880f4800000000401a98a5cc33f5d <|
  consChunk 288 0x80000000019594b6f121f40b8000000000aea74f61c9aa7a80000000010602bb58b2d1db <|
  consChunk 288 0x800000000005151aecf5d63f80000000015e4e1cec00367a800000000003a4fe1e92f62b <|
  consChunk 288 0x800000000000000001eb5c14800000000003f87848c2b9698000000000c762f247a98226 <|
  0x800000000001cbc16685db2e8000000000019ca14ff2f0318000000000000000005a76c1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3978` pass. -/
theorem node3978_first : firstCheck 3978 node3978 = true := by
  cega

/-- The fields `13` to `24` of the node `3978` pass. -/
theorem node3978_second : fieldsCheck 13 12 3978 node3978 = true := by
  cega

/-- The stored value of the node `3979`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3979 : ℕ :=
  consChunk 288 0x7fffffffffffff895c2485a07fffffffffffff803e3f4c65800000000000007c0bd97167 <|
  consChunk 288 0x7fffffffffffffb6505bd9cf8000000000000054a6b8e2ce8000000000000062c7d41c51 <|
  consChunk 288 0x80000000000000331c34878a7fffffffffffffeb8c36de12800000000000003bc9897258 <|
  consChunk 288 0x7fffffffffffffedc82864a0800000000000001eca03dcb27fffffffffffffd6c7b67a75 <|
  consChunk 288 0x80000000000000150615506c8000000000000006f64b3a777fffffffffffffe7e4b5113b <|
  consChunk 288 0x800000000000000a85e4bfa47fffffffffffffefd5b7a1f980000000000000022434a8ad <|
  consChunk 288 0x800000000000000000fb952b7ffffffffffffff2d9b9879a8000000000000008af711ff8 <|
  consChunk 288 0x80000000000000093c3cfdc97fffffffffffffff8bd5c6df800000000000000c433d53dd <|
  consChunk 288 0x800000008c80d92be4a86fe680000000846e7a37218b4f3f8000000000000000188163ca <|
  consChunk 288 0x800000003db69a402e7cb3888000000053ff00d37e8fddab8000000079184c5785906c91 <|
  consChunk 288 0x80000000039c250d1f69d091800000001ed40e965dd3c97e800000002ec9d6c1284cec69 <|
  consChunk 288 0x800000000835ed95ec313a11800000000eb16f59730c69a180000000168df5e927d4faf6 <|
  consChunk 288 0x80000000006a8dde97bc4a5280000000050c7c911ed17a568000000002e164dfafcd8754 <|
  consChunk 288 0x8000000002428ba1590e9ad080000000000cedbce856984b8000000003d7b5b2ea100ac1 <|
  consChunk 288 0x800000000184ee80f9a3b9d78000000000a5cb902d8aefe58000000000fc201c45a9a7fe <|
  consChunk 288 0x8000000000048c58022a09f180000000014eb63b0839c8728000000000032dd758fbd797 <|
  consChunk 288 0x800000000000000001d2ecd28000000000037c8a1d54effe8000000000be16b4c92aca98 <|
  0x800000000001c5bbb1e1cb1880000000000191e40f4c05fc8000000000000000005819f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3979` pass. -/
theorem node3979_first : firstCheck 3979 node3979 = true := by
  cega

/-- The fields `13` to `24` of the node `3979` pass. -/
theorem node3979_second : fieldsCheck 13 12 3979 node3979 = true := by
  cega

/-- The stored value of the node `3980`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3980 : ℕ :=
  consChunk 288 0x7fffffffffffff8f2d7f21557fffffffffffff86881bc0be8000000000000075ede4f125 <|
  consChunk 288 0x7fffffffffffffb9dd2bdda780000000000000508baf770d800000000000005df6196ef3 <|
  consChunk 288 0x8000000000000030b056fec87fffffffffffffec85aeed568000000000000038eddeb0d9 <|
  consChunk 288 0x7fffffffffffffee9f478ae4800000000000001d5b438eaa7fffffffffffffd8b6c69e72 <|
  consChunk 288 0x80000000000000140db5425a8000000000000006981722827fffffffffffffe900b38bf2 <|
  consChunk 288 0x800000000000000a10db0cc47ffffffffffffff09b116dd9800000000000000215687f35 <|
  consChunk 288 0x7ffffffffffffffff6a622957ffffffffffffff3739f5b2d80000000000000083cc2936f <|
  consChunk 288 0x8000000000000008c88657167fffffffffffffff8857bd71800000000000000bacc0db76 <|
  consChunk 288 0x8000000085cf8c32c92557c3800000007e19eca86dd9d2dd80000000000000001ded8736 <|
  consChunk 288 0x800000003adb2db7957ed3ca80000000501023cbcdab82ed80000000735e67fc50d0afe7 <|
  consChunk 288 0x800000000372c702e4096da4800000001d7096fc6acbbe0f800000002ca65298393b91ed <|
  consChunk 288 0x8000000007dbc4d27427b2c9800000000e0dc532ae6675b680000000158e3c02fabbe4b0 <|
  consChunk 288 0x800000000064b9abd453092a8000000004d601b1d08fb5fe8000000002c23af7edceb5d9 <|
  consChunk 288 0x8000000002287bc26c435d4c80000000000c86419f2db8d68000000003adeefeaa66c49c <|
  consChunk 288 0x800000000174611eda75c3c880000000009d2512792a6cc08000000000f23a50532566e8 <|
  consChunk 288 0x80000000000411a5eff49bf080000000013f502533aff4ef800000000002c4273b4c9505 <|
  consChunk 288 0x800000000000000001bb09f38000000000030d0981690a198000000000b4f1f6f4f250d0 <|
  0x800000000001bf9c4ff541ed800000000001871e2d6530f780000000000000000055bcd4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3980` pass. -/
theorem node3980_first : firstCheck 3980 node3980 = true := by
  cega

/-- The fields `13` to `24` of the node `3980` pass. -/
theorem node3980_second : fieldsCheck 13 12 3980 node3980 = true := by
  cega

/-- The stored value of the node `3981`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3981 : ℕ :=
  consChunk 288 0x7fffffffffffff94e2faf2407fffffffffffff8cb3341e0f800000000000006fee2a8e7a <|
  consChunk 288 0x7fffffffffffffbd5aa92833800000000000004c831a013c80000000000000593acb55f8 <|
  consChunk 288 0x800000000000002e4dd7dae97fffffffffffffed7b3be6c880000000000000361df1f71c <|
  consChunk 288 0x7fffffffffffffef73be99fb800000000000001bf1609f897fffffffffffffda9edb1fb9 <|
  consChunk 288 0x8000000000000013186ff68080000000000000063c57a1d07fffffffffffffea193f1d86 <|
  consChunk 288 0x80000000000000099c86e4557ffffffffffffff15d456f81800000000000000205afacac <|
  consChunk 288 0x7fffffffffffffffed7f78247ffffffffffffff40bba4b3a8000000000000007ccc64b0a <|
  consChunk 288 0x800000000000000856f0f9317fffffffffffffff85c92abe800000000000000b18bebcd0 <|
  consChunk 288 0x800000007f3992f1f6c76fb88000000077dfcd32d465a20d800000000000000022a1e7c8 <|
  consChunk 288 0x8000000038094c6a28602285800000004c2f924ebf060301800000006dbacbac3a2fd7b2 <|
  consChunk 288 0x800000000349cf92cffed7e0800000001c10c8b39c22461e800000002a893ff0bce34bd1 <|
  consChunk 288 0x8000000007821ee3c22ebe78800000000d6b3ec410b5a99e800000001490b8c7a7936cbb <|
  consChunk 288 0x80000000005f1134ff31bc0280000000049fc1a36a8cb55e8000000002a33364fbd901dc <|
  consChunk 288 0x80000000020eb4449bb1ff0a80000000000c1fcd7654d4468000000003845fab1a46a2c9 <|
  consChunk 288 0x800000000163ef9b26132e0f800000000094b49f451dacb08000000000e8530453a1e8b6 <|
  consChunk 288 0x800000000003a3f3bd15c25b8000000001301e92b9775d7480000000000266df5946f2d9 <|
  consChunk 288 0x800000000000000001a3b539800000000002a92e0ef2bac08000000000abf6162d73d391 <|
  0x800000000001b9613566cc3d8000000000017c4dfb83da5a800000000000000000535f6e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3981` pass. -/
theorem node3981_first : firstCheck 3981 node3981 = true := by
  cega

/-- The fields `13` to `24` of the node `3981` pass. -/
theorem node3981_second : fieldsCheck 13 12 3981 node3981 = true := by
  cega

/-- The stored value of the node `3982`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3982 : ℕ :=
  consChunk 288 0x7fffffffffffff9a7baf582d7fffffffffffff92be97b307800000000000006a0d8f630f <|
  consChunk 288 0x7fffffffffffffc0c82ac68680000000000000488db06d72800000000000005496b56a56 <|
  consChunk 288 0x800000000000002bf53a91ef7fffffffffffffee6cab0ca380000000000000335a545ecd <|
  consChunk 288 0x7ffffffffffffff04557a812800000000000001a8cb237427fffffffffffffdc7f83e0ae <|
  consChunk 288 0x800000000000001226822adf8000000000000005e310d4457fffffffffffffeb2e1042a4 <|
  consChunk 288 0x8000000000000009290f0cd77ffffffffffffff21c2d5aa48000000000000001f51d9e33 <|
  consChunk 288 0x7fffffffffffffffe57c7a8d7ffffffffffffff4a1e39c9680000000000000075f86f3ab <|
  consChunk 288 0x8000000000000007e790739f7fffffffffffffff841ff782800000000000000a875365c2 <|
  consChunk 288 0x8000000078c02c5ef6a272598000000071c1411e0dcebee1800000000000000026a4c7b4 <|
  consChunk 288 0x8000000035419b97e4553b9e80000000485e20a6a53b32a980000000682e982e77bbd30c <|
  consChunk 288 0x80000000032149ad5adc7e2b800000001ab4ff7aac92eebc800000002873231015077d82 <|
  consChunk 288 0x8000000007291652d2925dee800000000cca0b2d51b5023e800000001395b257c038848e <|
  consChunk 288 0x800000000059946a0d957b5d800000000469cc71fff07215800000000284578c7a895207 <|
  consChunk 288 0x8000000001f53b29a4dd0ad980000000000bb9ca4ad4813080000000035b1350c4680643 <|
  consChunk 288 0x8000000001539d9770d3903980000000008c7af48572256d8000000000de6c7fa30c98a9 <|
  consChunk 288 0x8000000000034234a0e0b30c800000000121247a57015c9780000000000214f8520915c7 <|
  consChunk 288 0x8000000000000000018cf063800000000002502bf89e92ac8000000000a324806fa79811 <|
  0x800000000001b309526b1c1b8000000000017173b202329a8000000000000000005101bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3982` pass. -/
theorem node3982_first : firstCheck 3982 node3982 = true := by
  cega

/-- The fields `13` to `24` of the node `3982` pass. -/
theorem node3982_second : fieldsCheck 13 12 3982 node3982 = true := by
  cega

/-- The stored value of the node `3983`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3983 : ℕ :=
  consChunk 288 0x7fffffffffffff9ff6ae82587fffffffffffff98a950865b80000000000000644cfd9445 <|
  consChunk 288 0x7fffffffffffffc425039d1f8000000000000044ac2efe9980000000000000500aa7e9bb <|
  consChunk 288 0x8000000000000029a7063eaa7fffffffffffffef59c846f98000000000000030a39ac4e3 <|
  consChunk 288 0x7ffffffffffffff113daffda80000000000000192d9246c67fffffffffffffde584d6d8e <|
  consChunk 288 0x8000000000000011382ad30b80000000000000058c46c85c7fffffffffffffec3edcf3ba <|
  consChunk 288 0x8000000000000008b69c11757ffffffffffffff2d7a1a61b8000000000000001e3c6d2a7 <|
  consChunk 288 0x7fffffffffffffffde9102bb7ffffffffffffff535f2f6418000000000000006f50f0cea <|
  consChunk 288 0x80000000000000077a789a117fffffffffffffff8350fb6d8000000000000009f89c10cb <|
  consChunk 288 0x800000007264a461db0f7972800000006bbf797109cb4382800000000000000029fd4204 <|
  consChunk 288 0x800000003284c8b19295f11680000000449cacd3b69018c68000000062bafaa53d065d95 <|
  consChunk 288 0x8000000002f940f2a9725a4880000000195d9c90735ad61e800000002664876633be94c1 <|
  consChunk 288 0x8000000006d0c7ef859d9d42800000000c2a5d2849eef73a80000000129d738e6c1ce66c <|
  consChunk 288 0x80000000005443377765ec5980000000043433ca56daadc0800000000265b1b842dbd16b <|
  consChunk 288 0x8000000001dc16e4a3e39fd680000000000b53c44c88fa5c80000000033216bbe483cdb7 <|
  consChunk 288 0x8000000001436f3e3b9c665f80000000008478c5baea83558000000000d489965614e30d <|
  consChunk 288 0x800000000002eb63d62bd53f8000000001126509f2e7cc6a800000000001cd7471e23380 <|
  consChunk 288 0x80000000000000000176bd2f8000000000020137f2a5a06f80000000009a7eb0ba54241c <|
  0x800000000001ac94b00641e28000000000016691838ae6388000000000000000004ea3c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3983` pass. -/
theorem node3983_first : firstCheck 3983 node3983 = true := by
  cega

/-- The fields `13` to `24` of the node `3983` pass. -/
theorem node3983_second : fieldsCheck 13 12 3983 node3983 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
