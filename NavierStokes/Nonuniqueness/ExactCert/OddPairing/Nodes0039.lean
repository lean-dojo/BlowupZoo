/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0027
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `312` to `319` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `312` to `319`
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

* `node0312` to `node0319`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0312_first`, `_second` to `node0319_first`, `_second`: the two tests of a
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

/-- The stored value of the node `312`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0312 : ℕ :=
  consChunk 288 0x8000000000000007d373f253800000000000002354e9a5eb7fffffffffffffcf7b2e084c <|
  consChunk 288 0x7ffffffffffffff5e45340e4800000000000000e8429c11f80000000000000094df54c5b <|
  consChunk 288 0x7ffffffffffffff9db9a37ad8000000000000000805a2708800000000000000180775b9d <|
  consChunk 288 0x8000000000000001511260437ffffffffffffffb0b66c6af8000000000000007e4950014 <|
  consChunk 288 0x8000000000000003707389897ffffffffffffffd4a6f81e17fffffffffffffffc5eaf253 <|
  consChunk 288 0x80000000000000032586dbd77ffffffffffffffb34dbb9d980000000000000011ecc9d60 <|
  consChunk 288 0x80000000000000009e9d23697ffffffffffffffcaf16ccf18000000000000003244d5ada <|
  consChunk 288 0x7ffffffffffffffbcb46477c8000000000000000d0a2e3227fffffffffffffff8bafc348 <|
  consChunk 288 0x80000000020b855957f6f518800000000429dac7d9eb0b397fffffffffffffff169146b2 <|
  consChunk 288 0x80000000009d10c8e011d80c80000000006754f5ea8c67148000000000178795a7f66777 <|
  consChunk 288 0x8000000000010fdfdb84e7098000000000075dea4f224bfe800000000039c46f2da984dd <|
  consChunk 288 0x80000000000cb42b9f29cd4f8000000000379a833f38719280000000003515f3e9355cd8 <|
  consChunk 288 0x800000000016c4b0de1b6a1b80000000000a8e1b155b7f95800000000002dee91d05ddaf <|
  consChunk 288 0x80000000000c7f6258905e1680000000002582a36300241380000000000c34dbf5097627 <|
  consChunk 288 0x800000000007ce711e1d569b80000000000c7f24fe58de1780000000000dbf2627e28492 <|
  consChunk 288 0x800000000010f423a57164378000000000016e9c3f280b2c80000000000d136533046ecb <|
  consChunk 288 0x8000000000000000246bb7fc80000000000b1b17a20093d080000000000cd12d756136bd <|
  0x80000000000069f99f2f3ddb8000000000006a2a5891aef5800000000000000002be1090

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `312` pass. -/
theorem node0312_first : firstCheck 312 node0312 = true := by
  cega

/-- The fields `13` to `24` of the node `312` pass. -/
theorem node0312_second : fieldsCheck 13 12 312 node0312 = true := by
  cega

/-- The stored value of the node `313`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0313 : ℕ :=
  consChunk 288 0x80000000000000078bfbe2c08000000000000022d45e83867fffffffffffffd00b324296 <|
  consChunk 288 0x7ffffffffffffff621727d53800000000000000e5b80a9cc800000000000000954a8e78b <|
  consChunk 288 0x7ffffffffffffff9d2d64f0380000000000000008f4cd712800000000000000151e0fe20 <|
  consChunk 288 0x800000000000000130cf9cd97ffffffffffffffb37f9a1898000000000000007c5fd1eaa <|
  consChunk 288 0x800000000000000382be49ff7ffffffffffffffd5d80fe957fffffffffffffffa2a5f37b <|
  consChunk 288 0x80000000000000030f4117437ffffffffffffffb3988cfd480000000000000010ee9b8ee <|
  consChunk 288 0x8000000000000000a0d4d75b7ffffffffffffffcdd7b67608000000000000003190e1142 <|
  consChunk 288 0x7ffffffffffffffbc25dba9b8000000000000000d276f0677fffffffffffffff5d893d43 <|
  consChunk 288 0x800000000208b08cd940018480000000042b6254640243d07fffffffffffffff1d1e437c <|
  consChunk 288 0x80000000009d19bba29a9c30800000000069867a92e18bdc800000000016a1a42e72942f <|
  consChunk 288 0x80000000000126375a73df82800000000007ae616916f2fb800000000037fb4a32af0753 <|
  consChunk 288 0x80000000000be166776d91d2800000000036ea8fa8cf82e38000000000366c6fbdfb2e90 <|
  consChunk 288 0x800000000016b3c6ea14d58880000000000b5e10d058492e8000000000029fb90dee5e41 <|
  consChunk 288 0x80000000000c90f368388ee58000000000255b5dc3b8fef380000000000cc7ceea0aa83f <|
  consChunk 288 0x800000000006ff610508954180000000000c6d6a325fb02780000000000d1dfaf5a7f13c <|
  consChunk 288 0x8000000000114819aa38de158000000000018f53354ee4c180000000000db96ee0b916b9 <|
  consChunk 288 0x80000000000000002487168180000000000adba89866129980000000000d3a4c4f5731cc <|
  0x8000000000006a38d7990c628000000000006a6754eab00f800000000000000002c0d5c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `313` pass. -/
theorem node0313_first : firstCheck 313 node0313 = true := by
  cega

/-- The fields `13` to `24` of the node `313` pass. -/
theorem node0313_second : fieldsCheck 13 12 313 node0313 = true := by
  cega

/-- The stored value of the node `314`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0314 : ℕ :=
  consChunk 288 0x800000000000000745a29e818000000000000022530a593d7fffffffffffffd09d364387 <|
  consChunk 288 0x7ffffffffffffff65e92c8d3800000000000000e31777d8d8000000000000009597ec04e <|
  consChunk 288 0x7ffffffffffffff9cc0693ae80000000000000009da2754a8000000000000001249f3657 <|
  consChunk 288 0x8000000000000001113557697ffffffffffffffb646e630c8000000000000007a62f8b3c <|
  consChunk 288 0x8000000000000003931afc4d7ffffffffffffffd70ed6b017fffffffffffffff80eef934 <|
  consChunk 288 0x8000000000000002f83b3eee7ffffffffffffffb3f90fdc78000000000000000fe7acf3d <|
  consChunk 288 0x8000000000000000a247ffab7ffffffffffffffd0bac615d80000000000000030d2c9f1b <|
  consChunk 288 0x7ffffffffffffffbbbc3933e8000000000000000d32c838c7fffffffffffffff31064e8b <|
  consChunk 288 0x800000000205dd93a7b5910180000000042ced93c5f421d37fffffffffffffff24705aee <|
  consChunk 288 0x80000000009d11df070bda9280000000006bb64b9f759fbf800000000015c75efc31ba76 <|
  consChunk 288 0x8000000000013e35c65b60ab8000000000080d78893da8e680000000003632205bcfe40e <|
  consChunk 288 0x80000000000b15b6b6621b3a8000000000362dbbf0058181800000000037bdacd92db8d4 <|
  consChunk 288 0x800000000016a2ded820840980000000000c36474233d74380000000000267b48bf2284b <|
  consChunk 288 0x80000000000c9d0360a4bdd38000000000252af7bce5ea3a80000000000d55d5f339cbbc <|
  consChunk 288 0x8000000000063b2d66fcfc1380000000000c5cbb478e1a2e80000000000c792dfba32af6 <|
  consChunk 288 0x800000000011951c112e6354800000000001bb390c8c641d80000000000e625deb2316fb <|
  consChunk 288 0x800000000000000024a327f080000000000a95e9ac3cdf0080000000000d9abcce166b0c <|
  0x8000000000006a78a80e247e8000000000006aa4e30b30f7800000000000000002c39593

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `314` pass. -/
theorem node0314_first : firstCheck 314 node0314 = true := by
  cega

/-- The fields `13` to `24` of the node `314` pass. -/
theorem node0314_second : fieldsCheck 13 12 314 node0314 = true := by
  cega

/-- The stored value of the node `315`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0315 : ℕ :=
  consChunk 288 0x800000000000000700f706018000000000000021d18073dd7fffffffffffffd130b0f41f <|
  consChunk 288 0x7ffffffffffffff69c0296f5800000000000000e05aea59380000000000000095c00b6fe <|
  consChunk 288 0x7ffffffffffffff9c6e53c678000000000000000ab72f5268000000000000000f86fa34c <|
  consChunk 288 0x8000000000000000f269dc897ffffffffffffffb908699f880000000000000078574897d <|
  consChunk 288 0x8000000000000003a16d4c627ffffffffffffffd84abab707fffffffffffffff60f41e59 <|
  consChunk 288 0x8000000000000002e076d8a87ffffffffffffffb470079eb8000000000000000ed805dd8 <|
  consChunk 288 0x8000000000000000a2f500f37ffffffffffffffd39a4bbab800000000000000300a3460e <|
  consChunk 288 0x7ffffffffffffffbb7608aef8000000000000000d2cc4d477fffffffffffffff06233fcb <|
  consChunk 288 0x8000000002030e3b1fca09d180000000042e7f42707bf2687fffffffffffffff2c74ed9f <|
  consChunk 288 0x80000000009cf7e4d878786980000000006de2adc6271dcd800000000014f8530f151db9 <|
  consChunk 288 0x80000000000157d86883d7488000000000087b6b4f94bc7b80000000003468edeb39b077 <|
  consChunk 288 0x80000000000a51d0b58505ce80000000003564fe6905e57480000000003909c1037c5bb0 <|
  consChunk 288 0x80000000001691f08763476180000000000d15c9ce1235d380000000000236fd64414438 <|
  consChunk 288 0x80000000000ca382a179c486800000000024f1660108e78a80000000000dde16e09f4e59 <|
  consChunk 288 0x80000000000582b2ba3ac07e80000000000c4d182c17acb980000000000bd18761171cfa <|
  consChunk 288 0x800000000011daa01560a177800000000001f1c2be110dfe80000000000f0db4d6adecf5 <|
  consChunk 288 0x800000000000000024bff2c980000000000a4a452eac60ef80000000000df1e81bdd320c <|
  0x8000000000006ab94f62dd298000000000006ae341c0997f800000000000000002c64ff2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `315` pass. -/
theorem node0315_first : firstCheck 315 node0315 = true := by
  cega

/-- The fields `13` to `24` of the node `315` pass. -/
theorem node0315_second : fieldsCheck 13 12 315 node0315 = true := by
  cega

/-- The stored value of the node `316`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0316 : ℕ :=
  consChunk 288 0x8000000000000006be6ad30a80000000000000215035935d7fffffffffffffd1c5369eb8 <|
  consChunk 288 0x7ffffffffffffff6d9fc2be3800000000000000dd7dcfcfd80000000000000095bd1d7ed <|
  consChunk 288 0x7ffffffffffffff9c33b4bcb8000000000000000b8d0746b8000000000000000cd20b510 <|
  consChunk 288 0x8000000000000000d48cf2b47ffffffffffffffbbc0e142180000000000000076407bf6b <|
  consChunk 288 0x8000000000000003ada1399b7ffffffffffffffd98b3bb2b7fffffffffffffff42da40ff <|
  consChunk 288 0x8000000000000002c7fa843b7ffffffffffffffb4fddfb1f8000000000000000dbfd617c <|
  consChunk 288 0x8000000000000000a2d957867ffffffffffffffd675acab98000000000000002f36dd3aa <|
  consChunk 288 0x7ffffffffffffffbb51eaaaf8000000000000000d15e4aa87ffffffffffffffedcdef6e4 <|
  consChunk 288 0x80000000020042a3538be90e80000000043017b4e006372e7fffffffffffffff351a0ae9 <|
  consChunk 288 0x80000000009ccb84608752fd8000000000700adcfa70c03c800000000014341a8d218f8e <|
  consChunk 288 0x8000000000017316144f3635800000000008f84c65592c36800000000032a02f99822d5d <|
  consChunk 288 0x800000000009963f04d721f880000000003490e1c6fe1f3880000000003a504152a93e3a <|
  consChunk 288 0x80000000001680f4446a81ad80000000000dfbbccc4119fc8000000000020da481e3b069 <|
  consChunk 288 0x80000000000ca472fd1ce85f800000000024aebdb324c08880000000000e5fddb3bc0280 <|
  consChunk 288 0x800000000004d6cb2d2ba04b80000000000c3e80f0b1905a80000000000b27efb29a9bc1 <|
  consChunk 288 0x800000000012181a5b8982c380000000000232556a3a564680000000000fbae83443e4b9 <|
  consChunk 288 0x800000000000000024dd7da5800000000009f92a7d3736a480000000000e3f44088b5d59 <|
  0x8000000000006afad35604228000000000006b2276c2b721800000000000000002c904c7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `316` pass. -/
theorem node0316_first : firstCheck 316 node0316 = true := by
  cega

/-- The fields `13` to `24` of the node `316` pass. -/
theorem node0316_second : fieldsCheck 13 12 316 node0316 = true := by
  cega

/-- The stored value of the node `317`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0317 : ℕ :=
  consChunk 288 0x80000000000000067e3b60d28000000000000020cf6750e57fffffffffffffd25a909915 <|
  consChunk 288 0x7ffffffffffffff718962a8e800000000000000da7e11fb5800000000000000958c2195f <|
  consChunk 288 0x7ffffffffffffff9c0ebf9478000000000000000c5c2c3528000000000000000a29e923d <|
  consChunk 288 0x8000000000000000b7b35baa7ffffffffffffffbe6e246cc8000000000000007420ea5e1 <|
  consChunk 288 0x8000000000000003b7b0713c7ffffffffffffffdacfff8967fffffffffffffff26b6e851 <|
  consChunk 288 0x8000000000000002aed51fbb7ffffffffffffffb5a26d8638000000000000000c9f87592 <|
  consChunk 288 0x8000000000000000a1f0e4ea7ffffffffffffffd94bc8c688000000000000002e58b29bb <|
  consChunk 288 0x7ffffffffffffffbb4ebab9f8000000000000000cee8d5f57ffffffffffffffeb53e129d <|
  consChunk 288 0x8000000001fd7942512ee8b6800000000431b4c83afca86c7fffffffffffffff3e4f404e <|
  consChunk 288 0x80000000009c8d89b7d32f2d8000000000722f2c018e828b8000000000137a7ca5cf1e4e <|
  consChunk 288 0x8000000000018fdd825c851880000000000983f43f60e60f800000000030d8dc7aa98361 <|
  consChunk 288 0x800000000008e36a127defe4800000000033b183d372958980000000003b9034868f8a67 <|
  consChunk 288 0x8000000000166fe29ee2b6f580000000000ee768ef524933800000000001ebacd246244d <|
  consChunk 288 0x80000000000c9fe800e6096c8000000000246335ed61802880000000000edaa1871d8681 <|
  consChunk 288 0x80000000000438491466629d80000000000c30f601cfb1f580000000000a7d6c78be1e09 <|
  consChunk 288 0x8000000000124cff285142408000000000027c4489f204bf800000000010695d7f817b35 <|
  consChunk 288 0x800000000000000024fbcf37800000000009a30dc280602d80000000000e8252d5780cbd <|
  0x8000000000006b3cf12120bc8000000000006b623f43f4db800000000000000002cbb3fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `317` pass. -/
theorem node0317_first : firstCheck 317 node0317 = true := by
  cega

/-- The fields `13` to `24` of the node `317` pass. -/
theorem node0317_second : fieldsCheck 13 12 317 node0317 = true := by
  cega

/-- The stored value of the node `318`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0318 : ℕ :=
  consChunk 288 0x80000000000000064065befa80000000000000204f0f6c667fffffffffffffd2f0c97bfa <|
  consChunk 288 0x7ffffffffffffff757bbcc42800000000000000d75ca32c1800000000000000952d87207 <|
  consChunk 288 0x7ffffffffffffff9bffa5a618000000000000000d2452bad800000000000000078f98a72 <|
  consChunk 288 0x80000000000000009be4a3ac7ffffffffffffffc10f5f19680000000000000071f93d256 <|
  consChunk 288 0x8000000000000003bfa4eaaf7ffffffffffffffdc18de72e7fffffffffffffff0c8d4b8c <|
  consChunk 288 0x8000000000000002951f38367ffffffffffffffb65cd14118000000000000000b77c43aa <|
  consChunk 288 0x8000000000000000a035b94a7ffffffffffffffdc1ade53c8000000000000002d6fe2085 <|
  consChunk 288 0x7ffffffffffffffbb6ba40fa8000000000000000cb704aa77ffffffffffffffe8f4c8303 <|
  consChunk 288 0x8000000001faaf443d5791b8800000000433525d493091297fffffffffffffff4805f04e <|
  consChunk 288 0x80000000009c3fa7e95dfecb80000000007450e5845055c5800000000012cb821bfd7c3b <|
  consChunk 288 0x800000000001ae15611e5a8180000000000a1dfbc56265a180000000002f144489722381 <|
  consChunk 288 0x80000000000839a5d3606334800000000032c6ae12b9e15a80000000003cc825fab96c2c <|
  consChunk 288 0x8000000000165eb4383302c280000000000fd83c75bbdb64800000000001d10fc9519eac <|
  consChunk 288 0x80000000000c9604915989a78000000000240f2314c8a8f480000000000f4e01538ec69e <|
  consChunk 288 0x800000000003a7eedfa6878280000000000c24782f31a7f7800000000009d31735e140e3 <|
  consChunk 288 0x80000000001278c536a6a4f8800000000002ced1704f45ea800000000011186c4ca4e053 <|
  consChunk 288 0x8000000000000000251aee4c80000000000948698288953580000000000ebaa47abd57a4 <|
  0x8000000000006b7f3ff14c828000000000006ba2326a3c24800000000000000002ce5d7b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `318` pass. -/
theorem node0318_first : firstCheck 318 node0318 = true := by
  cega

/-- The fields `13` to `24` of the node `318` pass. -/
theorem node0318_second : fieldsCheck 13 12 318 node0318 = true := by
  cega

/-- The stored value of the node `319`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0319 : ℕ :=
  consChunk 288 0x800000000000000604a8adad800000000000001fcee5cb8c7fffffffffffffd3882b3a0d <|
  consChunk 288 0x7ffffffffffffff7972e7751800000000000000d41d6388880000000000000094a511139 <|
  consChunk 288 0x7ffffffffffffff9c0880e4d8000000000000000de46f3f380000000000000005064ab38 <|
  consChunk 288 0x8000000000000000811bb8b17ffffffffffffffc3a5031138000000000000006fc8821b0 <|
  consChunk 288 0x8000000000000003c598327b7ffffffffffffffdd65e3ccd7ffffffffffffffef44f2036 <|
  consChunk 288 0x80000000000000027afa73527ffffffffffffffb72b7c2288000000000000000a49729f5 <|
  consChunk 288 0x80000000000000009da065f27ffffffffffffffdee092b528000000000000002c7cd9103 <|
  consChunk 288 0x7ffffffffffffffbba8205658000000000000000c6f7501f7ffffffffffffffe6b1d43ad <|
  consChunk 288 0x8000000001f7e13172a4d860800000000434eb41b9c9897c7fffffffffffffff52312088 <|
  consChunk 288 0x80000000009be41833b7f11d80000000007671f4779d8897800000000012277805633123 <|
  consChunk 288 0x800000000001cd9e3113830680000000000ac5c4f25efff980000000002d53dc385b7183 <|
  consChunk 288 0x80000000000799415a415538800000000031d001f675bffb80000000003df6551c75aab4 <|
  consChunk 288 0x8000000000164d6194576f26800000000010cdc16e846a9c800000000001bdc2124fe908 <|
  consChunk 288 0x80000000000c86f6678863b2800000000023b2ed130258c480000000000fb9b94b1d1390 <|
  consChunk 288 0x8000000000032666a23f3ddd80000000000c190881f1c9dc8000000000092a10eacd9f10 <|
  consChunk 288 0x8000000000129aead2baae00800000000003292ca76d962c800000000011c761cdcae172 <|
  consChunk 288 0x8000000000000000253ae1ca800000000008e9c15f514c9780000000000ee7d93edd480c <|
  0x8000000000006bc14679a09b8000000000006be1d6e1659b800000000000000002d1012a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `319` pass. -/
theorem node0319_first : firstCheck 319 node0319 = true := by
  cega

/-- The fields `13` to `24` of the node `319` pass. -/
theorem node0319_second : fieldsCheck 13 12 319 node0319 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
