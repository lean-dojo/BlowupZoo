/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0074
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `688` to `695` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `688` to `695`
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

* `node0688` to `node0695`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0688_first`, `_second` to `node0695_first`, `_second`: the two tests of a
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

/-- The stored value of the node `688`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0688 : ℕ :=
  consChunk 288 0x8000000000000229e71addd9800000000000047f63eedcae800000000000031fcfc95f1d <|
  consChunk 288 0x80000000000001d2aa1507077ffffffffffffeee77cb2c7e80000000000001f7bb81444b <|
  consChunk 288 0x800000000000001227a5dac77fffffffffffff8b574745bc80000000000000de5653891d <|
  consChunk 288 0x7fffffffffffffb4612ad6648000000000000066d145404d800000000000017cbb5f2192 <|
  consChunk 288 0x7fffffffffffff0efe3a7c837fffffffffffffeb781dcc447fffffffffffff6ca69d7aa7 <|
  consChunk 288 0x7fffffffffffffe6121e8e99800000000000001f4959dc627fffffffffffffac0d337d9c <|
  consChunk 288 0x7fffffffffffffba4de8a10c7fffffffffffff500f9f3fd27fffffffffffffde07797771 <|
  consChunk 288 0x7fffffffffffffd9ca774f698000000000000094403633ab7fffffffffffff9fd2d6f6d5 <|
  consChunk 288 0x80000000009d080ff75330918000000003a81a5829dc45e57fffffffffffffd0b5610dbe <|
  consChunk 288 0x800000000012de973f0397038000000000fa868c3b306e8f80000000006e376d511b21b2 <|
  consChunk 288 0x800000000012881e15c4bf9c800000000033698a982782fe800000000051288c9e76945b <|
  consChunk 288 0x800000000011e40d34a95c1c80000000003f9d54490c66968000000000089f909bb3dbae <|
  consChunk 288 0x8000000000014770c13220b780000000001308b62779aff380000000000766042688f159 <|
  consChunk 288 0x80000000000f5ad241cc082d800000000005a8071c9505de800000000028119ecaca2cb1 <|
  consChunk 288 0x800000000017913843201fdc800000000007012197fa4d60800000000000d89c0731ffac <|
  consChunk 288 0x80000000000d1c6a01df88c880000000000d354d4c6a491480000000000385d6139d755f <|
  consChunk 288 0x800000000000003f6656666a800000000002c14a0b4e0bec80000000000672026b02ea13 <|
  0x800000000000a8f8fd75d0888000000000008f6c16a5825a80000000000000003fb7be1b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `688` pass. -/
theorem node0688_first : firstCheck 688 node0688 = true := by
  cega

/-- The fields `13` to `24` of the node `688` pass. -/
theorem node0688_second : fieldsCheck 13 12 688 node0688 = true := by
  cega

/-- The stored value of the node `689`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0689 : ℕ :=
  consChunk 288 0x800000000000022c2b40dfe08000000000000496aceee409800000000000031fb326932b <|
  consChunk 288 0x80000000000001d41d2ad4597ffffffffffffee318e6334380000000000001fb29142a92 <|
  consChunk 288 0x800000000000000990ce558e7fffffffffffff8ae1364b6f80000000000000e3f80e2b5f <|
  consChunk 288 0x7fffffffffffffb2eb52eb88800000000000006e65953c81800000000000017f7604ca12 <|
  consChunk 288 0x7fffffffffffff08b52277877fffffffffffffeb8526507d7fffffffffffff722cd279bf <|
  consChunk 288 0x7fffffffffffffecfa292515800000000000001bb48384717fffffffffffffab9f0d8dbd <|
  consChunk 288 0x7fffffffffffffbe531e8c277fffffffffffff501fd9586d7fffffffffffffdc97e75384 <|
  consChunk 288 0x7fffffffffffffde0ee6366c8000000000000097824016097fffffffffffff99fd1869e5 <|
  consChunk 288 0x80000000009f32d88edb8d8b8000000003a80fb6a06ff8377fffffffffffffd6209a4b0c <|
  consChunk 288 0x80000000001415e1c38abb318000000000fb6be3abd6464b80000000006c1afb03ff5a9b <|
  consChunk 288 0x8000000000128cf68d72ee03800000000034eb2db09b83ba80000000004f84efd47a01fe <|
  consChunk 288 0x80000000001302d316baeac180000000003f108ab6810b4d80000000000821a6da4661d4 <|
  consChunk 288 0x80000000000148b6fecf6235800000000011c1a47819f8848000000000079c7abd8b9fad <|
  consChunk 288 0x80000000000f8d4d20a9be44800000000005a2844ab28d6c800000000028eb6f854e562c <|
  consChunk 288 0x800000000017282eea6631268000000000070cde3b1ad712800000000000b2f68496213c <|
  consChunk 288 0x80000000000d5a48ff534a7380000000000dba6834168a0780000000000330bdfbbe6c76 <|
  consChunk 288 0x8000000000000040e5ac2fb28000000000027664a51c84688000000000068a0985602d5a <|
  0x800000000000a961f5f7d0d88000000000008f75b8242ba4800000000000000040536006

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `689` pass. -/
theorem node0689_first : firstCheck 689 node0689 = true := by
  cega

/-- The fields `13` to `24` of the node `689` pass. -/
theorem node0689_second : fieldsCheck 13 12 689 node0689 = true := by
  cega

/-- The stored value of the node `690`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0690 : ℕ :=
  consChunk 288 0x800000000000022e7018593d80000000000004ae74d9228d800000000000031f5ea41a6a <|
  consChunk 288 0x80000000000001d576f87ab87ffffffffffffed785a0f9fa80000000000001fe7f813d57 <|
  consChunk 288 0x8000000000000000c4e72ec57fffffffffffff8a7fe4d19880000000000000e98c829090 <|
  consChunk 288 0x7fffffffffffffb19807a4b18000000000000076032a3062800000000000018200fe0f70 <|
  consChunk 288 0x7fffffffffffff028d86fbf47fffffffffffffeb8f1c7ba07fffffffffffff77f645df3d <|
  consChunk 288 0x7ffffffffffffff3fb60a44c8000000000000017f9d970517fffffffffffffab53b2a445 <|
  consChunk 288 0x7fffffffffffffc27b92822a7fffffffffffff50873363e67fffffffffffffdb23078e20 <|
  consChunk 288 0x7fffffffffffffe287fc2c5d800000000000009a8dbfb5ee7fffffffffffff9434de941a <|
  consChunk 288 0x8000000000a1621deee500e08000000003a80d297e02e52c7fffffffffffffdbb7c5b8cc <|
  consChunk 288 0x8000000000155ac9ae95541c8000000000fc4861af6a271280000000006a01d7c0a277a1 <|
  consChunk 288 0x8000000000128f2767b217d880000000003669d6a41b7d9d80000000004ddb88e83a43fa <|
  consChunk 288 0x8000000000142b28a5ccf4d780000000003e71edd339f9d1800000000007b4d34090e41e <|
  consChunk 288 0x8000000000014a1cbde65ba880000000001080cfcdf01dcc800000000007d04c722e61c1 <|
  consChunk 288 0x80000000000fc414196dd56e8000000000059b131de01957800000000029b9210dcb0a1a <|
  consChunk 288 0x800000000016b08e0f979ded80000000000718d480ae09e48000000000009c93a2f11dfa <|
  consChunk 288 0x80000000000d8e690b962c2380000000000e3ff7de6a6669800000000002e0c016d8bbd3 <|
  consChunk 288 0x80000000000000426f3e3b47800000000002345694228a66800000000006a83a3a829a0a <|
  0x800000000000a9cb56d974218000000000008f7f9ce30e20800000000000000040ef4e9a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `690` pass. -/
theorem node0690_first : firstCheck 690 node0690 = true := by
  cega

/-- The fields `13` to `24` of the node `690` pass. -/
theorem node0690_second : fieldsCheck 13 12 690 node0690 = true := by
  cega

/-- The stored value of the node `691`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0691 : ℕ :=
  consChunk 288 0x8000000000000230b7b19e2280000000000004c6c0b5b1f3800000000000031ecdf40cfb <|
  consChunk 288 0x80000000000001d6b8a214037ffffffffffffecbbbd4ba5f8000000000000201bbf1aa76 <|
  consChunk 288 0x7ffffffffffffff7c2e1f26c7fffffffffffff8a348a23cc80000000000000ef11076f4d <|
  consChunk 288 0x7fffffffffffffb069299431800000000000007da743638780000000000001845c3900c9 <|
  consChunk 288 0x7ffffffffffffefc8958771a7fffffffffffffeb95af56547fffffffffffff7e036e7b9f <|
  consChunk 288 0x7ffffffffffffffb12cdec7180000000000000141a7d8a1a7fffffffffffffab2b7ac360 <|
  consChunk 288 0x7fffffffffffffc6c61e6c137fffffffffffff5147e039507fffffffffffffd9a8e23dfd <|
  consChunk 288 0x7fffffffffffffe733a82ab5800000000000009d60839dff7fffffffffffff8e7d64ad94 <|
  consChunk 288 0x8000000000a396d02fa6c6b68000000003a810b8c61a21f37fffffffffffffe17862440b <|
  consChunk 288 0x800000000016ad7484fa23528000000000fd1af928d4d6cf800000000067eccf3524636f <|
  consChunk 288 0x8000000000128ea37691d90b800000000037e49e26046d7280000000004c2d42275631f5 <|
  consChunk 288 0x8000000000155c433ba787d880000000003dc227a68e10de800000000007594acd5f6904 <|
  consChunk 288 0x8000000000014ba080e5288580000000000f4722170f0d8280000000000801489f27964e <|
  consChunk 288 0x80000000000fff63ceee3a6980000000000591cf8570cb6780000000002a79ec7574c6a7 <|
  consChunk 288 0x8000000000162af08489e67b8000000000072503420229c4800000000000953f31af3f12 <|
  consChunk 288 0x80000000000db86c103e475f80000000000ec52b4aa5ffb780000000000296286bf19973 <|
  consChunk 288 0x8000000000000044035acae6800000000001fb7bb6d6a00c800000000006ccfc96c73561 <|
  0x800000000000aa35231352c68000000000008f8987cd3c8d800000000000000041ad9a26

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `691` pass. -/
theorem node0691_first : firstCheck 691 node0691 = true := by
  cega

/-- The fields `13` to `24` of the node `691` pass. -/
theorem node0691_second : fieldsCheck 13 12 691 node0691 = true := by
  cega

/-- The stored value of the node `692`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0692 : ℕ :=
  consChunk 288 0x800000000000023303e8824f80000000000004df9564f66e800000000000031dfcdffbc6 <|
  consChunk 288 0x80000000000001d7e3214f7f7ffffffffffffebfb988bc478000000000000204dbba25bd <|
  consChunk 288 0x7fffffffffffffee89deaa967fffffffffffff8a005328b380000000000000f4831351a5 <|
  consChunk 288 0x7fffffffffffffaf6085f0a380000000000000854f2a878680000000000001868787a7c9 <|
  consChunk 288 0x7ffffffffffffef6aa9b601d7fffffffffffffeb988b41e67fffffffffffff845495e3bb <|
  consChunk 288 0x80000000000000023d71e5438000000000000010179db8f97fffffffffffffab26bb64e5 <|
  consChunk 288 0x7fffffffffffffcb317cb1667fffffffffffff5263e5bad67fffffffffffffd8297fb1e6 <|
  consChunk 288 0x7fffffffffffffec0fad179e800000000000009ff864e2407fffffffffffff88d9f7dbcd <|
  consChunk 288 0x8000000000a5d1c0a1ae72598000000003a818ccf855536f7fffffffffffffe75fcfeec2 <|
  consChunk 288 0x8000000000180e05e257d4f18000000000fde2c612b93112800000000065dc8661bd6d0b <|
  consChunk 288 0x8000000000128b60ed6050798000000000395aa84a665e9d80000000004a7aefbe263184 <|
  consChunk 288 0x800000000016955021f350e180000000003d01ded6f7683d8000000000070f43cf3c1faa <|
  consChunk 288 0x8000000000014d407775bfa680000000000e1585f30cf13a8000000000082f45981bd7db <|
  consChunk 288 0x8000000000103f741228781280000000000586d8b493b50c80000000002b2d10fd201b60 <|
  consChunk 288 0x800000000015980cbc50f56e80000000000731686936eded8000000000009caeedb9c45e <|
  consChunk 288 0x80000000000dd804f4d450dd80000000000f492db8d0e5c6800000000002513b498ddb5e <|
  consChunk 288 0x8000000000000045a252a5db800000000001cc1c1cfdc257800000000006f8aaafc04090 <|
  0x800000000000aa9f5e3844a88000000000008f9355bdd8e2800000000000000042875bed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `692` pass. -/
theorem node0692_first : firstCheck 692 node0692 = true := by
  cega

/-- The fields `13` to `24` of the node `692` pass. -/
theorem node0692_second : fieldsCheck 13 12 692 node0692 = true := by
  cega

/-- The stored value of the node `693`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0693 : ℕ :=
  consChunk 288 0x80000000000002355608547980000000000004f8f74661cc800000000000031ce7a3b0b8 <|
  consChunk 288 0x80000000000001d8f6fe1d817ffffffffffffeb37d3e6e2b8000000000000207dcab79ec <|
  consChunk 288 0x7fffffffffffffe51967d9237fffffffffffff89e44b906680000000000000f9e07bb63c <|
  consChunk 288 0x7fffffffffffffae7fbaa14d800000000000008cf85deff78000000000000188826c49eb <|
  consChunk 288 0x7ffffffffffffef0f385e3b47fffffffffffffeb9758f9347fffffffffffff8ae9b41e62 <|
  consChunk 288 0x8000000000000009785d64ac800000000000000bf262fa687fffffffffffffab45d56c4c <|
  consChunk 288 0x7fffffffffffffcfbc3bd6ff7fffffffffffff53dd0656bb7fffffffffffffd6a4e79fea <|
  consChunk 288 0x7ffffffffffffff119a7687980000000000000a2533c5a617fffffffffffff834e0109b8 <|
  consChunk 288 0x8000000000a81377146fdc5e8000000003a82490bff623d47fffffffffffffed6b5a5524 <|
  consChunk 288 0x8000000000197c91d12516bf8000000000fe9f3c9d5a129e800000000063d15c8e9b1d70 <|
  consChunk 288 0x800000000012855b8469c3f180000000003acb37368fb9a3800000000048c53a543a10d4 <|
  consChunk 288 0x800000000017d57ac998ab9580000000003c31a8972c9932800000000006d6f6879d1773 <|
  consChunk 288 0x8000000000014efa8b5350f180000000000cece8a85161828000000000085a243cdc386a <|
  consChunk 288 0x8000000000108477455c2b768000000000057a4fef52cf8380000000002bd1cf242d4fa2 <|
  consChunk 288 0x800000000014f8b6e324041a8000000000073e011cf2abb9800000000000b283f1582440 <|
  consChunk 288 0x80000000000decf67cfb9fb180000000000fcb2742432d478000000000021234da34ff7b <|
  consChunk 288 0x80000000000000474c792e04800000000001a66b87dfdb988000000000072b8f60fd8ac8 <|
  0x800000000000ab0a0c1742e88000000000008f9cfc61b2c580000000000000004389ea8e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `693` pass. -/
theorem node0693_first : firstCheck 693 node0693 = true := by
  cega

/-- The fields `13` to `24` of the node `693` pass. -/
theorem node0693_second : fieldsCheck 13 12 693 node0693 = true := by
  cega

/-- The stored value of the node `694`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0694 : ℕ :=
  consChunk 288 0x8000000000000237ae8ca16b8000000000000512e9fd15c3800000000000031b8b2cd87e <|
  consChunk 288 0x80000000000001d9f41e61f67ffffffffffffea706257929800000000000020abd48bc84 <|
  consChunk 288 0x7fffffffffffffdb719b8ddf7fffffffffffff89e14e2aec80000000000000ff279fd453 <|
  consChunk 288 0x7fffffffffffffadc822f15b8000000000000094a0adad5c800000000000018a4bf6d226 <|
  consChunk 288 0x7ffffffffffffeeb6693c3937fffffffffffffeb91bce7cc7fffffffffffff91c25728b4 <|
  consChunk 288 0x8000000000000010c0c19b8f8000000000000007abe5ca5f7fffffffffffffab893e9da0 <|
  consChunk 288 0x7fffffffffffffd464b618ca7fffffffffffff55b4b1692e7fffffffffffffd51b208f76 <|
  consChunk 288 0x7ffffffffffffff64f10e2d980000000000000a46edbe5757fffffffffffff7ddd0b36c7 <|
  consChunk 288 0x8000000000aa5c1730d1b1738000000003a834277de096a27ffffffffffffff398401629 <|
  consChunk 288 0x80000000001af91196b80fe28000000000ff5044c93050a9800000000061cb5c46802cf0 <|
  consChunk 288 0x8000000000127c959055f4da80000000003c35b7aa69cdb78000000000470c94430f8b9d <|
  consChunk 288 0x8000000000191bf20ba465df80000000003b5201276eb9e6800000000006b09af4473161 <|
  consChunk 288 0x80000000000150cc76f8ed8180000000000bce395ab2025080000000000881d25eaac944 <|
  consChunk 288 0x800000000010ce99d529dc2b8000000000056c57cba74fbb80000000002c6765f0e43836 <|
  consChunk 288 0x8000000000144de116519a128000000000074aca162cd7fd800000000000d64ce90ddb64 <|
  consChunk 288 0x80000000000df712b984e3ae8000000000104a3da56445c4800000000001d94855119c36 <|
  consChunk 288 0x80000000000000490224756c8000000000018a895e4d63cd80000000000765e548a38833 <|
  0x800000000000ab75304fda438000000000008fa695704bb68000000000000000448f218a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `694` pass. -/
theorem node0694_first : firstCheck 694 node0694 = true := by
  cega

/-- The fields `13` to `24` of the node `694` pass. -/
theorem node0694_second : fieldsCheck 13 12 694 node0694 = true := by
  cega

/-- The stored value of the node `695`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0695 : ℕ :=
  consChunk 288 0x800000000000023a0d0d546a800000000000052d70603aa08000000000000319e530ca24 <|
  consChunk 288 0x80000000000001dad9b7e1fc7ffffffffffffe9a542bd3c5800000000000020d7cd696af <|
  consChunk 288 0x7fffffffffffffd193382d997fffffffffffff89f8000592800000000000010457752274 <|
  consChunk 288 0x7fffffffffffffad3ad14082800000000000009c4644df0c800000000000018be2bb8515 <|
  consChunk 288 0x7ffffffffffffee6068b99557fffffffffffffeb875702e87fffffffffffff98dd9be610 <|
  consChunk 288 0x800000000000001813f55ffe8000000000000003452a962f7fffffffffffffabf1844b3b <|
  consChunk 288 0x7fffffffffffffd9290efe7f7fffffffffffff57ebfdbe247fffffffffffffd38c2fa38c <|
  consChunk 288 0x7ffffffffffffffbad41a48880000000000000a6490db2dd7fffffffffffff788ac46243 <|
  consChunk 288 0x8000000000acab5c14c11d0a8000000003a848ad31222cf77ffffffffffffff9e3b595e9 <|
  consChunk 288 0x80000000001c835de79d51ff8000000000fff63c946f0c0b80000000005fca3f5618977f <|
  consChunk 288 0x8000000000127117d3a7b82b80000000003d99c47c2fcb14800000000045513b8315e338 <|
  consChunk 288 0x80000000001a67eb2df87c9b80000000003a634c7204488f8000000000069c64a0f1c7f6 <|
  consChunk 288 0x80000000000152b3e1c94a7780000000000aba65b6cea2f0800000000008a64b6f688456 <|
  consChunk 288 0x8000000000111e01c08904b78000000000055d1403e3755580000000002ced13598df9e3 <|
  consChunk 288 0x8000000000139899752376a380000000000757c00dcaa9b880000000000107888bde4c2a <|
  consChunk 288 0x80000000000df63b48b1806d800000000010c5957da9bb3e800000000001a69ef58f8488 <|
  consChunk 288 0x800000000000004ac3ad54888000000000017880f35b6caf800000000007a7d5f9f2ddfb <|
  0x800000000000abe0cdf075258000000000008fb0532feb3980000000000000004596f8ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `695` pass. -/
theorem node0695_first : firstCheck 695 node0695 = true := by
  cega

/-- The fields `13` to `24` of the node `695` pass. -/
theorem node0695_second : fieldsCheck 13 12 695 node0695 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
