/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0900
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7296` to `7303` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7296` to `7303`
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

* `node7296` to `node7303`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7296_first`, `_second` to `node7303_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7296`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7296 : ℕ :=
  consChunk 288 0x7fffffffffffd887c56bf79b7fffffffffff9111a05cceae800000000000607177359684 <|
  consChunk 288 0x7fffffffffffe9cd8e3f498180000000000020e3e8e3826980000000000015f0f0981f52 <|
  consChunk 288 0x800000000000105ea63be1ef7ffffffffffff8579e7ee5ee80000000000008770d136962 <|
  consChunk 288 0x7ffffffffffffe8becb7aebc80000000000003ba9a9b33617ffffffffffff571c4a0677f <|
  consChunk 288 0x8000000000000518ad493986800000000000033d45268af27ffffffffffff6e8dafb6425 <|
  consChunk 288 0x7ffffffffffffe94c9ddc15b7ffffffffffffbbbe602f9317fffffffffffff4659763081 <|
  consChunk 288 0x7ffffffffffffdf8ca6332137ffffffffffffbecbfb6252c800000000000027d12869aaf <|
  consChunk 288 0x800000000000023c8af0852880000000000001e604f80e7f80000000000003515a42f04a <|
  consChunk 288 0x80000005b80c639b2ee0d0e380000003a6bd718fdd8c4fe17ffffffffffffd950a5950b1 <|
  consChunk 288 0x80000000bb0454cbcf2d9ac980000000cb3da482071f09e580000001e75da9d0c4cd56fc <|
  consChunk 288 0x8000000008b4a3fd742a5c26800000003296a9e6b04a4c5f8000000061626b6d46e4e849 <|
  consChunk 288 0x800000000a8187d61c77ed04800000001458f922eb5a6887800000002dc5d3302e692cc0 <|
  consChunk 288 0x800000000380a81e004e88eb8000000009957ddcf48f2be28000000003ae43fbde3515c2 <|
  consChunk 288 0x800000000442b88f944578a0800000000046a9b7f959fc468000000004d336307d26ea40 <|
  consChunk 288 0x8000000002cf8d5f24535dcd80000000019eb0a5f2ad31b88000000000b841f4a3fc207b <|
  consChunk 288 0x80000000004a9b3c598d86828000000002417b815ceb7d0080000000004c44050283a624 <|
  consChunk 288 0x80000000000000d320773d4080000000002a92d8ed81d2198000000000f4d0d777ef9d67 <|
  0x800000000011965204e06ecc800000000011ade217f019928000000000000000927742c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7296` pass. -/
theorem node7296_first : firstCheck 7296 node7296 = true := by
  cega

/-- The fields `13` to `24` of the node `7296` pass. -/
theorem node7296_second : fieldsCheck 13 12 7296 node7296 = true := by
  cega

/-- The stored value of the node `7297`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7297 : ℕ :=
  consChunk 288 0x7fffffffffffd9ec01105d007fffffffffff94b352d6de798000000000005df0d04b025d <|
  consChunk 288 0x7fffffffffffea6defd7bdd88000000000001fa9bd854661800000000000150143c2d888 <|
  consChunk 288 0x8000000000000fba8f414b7a7ffffffffffff8ad6d7d4863800000000000080ab11837f3 <|
  consChunk 288 0x7ffffffffffffeb89858e3558000000000000385cf6425577ffffffffffff5a9a2deec51 <|
  consChunk 288 0x80000000000005047d20eac9800000000000031db739197f7ffffffffffff7416a318abe <|
  consChunk 288 0x7ffffffffffffe8ba3a6495e7ffffffffffffbe08802f59d7fffffffffffff610e39e049 <|
  consChunk 288 0x7ffffffffffffdf660bff4d97ffffffffffffc27af750f148000000000000271997dfe0c <|
  consChunk 288 0x800000000000022897ee801b80000000000001c03dce24a48000000000000340de956c37 <|
  consChunk 288 0x80000005af99817f48fcaf0380000003a367325efaf7eeae7ffffffffffffd8ffef9a6f2 <|
  consChunk 288 0x80000000ba402ed6e5c4c6c580000000cb0d2be26465958580000001e7b63c79d6b445fe <|
  consChunk 288 0x8000000008a43b7a6216126d80000000326fce9854d83d558000000061944b10a5131ef0 <|
  consChunk 288 0x800000000a6e4759265d373e800000001471a8243d07e935800000002da136b70c643607 <|
  consChunk 288 0x80000000037ef047d640e58f80000000098fcb75b538f0298000000003a7bcd3087b2c5b <|
  consChunk 288 0x80000000043f056032b4ae75800000000045b320e7e64e138000000004dc9e534ae73b17 <|
  consChunk 288 0x8000000002cb408a1bd0c68b80000000019eff5985bd2b738000000000b5545d17ec221a <|
  consChunk 288 0x8000000000490ab6f6cc171e800000000245ce6d6760810980000000004adba620e322d4 <|
  consChunk 288 0x80000000000000cd8dd9fb7180000000002ae9483307c2b48000000000f2527e4af8e0eb <|
  0x800000000011882a78adc19d8000000000119ff92745022180000000000000008fed8f53

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7297` pass. -/
theorem node7297_first : firstCheck 7297 node7297 = true := by
  cega

/-- The fields `13` to `24` of the node `7297` pass. -/
theorem node7297_second : fieldsCheck 13 12 7297 node7297 = true := by
  cega

/-- The stored value of the node `7298`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7298 : ℕ :=
  consChunk 288 0x7fffffffffffdb42a05b39567fffffffffff9834e14455b28000000000005b85e300b975 <|
  consChunk 288 0x7fffffffffffeb0930532f0f8000000000001e7ae0008cef800000000000141b7daf6a66 <|
  consChunk 288 0x8000000000000f1bd106bfa67ffffffffffff9000ed7751a80000000000007a3f67c544b <|
  consChunk 288 0x7ffffffffffffee2f14b253f80000000000003548a940ca97ffffffffffff5e031d7c409 <|
  consChunk 288 0x80000000000004f0474d833880000000000002ff8b2a919c7ffffffffffff797e3b79b4b <|
  consChunk 288 0x7ffffffffffffe8466f1e6557ffffffffffffc032c5b7d147fffffffffffff7add802c18 <|
  consChunk 288 0x7ffffffffffffdf5665f83087ffffffffffffc61124071f980000000000002668d4ebf34 <|
  consChunk 288 0x80000000000002164c6e4ebc800000000000019b4b773df8800000000000033057f7dd50 <|
  consChunk 288 0x80000005a71619c831fe591e80000003a013cabe4b044f397ffffffffffffd8c8b92ab43 <|
  consChunk 288 0x80000000b9777dffc09d8ae780000000cad81d9bda36391780000001e800cb861a532090 <|
  consChunk 288 0x800000000893ce456f5809f280000000324887578fee44a48000000061c3874cbd79b193 <|
  consChunk 288 0x800000000a5b55f8d015ce5480000000148a204fe20a5768800000002d7a7ffa1c6308e1 <|
  consChunk 288 0x80000000037d271a678973078000000009893cf0a324e4fb8000000003a116ccff3d7643 <|
  consChunk 288 0x80000000043b7b97a8b6cb00800000000044ba858db3efd98000000004e6077ee3bdbfef <|
  consChunk 288 0x8000000002c68d6d63c8785b80000000019f4ba7244ff8b18000000000b2769c875e32fb <|
  consChunk 288 0x80000000004774dc9228865d80000000024a2577050df6ce8000000000497236bdbf61ab <|
  consChunk 288 0x80000000000000c82426b3ed80000000002b3c3beef0d66c8000000000effac959f7c6cd <|
  0x800000000011797d749b71a78000000000119185fc81b79c80000000000000008d6aa948

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7298` pass. -/
theorem node7298_first : firstCheck 7298 node7298 = true := by
  cega

/-- The fields `13` to `24` of the node `7298` pass. -/
theorem node7298_second : fieldsCheck 13 12 7298 node7298 = true := by
  cega

/-- The stored value of the node `7299`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7299 : ℕ :=
  consChunk 288 0x7fffffffffffdc8be734ae907fffffffffff9b9703e706e080000000000059301a47078f <|
  consChunk 288 0x7fffffffffffeb9f61c9f7b88000000000001d5712e4f05a800000000000133f64da363d <|
  consChunk 288 0x8000000000000e82598b4a7d7ffffffffffff94f91e148d88000000000000742b067a80a <|
  consChunk 288 0x7fffffffffffff0b039432558000000000000326a8615e787ffffffffffff6157543e512 <|
  consChunk 288 0x80000000000004dc0c2e001480000000000002e2b813d05a7ffffffffffff7ec3fbebfbc <|
  consChunk 288 0x7ffffffffffffe7efceb49ec7ffffffffffffc23e8fc41767fffffffffffff93c55986c9 <|
  consChunk 288 0x7ffffffffffffdf5c7d69d107ffffffffffffc98db4b2040800000000000025beb4ddba9 <|
  consChunk 288 0x800000000000020596c8c79480000000000001773c25ee8c800000000000031fc2476ec3 <|
  consChunk 288 0x800000059e83e2b09bb3f148800000039cc4137e9790fa677ffffffffffffd8aa133f082 <|
  consChunk 288 0x80000000b8aa8085f499ff1180000000ca9ea627828c494780000001e83da4e0a6ae42ba <|
  consChunk 288 0x8000000008835efd10251e45800000003220e386c61fb17e8000000061f02adfa3859e4b <|
  consChunk 288 0x800000000a48b79ce78eed578000000014a25ef69e09f4f3800000002d51c24df95c5cbf <|
  consChunk 288 0x80000000037b4d9c2e5fb91b800000000981d7df1ce1d9cc80000000039a54d8138d65ec <|
  consChunk 288 0x8000000004381c157ebd4f3c800000000043c0a044f01d7c8000000004ef6e17f6706418 <|
  consChunk 288 0x8000000002c1787d5963c18f80000000019f95bae84f7af08000000000afa8c7047e4ba0 <|
  consChunk 288 0x800000000045db59724d60a780000000024e7dbe0c4732958000000000480783f2a86ba3 <|
  consChunk 288 0x80000000000000c2e22b318580000000002b8a6f052f3c7d8000000000edcab5f098bbcf <|
  0x8000000000116a51016d9c34800000000011828ecaa4c05f80000000000000008aeea37b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7299` pass. -/
theorem node7299_first : firstCheck 7299 node7299 = true := by
  cega

/-- The fields `13` to `24` of the node `7299` pass. -/
theorem node7299_second : fieldsCheck 13 12 7299 node7299 = true := by
  cega

/-- The stored value of the node `7300`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7300 : ℕ :=
  consChunk 288 0x7fffffffffffddc81a5142fa7fffffffffff9eda7414b39080000000000056eee32b28c9 <|
  consChunk 288 0x7fffffffffffec309631af878000000000001c3e1911e10e800000000000126cc0479d7b <|
  consChunk 288 0x8000000000000dee16c218257ffffffffffff99c05fb905c80000000000006e6b38eaebb <|
  consChunk 288 0x7fffffffffffff30db33748480000000000002fc067422907ffffffffffff6496feb9edb <|
  consChunk 288 0x80000000000004c7cd408e6a80000000000002c734d1dae27ffffffffffff83e7711bf07 <|
  consChunk 288 0x7ffffffffffffe7b4f4efca17ffffffffffffc42d31dd09e7fffffffffffffabc4d304aa <|
  consChunk 288 0x7ffffffffffffdf7717e67317ffffffffffffccefef1a5328000000000000251b0afc6a4 <|
  consChunk 288 0x80000000000001f66503435980000000000001541c568197800000000000030f1a98f8a5 <|
  consChunk 288 0x8000000595e491673e7da482800000039978e4f4358c25327ffffffffffffd8a30919cc3 <|
  consChunk 288 0x80000000b7d975e8d0ce747c80000000ca60f2e21213a5b080000001e86d1bf2152c8ac5 <|
  consChunk 288 0x800000000872f04b10b05bb08000000031f8f2520b5e37ef80000000621a42447929ce0b <|
  consChunk 288 0x800000000a366ff828abdb388000000014ba61d8c890fce8800000002d2711d683c80f66 <|
  consChunk 288 0x80000000037964d5bf865ad7800000000979a25b5c26b08e80000000039379d3ca155dbe <|
  consChunk 288 0x800000000434e7ae0623bbf1800000000042c623287fc4678000000004f8ce8eeef8e36e <|
  consChunk 288 0x8000000002bc06662d901fa780000000019fddc34233f9cf8000000000acead76d97a494 <|
  consChunk 288 0x8000000000443fca90560937800000000252d4550e7cd06c8000000000469b70cb190295 <|
  consChunk 288 0x80000000000000bdc6bd578080000000002bd29a902f892e8000000000ebc32679b01901 <|
  0x8000000000115aaaf2c477ab80000000001173198e68355a80000000000000008879aec3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7300` pass. -/
theorem node7300_first : firstCheck 7300 node7300 = true := by
  cega

/-- The fields `13` to `24` of the node `7300` pass. -/
theorem node7300_second : fieldsCheck 13 12 7300 node7300 = true := by
  cega

/-- The stored value of the node `7301`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7301 : ℕ :=
  consChunk 288 0x7fffffffffffdef77fc2deac7fffffffffffa1ffec81e01f80000000000054c1ac3f678c <|
  consChunk 288 0x7fffffffffffecbcdff6e0248000000000001b2fb528261980000000000011a356e461bc <|
  consChunk 288 0x8000000000000d5ef613bc9a7ffffffffffff9e57abc5a79800000000000068fd59f5270 <|
  consChunk 288 0x7fffffffffffff5484581f7680000000000002d4838182677ffffffffffff67c242e5955 <|
  consChunk 288 0x80000000000004b38cc503e980000000000002acf813fd1b7ffffffffffff88e836679de <|
  consChunk 288 0x7ffffffffffffe79483ddc987ffffffffffffc5fff643dc37fffffffffffffc2dbc67f00 <|
  consChunk 288 0x7ffffffffffffdfa4fa6d7777ffffffffffffd0372e67b208000000000000247da8faab3 <|
  consChunk 288 0x80000000000001e8a4dbe9278000000000000131f6f9b6a880000000000002fe5f0b19cf <|
  consChunk 288 0x800000058d39cf8224edf65c8000000396330f1f55f027557ffffffffffffd8b29ff4360 <|
  consChunk 288 0x80000000b7049c2c919d932280000000ca1f2f4d8ad2e18080000001e88f847cc7381e70 <|
  consChunk 288 0x80000000086284b641f41d4f8000000031d0c1cd0cbaef4c800000006241d9ebfcb004e1 <|
  consChunk 288 0x800000000a248249583ae8638000000014d2269cc2969461800000002cfa8285400687e4 <|
  consChunk 288 0x8000000003776dcedc2feb56800000000970a2b7086d14df80000000038c887be4cbe126 <|
  consChunk 288 0x800000000431df152364c40c800000000041cbbb213be1d8800000000502253d6a078a50 <|
  consChunk 288 0x8000000002b63bef62c404ca8000000001a023edb6dbb2dd8000000000aa3cb002790cb0 <|
  consChunk 288 0x800000000042a3c04e45a6a980000000025726387980297d8000000000452df4e63cae12 <|
  consChunk 288 0x80000000000000b8d0baff9480000000002c137b01eeb0438000000000e9e4de9c5cd4f6 <|
  0x8000000000114a90e7f8e656800000000011632c0f23ebe78000000000000000860bd0c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7301` pass. -/
theorem node7301_first : firstCheck 7301 node7301 = true := by
  cega

/-- The fields `13` to `24` of the node `7301` pass. -/
theorem node7301_second : fieldsCheck 13 12 7301 node7301 = true := by
  cega

/-- The stored value of the node `7302`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7302 : ℕ :=
  consChunk 288 0x7fffffffffffe01a5fcbb6d87fffffffffffa50829d35d2d80000000000052a7e4c143bb <|
  consChunk 288 0x7fffffffffffed4452c779788000000000001a2ba8c63cd080000000000010e2eead54f5 <|
  consChunk 288 0x8000000000000cd4e3b790cb7ffffffffffffa2c0027b4dd800000000000063dec82cd5b <|
  consChunk 288 0x7fffffffffffff760baa26d980000000000002affecb544e7ffffffffffff6ad94ad3b02 <|
  consChunk 288 0x800000000000049f4d4bf4708000000000000293f869af2a7ffffffffffff8dc5fc70ed5 <|
  consChunk 288 0x7ffffffffffffe78d1ff2d5f7ffffffffffffc7b820e0d577fffffffffffffd90aa18c3d <|
  consChunk 288 0x7ffffffffffffdfe4ecfdf997ffffffffffffd362e6b3bd7800000000000023e65f6a946 <|
  consChunk 288 0x80000000000001dc43d06cbf8000000000000110d5a894d980000000000002ed8e910368 <|
  consChunk 288 0x800000058485315c5f660df68000000392f352b531457a337ffffffffffffd8d7d63e78c <|
  consChunk 288 0x80000000b62c2d673868716c80000000c9d982e6b1e09c3080000001e8a52e5a83fd5abe <|
  consChunk 288 0x8000000008521e797f1f8b0d8000000031a85e4eaaf8775b800000006266fcac0462279c <|
  consChunk 288 0x800000000a12f1322a3d7e5b8000000014e9aa4e74de7fa6800000002ccc2732dd38d881 <|
  consChunk 288 0x800000000375698be89aacc1800000000966df2e90c4ffc0800000000385835a829b8641 <|
  consChunk 288 0x80000000042f02cc4664b44f800000000040d2126291d03480000000050b6e45618593fc <|
  consChunk 288 0x8000000002b01de31fe08ef98000000001a068641e8ed3ab8000000000a79e2031a77ef1 <|
  consChunk 288 0x80000000004108c13987399a80000000025b7046b9a3cbe4800000000043bf1880a2b3fe <|
  consChunk 288 0x80000000000000b3ff09d6fc80000000002c4bd6cd6dfc9e8000000000e8308016e1a7f6 <|
  0x8000000000113a084e2793f880000000001152cbe0de25c9800000000000000083a52607

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7302` pass. -/
theorem node7302_first : firstCheck 7302 node7302 = true := by
  cega

/-- The fields `13` to `24` of the node `7302` pass. -/
theorem node7302_second : fieldsCheck 13 12 7302 node7302 = true := by
  cega

/-- The stored value of the node `7303`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7303 : ℕ :=
  consChunk 288 0x7fffffffffffe13105ac20ca7fffffffffffa7f3eb2f04c880000000000050a0fbc3135e <|
  consChunk 288 0x7fffffffffffedc70456884e8000000000001931b3ca769a800000000000102b4bdd8fd9 <|
  consChunk 288 0x8000000000000c4fca132a947ffffffffffffa6fa6e770a780000000000005f0cda5be5e <|
  consChunk 288 0x7fffffffffffff957e9125f6800000000000028e57a41c3e7ffffffffffff6ddc4f0010b <|
  consChunk 288 0x800000000000048b114a231c800000000000027c2c4f766b7ffffffffffff92808f6bbc6 <|
  consChunk 288 0x7ffffffffffffe79d6c4456d7ffffffffffffc956f2223677fffffffffffffee522e539a <|
  consChunk 288 0x7ffffffffffffe035bdfb3b97ffffffffffffd672a869f1780000000000002354fe28e3e <|
  consChunk 288 0x80000000000001d12f23b96980000000000000f0c0d7981080000000000002dca8beef79 <|
  consChunk 288 0x800000057bc82f8a9b7ef723800000038fba5c9649a8d6747ffffffffffffd911a2ed8ba <|
  consChunk 288 0x80000000b5505e21345f491280000000c990100a97d4819180000001e8ae63047508d6be <|
  consChunk 288 0x800000000841bf69a9195f3180000000317fd22fb5ebfcfd800000006289b2bda554b1ea <|
  consChunk 288 0x800000000a01bead87cb9dca800000001500e904d0b2be1e800000002c9c1106f3db6908 <|
  consChunk 288 0x800000000373590c3c8a501280000000095c5db1e8f6d5b280000000037e6cc478716bdf <|
  consChunk 288 0x80000000042c5317a9f0872780000000003fd9d19947d14a800000000514a57a1f1d42c1 <|
  consChunk 288 0x8000000002a9b0fdf5a556888000000001a0ab4af0a766498000000000a50eee98cdb812 <|
  consChunk 288 0x80000000003f704b9f8187cd80000000025faf3bc92327dc8000000000424eeef9094f90 <|
  consChunk 288 0x80000000000000af50973abe80000000002c7a859635f85f8000000000e6a689433c5861 <|
  0x8000000000112916632c732a80000000001141fe674c9ae380000000000000008145e275

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7303` pass. -/
theorem node7303_first : firstCheck 7303 node7303 = true := by
  cega

/-- The fields `13` to `24` of the node `7303` pass. -/
theorem node7303_second : fieldsCheck 13 12 7303 node7303 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
