/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0663
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5400` to `5407` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5400` to `5407`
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

* `node5400` to `node5407`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5400_first`, `_second` to `node5407_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5400`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5400 : ℕ :=
  consChunk 288 0x8000000000000001d004e9668000000000000006d2428ee87fffffffffffffeed5ee8eeb <|
  consChunk 288 0x8000000000000001245e53d97ffffffffffffffe37adf48a7ffffffffffffffde8c06566 <|
  consChunk 288 0x7fffffffffffffff5ae70de78000000000000000d73efeab7fffffffffffffff0de52ff0 <|
  consChunk 288 0x800000000000000058657d217fffffffffffffffab8f145e8000000000000000b4857f85 <|
  consChunk 288 0x7fffffffffffffffbbf6ed3a7fffffffffffffffbe0a3dd98000000000000000574d8170 <|
  consChunk 288 0x7fffffffffffffffea915ec080000000000000004fad64118000000000000000009cd316 <|
  consChunk 288 0x7ffffffffffffffff3c984bc80000000000000002f31a6e27fffffffffffffffda117ec2 <|
  consChunk 288 0x7fffffffffffffffde9ef2ca7ffffffffffffffff6d823267fffffffffffffffcd7c4078 <|
  consChunk 288 0x8000000000043e15caff0e428000000000b07832f36a36297ffffffffffffffffd78891d <|
  consChunk 288 0x800000000000047389b8c9b68000000000001b69dd7252ff80000000000028987cdcf8ae <|
  consChunk 288 0x8000000000000e44978a81c4800000000000007425fbda6b80000000000004c0d7ad1373 <|
  consChunk 288 0x80000000000000a00b9564af800000000000003bb81913a480000000000002992507375a <|
  consChunk 288 0x8000000000000006cbabc4a180000000000000045df5760680000000000000037ebe81ed <|
  consChunk 288 0x80000000000000025da4632c8000000000000001f57592e9800000000000001ab49edca2 <|
  consChunk 288 0x8000000000000002b63b69198000000000000014d668936a8000000000000000637f5127 <|
  consChunk 288 0x800000000000000356f7e51d800000000000000143405fe38000000000000009dd683857 <|
  consChunk 288 0x8000000000000000dbfdbedc8000000000000001ebc0d9838000000000000008f86aa33a <|
  0x80000000000098e07dee6b25800000000000319d3a08870c80000000000000002668a2ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5400` pass. -/
theorem node5400_first : firstCheck 5400 node5400 = true := by
  cega

/-- The fields `13` to `24` of the node `5400` pass. -/
theorem node5400_second : fieldsCheck 13 12 5400 node5400 = true := by
  cega

/-- The stored value of the node `5401`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5401 : ℕ :=
  consChunk 288 0x8000000000000001c860fa858000000000000006b64c1b577fffffffffffffef12364ee9 <|
  consChunk 288 0x80000000000000011f32631b7ffffffffffffffe3f38b80f7ffffffffffffffdf1ba49b6 <|
  consChunk 288 0x7fffffffffffffff5e0c035e8000000000000000d3e87ac27fffffffffffffff12337644 <|
  consChunk 288 0x800000000000000056ca45c47fffffffffffffffad4bd8ac8000000000000000b1465fa1 <|
  consChunk 288 0x7fffffffffffffffbd523e0a7fffffffffffffffbf01288b8000000000000000559c082f <|
  consChunk 288 0x7fffffffffffffffeb24d83380000000000000004e4e7361800000000000000000c42074 <|
  consChunk 288 0x7ffffffffffffffff3d27aab80000000000000002e4265947fffffffffffffffda9f5627 <|
  consChunk 288 0x7fffffffffffffffdf2da5ab7ffffffffffffffff6d7f69b7fffffffffffffffce5ca0d5 <|
  consChunk 288 0x8000000000043659d00e16ea8000000000af5ff1e0a2f86c7ffffffffffffffffd9f3c6a <|
  consChunk 288 0x800000000000046fb99a34b98000000000001b2b4563e2b9800000000000286e9d190748 <|
  consChunk 288 0x8000000000000e3015e8272980000000000000727a83e82e80000000000004b43b3e01e5 <|
  consChunk 288 0x800000000000009e7fce7bd6800000000000003b7f5229c280000000000002930b8afa75 <|
  consChunk 288 0x8000000000000006a8bdf0e6800000000000000452a7b4508000000000000003796b1843 <|
  consChunk 288 0x800000000000000252b09b7c8000000000000001f4ff3732800000000000001a6343f0f8 <|
  consChunk 288 0x8000000000000002ab367ae9800000000000001498f061cb8000000000000000621d13e1 <|
  consChunk 288 0x80000000000000034d1732c480000000000000013d74249c8000000000000009d5568e38 <|
  consChunk 288 0x8000000000000000d8b303eb8000000000000001e6511be48000000000000008dd7a2d1c <|
  0x800000000000989a5b130cf3800000000000316b9f91321480000000000000002643dd38

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5401` pass. -/
theorem node5401_first : firstCheck 5401 node5401 = true := by
  cega

/-- The fields `13` to `24` of the node `5401` pass. -/
theorem node5401_second : fieldsCheck 13 12 5401 node5401 = true := by
  cega

/-- The stored value of the node `5402`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5402 : ℕ :=
  consChunk 288 0x8000000000000001c0ca7ab480000000000000069ab6e4487fffffffffffffef4dbd2945 <|
  consChunk 288 0x80000000000000011a0eba567ffffffffffffffe46b32e497ffffffffffffffdfa9ed136 <|
  consChunk 288 0x7fffffffffffffff612e4b1b8000000000000000d09a81fa7fffffffffffffff167ba7a2 <|
  consChunk 288 0x800000000000000055312c8a7fffffffffffffffaf08b8a28000000000000000ae0ae793 <|
  consChunk 288 0x7fffffffffffffffbead5ebc7fffffffffffffffbff4275e800000000000000053eaf4b1 <|
  consChunk 288 0x7fffffffffffffffebb9e3f180000000000000004cf20100800000000000000000ece19c <|
  consChunk 288 0x7ffffffffffffffff3d97e5280000000000000002d532c707fffffffffffffffdb2ae2e8 <|
  consChunk 288 0x7fffffffffffffffdfbb36207ffffffffffffffff6d5d0997fffffffffffffffcf3b8f4a <|
  consChunk 288 0x8000000000042eb3bd02f4488000000000ae495b6ee774437ffffffffffffffffdc6ff56 <|
  consChunk 288 0x800000000000046beab71acf8000000000001aee7a55385080000000000028445a762c06 <|
  consChunk 288 0x8000000000000e1b8c2853db80000000000000710e1cc61e80000000000004a84b688137 <|
  consChunk 288 0x800000000000009d186a8fd6800000000000003b53021fa5800000000000028d52b962ae <|
  consChunk 288 0x8000000000000006862e7f96800000000000000450ae08c4800000000000000377f2ee52 <|
  consChunk 288 0x80000000000000024aea8b2f8000000000000001f5b22ce6800000000000001a1faca744 <|
  consChunk 288 0x8000000000000002a4a70d7680000000000000145bcbc3e0800000000000000063fce8e1 <|
  consChunk 288 0x8000000000000003431adee78000000000000001392a5bf48000000000000009cedeeeab <|
  consChunk 288 0x8000000000000000d57544798000000000000001e0eba21d8000000000000008c3b2ffb8 <|
  0x80000000000098544b091e11800000000000313a353484f58000000000000000261f47f3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5402` pass. -/
theorem node5402_first : firstCheck 5402 node5402 = true := by
  cega

/-- The fields `13` to `24` of the node `5402` pass. -/
theorem node5402_second : fieldsCheck 13 12 5402 node5402 = true := by
  cega

/-- The stored value of the node `5403`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5403 : ℕ :=
  consChunk 288 0x8000000000000001b97bcf5d80000000000000067fbd33b27fffffffffffffef884df826 <|
  consChunk 288 0x80000000000000011521aaba7ffffffffffffffe4dec80e97ffffffffffffffe0339730f <|
  consChunk 288 0x7fffffffffffffff6427348f8000000000000000cd6386c37fffffffffffffff1a949d28 <|
  consChunk 288 0x800000000000000053ab5abc7fffffffffffffffb0aa051f8000000000000000aaf52c0b <|
  consChunk 288 0x7fffffffffffffffbff423107fffffffffffffffc0e441df80000000000000005251de5f <|
  consChunk 288 0x7fffffffffffffffec41450c80000000000000004ba30e1d8000000000000000010dd956 <|
  consChunk 288 0x7ffffffffffffffff3e6beb080000000000000002c71c4e97fffffffffffffffdbb50291 <|
  consChunk 288 0x7fffffffffffffffe0442e647ffffffffffffffff6d9ed537fffffffffffffffd0119565 <|
  consChunk 288 0x800000000004271c445be6be8000000000ad349471a7b80d7ffffffffffffffffde909a9 <|
  consChunk 288 0x80000000000004683d0ce1b48000000000001ab24a69e2ed800000000000281a804eed27 <|
  consChunk 288 0x8000000000000e0721597d25800000000000006fb1e1e4a8800000000000049c8a092298 <|
  consChunk 288 0x800000000000009bb91cf8ba800000000000003b3090765b8000000000000287aff9e108 <|
  consChunk 288 0x8000000000000006640c45fe800000000000000452fb68f5800000000000000378a67e3e <|
  consChunk 288 0x8000000000000002440d32cc8000000000000001f6e00a4a8000000000000019dfae1e39 <|
  consChunk 288 0x80000000000000029f8b0e7580000000000000141f04ae318000000000000000677035ca <|
  consChunk 288 0x8000000000000003399ef4e58000000000000001351b5d3c8000000000000009c8bf3f95 <|
  consChunk 288 0x8000000000000000d24449f88000000000000001dbef00688000000000000008aa0929aa <|
  0x800000000000980e487232df8000000000003108f6e53d43800000000000000025fae59c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5403` pass. -/
theorem node5403_first : firstCheck 5403 node5403 = true := by
  cega

/-- The fields `13` to `24` of the node `5403` pass. -/
theorem node5403_second : fieldsCheck 13 12 5403 node5403 = true := by
  cega

/-- The stored value of the node `5404`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5404 : ℕ :=
  consChunk 288 0x8000000000000001b2a458c58000000000000006658e57077fffffffffffffefc1bdff91 <|
  consChunk 288 0x80000000000000011090c9a97ffffffffffffffe54bd121a7ffffffffffffffe0b5f79b5 <|
  consChunk 288 0x7fffffffffffffff66d76ae08000000000000000ca4f49427fffffffffffffff1e5cf00d <|
  consChunk 288 0x80000000000000005246ac0b7fffffffffffffffb21952fc8000000000000000a820d993 <|
  consChunk 288 0x7fffffffffffffffc11631d47fffffffffffffffc1d24ab0800000000000000050e3eefb <|
  consChunk 288 0x7fffffffffffffffecaea37e80000000000000004a6a87378000000000000000011f9879 <|
  consChunk 288 0x7ffffffffffffffff400d24d80000000000000002ba961c97fffffffffffffffdc3e6420 <|
  consChunk 288 0x7fffffffffffffffe0c5b78b7ffffffffffffffff6eaf4017fffffffffffffffd0d8a3e6 <|
  consChunk 288 0x8000000000041f8cb421654c8000000000ac21c0b3b15e1d7ffffffffffffffffdffdfc6 <|
  consChunk 288 0x8000000000000464c9c140298000000000001a759520678a80000000000027f1c743bce5 <|
  consChunk 288 0x8000000000000df2fa667fcc800000000000006e352cf71380000000000004907b8efc79 <|
  consChunk 288 0x800000000000009a4457018f800000000000003b118165008000000000000281d84779c1 <|
  consChunk 288 0x800000000000000642875e2080000000000000045298f923800000000000000378cba3bd <|
  consChunk 288 0x80000000000000023bce77348000000000000001f765a9d3800000000000001998220ea8 <|
  consChunk 288 0x8000000000000002985822618000000000000013e2db6b9b800000000000000069c5bad2 <|
  consChunk 288 0x800000000000000330da51fe8000000000000001302a756e8000000000000009c15cfb72 <|
  consChunk 288 0x8000000000000000cf1fdec88000000000000001d770d53780000000000000088fb52245 <|
  0x80000000000097c85e18a7aa80000000000030d7e9f0b17e800000000000000025d6b180

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5404` pass. -/
theorem node5404_first : firstCheck 5404 node5404 = true := by
  cega

/-- The fields `13` to `24` of the node `5404` pass. -/
theorem node5404_second : fieldsCheck 13 12 5404 node5404 = true := by
  cega

/-- The stored value of the node `5405`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5405 : ℕ :=
  consChunk 288 0x8000000000000001ac5e476d80000000000000064c44274a7fffffffffffffeff9f6a00f <|
  consChunk 288 0x80000000000000010c70e1117ffffffffffffffe5b0f01fe7ffffffffffffffe12f937f5 <|
  consChunk 288 0x7fffffffffffffff692da8ca8000000000000000c7644cee7fffffffffffffff21c2227f <|
  consChunk 288 0x8000000000000000510ab72a7fffffffffffffffb34a44d18000000000000000a59d4726 <|
  consChunk 288 0x7fffffffffffffffc20a83247fffffffffffffffc2beb63080000000000000004fabc9b6 <|
  consChunk 288 0x7fffffffffffffffecfb2ddb8000000000000000494d59c18000000000000000011e12af <|
  consChunk 288 0x7ffffffffffffffff42b511280000000000000002b003a6f7fffffffffffffffdcc764ea <|
  consChunk 288 0x7fffffffffffffffe13e36417ffffffffffffffff70c8cfc7fffffffffffffffd18d5f81 <|
  consChunk 288 0x80000000000418006b1e4bfc8000000000ab10faa4be5b1c7ffffffffffffffffe087d72 <|
  consChunk 288 0x8000000000000461a9be8be68000000000001a379618378b80000000000027cabecb48d3 <|
  consChunk 288 0x8000000000000ddf333ee4e0800000000000006c787c58e28000000000000483cbff0f92 <|
  consChunk 288 0x8000000000000098a5740397800000000000003af2c22e5c800000000000027b97b966a0 <|
  consChunk 288 0x800000000000000621e5e8c580000000000000044af8d14a800000000000000376b7bc3e <|
  consChunk 288 0x800000000000000230f6e2df8000000000000001f65ad319800000000000001941575d36 <|
  consChunk 288 0x80000000000000028cb418428000000000000013a7b6e8e78000000000000000690dad2b <|
  consChunk 288 0x800000000000000328ec1fb7800000000000000129e7a4f18000000000000009b7759424 <|
  consChunk 288 0x8000000000000000cc07ce378000000000000001d3760d228000000000000008746b9f13 <|
  0x8000000000009782a4f6cf6a80000000000030a71d144664800000000000000025b29f8f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5405` pass. -/
theorem node5405_first : firstCheck 5405 node5405 = true := by
  cega

/-- The fields `13` to `24` of the node `5405` pass. -/
theorem node5405_second : fieldsCheck 13 12 5405 node5405 = true := by
  cega

/-- The stored value of the node `5406`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5406 : ℕ :=
  consChunk 288 0x8000000000000001a6a92738800000000000000633dd58947ffffffffffffff030fa8e7e <|
  consChunk 288 0x800000000000000108c19ba07ffffffffffffffe60e2c23b7ffffffffffffffe1a070244 <|
  consChunk 288 0x7fffffffffffffff6b2a4c7d8000000000000000c4a278757fffffffffffffff24c477e8 <|
  consChunk 288 0x80000000000000004ff73af77fffffffffffffffb43d18c68000000000000000a36a46ba <|
  consChunk 288 0x7fffffffffffffffc2d13e547fffffffffffffffc3a9860580000000000000004ea95771 <|
  consChunk 288 0x7fffffffffffffffed2700a98000000000000000484b6d3f8000000000000000010972ce <|
  consChunk 288 0x7ffffffffffffffff466185380000000000000002a7641987fffffffffffffffdd4fff9a <|
  consChunk 288 0x7fffffffffffffffe1ada1487ffffffffffffffff73ea22c7fffffffffffffffd22fd3c9 <|
  consChunk 288 0x8000000000041075c1c298d18000000000aa024d1542c4977ffffffffffffffffe02f44b <|
  consChunk 288 0x800000000000045ef1fa339480000000000019f80d874d5780000000000027a5ad5e2806 <|
  consChunk 288 0x8000000000000dcbd956b3cd800000000000006a76a9c0d9800000000000047662b37d34 <|
  consChunk 288 0x8000000000000096d6ec6d18800000000000003ad7f936d48000000000000274df3a0aa8 <|
  consChunk 288 0x800000000000000602639a3c80000000000000043c69f618800000000000000372f49ca1 <|
  consChunk 288 0x800000000000000223b517628000000000000001f3a27b618000000000000018d9b356b6 <|
  consChunk 288 0x80000000000000027c6ab88c80000000000000136df5b1fa8000000000000000654f1917 <|
  consChunk 288 0x80000000000000032221e752800000000000000122940f238000000000000009aaafb86b <|
  consChunk 288 0x8000000000000000c8fbe47a8000000000000001d025ea508000000000000008584987cd <|
  0x800000000000973d4d1736708000000000003076ac06b60c8000000000000000258e99b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5406` pass. -/
theorem node5406_first : firstCheck 5406 node5406 = true := by
  cega

/-- The fields `13` to `24` of the node `5406` pass. -/
theorem node5406_second : fieldsCheck 13 12 5406 node5406 = true := by
  cega

/-- The stored value of the node `5407`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5407 : ℕ :=
  consChunk 288 0x8000000000000001a16a3e2a80000000000000061c3dbb6b7ffffffffffffff066e57fce <|
  consChunk 288 0x8000000000000001056dcf807ffffffffffffffe664ec7e47ffffffffffffffe20a0e783 <|
  consChunk 288 0x7fffffffffffffff6cdf10368000000000000000c203280e7fffffffffffffff2776b32a <|
  consChunk 288 0x80000000000000004f0442897fffffffffffffffb4fe74bf8000000000000000a1785ab4 <|
  consChunk 288 0x7fffffffffffffffc37395c67fffffffffffffffc4924d9880000000000000004dd1eb9b <|
  consChunk 288 0x7fffffffffffffffed3909ec8000000000000000475fb597800000000000000000e60363 <|
  consChunk 288 0x7ffffffffffffffff4ad5f6b80000000000000002a053b0e7fffffffffffffffddd7d0a5 <|
  consChunk 288 0x7fffffffffffffffe2157ff57ffffffffffffffff77d70f07fffffffffffffffd2c367a3 <|
  consChunk 288 0x80000000000408ee394a9b2a8000000000a8f5b053109b357ffffffffffffffffdf25da6 <|
  consChunk 288 0x800000000000045ca4d50a1080000000000019b73da15f3e80000000000027826f44bfde <|
  consChunk 288 0x8000000000000db8e855dd518000000000000068403f6b7d80000000000004685ea0872b <|
  consChunk 288 0x8000000000000094e1aae153800000000000003ac7ed3ad8800000000000026dc31203b2 <|
  consChunk 288 0x8000000000000005e410cede80000000000000042aea669680000000000000036f89ff67 <|
  consChunk 288 0x8000000000000002150a83658000000000000001efef0c4f8000000000000018651ac17c <|
  consChunk 288 0x80000000000000026909476a800000000000001335bd8dd380000000000000006043fedd <|
  consChunk 288 0x80000000000000031ce8a83680000000000000011ab6ada080000000000000099baf639c <|
  consChunk 288 0x8000000000000000c5fbeeb68000000000000001cdc2652c80000000000000083b94d1c1 <|
  0x80000000000096f819c47f32800000000000304672eae0f38000000000000000256abb20

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5407` pass. -/
theorem node5407_first : firstCheck 5407 node5407 = true := by
  cega

/-- The fields `13` to `24` of the node `5407` pass. -/
theorem node5407_second : fieldsCheck 13 12 5407 node5407 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
