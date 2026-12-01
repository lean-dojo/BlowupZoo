/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0654
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5328` to `5335` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5328` to `5335`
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

* `node5328` to `node5335`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5328_first`, `_second` to `node5335_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5328`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5328 : ℕ :=
  consChunk 288 0x800000000000000536a42da080000000000000158f15c4ad7fffffffffffffd21034cd7b <|
  consChunk 288 0x8000000000000003795acba17ffffffffffffffab3be9c107ffffffffffffff993ae85ab <|
  consChunk 288 0x7ffffffffffffffe0811e7f080000000000000026dc4308f7ffffffffffffffd25c7a395 <|
  consChunk 288 0x8000000000000001098ad6aa7ffffffffffffffefff5195a80000000000000021ad5cec7 <|
  consChunk 288 0x7fffffffffffffff33447b887fffffffffffffff387a191b800000000000000104df1806 <|
  consChunk 288 0x7fffffffffffffffc0a38f878000000000000000ef9dc7a380000000000000000148451b <|
  consChunk 288 0x7fffffffffffffffdc4f152680000000000000008d6418e87fffffffffffffff8c287c50 <|
  consChunk 288 0x7fffffffffffffff9ab518e47fffffffffffffffe2fd584a7fffffffffffffff684b3ee7 <|
  consChunk 288 0x80000000000759c2071cda21800000000115d1df28f040767ffffffffffffffff947c34c <|
  consChunk 288 0x8000000000000551e8bdd72e8000000000003a222f088e5380000000000032eef9930e0a <|
  consChunk 288 0x80000000000014f07222336480000000000001c911b4cd978000000000000bf8b5e6221b <|
  consChunk 288 0x80000000000001966fb891f9800000000000005253867726800000000000060263b174dc <|
  consChunk 288 0x800000000000001d20d7a36b800000000000001394642df0800000000000000796cab9ea <|
  consChunk 288 0x800000000000000f23ad8fd2800000000000000263c3ef42800000000000005a2bbd61db <|
  consChunk 288 0x800000000000000ee3ba59c48000000000000033c3d45ccc80000000000000029304617e <|
  consChunk 288 0x800000000000000609a329758000000000000008226b8652800000000000000d72d82f39 <|
  consChunk 288 0x80000000000000029dad6bd7800000000000000326df7fbd80000000000000190758f52b <|
  0x800000000000ae2b41d837ec800000000000424379fd03c6800000000000000032e32e81

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5328` pass. -/
theorem node5328_first : firstCheck 5328 node5328 = true := by
  cega

/-- The fields `13` to `24` of the node `5328` pass. -/
theorem node5328_second : fieldsCheck 13 12 5328 node5328 = true := by
  cega

/-- The stored value of the node `5329`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5329 : ℕ :=
  consChunk 288 0x80000000000000052437220880000000000000153629c4557fffffffffffffd2b0be98f6 <|
  consChunk 288 0x80000000000000036c81c4907ffffffffffffffac76f6b5d7ffffffffffffff9ac8e9fc7 <|
  consChunk 288 0x7ffffffffffffffe0f0b1985800000000000000264ce7f5c7ffffffffffffffd302671da <|
  consChunk 288 0x800000000000000105d880437fffffffffffffff0342b3f78000000000000002135e22f5 <|
  consChunk 288 0x7fffffffffffffff35eff4857fffffffffffffff3ba59c8e80000000000000010170b61c <|
  consChunk 288 0x7fffffffffffffffc13586808000000000000000ec28811f80000000000000000106442a <|
  consChunk 288 0x7fffffffffffffffdd11e82b80000000000000008b8d80137fffffffffffffff8e05f218 <|
  consChunk 288 0x7fffffffffffffff9c374f517fffffffffffffffe3af7bc37fffffffffffffff6a776e37 <|
  consChunk 288 0x8000000000074a6306de0eec8000000001140c1720744b067ffffffffffffffff930d85c <|
  consChunk 288 0x800000000000054deb5944fe800000000000396effb4435680000000000032cfd7de6d61 <|
  consChunk 288 0x80000000000014d5e1ad33e380000000000001be99be7a158000000000000bc9bce7efd2 <|
  consChunk 288 0x800000000000018fc55ff256800000000000005164a001a780000000000005ec63b18b57 <|
  consChunk 288 0x800000000000001c8d3eba168000000000000012e9d6fa608000000000000007652c36ae <|
  consChunk 288 0x800000000000000eacf71c468000000000000002619bbc6d8000000000000058389f9630 <|
  consChunk 288 0x800000000000000e726a44e380000000000000331186cb808000000000000002773ca9f5 <|
  consChunk 288 0x800000000000000603dbcefd8000000000000007e39d3459800000000000000d5f4f1e79 <|
  consChunk 288 0x80000000000000029311332c8000000000000003259c0b0f80000000000000189d9f148f <|
  0x800000000000add9c8d7c64980000000000041fd4edcebbc800000000000000032ad980d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5329` pass. -/
theorem node5329_first : firstCheck 5329 node5329 = true := by
  cega

/-- The fields `13` to `24` of the node `5329` pass. -/
theorem node5329_second : fieldsCheck 13 12 5329 node5329 = true := by
  cega

/-- The stored value of the node `5330`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5330 : ℕ :=
  consChunk 288 0x800000000000000511a66d6b8000000000000014de5eaed97fffffffffffffd34f616fd4 <|
  consChunk 288 0x80000000000000035f88dcaa7ffffffffffffffadb296bf07ffffffffffffff9c56456f7 <|
  consChunk 288 0x7ffffffffffffffe162fcc1480000000000000025be279bb7ffffffffffffffd3aa6555f <|
  consChunk 288 0x80000000000000010214ee877fffffffffffffff06b6f7db80000000000000020bc61b4a <|
  consChunk 288 0x7fffffffffffffff38b66b097fffffffffffffff3ec161048000000000000000fde4a711 <|
  consChunk 288 0x7fffffffffffffffc1e20e048000000000000000e8ad288d800000000000000000d76462 <|
  consChunk 288 0x7fffffffffffffffddc198d2800000000000000089a4c51f7fffffffffffffff8fd97546 <|
  consChunk 288 0x7fffffffffffffff9db9344d7fffffffffffffffe44eb5db7fffffffffffffff6ca87492 <|
  consChunk 288 0x8000000000073b35a77787cd8000000001124948bc686a307ffffffffffffffff927678e <|
  consChunk 288 0x8000000000000549b15bedde80000000000038bfd69d2baa80000000000032af3fb327e6 <|
  consChunk 288 0x80000000000014bb399f64a780000000000001b4822654058000000000000b9c1919d6c3 <|
  consChunk 288 0x800000000000018958aeb3a4800000000000005076786ea680000000000005d7117983a9 <|
  consChunk 288 0x800000000000001bfc7a2fde8000000000000012464a4bee800000000000000734c553a5 <|
  consChunk 288 0x800000000000000e3a36cfd6800000000000000260259cfa800000000000005659cb7b66 <|
  consChunk 288 0x800000000000000e0601f04d8000000000000032621b23cc80000000000000025d698771 <|
  consChunk 288 0x8000000000000005fd84aba38000000000000007a6cb4903800000000000000d4d4c6b5e <|
  consChunk 288 0x800000000000000288a30c7a800000000000000323e139128000000000000018366ce977 <|
  0x800000000000ad88632d0edc80000000000041b76dca72fa80000000000000003278620f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5330` pass. -/
theorem node5330_first : firstCheck 5330 node5330 = true := by
  cega

/-- The fields `13` to `24` of the node `5330` pass. -/
theorem node5330_second : fieldsCheck 13 12 5330 node5330 = true := by
  cega

/-- The stored value of the node `5331`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5331 : ℕ :=
  consChunk 288 0x8000000000000004feb27be78000000000000014876c41507fffffffffffffd3ec6214f5 <|
  consChunk 288 0x8000000000000003523dab337ffffffffffffffaef2266087ffffffffffffff9de6a50ef <|
  consChunk 288 0x7ffffffffffffffe1da983a2800000000000000252efd27c7ffffffffffffffd45740be4 <|
  consChunk 288 0x8000000000000000fe2dd3cb7fffffffffffffff0a6f74a1800000000000000203e8c91f <|
  consChunk 288 0x7fffffffffffffff3bad75ce7fffffffffffffff41ccad6f8000000000000000fa218299 <|
  consChunk 288 0x7fffffffffffffffc2b942008000000000000000e51fb83f800000000000000000c532ac <|
  consChunk 288 0x7fffffffffffffffde55ba8b8000000000000000879b157b7fffffffffffffff91a25544 <|
  consChunk 288 0x7fffffffffffffff9f3ea95e7fffffffffffffffe4d27cfe7fffffffffffffff6ee67dfd <|
  consChunk 288 0x8000000000072c43bd07aaeb8000000001108935dd8a684d7ffffffffffffffff9328e33 <|
  consChunk 288 0x8000000000000545365664048000000000003816910d2b94800000000000328c91f97483 <|
  consChunk 288 0x80000000000014a04533944480000000000001ab167fe8938000000000000b7097951cc3 <|
  consChunk 288 0x80000000000001835435e6e4800000000000004f8ed8090480000000000005c2dea6819f <|
  consChunk 288 0x800000000000001b6dfd141a8000000000000011b04d5a0c8000000000000007070607b1 <|
  consChunk 288 0x800000000000000dcf5bd75580000000000000025ecc217880000000000000549e9a3aaf <|
  consChunk 288 0x800000000000000da2c8a64a8000000000000031b50807148000000000000002463ed6dd <|
  consChunk 288 0x8000000000000005f496887080000000000000076e151a79800000000000000d3d5e9986 <|
  consChunk 288 0x80000000000000027e621cd78000000000000003207d4b848000000000000017d3698c00 <|
  0x800000000000ad37235b83a18000000000004171e2ead94a8000000000000000324381e1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5331` pass. -/
theorem node5331_first : firstCheck 5331 node5331 = true := by
  cega

/-- The fields `13` to `24` of the node `5331` pass. -/
theorem node5331_second : fieldsCheck 13 12 5331 node5331 = true := by
  cega

/-- The stored value of the node `5332`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5332 : ℕ :=
  consChunk 288 0x8000000000000004eb43651d8000000000000014313299547fffffffffffffd487df5e7d <|
  consChunk 288 0x8000000000000003448d330c7ffffffffffffffb036ee69d7ffffffffffffff9f7b78d9e <|
  consChunk 288 0x7ffffffffffffffe258775a0800000000000000249f00bff7ffffffffffffffd50a07062 <|
  consChunk 288 0x8000000000000000fa1c92dd7fffffffffffffff0e76e3888000000000000001fbb845a3 <|
  consChunk 288 0x7fffffffffffffff3edcf8107fffffffffffffff44c777808000000000000000f61dc96b <|
  consChunk 288 0x7fffffffffffffffc3c0f18a8000000000000000e17ba717800000000000000000d2ec7f <|
  consChunk 288 0x7fffffffffffffffdecb74a98000000000000000856aef707fffffffffffffff93607b47 <|
  consChunk 288 0x7fffffffffffffffa0c945107fffffffffffffffe537dc907fffffffffffffff7134a24c <|
  consChunk 288 0x8000000000071d925484bd0a80000000010ecbb8952b80c87ffffffffffffffff954cda1 <|
  consChunk 288 0x8000000000000540932e17ff80000000000037744ccb807d8000000000003267b401647a <|
  consChunk 288 0x8000000000001484e81cf42c80000000000001a28cfd6d188000000000000b47bb6138bb <|
  consChunk 288 0x800000000000017dd37808fb800000000000004eb806143380000000000005b013714a52 <|
  consChunk 288 0x800000000000001ae1706cd080000000000000112e4c9f998000000000000006de3211dc <|
  consChunk 288 0x800000000000000d6fa8eb5480000000000000025d448218800000000000005311b7af19 <|
  consChunk 288 0x800000000000000d4c262ef9800000000000003109ef99e6800000000000000232ce9848 <|
  consChunk 288 0x8000000000000005e7e3f8f980000000000000073b45d48c800000000000000d2fdc0e11 <|
  consChunk 288 0x8000000000000002744d8de480000000000000031ac9d0f6800000000000001775cb4b93 <|
  0x800000000000ace635ea4693800000000000412ccc2ddca38000000000000000320edf2b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5332` pass. -/
theorem node5332_first : firstCheck 5332 node5332 = true := by
  cega

/-- The fields `13` to `24` of the node `5332` pass. -/
theorem node5332_second : fieldsCheck 13 12 5332 node5332 = true := by
  cega

/-- The stored value of the node `5333`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5333 : ℕ :=
  consChunk 288 0x8000000000000004d76d410f8000000000000013dbbeeb237fffffffffffffd521ce1217 <|
  consChunk 288 0x8000000000000003368754ce7ffffffffffffffb17fe97ae7ffffffffffffffa113b5cb5 <|
  consChunk 288 0x7ffffffffffffffe2dbbbc5b800000000000000240e799147ffffffffffffffd5c1d66a0 <|
  consChunk 288 0x8000000000000000f5e773ab7fffffffffffffff12c3283e8000000000000001f34041ba <|
  consChunk 288 0x7fffffffffffffff423da9b97fffffffffffffff47b2712e8000000000000000f1e1abc8 <|
  consChunk 288 0x7fffffffffffffffc4f384488000000000000000ddc4b9d6800000000000000000fce20a <|
  consChunk 288 0x7fffffffffffffffdf260f278000000000000000831929bf7fffffffffffffff95147532 <|
  consChunk 288 0x7fffffffffffffffa25809a27fffffffffffffffe58207d57fffffffffffffff73905595 <|
  consChunk 288 0x8000000000070f208d73039d80000000010d10c98186461a7ffffffffffffffff98b9094 <|
  consChunk 288 0x800000000000053bf4db90cc80000000000036d9265da66d80000000000032410a3a084f <|
  consChunk 288 0x8000000000001469243b969d800000000000019afa627b0b8000000000000b21a034f930 <|
  consChunk 288 0x8000000000000178ddc63a0d800000000000004dff08fb1a800000000000059ebfd2f0c5 <|
  consChunk 288 0x800000000000001a56ab142c8000000000000010c5b393528000000000000006bd20e648 <|
  consChunk 288 0x800000000000000d1cd12a2f80000000000000025bd8ecd18000000000000051b738f7c4 <|
  consChunk 288 0x800000000000000d040b68ae8000000000000030609109c6800000000000000224b666f1 <|
  consChunk 288 0x8000000000000005d7882f6d80000000000000070f3a3377800000000000000d250362ee <|
  consChunk 288 0x80000000000000026a648da4800000000000000312ef131880000000000000171de34dde <|
  0x800000000000ac95945c6ba780000000000040e82518b14e800000000000000031da7c19

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5333` pass. -/
theorem node5333_first : firstCheck 5333 node5333 = true := by
  cega

/-- The fields `13` to `24` of the node `5333` pass. -/
theorem node5333_second : fieldsCheck 13 12 5333 node5333 = true := by
  cega

/-- The stored value of the node `5334`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5334 : ℕ :=
  consChunk 288 0x8000000000000004c36af50d8000000000000013874678ed7fffffffffffffd5b9fdd5c4 <|
  consChunk 288 0x8000000000000003285ab36b7ffffffffffffffb2ca095d17ffffffffffffffa2ac1ebdd <|
  consChunk 288 0x7ffffffffffffffe361ed863800000000000000237e49f487ffffffffffffffd67c17c61 <|
  consChunk 288 0x8000000000000000f1a00d077fffffffffffffff1737d5078000000000000001eaa30a08 <|
  consChunk 288 0x7fffffffffffffff45bae8cf7fffffffffffffff4a8eed328000000000000000ed84faac <|
  consChunk 288 0x7fffffffffffffffc641588d8000000000000000da0607ee80000000000000000139586f <|
  consChunk 288 0x7fffffffffffffffdf6e2b9c800000000000000080b3bd527fffffffffffffff96bf5cb1 <|
  consChunk 288 0x7fffffffffffffffa3e7aae67fffffffffffffffe5b9974b7fffffffffffffff75f21169 <|
  consChunk 288 0x80000000000700e7b742cbc880000000010b587f84d7970b7ffffffffffffffff9cfcac5 <|
  consChunk 288 0x800000000000053788009102800000000000364428404d24800000000000321950387063 <|
  consChunk 288 0x800000000000144d18037c2c8000000000000194476566048000000000000afdece2218f <|
  consChunk 288 0x8000000000000174626c82b4800000000000004d6ccaec5c800000000000058eb35aec9e <|
  consChunk 288 0x8000000000000019cda9542b800000000000001077fa5f248000000000000006a5a4e3d8 <|
  consChunk 288 0x800000000000000cd613677480000000000000025b217cdd80000000000000508a7cdd29 <|
  consChunk 288 0x800000000000000cc9e9b534800000000000002fb8c2225d80000000000000021d1d7d3c <|
  consChunk 288 0x8000000000000005c4b47b348000000000000006e962304d800000000000000d1cc6d5b5 <|
  consChunk 288 0x800000000000000260a64e66800000000000000309bcfdb28000000000000016cae8bc24 <|
  0x800000000000ac451b45508f80000000000040a3d5b00307800000000000000031a669c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5334` pass. -/
theorem node5334_first : firstCheck 5334 node5334 = true := by
  cega

/-- The fields `13` to `24` of the node `5334` pass. -/
theorem node5334_second : fieldsCheck 13 12 5334 node5334 = true := by
  cega

/-- The stored value of the node `5335`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5335 : ℕ :=
  consChunk 288 0x8000000000000004af90b6b18000000000000013341900c57fffffffffffffd65026070e <|
  consChunk 288 0x80000000000000031a4a06857ffffffffffffffb410eb9b07ffffffffffffffa44005635 <|
  consChunk 288 0x7ffffffffffffffe3e78a9ec80000000000000022efba6c77ffffffffffffffd735161f5 <|
  consChunk 288 0x8000000000000000ed5f44427fffffffffffffff1bac98b88000000000000001e211b5ea <|
  consChunk 288 0x7fffffffffffffff493765247fffffffffffffff4d5ea0fb8000000000000000e929c195 <|
  consChunk 288 0x7fffffffffffffffc79446b58000000000000000d64f6fda8000000000000000017ab65a <|
  consChunk 288 0x7fffffffffffffffdfafd99080000000000000007e4e9b2d7fffffffffffffff9862a06a <|
  consChunk 288 0x7fffffffffffffffa57352597fffffffffffffffe5ea9ee37fffffffffffffff784f0e55 <|
  consChunk 288 0x800000000006f2dcb772e4e2800000000109a3090ce1154d7ffffffffffffffffa178cc6 <|
  consChunk 288 0x80000000000005336708edac80000000000035b3794a316580000000000031f1662a0b11 <|
  consChunk 288 0x8000000000001430f6b73604800000000000018e2f68bd878000000000000adbdfb904f2 <|
  consChunk 288 0x800000000000017039268bea800000000000004cff22bea8800000000000057f820a70c3 <|
  consChunk 288 0x80000000000000194690319380000000000000103fd215bf800000000000000696cb1b13 <|
  consChunk 288 0x800000000000000c97fcf18480000000000000025b67c23e800000000000004f7d71a1d9 <|
  consChunk 288 0x800000000000000c99ff2cfc800000000000002f127fe10d80000000000000021b4bfca6 <|
  consChunk 288 0x8000000000000005b109fcd78000000000000006c7bec824800000000000000d166eecb6 <|
  consChunk 288 0x80000000000000025712069d80000000000000030039f19080000000000000167b2d9a8e <|
  0x800000000000abf4bd3a76c0800000000000405fd4c9041080000000000000003172adf7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5335` pass. -/
theorem node5335_first : firstCheck 5335 node5335 = true := by
  cega

/-- The fields `13` to `24` of the node `5335` pass. -/
theorem node5335_second : fieldsCheck 13 12 5335 node5335 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
