/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0168
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1440` to `1447` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1440` to `1447`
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

* `node1440` to `node1447`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1440_first`, `_second` to `node1447_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1440`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1440 : ℕ :=
  consChunk 288 0x8000000000000000a66a8af780000000000000039700a67b7ffffffffffffffccd83a4fc <|
  consChunk 288 0x8000000000000000878b6f427fffffffffffffff46b7857b7fffffffffffffff005a858c <|
  consChunk 288 0x7fffffffffffffffb1d8cb6880000000000000004960ff057fffffffffffffff95aae381 <|
  consChunk 288 0x80000000000000002543f6407fffffffffffffffd870b42680000000000000004ad0495c <|
  consChunk 288 0x7fffffffffffffffe1afed6f7fffffffffffffffe2dbeb9a800000000000000024cdcc2b <|
  consChunk 288 0x7ffffffffffffffff71f93ef800000000000000022293d7a8000000000000000000cad3a <|
  consChunk 288 0x7ffffffffffffffffb85a94b8000000000000000145d38ed7fffffffffffffffee3b51b3 <|
  consChunk 288 0x7ffffffffffffffff0cbb33c7ffffffffffffffffb45b9477fffffffffffffffea5650fc <|
  consChunk 288 0x800000000000000089322e3580000000000000007e26c2947fffffffffffffffff840c0a <|
  consChunk 288 0x800000000000000048e0fb0a80000000000000005bc71e4e80000000000000007c0623b2 <|
  consChunk 288 0x80000000000000000538def280000000000000002bf1f58580000000000000003bec50d6 <|
  consChunk 288 0x80000000000000000fe82c1e8000000000000000195f4e7d800000000000000022ac0858 <|
  consChunk 288 0x8000000000000000005ed78980000000000000000b1daab4800000000000000005e95132 <|
  consChunk 288 0x800000000000000003ad7239800000000000000000f4159d800000000000000008653de3 <|
  consChunk 288 0x80000000000000000413febd80000000000000000081df57800000000000000003ab4ee5 <|
  consChunk 288 0x800000000000000000c5ca0180000000000000000236ea0e800000000000000000ad2fe8 <|
  consChunk 288 0x80000000000000005f2ec1d18000000000000000007c447b800000000000000001209ba1 <|
  0x800000000000000226895ba180000000000002ef13494f5b800000000000000004da5f07

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1440` pass. -/
theorem node1440_first : firstCheck 1440 node1440 = true := by
  cega

/-- The fields `13` to `24` of the node `1440` pass. -/
theorem node1440_second : fieldsCheck 13 12 1440 node1440 = true := by
  cega

/-- The stored value of the node `1441`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1441 : ℕ :=
  consChunk 288 0x8000000000000000a37a02b3800000000000000388e8491d7ffffffffffffffcda156098 <|
  consChunk 288 0x8000000000000000852949ab7fffffffffffffff49dbae0d7fffffffffffffff0491b16a <|
  consChunk 288 0x7fffffffffffffffb35134f28000000000000000482c67a07fffffffffffffff97936ffa <|
  consChunk 288 0x8000000000000000249333687fffffffffffffffd93fc6d08000000000000000496dca29 <|
  consChunk 288 0x7fffffffffffffffe24c88727fffffffffffffffe3487a22800000000000000024114fbb <|
  consChunk 288 0x7ffffffffffffffff760b2a780000000000000002190db888000000000000000001f6148 <|
  consChunk 288 0x7ffffffffffffffffb85ed42800000000000000013f3714e7fffffffffffffffee7d1443 <|
  consChunk 288 0x7ffffffffffffffff10cb7ed7ffffffffffffffffb46c3f67fffffffffffffffeab7f81d <|
  consChunk 288 0x80000000000000009b70c9f780000000000000008cc343ee7fffffffffffffffff93d091 <|
  consChunk 288 0x800000000000000058e5e9d180000000000000006cef7f5e80000000000000008f0416c7 <|
  consChunk 288 0x800000000000000006db4d68800000000000000038d1effb80000000000000004b5b4030 <|
  consChunk 288 0x800000000000000016576430800000000000000022fea62780000000000000002e92b0ed <|
  consChunk 288 0x8000000000000000004f2fe480000000000000000fecc10f8000000000000000087c252a <|
  consChunk 288 0x8000000000000000047c32e9800000000000000001d2dc2680000000000000000bd4ed67 <|
  consChunk 288 0x800000000000000005ad832e8000000000000000006a99b4800000000000000005d64ada <|
  consChunk 288 0x80000000000000000176bd2f8000000000000000027ab72b8000000000000000015d894d <|
  consChunk 288 0x80000000000000005dc60914800000000000000000f3a59a800000000000000001127633 <|
  0x8000000000000002663ff0a480000000000002e96b084075800000000000000004d11644

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1441` pass. -/
theorem node1441_first : firstCheck 1441 node1441 = true := by
  cega

/-- The fields `13` to `24` of the node `1441` pass. -/
theorem node1441_second : fieldsCheck 13 12 1441 node1441 = true := by
  cega

/-- The stored value of the node `1442`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1442 : ℕ :=
  consChunk 288 0x8000000000000000a0e2fd4780000000000000037b54d3c47ffffffffffffffce62cf969 <|
  consChunk 288 0x8000000000000000830e49317fffffffffffffff4cb254857fffffffffffffff08726228 <|
  consChunk 288 0x7fffffffffffffffb4902a228000000000000000470fd49e7fffffffffffffff993d9d23 <|
  consChunk 288 0x800000000000000023fc35427fffffffffffffffd9e6be6e8000000000000000483e3716 <|
  consChunk 288 0x7fffffffffffffffe2cbd2ae7fffffffffffffffe3b4bfac800000000000000023772f48 <|
  consChunk 288 0x7ffffffffffffffff78c6fd6800000000000000021097e6c800000000000000000255b7f <|
  consChunk 288 0x7ffffffffffffffffb9131618000000000000000139daa647fffffffffffffffeebefe38 <|
  consChunk 288 0x7ffffffffffffffff148228f7ffffffffffffffffb52d6837fffffffffffffffeb0e3399 <|
  consChunk 288 0x80000000000000007cf1046e80000000000000006f4e33e37fffffffffffffffff9a4703 <|
  consChunk 288 0x80000000000000004d3c6f4280000000000000005bf7d5168000000000000000752244a2 <|
  consChunk 288 0x8000000000000000065397208000000000000000344bbaca8000000000000000436034f9 <|
  consChunk 288 0x800000000000000015e0d770800000000000000021ad7c2980000000000000002bc9bd7c <|
  consChunk 288 0x80000000000000000027189f80000000000000000fd01dc0800000000000000008663236 <|
  consChunk 288 0x800000000000000003e3c5518000000000000000021ed14c80000000000000000b9bc715 <|
  consChunk 288 0x8000000000000000058c1b97800000000000000000324c308000000000000000062e4a5a <|
  consChunk 288 0x800000000000000001b61154800000000000000001f763258000000000000000019fbd51 <|
  consChunk 288 0x80000000000000005c62a1008000000000000000011da4ea800000000000000000af54c4 <|
  0x800000000000000287a6d11180000000000002e3cab95139800000000000000004c7df5e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1442` pass. -/
theorem node1442_first : firstCheck 1442 node1442 = true := by
  cega

/-- The fields `13` to `24` of the node `1442` pass. -/
theorem node1442_second : fieldsCheck 13 12 1442 node1442 = true := by
  cega

/-- The stored value of the node `1443`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1443 : ℕ :=
  consChunk 288 0x80000000000000009eac784b80000000000000036e4d18127ffffffffffffffcf1c465b9 <|
  consChunk 288 0x8000000000000000813ff7907fffffffffffffff4f35a56d7fffffffffffffff0bf63dfc <|
  consChunk 288 0x7fffffffffffffffb5911b338000000000000000460d077e7fffffffffffffff9aa47c49 <|
  consChunk 288 0x80000000000000002380f7617fffffffffffffffda62575e80000000000000004745a971 <|
  consChunk 288 0x7fffffffffffffffe32b679e7fffffffffffffffe420d8d580000000000000002302431d <|
  consChunk 288 0x7ffffffffffffffff7a0fdd180000000000000002094756a8000000000000000001d91f4 <|
  consChunk 288 0x7ffffffffffffffffba862088000000000000000135d8dc77fffffffffffffffef012491 <|
  consChunk 288 0x7ffffffffffffffff17d7fc07ffffffffffffffffb6ae58c7fffffffffffffffeb581d72 <|
  consChunk 288 0x800000000000000046cef67680000000000000003e0568ca7fffffffffffffffff96a541 <|
  consChunk 288 0x80000000000000002f95b1c9800000000000000036e39849800000000000000043b4cd8d <|
  consChunk 288 0x80000000000000000411179e80000000000000002234c66180000000000000002aa4a783 <|
  consChunk 288 0x80000000000000000ef079688000000000000000168c2c6b80000000000000001ca1ecc0 <|
  consChunk 288 0x8000000000000000000746ad80000000000000000ae6b1a2800000000000000005bc1bc7 <|
  consChunk 288 0x8000000000000000026280318000000000000000019a2077800000000000000007ee110c <|
  consChunk 288 0x800000000000000003ce7df880000000000000000007007c8000000000000000046d2f18 <|
  consChunk 288 0x800000000000000001507c7e800000000000000001190e8f8000000000000000013dc33e <|
  consChunk 288 0x80000000000000005b0474c0800000000000000000d7ed7180000000000000000048c372 <|
  0x800000000000000235d9c11b80000000000002de4c8d1ac9800000000000000004beba2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1443` pass. -/
theorem node1443_first : firstCheck 1443 node1443 = true := by
  cega

/-- The fields `13` to `24` of the node `1443` pass. -/
theorem node1443_second : fieldsCheck 13 12 1443 node1443 = true := by
  cega

/-- The stored value of the node `1444`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1444 : ℕ :=
  consChunk 288 0x80000000000000009cca7a5b800000000000000361c48b337ffffffffffffffcfce7a7aa <|
  consChunk 288 0x80000000000000007fb4d6977fffffffffffffff516faed67fffffffffffffff0f2805da <|
  consChunk 288 0x7fffffffffffffffb65c00068000000000000000452109667fffffffffffffff9bd076dd <|
  consChunk 288 0x8000000000000000231de12c7fffffffffffffffdab83f738000000000000000467d2cd6 <|
  consChunk 288 0x7fffffffffffffffe36f686a7fffffffffffffffe48c92db800000000000000022adbfe8 <|
  consChunk 288 0x7ffffffffffffffff7a17c578000000000000000202f7d7e80000000000000000009f797 <|
  consChunk 288 0x7ffffffffffffffffbc9c774800000000000000013304ef67fffffffffffffffef4358fc <|
  consChunk 288 0x7ffffffffffffffff1ad7e457ffffffffffffffffb8d3d257fffffffffffffffeb973a2d <|
  consChunk 288 0x800000000000000025b860b3800000000000000021948fbd7fffffffffffffffff8a50a2 <|
  consChunk 288 0x80000000000000001889a05b80000000000000001c5b42a48000000000000000238d91fb <|
  consChunk 288 0x800000000000000001effe18800000000000000011a17e49800000000000000015b13e8f <|
  consChunk 288 0x8000000000000000074db31180000000000000000ad6f14280000000000000000da18160 <|
  consChunk 288 0x80000000000000000009ac8880000000000000000547a309800000000000000002b3b2d6 <|
  consChunk 288 0x800000000000000001376e9d800000000000000000b2fb4c800000000000000003dbaa3d <|
  consChunk 288 0x800000000000000001e8c2c38000000000000000000c1dfb800000000000000002083be8 <|
  consChunk 288 0x8000000000000000009aec39800000000000000000973d9580000000000000000088e087 <|
  consChunk 288 0x800000000000000059ab6fd68000000000000000005c242d80000000000000000033715c <|
  0x800000000000000235037d6a80000000000002d8eafa669a800000000000000004b5a686

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1444` pass. -/
theorem node1444_first : firstCheck 1444 node1444 = true := by
  cega

/-- The fields `13` to `24` of the node `1444` pass. -/
theorem node1444_second : fieldsCheck 13 12 1444 node1444 = true := by
  cega

/-- The stored value of the node `1445`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1445 : ℕ :=
  consChunk 288 0x80000000000000009b20e4038000000000000003559e14bd7ffffffffffffffd07b21bda <|
  consChunk 288 0x80000000000000007e569b7b7fffffffffffffff5378052b7fffffffffffffff122112a5 <|
  consChunk 288 0x7fffffffffffffffb703772d80000000000000004444dc3e7fffffffffffffff9cd5536d <|
  consChunk 288 0x800000000000000022ca9e8a7fffffffffffffffdaf5be55800000000000000045d4630b <|
  consChunk 288 0x7fffffffffffffffe3a1820c7fffffffffffffffe4f779078000000000000000226e58ee <|
  consChunk 288 0x7ffffffffffffffff7953af580000000000000001fd549607fffffffffffffffffef05f3 <|
  consChunk 288 0x7ffffffffffffffffbf16e348000000000000000130f54d57fffffffffffffffef8535a1 <|
  consChunk 288 0x7ffffffffffffffff1d9c6097ffffffffffffffffbb5e88c7fffffffffffffffebcf1d67 <|
  consChunk 288 0x8000000000000000353a09f1800000000000000031ae8b317fffffffffffffffff78891b <|
  consChunk 288 0x80000000000000001b59ec90800000000000000022785f0a80000000000000002f727cb5 <|
  consChunk 288 0x800000000000000001b200c880000000000000001076b51180000000000000001605d3f9 <|
  consChunk 288 0x800000000000000005573e948000000000000000084a41a480000000000000000b365709 <|
  consChunk 288 0x8000000000000000002c4931800000000000000003a29093800000000000000001d1bd76 <|
  consChunk 288 0x8000000000000000015be10480000000000000000028959b800000000000000002c99e8b <|
  consChunk 288 0x800000000000000001714ed98000000000000000003d7b21800000000000000000fc1f5f <|
  consChunk 288 0x8000000000000000002c3d43800000000000000000de1f0c800000000000000000168729 <|
  consChunk 288 0x800000000000000058577e1b80000000000000000010571580000000000000000081b981 <|
  0x800000000000000238b8ff7e80000000000002d38bfb0642800000000000000004aca443

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1445` pass. -/
theorem node1445_first : firstCheck 1445 node1445 = true := by
  cega

/-- The fields `13` to `24` of the node `1445` pass. -/
theorem node1445_second : fieldsCheck 13 12 1445 node1445 = true := by
  cega

/-- The stored value of the node `1446`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1446 : ℕ :=
  consChunk 288 0x80000000000000009989b4b8800000000000000349b268c47ffffffffffffffd12487f1f <|
  consChunk 288 0x80000000000000007d0726ea7fffffffffffffff556e839e7fffffffffffffff1503b341 <|
  consChunk 288 0x7fffffffffffffffb7a09e038000000000000000436f08607fffffffffffffff9dcdcc7c <|
  consChunk 288 0x8000000000000000227bfb7b7fffffffffffffffdb2cbdef800000000000000045352b33 <|
  consChunk 288 0x7fffffffffffffffe3cec3f07fffffffffffffffe560f02280000000000000002234c65b <|
  consChunk 288 0x7ffffffffffffffff786164880000000000000001f7eaff77fffffffffffffffffd2bcce <|
  consChunk 288 0x7ffffffffffffffffc1a09bf800000000000000012f1b3207fffffffffffffffefc634b6 <|
  consChunk 288 0x7ffffffffffffffff20499cc7ffffffffffffffffbdf95257fffffffffffffffec049db1 <|
  consChunk 288 0x80000000000000006903a9de8000000000000000617e25bb7fffffffffffffffff65aef8 <|
  consChunk 288 0x80000000000000003609cf7980000000000000004487f97080000000000000005e055112 <|
  consChunk 288 0x8000000000000000038c132580000000000000001feccdaa80000000000000002ba4f3f9 <|
  consChunk 288 0x80000000000000000ac06ffc8000000000000000111a2c13800000000000000017770008 <|
  consChunk 288 0x80000000000000000052d1fc800000000000000007610bfe800000000000000003d61c9e <|
  consChunk 288 0x800000000000000002b599f88000000000000000006d93a7800000000000000005a492aa <|
  consChunk 288 0x800000000000000002d0f30b80000000000000000072ca6e8000000000000000022968f5 <|
  consChunk 288 0x80000000000000000060c1f3800000000000000001b5427080000000000000000045373e <|
  consChunk 288 0x800000000000000057088bbf80000000000000000032f5e2800000000000000000f45f73 <|
  0x800000000000000236fe6f9980000000000002ce2846550d800000000000000004a3b33d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1446` pass. -/
theorem node1446_first : firstCheck 1446 node1446 = true := by
  cega

/-- The fields `13` to `24` of the node `1446` pass. -/
theorem node1446_second : fieldsCheck 13 12 1446 node1446 = true := by
  cega

/-- The stored value of the node `1447`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1447 : ℕ :=
  consChunk 288 0x800000000000000097dd5ce580000000000000033dd8811b7ffffffffffffffd1cd1018f <|
  consChunk 288 0x80000000000000007ba71d3a7fffffffffffffff5774549d7fffffffffffffff17f3ae05 <|
  consChunk 288 0x7fffffffffffffffb84d8fc280000000000000004295ade97fffffffffffffff9ed5b5d5 <|
  consChunk 288 0x80000000000000002226585c7fffffffffffffffdb6fdcb2800000000000000044887b2a <|
  consChunk 288 0x7fffffffffffffffe404c2c07fffffffffffffffe5c859d5800000000000000021f11f27 <|
  consChunk 288 0x7ffffffffffffffff77e4dc880000000000000001f243d937fffffffffffffffffbb50e6 <|
  consChunk 288 0x7ffffffffffffffffc3e1e8f800000000000000012ce1f697ffffffffffffffff005cea8 <|
  consChunk 288 0x7ffffffffffffffff23058977ffffffffffffffffc04bdf77fffffffffffffffec3cc560 <|
  consChunk 288 0x800000000000000096d78f8e80000000000000008a0663e47fffffffffffffffff564ccc <|
  consChunk 288 0x800000000000000052e31830800000000000000066c6a12c8000000000000000894b9b7e <|
  consChunk 288 0x800000000000000005f9be2c8000000000000000337a8fa7800000000000000044f97e99 <|
  consChunk 288 0x80000000000000001324c56780000000000000001e19adb98000000000000000286162e8 <|
  consChunk 288 0x8000000000000000005dd53c80000000000000000d78dc348000000000000000071c1aa8 <|
  consChunk 288 0x8000000000000000042b01d7800000000000000001499bf680000000000000000a1ad96c <|
  consChunk 288 0x800000000000000004eaddf7800000000000000000808d8f8000000000000000049ac51e <|
  consChunk 288 0x8000000000000000010e14008000000000000000026d3537800000000000000000eeb83e <|
  consChunk 288 0x800000000000000055be854e800000000000000000a779a78000000000000000012e0ff1 <|
  0x8000000000000002307e564680000000000002c8be7321a38000000000000000049ad34c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1447` pass. -/
theorem node1447_first : firstCheck 1447 node1447 = true := by
  cega

/-- The fields `13` to `24` of the node `1447` pass. -/
theorem node1447_second : fieldsCheck 13 12 1447 node1447 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
