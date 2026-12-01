/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0076
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `704` to `711` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `704` to `711`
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

* `node0704` to `node0711`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0704_first`, `_second` to `node0711_first`, `_second`: the two tests of a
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

/-- The stored value of the node `704`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0704 : ℕ :=
  consChunk 288 0x800000000000024fb8c413338000000000000637b9b108e180000000000002fceeec8eb9 <|
  consChunk 288 0x80000000000001ddf6f84adf7ffffffffffffe1e0dffec8f80000000000002203e1f7ff4 <|
  consChunk 288 0x7fffffffffffff70059e6be97fffffffffffff8f9ba93ace800000000000012e7ed4bf5e <|
  consChunk 288 0x7fffffffffffffb03444ddae80000000000000df8c37e9d380000000000001902c7545ed <|
  consChunk 288 0x7ffffffffffffebf7282789c7fffffffffffffea0fd8ef5f7fffffffffffffe39f1ba0d5 <|
  consChunk 288 0x800000000000005a285b9df17fffffffffffffd6bc5436da7fffffffffffffb669e37d13 <|
  consChunk 288 0x8000000000000007882ff4e67fffffffffffff7cfa9d698b7fffffffffffffc4a0c7182f <|
  consChunk 288 0x80000000000000311d76b96080000000000000aa2f9d4fdf7fffffffffffff507bf907bb <|
  consChunk 288 0x8000000000c24bb634c154788000000003aae235144c7bfe8000000000000035ead29d8e <|
  consChunk 288 0x80000000002c9b84c230e6338000000001044034da8bc9a480000000004e5ee4591b4f1e <|
  consChunk 288 0x80000000001197fcf9c79185800000000048d273ec3834758000000000355fc94b736636 <|
  consChunk 288 0x8000000000268744df11f6c080000000002fa465b89e1ef380000000000920f33ed3e0a2 <|
  consChunk 288 0x800000000001664d7f871ebb80000000000370196b57417d80000000000969f2c2502f3f <|
  consChunk 288 0x800000000014df6aaebd0ec4800000000004b55eadf54ec680000000002e706f527029b1 <|
  consChunk 288 0x80000000000c307f994d137f800000000007d36f956440fe800000000004b397ee81589f <|
  consChunk 288 0x80000000000c12fda2712f22800000000013eeccb94797aa800000000000fd0569a3712d <|
  consChunk 288 0x800000000000005ce68980ac80000000000273bb834fce5f80000000000b467383ad60bf <|
  0x800000000000afbf618223aa80000000000090298e22707880000000000000004f4cd67e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `704` pass. -/
theorem node0704_first : firstCheck 704 node0704 = true := by
  cega

/-- The fields `13` to `24` of the node `704` pass. -/
theorem node0704_second : fieldsCheck 13 12 704 node0704 = true := by
  cega

/-- The stored value of the node `705`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0705 : ℕ :=
  consChunk 288 0x8000000000000252328589ce8000000000000658aea66e1480000000000002f7e2bec14f <|
  consChunk 288 0x80000000000001ddc17347b27ffffffffffffe0f1573aeba80000000000002218a2c2f2b <|
  consChunk 288 0x7fffffffffffff643ff0ae2a7fffffffffffff90d666dfb080000000000001328c4c2231 <|
  consChunk 288 0x7fffffffffffffb17fcc756280000000000000e6ac63bacd800000000000018f7cd5ac08 <|
  consChunk 288 0x7ffffffffffffebc6b5382347fffffffffffffe9bf6509827fffffffffffffed0c3c42fe <|
  consChunk 288 0x80000000000000614842c26f7fffffffffffffd15cc6f3607fffffffffffffb8571c8982 <|
  consChunk 288 0x800000000000000ce86173ca7fffffffffffff8304f8f16e7fffffffffffffc2dfb3bcb1 <|
  consChunk 288 0x800000000000003759eaa90680000000000000a91a1402267fffffffffffff4d28946bdb <|
  consChunk 288 0x8000000000c4cd7679d936c88000000003ab61b6a6da03a0800000000000003cb4758fef <|
  consChunk 288 0x80000000002ea27b18d0f62d8000000001048c56f01f126b80000000004c837cae5dafcf <|
  consChunk 288 0x80000000001173bfc64c4930800000000049e39cb86e2a7780000000003399c2f72049d4 <|
  consChunk 288 0x800000000027dbe72593641580000000002e3df30ecfcd86800000000009c33fa484ff6c <|
  consChunk 288 0x800000000001689ffe654be2800000000002ef75afd5e709800000000009729daf9c7019 <|
  consChunk 288 0x80000000001564d8461a4214800000000004a32e34376ff780000000002e3b309843bfc2 <|
  consChunk 288 0x80000000000b58ab06874dcc800000000007e1f3937123fe8000000000054484586248ad <|
  consChunk 288 0x80000000000baed6860070a88000000000141ae36587ac5b8000000000010836bfb0148c <|
  consChunk 288 0x800000000000005f34768fee800000000002b65871d29abc80000000000bcd389e6eebb8 <|
  0x800000000000b02ff5df73b58000000000009039afb48e398000000000000000506c76e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `705` pass. -/
theorem node0705_first : firstCheck 705 node0705 = true := by
  cega

/-- The fields `13` to `24` of the node `705` pass. -/
theorem node0705_second : fieldsCheck 13 12 705 node0705 = true := by
  cega

/-- The stored value of the node `706`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0706 : ℕ :=
  consChunk 288 0x8000000000000254b7239472800000000000067a66add9b780000000000002f264607cb9 <|
  consChunk 288 0x80000000000001dd73fe731f7ffffffffffffdffda20dd5a8000000000000222a22092f8 <|
  consChunk 288 0x7fffffffffffff5849417db27fffffffffffff9234e12ad380000000000001366e9d8fb4 <|
  consChunk 288 0x7fffffffffffffb30239803f80000000000000edae805dd3800000000000018e92edf0af <|
  consChunk 288 0x7ffffffffffffeb9aae6ebbc7fffffffffffffe965b7200a7ffffffffffffff6afcd433c <|
  consChunk 288 0x80000000000000684efcdad87fffffffffffffcbefcf765c7fffffffffffffba6a33c79f <|
  consChunk 288 0x80000000000000124bae75ff7fffffffffffff8972273e3e7fffffffffffffc119e92c95 <|
  consChunk 288 0x800000000000003d95a7aaad80000000000000a7b42fa3237fffffffffffff4a1aa22190 <|
  consChunk 288 0x8000000000c757267c4c2cba8000000003abe78c00bd37fa80000000000000437558ce1f <|
  consChunk 288 0x800000000030b5f83b30db50800000000104ccc8a060ba9280000000004aadcfd1809a50 <|
  consChunk 288 0x8000000000114d2525c28d7b80000000004ae8ee6a3017f6800000000031d66c0bda1849 <|
  consChunk 288 0x8000000000292bdfb4615ed280000000002cd0a71af538bd80000000000a7734c8bb57b9 <|
  consChunk 288 0x8000000000016af2b118da578000000000027ff36757741e800000000009791638d99a2f <|
  consChunk 288 0x800000000015ef0f3b13367280000000000491edf78d079c80000000002df29cca333f7f <|
  consChunk 288 0x80000000000a84cdb47925da800000000007f09b80aac976800000000005da1946c47158 <|
  consChunk 288 0x80000000000b437709b609138000000000143bf6f6828a2880000000000118ac8578f4cc <|
  consChunk 288 0x800000000000006192e514b6800000000002fe889fedc12f80000000000c5879cafed1d7 <|
  0x800000000000b0a1142aa3168000000000009049bef85691800000000000000051a9f38e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `706` pass. -/
theorem node0706_first : firstCheck 706 node0706 = true := by
  cega

/-- The fields `13` to `24` of the node `706` pass. -/
theorem node0706_second : fieldsCheck 13 12 706 node0706 = true := by
  cega

/-- The stored value of the node `707`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0707 : ℕ :=
  consChunk 288 0x800000000000025747f9301d800000000000069ce788d11e80000000000002ec6e6cb0f9 <|
  consChunk 288 0x80000000000001dd0f52f0217ffffffffffffdf05aa94658800000000000022383472cf1 <|
  consChunk 288 0x7fffffffffffff4c21db13997fffffffffffff93b8468fe4800000000000013a233f83a6 <|
  consChunk 288 0x7fffffffffffffb4bcb4a3a480000000000000f48f6edc48800000000000018d6ed00513 <|
  consChunk 288 0x7ffffffffffffeb7330b83de7fffffffffffffe90261d4328000000000000000886b3741 <|
  consChunk 288 0x800000000000006f38c91ebb7fffffffffffffc677da1d2f7fffffffffffffbca2be0aca <|
  consChunk 288 0x8000000000000017af8706d87fffffffffffff90417d44f97fffffffffffffbf4f7776c3 <|
  consChunk 288 0x8000000000000043cbef7a9180000000000000a5fd98e0aa7fffffffffffff47553d2635 <|
  consChunk 288 0x8000000000c9e910215229ab8000000003ac7397cfcce840800000000000004a2952d776 <|
  consChunk 288 0x800000000032d5ef2d4e454180000000010501583b022b36800000000048ddf992173193 <|
  consChunk 288 0x800000000011243a873d171f80000000004be1e8f1c3ef0a80000000003016511dd92ec7 <|
  consChunk 288 0x80000000002a7631e00073c780000000002b5d720a8c6af380000000000b3c9abf714759 <|
  consChunk 288 0x8000000000016d435055e21f80000000000221ce11d31c598000000000097d90d7c11c23 <|
  consChunk 288 0x8000000000167dd42b1332d580000000000481d7e64ec26380000000002d96d5a3042db7 <|
  consChunk 288 0x800000000009b64ed1009c68800000000007ff648371650b8000000000067355778f90ad <|
  consChunk 288 0x80000000000ad1966818e3a980000000001451b67b8cef4c8000000000012e1ae678410e <|
  consChunk 288 0x80000000000000640256e9d88000000000034b8dbb539c2280000000000ce77e80e17592 <|
  0x800000000000b112bff5f2468000000000009059c78e26c080000000000000005302b3b6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `707` pass. -/
theorem node0707_first : firstCheck 707 node0707 = true := by
  cega

/-- The fields `13` to `24` of the node `707` pass. -/
theorem node0707_second : fieldsCheck 13 12 707 node0707 = true := by
  cega

/-- The stored value of the node `708`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0708 : ℕ :=
  consChunk 288 0x8000000000000259e54bb48d80000000000006c03602b85580000000000002e5fc697661 <|
  consChunk 288 0x80000000000001dc935535337ffffffffffffde096996b0080000000000002242bd5f1dd <|
  consChunk 288 0x7fffffffffffff3fcacca2697fffffffffffff956182576d800000000000013da862ec02 <|
  consChunk 288 0x7fffffffffffffb6b005ef0080000000000000fb4c87851e800000000000018c0ffc86a6 <|
  consChunk 288 0x7ffffffffffffeb505dce8de7fffffffffffffe894f3bdef800000000000000a942a9e82 <|
  consChunk 288 0x800000000000007602285b977fffffffffffffc0f73648ce7fffffffffffffbf006a1d0b <|
  consChunk 288 0x800000000000001d1127550d7fffffffffffff9771d9f4c67fffffffffffffbd806d2dda <|
  consChunk 288 0x8000000000000049f7f63daa80000000000000a3f5ff05e27fffffffffffff44db8aeb40 <|
  consChunk 288 0x8000000000cc830f2000836b8000000003ad06b0bd0ab9f48000000000000050cc4c9c0f <|
  consChunk 288 0x8000000000350225e5d82e268000000001052a480f0bfda180000000004713d16c88949f <|
  consChunk 288 0x800000000010f91306a0cbaf80000000004cce40c59ebe0f80000000002e59d456744aca <|
  consChunk 288 0x80000000002bb9f5870791bf800000000029e52c3253bf9d80000000000c132873c42bfd <|
  consChunk 288 0x8000000000016f8f9b7153e8800000000001d53205f6b4ac800000000009804e686de996 <|
  consChunk 288 0x80000000001710e59fc1474e8000000000047323d3f8ded180000000002d2800fdd9f4ab <|
  consChunk 288 0x800000000008ee956432132c8000000000080e4bac9da4268000000000070f3a0adbd415 <|
  consChunk 288 0x80000000000a59f3c55bcbae8000000000145be1cf0e1293800000000001482db987e0ae <|
  consChunk 288 0x800000000000006683520d4a8000000000039ca167b876f080000000000d797f893d6034 <|
  0x800000000000b184fc51971e8000000000009069ec6fd7d28000000000000000545f2fb5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `708` pass. -/
theorem node0708_first : firstCheck 708 node0708 = true := by
  cega

/-- The fields `13` to `24` of the node `708` pass. -/
theorem node0708_second : fieldsCheck 13 12 708 node0708 = true := by
  cega

/-- The stored value of the node `709`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0709 : ℕ :=
  consChunk 288 0x800000000000025c8e4f8f1580000000000006e455f99aaf80000000000002df0ac59067 <|
  consChunk 288 0x80000000000001dbff1ac7287ffffffffffffdd08e64234780000000000002249ae75e44 <|
  consChunk 288 0x7fffffffffffff3345e6b47a7fffffffffffff97313e2ac28000000000000140fcee6ac6 <|
  consChunk 288 0x7fffffffffffffb8dc9616788000000000000101e398286c800000000000018a756858ed <|
  consChunk 288 0x7ffffffffffffeb325c007747fffffffffffffe81cf7c4a68000000000000014d09b72e2 <|
  consChunk 288 0x800000000000007ca7dc80fb7fffffffffffffbb7016fa687fffffffffffffc182ff797f <|
  consChunk 288 0x80000000000000226d99d2427fffffffffffff9f01a73da37fffffffffffffbbacd7a6ff <|
  consChunk 288 0x800000000000005014e4386980000000000000a19d1a68787fffffffffffff42b0b86064 <|
  consChunk 288 0x8000000000cf249eb715c9448000000003ada27b8c7a319a80000000000000575a433872 <|
  consChunk 288 0x8000000000373a36c538d006800000000105483d8bf6c7d78000000000454ef976b9b1c8 <|
  consChunk 288 0x800000000010cbc64bf1a1e980000000004dadd988d1b26980000000002ca137050d7b31 <|
  consChunk 288 0x80000000002cf65683122c36800000000028689c11d05f4980000000000cfa813400bdbe <|
  consChunk 288 0x80000000000171d571ec798b8000000000019a39946b0470800000000009819ad69234ce <|
  consChunk 288 0x800000000017a7fbc9cc6f348000000000046607a858021980000000002ca64ba0b52615 <|
  consChunk 288 0x8000000000082f0415a8d42c8000000000081d4e660f28fe800000000007accc81609709 <|
  consChunk 288 0x800000000009dd55b860a6c08000000000145a4ac468a66e80000000000166889af427f2 <|
  consChunk 288 0x80000000000000691660bf8a800000000003f0f71019a29880000000000e0da8693f705c <|
  0x800000000000b1f7cb7b15fa800000000000907a61423365800000000000000055bf5b54

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `709` pass. -/
theorem node0709_first : firstCheck 709 node0709 = true := by
  cega

/-- The fields `13` to `24` of the node `709` pass. -/
theorem node0709_second : fieldsCheck 13 12 709 node0709 = true := by
  cega

/-- The stored value of the node `710`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0710 : ℕ :=
  consChunk 288 0x800000000000025f4169f51d80000000000007094aa27cac80000000000002d79699a0cf <|
  consChunk 288 0x80000000000001db511f532c7ffffffffffffdc0432bf8518000000000000224d03e1dcc <|
  consChunk 288 0x7fffffffffffff269590139f7fffffffffffff9927f2c0c88000000000000144204fe048 <|
  consChunk 288 0x7fffffffffffffbb4281ca68800000000000010852c695fa80000000000001889da4e191 <|
  consChunk 288 0x7ffffffffffffeb1954b53ac7fffffffffffffe799f625b9800000000000001f3ae48584 <|
  consChunk 288 0x800000000000008326d8d1107fffffffffffffb5e49ebffe7fffffffffffffc42a5382e9 <|
  consChunk 288 0x8000000000000027c1c1aa417fffffffffffffa6eee8fc367fffffffffffffb9d4c3bf6e <|
  consChunk 288 0x80000000000000561dd3ec4d800000000000009ef2b718787fffffffffffff40d7ef5401 <|
  consChunk 288 0x8000000000d1ccfd1003d35e8000000003ae49188d1b5673800000000000005dcf43510b <|
  consChunk 288 0x8000000000397d9bd4c561768000000001055c1acc884ea38000000000438ef89a9dd251 <|
  consChunk 288 0x8000000000109c6e9faf751380000000004e80b6f1a53e5a80000000002aecaa2bb2feb4 <|
  consChunk 288 0x80000000002e2a8ff5bb95dc800000000026e88115f2b87c80000000000df23523e7838c <|
  consChunk 288 0x8000000000017412e9fa462d80000000000170eacc66609a80000000000981ca5ac17c4a <|
  consChunk 288 0x80000000001842c7c0ee28bb8000000000045ab7c4709e9c80000000002c11eec15d8b25 <|
  consChunk 288 0x80000000000778f44d6be03b8000000000082c6ad05ba1f68000000000084b1770e75e07 <|
  consChunk 288 0x8000000000095c8a51027a0f8000000000144cd6d4c6bc2a80000000000188c782402568 <|
  consChunk 288 0x800000000000006bbc11a3bb80000000000447bd658e1eb680000000000ea318bdc28685 <|
  0x800000000000b26b2eb8ae47800000000000908b672ef5ac80000000000000005723293e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `710` pass. -/
theorem node0710_first : firstCheck 710 node0710 = true := by
  cega

/-- The fields `13` to `24` of the node `710` pass. -/
theorem node0710_second : fieldsCheck 13 12 710 node0710 = true := by
  cega

/-- The stored value of the node `711`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0711 : ℕ :=
  consChunk 288 0x8000000000000261fca38897800000000000072f16fcace080000000000002cf9d3830db <|
  consChunk 288 0x80000000000001da879f69e37ffffffffffffdafb6644efc8000000000000224cbde630e <|
  consChunk 288 0x7fffffffffffff19bc7b36437fffffffffffff9b460496018000000000000147122cded0 <|
  consChunk 288 0x7fffffffffffffbde1bb766f800000000000010e985ce8ce800000000000018687238d3b <|
  consChunk 288 0x7ffffffffffffeb0571edf8a7fffffffffffffe70b75fbab8000000000000029cff19216 <|
  consChunk 288 0x80000000000000897c25f5807fffffffffffffb056f4b4117fffffffffffffc6f6372525 <|
  consChunk 288 0x800000000000002d0a6be1547fffffffffffffaf3756db827fffffffffffffb7f83f04de <|
  consChunk 288 0x800000000000005c0dcd7554800000000000009bf6c60db07fffffffffffff3f54459479 <|
  consChunk 288 0x8000000000d47b5c76e323da8000000003aefcb68439f9858000000000000064275f6f9c <|
  consChunk 288 0x80000000003bcbc18503a3cd80000000010566cb06d34ba2800000000041d359e309c6a2 <|
  consChunk 288 0x8000000000106b26a650c9e980000000004f46e73ed901978000000000293c61f85277e5 <|
  consChunk 288 0x80000000002f55e48c4bb66780000000002565a059b511a680000000000ef9c4bc5b6c5f <|
  consChunk 288 0x80000000000176465fb4e0aa800000000001593683245bc98000000000098135e3865311 <|
  consChunk 288 0x800000000018e0f26e79e703800000000004516769dbfa6480000000002b6b36f317dfb6 <|
  consChunk 288 0x800000000006cdb16425a75b8000000000083b9ffb1cfc3f800000000008e92a0e14dd73 <|
  consChunk 288 0x800000000008d8673c4b976980000000001433810ea33a27800000000001ae7fe0078ebf <|
  consChunk 288 0x800000000000006e74f7e05c800000000004a01f9278e9c580000000000f38e589f467c7 <|
  0x800000000000b2df26690d81800000000000909d3b9a6c068000000000000000588a8af9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `711` pass. -/
theorem node0711_first : firstCheck 711 node0711 = true := by
  cega

/-- The fields `13` to `24` of the node `711` pass. -/
theorem node0711_second : fieldsCheck 13 12 711 node0711 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
