/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0592
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4832` to `4839` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4832` to `4839`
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

* `node4832` to `node4839`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4832_first`, `_second` to `node4839_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4832`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4832 : ℕ :=
  consChunk 288 0x7ffffffffffec16ec075a66c7ffffffffffd48f5581f865580000000000207ef41ce3720 <|
  consChunk 288 0x7fffffffffff7e7a255430c3800000000000f0130fc90792800000000000d9a7b36b35f6 <|
  consChunk 288 0x8000000000006638e472cf1a7fffffffffffcbfd13c249828000000000008157a6aa0e41 <|
  consChunk 288 0x7fffffffffffe4832d393712800000000000496cc86cf9d27fffffffffffc5a72cef23c0 <|
  consChunk 288 0x80000000000022653a23a2448000000000001d4e66026f577fffffffffffde992636e5ae <|
  consChunk 288 0x800000000000117f11a7bfa17fffffffffffd627e6d9c2217ffffffffffffceeb35fc1b8 <|
  consChunk 288 0x80000000000009d2354244e87ffffffffffff1eca509290780000000000010ee255b9dba <|
  consChunk 288 0x8000000000000f0d3aab4e787ffffffffffffe0187ec67ec8000000000001d0e68d88679 <|
  consChunk 288 0x8000000ea37f0179429c020480000007e23b98a4d0d2a6607ffffffffffffe2783d8bf00 <|
  consChunk 288 0x80000001de8c025c0d4acd1380000002090e1e0463cffe0c80000004ccfbd5445ce6d34f <|
  consChunk 288 0x80000000183b45cda416f4e4800000009035ae47867770ed80000000eb99900862caaeef <|
  consChunk 288 0x80000000242670974e1363b08000000031c61e396995ff2c8000000067fb025039365668 <|
  consChunk 288 0x80000000097e0506aafa5d188000000012299282f494d70180000000090b926baeba4d20 <|
  consChunk 288 0x800000000e1820512727a7bc800000000026aa8b0eee2496800000000b1bab691b8a8caa <|
  consChunk 288 0x800000000439f0793e521dcc8000000004e06d51fc097ee280000000024e33c0badfb041 <|
  consChunk 288 0x80000000002e394108ea0f9f8000000005dc3e4cb2245287800000000083c617a205b713 <|
  consChunk 288 0x800000000000071c0e9e846a800000000025d535b8fa96e18000000003aafa8dc7aa1028 <|
  0x80000000002308221ed2880b800000000022943c608822c78000000000000002518f64b3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4832` pass. -/
theorem node4832_first : firstCheck 4832 node4832 = true := by
  cega

/-- The fields `13` to `24` of the node `4832` pass. -/
theorem node4832_second : fieldsCheck 13 12 4832 node4832 = true := by
  cega

/-- The stored value of the node `4833`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4833 : ℕ :=
  consChunk 288 0x7ffffffffffebdd1d49b3d007ffffffffffd41fbf8f3a63b8000000000020e33f7acba40 <|
  consChunk 288 0x7fffffffffff7d3379fdbf31800000000000f2973f23c2de800000000000dc4a41cef3ce <|
  consChunk 288 0x80000000000066e843a1fb797fffffffffffcbc12e46a76980000000000083507fc436a8 <|
  consChunk 288 0x7fffffffffffe49a365484198000000000004a6e0ee4d44e7fffffffffffc4b40fc687d3 <|
  consChunk 288 0x800000000000233dbe946dd58000000000001d996f1a5fbd7fffffffffffde7efcdb2a3f <|
  consChunk 288 0x800000000000116553a2d1287fffffffffffd5c860e1ca077ffffffffffffd0ab5fac2e6 <|
  consChunk 288 0x80000000000009bd66b62a7b7ffffffffffff1d770481b3a800000000000112bcdfe4fc6 <|
  consChunk 288 0x8000000000000ee6e07b17517ffffffffffffde84faa5d518000000000001d9fa22f125f <|
  consChunk 288 0x8000000ea78db54cee47962480000007e5cbd8c5fa923fe27ffffffffffffdda80617008 <|
  consChunk 288 0x80000001df6b707b8e2ae108800000020b3dd5c4b50f49e080000004d21df188620b17b3 <|
  consChunk 288 0x80000000183caba425ecc58b8000000090f32c0d70952eb980000000ec8faa0135a9306d <|
  consChunk 288 0x80000000244c9c58ff2e9b2e800000003217ce87fb606633800000006803fb3c93dbbf6f <|
  consChunk 288 0x8000000009867c120b408c89800000001230447449a3e0cb80000000090cfe90ad4dff42 <|
  consChunk 288 0x800000000e1f89b24ec4f469800000000025bc6c03027458800000000b37188dd86d1efe <|
  consChunk 288 0x80000000043adfc75cf12bbb8000000004e771d28e01ee118000000002487c0059eb73a2 <|
  consChunk 288 0x80000000002e8c5972b4d4fb8000000005ecab4400146c4b800000000081359ff630c744 <|
  consChunk 288 0x800000000000074952409d558000000000261b2f63fe909b8000000003ab107125814008 <|
  0x8000000000233c03aa0a8d29800000000022c2b1621eb808800000000000000258d8fa61

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4833` pass. -/
theorem node4833_first : firstCheck 4833 node4833 = true := by
  cega

/-- The fields `13` to `24` of the node `4833` pass. -/
theorem node4833_second : fieldsCheck 13 12 4833 node4833 = true := by
  cega

/-- The stored value of the node `4834`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4834 : ℕ :=
  consChunk 288 0x7ffffffffffeba4675d3ad3b7ffffffffffd3b37283839c1800000000002145435e9f937 <|
  consChunk 288 0x7fffffffffff7bf37036097e800000000000f50a4ceeffc5800000000000dedfd40f6b2d <|
  consChunk 288 0x800000000000678f077ff7d87fffffffffffcb8bcec24c7380000000000085424a528169 <|
  consChunk 288 0x7fffffffffffe4b6ff6f47648000000000004b67ab567d3d7fffffffffffc3c03e25304a <|
  consChunk 288 0x800000000000241710bf85ed8000000000001de205348e2f7fffffffffffde6403554909 <|
  consChunk 288 0x80000000000011464850c4bd7fffffffffffd56ed2d51d7f7ffffffffffffd25f3ac3cc3 <|
  consChunk 288 0x80000000000009a55b23d63a7ffffffffffff1be3fa8595d8000000000001168e31da44e <|
  consChunk 288 0x8000000000000ebefd80e4937ffffffffffffdd3190713de8000000000001e2d382cc0c3 <|
  consChunk 288 0x8000000eab07e5feac84269080000007e8ae7373bcb704dc7ffffffffffffd8d03b46388 <|
  consChunk 288 0x80000001e048fe89b4007beb800000020d893ca858c1507d80000004d7aaeb8b25208aca <|
  consChunk 288 0x80000000183ea5a8d7b02c228000000091afa0022421750180000000ed9fbdb719641cc8 <|
  consChunk 288 0x80000000246ed7d6f142c71c80000000326ec0dcb813c211800000006812c893506bd88b <|
  consChunk 288 0x80000000098f966844c337f0800000001239ea9e0165db978000000009101f29c36d1fd0 <|
  consChunk 288 0x800000000e26326545093dd6800000000024db9bd65223da800000000b52f056fb2a4fbd <|
  consChunk 288 0x80000000043caf913e7660c58000000004ef06a3be7dea7e800000000242bf3417fe50b7 <|
  consChunk 288 0x80000000002ee4b682ee909d8000000005fc62ef934e310a80000000007e7ed8debd80c9 <|
  consChunk 288 0x800000000000077790ab80a68000000000266e8b45fadc5e8000000003abfea7ec0deeeb <|
  0x8000000000236eed8c49f696800000000022f00a8a33a9a580000000000000026031db32

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4834` pass. -/
theorem node4834_first : firstCheck 4834 node4834 = true := by
  cega

/-- The fields `13` to `24` of the node `4834` pass. -/
theorem node4834_second : fieldsCheck 13 12 4834 node4834 = true := by
  cega

/-- The stored value of the node `4835`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4835 : ℕ :=
  consChunk 288 0x7ffffffffffeb6cace36fba97ffffffffffd34a52297322f8000000000021a501d84ac54 <|
  consChunk 288 0x7fffffffffff7ab9179ee3d1800000000000f76d0c843d06800000000000e1696f0e32b4 <|
  consChunk 288 0x800000000000682dd4b5cbb47fffffffffffcb5ca745b193800000000000872d49438d56 <|
  consChunk 288 0x7fffffffffffe4d939603df88000000000004c599de6f81c7fffffffffffc2cb63ca317d <|
  consChunk 288 0x80000000000024f111febe5a8000000000001e284d6bd6497fffffffffffde47b584964c <|
  consChunk 288 0x8000000000001122292b34007fffffffffffd51b209133f07ffffffffffffd40449f4cb9 <|
  consChunk 288 0x800000000000098a3595a7577ffffffffffff1a0be47282880000000000011a57b141f0f <|
  consChunk 288 0x8000000000000e95fc6366b57ffffffffffffdc2102ae06d8000000000001eb6f1cb7997 <|
  consChunk 288 0x8000000eae18e6983f1aae9c80000007eaecbb1152116da47ffffffffffffd3f5965c4aa <|
  consChunk 288 0x80000001e12b240a25b11f71800000020ff7e5a7da1bfb1480000004ddb68faf5abd2127 <|
  consChunk 288 0x800000001841bfd9e8b1a7d880000000926c7e8697f3b28f80000000eecdc00853ad6100 <|
  consChunk 288 0x80000000248d6eaf88d1d54c8000000032cb94a8b16ae0b0800000006829479ba05efb0c <|
  consChunk 288 0x8000000009997ddbfce7d4c8800000001246cf015817d3aa800000000915455fa692bdc7 <|
  consChunk 288 0x800000000e2c58c95d565f0280000000002407da58a58a0d800000000b6f395b5ced34af <|
  consChunk 288 0x80000000043f694273fbbdc48000000004f73d8fcda2bafb80000000023d17420c679299 <|
  consChunk 288 0x80000000002f40af57482c5680000000060b6459b4327dab80000000007ba75666c94f46 <|
  consChunk 288 0x80000000000007a6d0003a83800000000026cde4c1ae9aed8000000003addd191fef6579 <|
  0x800000000023a0cc33f5b2d38000000000231c33c0730ee38000000000000002677a430c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4835` pass. -/
theorem node4835_first : firstCheck 4835 node4835 = true := by
  cega

/-- The fields `13` to `24` of the node `4835` pass. -/
theorem node4835_second : fieldsCheck 13 12 4835 node4835 = true := by
  cega

/-- The stored value of the node `4836`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4836 : ℕ :=
  consChunk 288 0x7ffffffffffeb35caa84a97d7ffffffffffd2e4387cfc60d80000000000220282b9b637c <|
  consChunk 288 0x7fffffffffff79835738da48800000000000f9c08b2d0a9f800000000000e3e854159bfd <|
  consChunk 288 0x80000000000068c56cdcd2227fffffffffffcb3359668d858000000000008911dd85ceac <|
  consChunk 288 0x7fffffffffffe500889ad35b8000000000004d43f7f5bf8b7fffffffffffc1d51d14ca6f <|
  consChunk 288 0x80000000000025cba8b4204f8000000000001e6c75a5511f7fffffffffffde2985efb703 <|
  consChunk 288 0x80000000000010f938b354cb7fffffffffffd4cd209312767ffffffffffffd5980f16ac7 <|
  consChunk 288 0x800000000000096c1dc9494b7ffffffffffff17e96fdee3680000000000011e1b1563c79 <|
  consChunk 288 0x8000000000000e6c4e98cdaf7ffffffffffffdb55d9b465c8000000000001f3c9da0a551 <|
  consChunk 288 0x8000000eb0f14965660d71e480000007ec921c5e9afd219c7ffffffffffffcf1ce4b953f <|
  consChunk 288 0x80000001e219067fae0f7af280000002129219989420436680000004e4564a175fdb4f02 <|
  consChunk 288 0x800000001846920f6aef594080000000932b6f1c819902d880000000f01df0f8f42e7905 <|
  consChunk 288 0x8000000024a8bc8d7294cdcb80000000332ef7a9591a9cee8000000068497902ca76705b <|
  consChunk 288 0x8000000009a45fcb611fd09f8000000012573e278efdc16e80000000091cc65a58af0781 <|
  consChunk 288 0x800000000e3242b3b5b30b4880000000002340d175553d79800000000b8bfd32e68bcca0 <|
  consChunk 288 0x8000000004431672f5360cd980000000050029b7d2daac9e8000000002379f00d8be5a28 <|
  consChunk 288 0x80000000002f9edf9566da79800000000619b23c26d772ff800000000078b4d73726d415 <|
  consChunk 288 0x80000000000007d716c41ce68000000000273781a9b1799b8000000003b0c31e4689e9c0 <|
  0x800000000023d18b7dc4f4e580000000002347185c71debf80000000000000026eb09d0f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4836` pass. -/
theorem node4836_first : firstCheck 4836 node4836 = true := by
  cega

/-- The fields `13` to `24` of the node `4836` pass. -/
theorem node4836_second : fieldsCheck 13 12 4836 node4836 = true := by
  cega

/-- The stored value of the node `4837`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4837 : ℕ :=
  consChunk 288 0x7ffffffffffeaff977ae511f7ffffffffffd280f534b1d0c80000000000225dd3dedfe17 <|
  consChunk 288 0x7fffffffffff7850ed8f5b61800000000000fc0611405783800000000000e65e01c60f02 <|
  consChunk 288 0x8000000000006956adf49b4b7fffffffffffcb0f761b67668000000000008af086022ec4 <|
  consChunk 288 0x7fffffffffffe52c85b6b6ab8000000000004e26dbf66cb97fffffffffffc0dcf7bec7cf <|
  consChunk 288 0x80000000000026a6c012c6e08000000000001eaeb51b66397fffffffffffde08dec7a6ce <|
  consChunk 288 0x80000000000010cbc1bc67a97fffffffffffd4849bc490ad7ffffffffffffd718060140a <|
  consChunk 288 0x800000000000094b409200767ffffffffffff157753a7770800000000000121da6cb708e <|
  consChunk 288 0x8000000000000e426bf62ddd7ffffffffffffdad266b8e1b8000000000001fbe126f5d19 <|
  consChunk 288 0x8000000eb3c711e05ea9797880000007edac3926027907c87ffffffffffffca4afaebf65 <|
  consChunk 288 0x80000001e31a7e546e7ce097800000021560dc5c1bf52e3280000004eba131a7f36a0495 <|
  consChunk 288 0x80000000184dc01de37404748000000093ee4e55ada66d8f80000000f194dd6fd10742ed <|
  consChunk 288 0x8000000024c12d98fff40850800000003399a6964aab9e00800000006875812acae195dc <|
  consChunk 288 0x8000000009b06d3393d11b3780000000126b872ce35231ad800000000926fb1d78063b52 <|
  consChunk 288 0x800000000e383d85ed4bac0980000000002286198b51669e800000000ba948c7c363f0a1 <|
  consChunk 288 0x800000000447c0fce2790cb4800000000509df9b1ba425798000000002327207dfad337e <|
  consChunk 288 0x80000000002ffe28cad169f080000000062753526bfffc4a800000000075ad3d11606a4b <|
  consChunk 288 0x80000000000008086be90094800000000027a959fa3cb2bd8000000003b4c764edf1eab0 <|
  0x8000000000240116b5b1970c80000000002370a326cbcbdf800000000000000275d34cf7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4837` pass. -/
theorem node4837_first : firstCheck 4837 node4837 = true := by
  cega

/-- The fields `13` to `24` of the node `4837` pass. -/
theorem node4837_second : fieldsCheck 13 12 4837 node4837 = true := by
  cega

/-- The stored value of the node `4838`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4838 : ℕ :=
  consChunk 288 0x7ffffffffffeac9e3fb9d2467ffffffffffd2204d42638fe8000000000022b70983afaa0 <|
  consChunk 288 0x7fffffffffff7720706f483a800000000000fe3f23c91899800000000000e8cc358000fb <|
  consChunk 288 0x80000000000069e2923b25ee7fffffffffffcaf07d6775698000000000008cc9e00241ff <|
  consChunk 288 0x7fffffffffffe55cbdcb83008000000000004f027d93a6d07fffffffffffbfe2733b91fc <|
  consChunk 288 0x8000000000002782482572ef8000000000001eef4ce683d27fffffffffffdde522b20274 <|
  consChunk 288 0x800000000000109a16d2f6237fffffffffffd4414d2f48007ffffffffffffd881a1223d8 <|
  consChunk 288 0x8000000000000927d01ec70f7ffffffffffff12b05aec914800000000000125982254936 <|
  consChunk 288 0x8000000000000e18d23f1e157ffffffffffffda98c5bc3e4800000000000203b2fd1a841 <|
  consChunk 288 0x8000000eb6d5e60d1cb4ab0480000007ee4b042f403d1aa67ffffffffffffc584a818c75 <|
  consChunk 288 0x80000001e4381bd9fbc2199280000002186df1cb0bd807e680000004f3b0122401efb0ee <|
  consChunk 288 0x800000001857f9fc960118fb8000000094b72fd1aeacbc1680000000f33760d1c1e6a7d1 <|
  consChunk 288 0x8000000024d73ef8507b82a980000000340c6dcb7f87906c8000000068afa88769e0654d <|
  consChunk 288 0x8000000009bddabfea2b3661800000001283fbd1697183bd80000000093440635e312279 <|
  consChunk 288 0x800000000e3e9e4216008a31800000000021d73c8fa32569800000000bc72cad49a35388 <|
  consChunk 288 0x80000000044d731302fcf605800000000514751c900f65e480000000022dac8299c38a8f <|
  consChunk 288 0x8000000000305db29342362c80000000063452abcb6c4be98000000000729682b98bd64f <|
  consChunk 288 0x800000000000083ad6d5e9ab80000000002821227c78651f8000000003b9ffd1fb321986 <|
  0x8000000000242f5897ef78b480000000002398be5a49638080000000000000027ce0af30

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4838` pass. -/
theorem node4838_first : firstCheck 4838 node4838 = true := by
  cega

/-- The fields `13` to `24` of the node `4838` pass. -/
theorem node4838_second : fieldsCheck 13 12 4838 node4838 = true := by
  cega

/-- The stored value of the node `4839`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4839 : ℕ :=
  consChunk 288 0x7ffffffffffea947a57647207ffffffffffd1c1fa426303680000000000230e3eaf68c93 <|
  consChunk 288 0x7fffffffffff75f04bb96130800000000001006d87290ea7800000000000eb34edca3d58 <|
  consChunk 288 0x8000000000006a6a30c2e0da7fffffffffffcad5ddb7b8808000000000008e9ea8675a32 <|
  consChunk 288 0x7fffffffffffe590b276abbb8000000000004fd7225b7b427fffffffffffbee50066feba <|
  consChunk 288 0x800000000000285e3643a54e8000000000001f2e8880cec07fffffffffffddbdad1ff71c <|
  consChunk 288 0x800000000000106491e5808c7fffffffffffd402e17c81657ffffffffffffd9d24936627 <|
  consChunk 288 0x8000000000000902040f6d447ffffffffffff0f8f6b4c6678000000000001295703378b9 <|
  consChunk 288 0x8000000000000df004c038ca7ffffffffffffdaaadd3ef0980000000000020b3df081ade <|
  consChunk 288 0x8000000eba5f3fcea514d11c80000007ee80df56deae9bfe7ffffffffffffc0ceaae5b3b <|
  consChunk 288 0x80000001e57b2c80c76af205800000021bc3e2649542fe6d80000004fc9d753791477d9f <|
  consChunk 288 0x800000001865fbef76f38b79800000009588605be3a3b43d80000000f50aa66a1fa26c9e <|
  consChunk 288 0x8000000024eb7f6a0dbc10aa80000000348829ebaf955dc58000000068fa5c0ab94ba8dd <|
  consChunk 288 0x8000000009cce0d517b985f78000000012a0f08b5e1986a2800000000944f674218a0cab <|
  consChunk 288 0x800000000e45c19d2203607d80000000002133b817d8cd7d800000000be5bd7f85e2e248 <|
  consChunk 288 0x80000000045437563c6b984f80000000052001867f6cb9e38000000002296b0794a53d9e <|
  consChunk 288 0x800000000030bcea84e1a429800000000640bffe0b6174e280000000006f76aee9cb7b17 <|
  consChunk 288 0x800000000000086e5f700dd98000000000289c59baf983118000000003c08166d3a6407e <|
  0x8000000000245c3b51d762bc800000000023bf53a4faf931800000000000000283d71801

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4839` pass. -/
theorem node4839_first : firstCheck 4839 node4839 = true := by
  cega

/-- The fields `13` to `24` of the node `4839` pass. -/
theorem node4839_second : fieldsCheck 13 12 4839 node4839 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
