/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0812
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6592` to `6599` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6592` to `6599`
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

* `node6592` to `node6599`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6592_first`, `_second` to `node6599_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6592`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6592 : ℕ :=
  consChunk 288 0x7fffffffffffffeedecbd3a67fffffffffffffdfc506324080000000000000064b3fd009 <|
  consChunk 288 0x7ffffffffffffff6a517d45f8000000000000009e1861295800000000000000e8b4083e7 <|
  consChunk 288 0x80000000000000059efd63197ffffffffffffffcf1ca7d378000000000000005ca40ed75 <|
  consChunk 288 0x7ffffffffffffffe925a737d80000000000000036345e9187ffffffffffffffc50481175 <|
  consChunk 288 0x80000000000000024d8076d580000000000000019b4dd83e7ffffffffffffffdfd2d04a2 <|
  consChunk 288 0x80000000000000009e406a1b7ffffffffffffffe5961b8927fffffffffffffffbc706e7a <|
  consChunk 288 0x800000000000000055d1837d7ffffffffffffffea58bdea480000000000000012c6736ef <|
  consChunk 288 0x8000000000000000ff73340c80000000000000002afc4a3a80000000000000012a74a69a <|
  consChunk 288 0x80000000003af050a6be03de8000000000040deb61b13b297ffffffffffffffffa180bc6 <|
  consChunk 288 0x800000000005612daf1cdab780000000000b3c9f12e6313980000000000f3d7799df9581 <|
  consChunk 288 0x8000000000007dd35e0769e0800000000001dfd1db69af468000000000048b01a493d137 <|
  consChunk 288 0x80000000000096192b6da297800000000000c236e0cba814800000000001a4a5647123e8 <|
  consChunk 288 0x80000000000023a34da5f6228000000000003bac66bd424c8000000000001c55deacd91d <|
  consChunk 288 0x80000000000026d402a60d7f80000000000000f84b74c10780000000000044708bc347c6 <|
  consChunk 288 0x80000000000017a0526be476800000000000130b89b6bf90800000000000060075807b60 <|
  consChunk 288 0x800000000000006c2dee6a6b80000000000013904ad61a398000000000000163804e8a73 <|
  consChunk 288 0x80000000000000005f2ec1d18000000000000006f2643c448000000000000d19feb53414 <|
  0x80000000000080d1ab56febd8000000000001d99c4bf5d0880000000000000002a239d0d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6592` pass. -/
theorem node6592_first : firstCheck 6592 node6592 = true := by
  cega

/-- The fields `13` to `24` of the node `6592` pass. -/
theorem node6592_second : fieldsCheck 13 12 6592 node6592 = true := by
  cega

/-- The stored value of the node `6593`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6593 : ℕ :=
  consChunk 288 0x7fffffffffffffeea3b42cbb7fffffffffffffdf54021bde80000000000000066293fc4a <|
  consChunk 288 0x7ffffffffffffff684972d3d800000000000000a03658e4e800000000000000ebdedfbaa <|
  consChunk 288 0x8000000000000005b256bf4a7ffffffffffffffce6d656ae8000000000000005ddcd692a <|
  consChunk 288 0x7ffffffffffffffe8d69c0b680000000000000036ee66c3c7ffffffffffffffc43d9615e <|
  consChunk 288 0x8000000000000002557b679d8000000000000001a0f5172f7ffffffffffffffdf69441af <|
  consChunk 288 0x8000000000000000a01efb8d7ffffffffffffffe53c098c27fffffffffffffffbb721ff0 <|
  consChunk 288 0x80000000000000005723fff87ffffffffffffffea0d7dd668000000000000001307eb7bd <|
  consChunk 288 0x800000000000000102f5e28780000000000000002bab8af980000000000000012e64f6b6 <|
  consChunk 288 0x80000000003bb99e07bd4a9d8000000000041d19da9e4a0e7ffffffffffffffff9f7545e <|
  consChunk 288 0x80000000000573212530cc9380000000000b6285208121b480000000000f70d44d06191c <|
  consChunk 288 0x8000000000007f855dccc91b800000000001e5f71251132f8000000000049a325e7b38fb <|
  consChunk 288 0x800000000000980357b98971800000000000c4abb8b2172f800000000001aa0ee74075d5 <|
  consChunk 288 0x800000000000241ecd564f928000000000003c6a240260a98000000000001cb1a6b18c72 <|
  consChunk 288 0x8000000000002754041ee17f80000000000000fc7ac2962c80000000000045509e5198e0 <|
  consChunk 288 0x80000000000017ed60d90dc2800000000000134d5368cbe380000000000006121cc9fe2c <|
  consChunk 288 0x800000000000006e177facd280000000000013d0d0ee078a800000000000016940c2ecc6 <|
  consChunk 288 0x8000000000000000609ce0618000000000000007299517498000000000000d46689ba479 <|
  0x800000000000814347fdcc788000000000001dce1649983f80000000000000002a2a766a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6593` pass. -/
theorem node6593_first : firstCheck 6593 node6593 = true := by
  cega

/-- The fields `13` to `24` of the node `6593` pass. -/
theorem node6593_second : fieldsCheck 13 12 6593 node6593 = true := by
  cega

/-- The stored value of the node `6594`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6594 : ℕ :=
  consChunk 288 0x7fffffffffffffee67e8f4167fffffffffffffdee192185780000000000000067a2e8bac <|
  consChunk 288 0x7ffffffffffffff663b4ec23800000000000000a25a7d67b800000000000000ef1380b8a <|
  consChunk 288 0x8000000000000005c5e71dcd7ffffffffffffffcdbbf3f958000000000000005f18ec14d <|
  consChunk 288 0x7ffffffffffffffe886c191880000000000000037aa6dfdf7ffffffffffffffc374aa1ae <|
  consChunk 288 0x80000000000000025d8c8bd48000000000000001a6af72e87ffffffffffffffdefecaba6 <|
  consChunk 288 0x8000000000000000a1ff29ca7ffffffffffffffe4e0fbdf97fffffffffffffffba6e7425 <|
  consChunk 288 0x8000000000000000587d41107ffffffffffffffe9c17042d800000000000000134a3e5d5 <|
  consChunk 288 0x80000000000000010683c0ab80000000000000002c5f2c2c800000000000000132601628 <|
  consChunk 288 0x80000000003c853a2965fe3f8000000000042c7997a2097f7ffffffffffffffff9d49fbc <|
  consChunk 288 0x800000000005853f59c5208e80000000000b88ce5bbb274180000000000fa4b7f03a6a99 <|
  consChunk 288 0x800000000000813bdd59ca14800000000001ec287732f8a3800000000004a9875eb15fa2 <|
  consChunk 288 0x80000000000099f0f61975cc800000000000c7249124852a800000000001af83701f2ea2 <|
  consChunk 288 0x800000000000249be5bb5d118000000000003d28be86dffb8000000000001d0deccaa292 <|
  consChunk 288 0x80000000000027d5101c0be58000000000000100cc57c3c380000000000046323b306848 <|
  consChunk 288 0x800000000000183ae8b4457b800000000000138ff5ee2ada8000000000000623ae92a097 <|
  consChunk 288 0x80000000000000701306c8c98000000000001411dec99c13800000000000016f27a4338b <|
  consChunk 288 0x800000000000000062107a3f800000000000000764567e518000000000000d734928baae <|
  0x80000000000081b51e001ab58000000000001e02b02049fe80000000000000002a316ea1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6594` pass. -/
theorem node6594_first : firstCheck 6594 node6594 = true := by
  cega

/-- The fields `13` to `24` of the node `6594` pass. -/
theorem node6594_second : fieldsCheck 13 12 6594 node6594 = true := by
  cega

/-- The stored value of the node `6595`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6595 : ℕ :=
  consChunk 288 0x7fffffffffffffee2b3e0deb7fffffffffffffde6d868cd1800000000000000692384c71 <|
  consChunk 288 0x7ffffffffffffff6424e7da3800000000000000a4871367e800000000000000f25469f16 <|
  consChunk 288 0x8000000000000005d9cafb747ffffffffffffffcd07a5cda800000000000000605a31a4b <|
  consChunk 288 0x7ffffffffffffffe8354f8518000000000000003869b81fb7ffffffffffffffc2a82ffb7 <|
  consChunk 288 0x800000000000000265c2a5008000000000000001ac7c78627ffffffffffffffde92532d8 <|
  consChunk 288 0x8000000000000000a3ebe02e7ffffffffffffffe484715277fffffffffffffffb96bf75e <|
  consChunk 288 0x800000000000000059d7857a7ffffffffffffffe973f42ea800000000000000138d65912 <|
  consChunk 288 0x80000000000000010a1f79b780000000000000002d1157468000000000000001366b78df <|
  consChunk 288 0x80000000003d53c17d586dc48000000000043c2f3ad146ce7ffffffffffffffff9b4c322 <|
  consChunk 288 0x80000000000597ae0769b61c80000000000bafb5b7cf22c780000000000fd96f1f839095 <|
  consChunk 288 0x80000000000082fa2801e1ce800000000001f278ae3f4c1a800000000004b92150cc7f48 <|
  consChunk 288 0x8000000000009be8f0fcf2b4800000000000c9ab2eb4071b800000000001b51349d512bd <|
  consChunk 288 0x800000000000251a7fc5281b8000000000003debf61fb9c78000000000001d6c892de689 <|
  consChunk 288 0x8000000000002858912716a0800000000000010511292a278000000000004718c494515a <|
  consChunk 288 0x800000000000188a441463c880000000000013d363390a0c8000000000000635ee2577a1 <|
  consChunk 288 0x800000000000007204e09627800000000000145423238b7c800000000000017505014f95 <|
  consChunk 288 0x80000000000000006389a53d80000000000000079e778e738000000000000da0e4f67967 <|
  0x8000000000008227309d36488000000000001e379379cfcc80000000000000002a388489

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6595` pass. -/
theorem node6595_first : firstCheck 6595 node6595 = true := by
  cega

/-- The fields `13` to `24` of the node `6595` pass. -/
theorem node6595_second : fieldsCheck 13 12 6595 node6595 = true := by
  cega

/-- The stored value of the node `6596`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6596 : ℕ :=
  consChunk 288 0x7fffffffffffffeded8c4d427fffffffffffffddf7b4cdcb8000000000000006aad53585 <|
  consChunk 288 0x7ffffffffffffff62045305f800000000000000a6be1e3b8800000000000000f5a3d38c0 <|
  consChunk 288 0x8000000000000005ee1b9b167ffffffffffffffcc4fe06a080000000000000061a252e23 <|
  consChunk 288 0x7ffffffffffffffe7e194c6e800000000000000392d648847ffffffffffffffc1d6c7bbf <|
  consChunk 288 0x80000000000000026e2ac9608000000000000001b25bc4277ffffffffffffffde22eb940 <|
  consChunk 288 0x8000000000000000a5eec9597ffffffffffffffe425f75b07fffffffffffffffb87073a1 <|
  consChunk 288 0x80000000000000005b2db5497ffffffffffffffe9247af2180000000000000013d15b4b1 <|
  consChunk 288 0x80000000000000010dcb679b80000000000000002dbce28980000000000000013a8bf517 <|
  consChunk 288 0x80000000003e25c11bce52328000000000044c59cc2884627ffffffffffffffff99c08aa <|
  consChunk 288 0x800000000005aa8ef4ed8a2380000000000bd7700d7f44b58000000000100f3e81981984 <|
  consChunk 288 0x80000000000084c32ce5eeb7800000000001f8f865bda3f6800000000004c91d6d060f31 <|
  consChunk 288 0x8000000000009df174e45028800000000000cc4849ab4f35800000000001bacd01f67d51 <|
  consChunk 288 0x800000000000259a875d07b38000000000003eb7240542798000000000001dcf1ef0975f <|
  consChunk 288 0x80000000000028dfcb7d04f880000000000001091e73f64d80000000000048073e5892b7 <|
  consChunk 288 0x80000000000018dca6b41e6380000000000014178f0f3d7f8000000000000649895b9a0f <|
  consChunk 288 0x8000000000000073d3dfeec980000000000014983a8dcdd5800000000000017aadbf436b <|
  consChunk 288 0x8000000000000000650877818000000000000007d3d72e658000000000000dcf79388d4c <|
  0x80000000000082999101d8f88000000000001e6cc85a86f480000000000000002a3fada3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6596` pass. -/
theorem node6596_first : firstCheck 6596 node6596 = true := by
  cega

/-- The fields `13` to `24` of the node `6596` pass. -/
theorem node6596_second : fieldsCheck 13 12 6596 node6596 = true := by
  cega

/-- The stored value of the node `6597`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6597 : ℕ :=
  consChunk 288 0x7fffffffffffffedaeb9926f7fffffffffffffdd7fff74ce8000000000000006c41cb3a1 <|
  consChunk 288 0x7ffffffffffffff5fd84ac12800000000000000a900f2ead800000000000000f903396a1 <|
  consChunk 288 0x800000000000000602e9a09d7ffffffffffffffcb943cb9080000000000000062f2690e5 <|
  consChunk 288 0x7ffffffffffffffe78b1da4080000000000000039f6306977ffffffffffffffc0ff8a817 <|
  consChunk 288 0x800000000000000276cd94be8000000000000001b84d25c07ffffffffffffffddaff5b73 <|
  consChunk 288 0x8000000000000000a80e2fcf7ffffffffffffffe3c5429127fffffffffffffffb77fa7b9 <|
  consChunk 288 0x80000000000000005c7c856f7ffffffffffffffe8d2a6f5e80000000000000014161c50c <|
  consChunk 288 0x8000000000000001118916f180000000000000002e5e768c80000000000000013ec4ba87 <|
  consChunk 288 0x80000000003efb996ae190138000000000045d0c01a552107ffffffffffffffff98d3d05 <|
  consChunk 288 0x800000000005bdf8ac9f692e80000000000c0020c9af32d58000000000104654147fc958 <|
  consChunk 288 0x8000000000008698dddec261800000000001ffb2b9222c3b800000000004d98f2bad7356 <|
  consChunk 288 0x800000000000a00e9a24c593800000000000cf01aa23f50c800000000001c0ba42a8611f <|
  consChunk 288 0x800000000000261bf0d876cd8000000000003f8c810d52478000000000001e36c150ede1 <|
  consChunk 288 0x800000000000296b96ccde55800000000000010cd795f35e80000000000048ffa6dfd4fb <|
  consChunk 288 0x8000000000001932db4aa166800000000000145c7239be9b800000000000065ef345fef9 <|
  consChunk 288 0x80000000000000756f2bd92680000000000014de8d7539d5800000000000018005770e7f <|
  consChunk 288 0x8000000000000000668d078d8000000000000008018203d58000000000000dff2e86f013 <|
  0x800000000000830c529948078000000000001ea25b5f263b80000000000000002a46d952

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6597` pass. -/
theorem node6597_first : firstCheck 6597 node6597 = true := by
  cega

/-- The fields `13` to `24` of the node `6597` pass. -/
theorem node6597_second : fieldsCheck 13 12 6597 node6597 = true := by
  cega

/-- The stored value of the node `6598`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6598 : ℕ :=
  consChunk 288 0x7fffffffffffffed6ebe27f47fffffffffffffdd065be7678000000000000006de149bf5 <|
  consChunk 288 0x7ffffffffffffff5da0739ab800000000000000ab4ff006a800000000000000fc730d338 <|
  consChunk 288 0x800000000000000618397d727ffffffffffffffcad49c680800000000000000644abe2e5 <|
  consChunk 288 0x7ffffffffffffffe731cd28c8000000000000003ac44dcb07ffffffffffffffc0223cfc4 <|
  consChunk 288 0x80000000000000027fad4af18000000000000001be50b8af7ffffffffffffffdd3949fa0 <|
  consChunk 288 0x8000000000000000aa4b94847ffffffffffffffe3623ee847fffffffffffffffb69a6c61 <|
  consChunk 288 0x80000000000000005dc33a477ffffffffffffffe87e60129800000000000000145ba94eb <|
  consChunk 288 0x80000000000000011558f65480000000000000002ef5519880000000000000014316a2a6 <|
  consChunk 288 0x80000000003fd56a43862dcf8000000000046e4835486f9b7ffffffffffffffff9890d82 <|
  consChunk 288 0x800000000005d1f19a8b3f5180000000000c29d25355226c8000000000107ebd50cb1df8 <|
  consChunk 288 0x800000000000887bc46740d580000000000206aac5986915800000000004ea7c0d8b0299 <|
  consChunk 288 0x800000000000a24180585942800000000000d1d8e53c088e800000000001c6ddb7d767e8 <|
  consChunk 288 0x800000000000269ebcbc2927800000000000406ca9b510568000000000001ea3b7ed0068 <|
  consChunk 288 0x80000000000029fc2f4c908b800000000000011034faf3818000000000004a0287e2f2b2 <|
  consChunk 288 0x800000000000198d176fe02980000000000014a20cc10e3380000000000006764b84cc5c <|
  consChunk 288 0x8000000000000076d2660b8080000000000015273971e2bb800000000000018505429265 <|
  consChunk 288 0x800000000000000068176c4480000000000000082696fa148000000000000e301031cbfa <|
  0x800000000000837f7ce837de8000000000001ed84fce58ad80000000000000002a4e0436

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6598` pass. -/
theorem node6598_first : firstCheck 6598 node6598 = true := by
  cega

/-- The fields `13` to `24` of the node `6598` pass. -/
theorem node6598_second : fieldsCheck 13 12 6598 node6598 = true := by
  cega

/-- The stored value of the node `6599`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6599 : ℕ :=
  consChunk 288 0x7fffffffffffffed2da627457fffffffffffffdc8ad3cf288000000000000006f8afe92b <|
  consChunk 288 0x7ffffffffffffff5b5d6e487800000000000000adaa6a962800000000000000fff2a1c48 <|
  consChunk 288 0x80000000000000062e027d477ffffffffffffffca112f92480000000000000065aabccc3 <|
  consChunk 288 0x7ffffffffffffffe6d5e3c5b8000000000000003b975883c7ffffffffffffffbf3f5ce4b <|
  consChunk 288 0x800000000000000288c557fc8000000000000001c466ed407ffffffffffffffdcbf40c2e <|
  consChunk 288 0x8000000000000000aca34d127ffffffffffffffe2fd13fdf7fffffffffffffffb5be790d <|
  consChunk 288 0x80000000000000005f03dd377ffffffffffffffe827d8fcd80000000000000014a20758b <|
  consChunk 288 0x8000000000000001193a438c80000000000000002f837cc08000000000000001478001b6 <|
  consChunk 288 0x800000000040b30cfdceedb88000000000047fffe66651d07ffffffffffffffff98ddae4 <|
  consChunk 288 0x800000000005e66ea0c6153480000000000c5473d2f85f59800000000010b8644cfb0628 <|
  consChunk 288 0x8000000000008a6ae3c829248000000000020ddaf4480deb800000000004fbda6331fdd6 <|
  consChunk 288 0x800000000000a4880bcd6e1b800000000000d4caff3de1c1800000000001cd3272f307b1 <|
  consChunk 288 0x8000000000002722f8f246da80000000000041567995631f8000000000001f156e219352 <|
  consChunk 288 0x8000000000002a91282bf6f380000000000001134637ed1e8000000000004b0ed68c4dd1 <|
  consChunk 288 0x80000000000019eaef31e32f80000000000014e866b0b22f800000000000068f56e7359a <|
  consChunk 288 0x800000000000007806e57a7980000000000015720abcf40e8000000000000189bdabe88a <|
  consChunk 288 0x800000000000000069a7bced8000000000000008449068c18000000000000e6209ff6819 <|
  0x80000000000083f2f6eff5208000000000001f0e992d4c0580000000000000002a55407d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6599` pass. -/
theorem node6599_first : firstCheck 6599 node6599 = true := by
  cega

/-- The fields `13` to `24` of the node `6599` pass. -/
theorem node6599_second : fieldsCheck 13 12 6599 node6599 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
