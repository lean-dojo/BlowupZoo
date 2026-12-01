/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0054
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `528` to `535` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `528` to `535`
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

* `node0528` to `node0535`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0528_first`, `_second` to `node0535_first`, `_second`: the two tests of a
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

/-- The stored value of the node `528`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0528 : ℕ :=
  consChunk 288 0x80000000000000b29eeb4fa57fffffffffffffffce071968800000000000011a23ba7098 <|
  consChunk 288 0x7fffffffffffffdb0cfa47ea800000000000006381d274db7fffffffffffffe9a5ead7f5 <|
  consChunk 288 0x7fffffffffffffd535e58dd3800000000000001efb2aa0807fffffffffffffb629982ed7 <|
  consChunk 288 0x80000000000000014547e6a98000000000000030236ed9437fffffffffffffd0c04a6c15 <|
  consChunk 288 0x7fffffffffffffcd0fd8b1e7800000000000000a6b6f2a5b800000000000001ba794a415 <|
  consChunk 288 0x800000000000000cda9b925580000000000000087d7d226f8000000000000001b7c3b5dd <|
  consChunk 288 0x7ffffffffffffff714bf7f547fffffffffffffd2ccfa0a12800000000000000bdfb9223a <|
  consChunk 288 0x7fffffffffffffdb42a81e148000000000000006b124dbd47ffffffffffffffda5bdf28f <|
  consChunk 288 0x80000000000c31795a1c3ef680000000043ea67531bc93c27fffffffffffffed3b5c599b <|
  consChunk 288 0x80000000008a8a37d9d46bec80000000000807df642a8218800000000170ac6990ac969f <|
  consChunk 288 0x80000000000bb55199c0301a80000000004287b9354e319a800000000017beab073cf21b <|
  consChunk 288 0x80000000001f187c78fcfddf800000000022d5643410c5c7800000000016f2203e493434 <|
  consChunk 288 0x800000000007995542e3375f80000000000b20ffe95c667c80000000000393c33a2cdb26 <|
  consChunk 288 0x80000000000691683c5166e480000000000a9e3e9556ca6780000000002013c9d0ca5b68 <|
  consChunk 288 0x80000000001cdfa52dde317b800000000002c804f64a4e54800000000005f2cf5382c1a8 <|
  consChunk 288 0x800000000003bb2b76e0b5ba800000000002ebde31eedc74800000000009cbdbcefb6d73 <|
  consChunk 288 0x80000000000000029d17c8158000000000075bac6b0b4990800000000017acd3be9cb5a3 <|
  0x800000000001128723352d388000000000008dd17c168f8a8000000000000000147fbba1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `528` pass. -/
theorem node0528_first : firstCheck 528 node0528 = true := by
  cega

/-- The fields `13` to `24` of the node `528` pass. -/
theorem node0528_second : fieldsCheck 13 12 528 node0528 = true := by
  cega

/-- The stored value of the node `529`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0529 : ℕ :=
  consChunk 288 0x80000000000000b4ab0c12418000000000000000f29456ce800000000000011cdfffa3b4 <|
  consChunk 288 0x7fffffffffffffdc1a500a3a8000000000000064f152b7f27fffffffffffffeabd9e0b05 <|
  consChunk 288 0x7fffffffffffffd6256fc063800000000000001f5494f7107fffffffffffffb486e180c1 <|
  consChunk 288 0x80000000000000026125a4f9800000000000002fc59748917fffffffffffffcf2b9bdc37 <|
  consChunk 288 0x7fffffffffffffccf26a2522800000000000000a7c9f7cff800000000000001d2496578d <|
  consChunk 288 0x800000000000000e3f46abbe8000000000000007761671a880000000000000025c4559f1 <|
  consChunk 288 0x7ffffffffffffff79b0ea6b87fffffffffffffd273ed9cf5800000000000000c034cb6d9 <|
  consChunk 288 0x7fffffffffffffdaf971218f8000000000000007a83e57be7ffffffffffffffc15a87443 <|
  consChunk 288 0x80000000000ba643cbde858d80000000043da1040e2ab3a47fffffffffffffed28275420 <|
  consChunk 288 0x80000000008b7c9cd0f21cf080000000000796a44ba482a5800000000170fa483848067c <|
  consChunk 288 0x80000000000bb35de04e47e0800000000043e863c8dc1c0c80000000001669db863374b4 <|
  consChunk 288 0x80000000001e0489290e372780000000002422b6f95b2dc28000000000159c3ff886b8d0 <|
  consChunk 288 0x80000000000787eb99865a4280000000000bf28960824ba7800000000003aa405aab06cb <|
  consChunk 288 0x8000000000063cf400fb2bb680000000000ad32672b76c9780000000001f712530a0e372 <|
  consChunk 288 0x80000000001c9235225aee50800000000002ce1b094829f380000000000683ad699f8b7d <|
  consChunk 288 0x800000000003f3e1bd96e2b4800000000002e8e9f8860bc4800000000009c44308915dae <|
  consChunk 288 0x8000000000000002a98920bf8000000000075ff652ad36be8000000000177731e721b8e4 <|
  0x80000000000112a397bea90b8000000000008de317f2656e800000000000000014b86b11

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `529` pass. -/
theorem node0529_first : firstCheck 529 node0529 = true := by
  cega

/-- The fields `13` to `24` of the node `529` pass. -/
theorem node0529_second : fieldsCheck 13 12 529 node0529 = true := by
  cega

/-- The stored value of the node `530`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0530 : ℕ :=
  consChunk 288 0x80000000000000b6bac6341880000000000000021f5c35a8800000000000011f9e727c76 <|
  consChunk 288 0x7fffffffffffffdd3270d44780000000000000665f00327d7fffffffffffffebdb49d500 <|
  consChunk 288 0x7fffffffffffffd72010cc50800000000000001fac16e7387fffffffffffffb2e39084f4 <|
  consChunk 288 0x800000000000000384f8f409800000000000002f5a98044c7fffffffffffffcd99072355 <|
  consChunk 288 0x7fffffffffffffcce252abe7800000000000000a8c881702800000000000001ea1087097 <|
  consChunk 288 0x800000000000000fa509cfa680000000000000066861c16b8000000000000003085ea168 <|
  consChunk 288 0x7ffffffffffffff82a518d227fffffffffffffd22ba8913b800000000000000c26b03741 <|
  consChunk 288 0x7fffffffffffffdabfbe187d80000000000000089db6bf477ffffffffffffffa7d70864a <|
  consChunk 288 0x80000000000b20c68a5b5ecb80000000043c9e5f583c1c3b7fffffffffffffed2196d9c8 <|
  consChunk 288 0x80000000008c6502118e37c680000000000730d23d56dab68000000001713bfe37e9e54f <|
  consChunk 288 0x80000000000baf36133675f9800000000045408175bbebb28000000000152013176b7915 <|
  consChunk 288 0x80000000001cec4f69bf63a48000000000256c50623ace468000000000144e5f81ae47a1 <|
  consChunk 288 0x800000000007761449ecf8ab80000000000cc5f51093aea3800000000003c88916df1524 <|
  consChunk 288 0x800000000005f0990e089d6e80000000000b0b01b6c6b12e80000000001ec132ef6c1935 <|
  consChunk 288 0x80000000001c3254660d8308800000000002d49dca4417988000000000071b32220be119 <|
  consChunk 288 0x8000000000042f97470ea364800000000002f62650127a90800000000009bd870c4c7e3e <|
  consChunk 288 0x8000000000000002b63614a28000000000075f71956d2b14800000000017318ef1d0aa1d <|
  0x80000000000112c00f3c34a78000000000008df4a67e82e4800000000000000014f19691

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `530` pass. -/
theorem node0530_first : firstCheck 530 node0530 = true := by
  cega

/-- The fields `13` to `24` of the node `530` pass. -/
theorem node0530_second : fieldsCheck 13 12 530 node0530 = true := by
  cega

/-- The stored value of the node `531`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0531 : ℕ :=
  consChunk 288 0x80000000000000b8ce70ce1d800000000000000354d4370180000000000001225eb9ad6a <|
  consChunk 288 0x7fffffffffffffde55b7c9708000000000000067ca6c52787fffffffffffffecfea85db6 <|
  consChunk 288 0x7fffffffffffffd825a01404800000000000002001af98687fffffffffffffb13f9cbefe <|
  consChunk 288 0x8000000000000004b0c050d1800000000000002ee2219c857fffffffffffffcc091daea1 <|
  consChunk 288 0x7fffffffffffffccdfba7141800000000000000a9b1c0c4b80000000000000201c951d68 <|
  consChunk 288 0x80000000000000110b3e66ef800000000000000554ab54098000000000000003bbfc871d <|
  consChunk 288 0x7ffffffffffffff8c274d2777fffffffffffffd1f4b76538800000000000000c49e3d606 <|
  consChunk 288 0x7fffffffffffffda95fe1e85800000000000000990f7c1a77ffffffffffffff8dd986282 <|
  consChunk 288 0x80000000000aa0bc65e7337a80000000043b9b05164ccd5c7fffffffffffffed27e32398 <|
  consChunk 288 0x80000000008d42255d41ba89800000000006d69a9e00b28180000000017173ba3d0fb23e <|
  consChunk 288 0x80000000000ba8f50310345480000000004690332e0d5dc8800000000013e13c68fd239f <|
  consChunk 288 0x80000000001bd0531e45644b800000000026b0fe7bcc376b800000000013098080f097ce <|
  consChunk 288 0x80000000000763d1ff69477780000000000d9a8121185895800000000003eeab4d732bcd <|
  consChunk 288 0x800000000005ac76a699671d80000000000b45f2ab679bd080000000001e04d2889ac47b <|
  consChunk 288 0x80000000001bc05aa5a7ceed800000000002db8a81128e72800000000007b88b29dd2000 <|
  consChunk 288 0x8000000000046dca68bf43c28000000000031359678733d0800000000009b7dfe2b17715 <|
  consChunk 288 0x8000000000000002c31fc80a8000000000075a63bd02b892800000000016dc4dfe1d53b1 <|
  0x80000000000112dc3f1c6f4f8000000000008e05d7a42cc28000000000000000152b4b0c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `531` pass. -/
theorem node0531_first : firstCheck 531 node0531 = true := by
  cega

/-- The fields `13` to `24` of the node `531` pass. -/
theorem node0531_second : fieldsCheck 13 12 531 node0531 = true := by
  cega

/-- The stored value of the node `532`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0532 : ℕ :=
  consChunk 288 0x80000000000000bae6083fd88000000000000004931309ac800000000000012520d51236 <|
  consChunk 288 0x7fffffffffffffdf843df8568000000000000069336f33697fffffffffffffee27c32f18 <|
  consChunk 288 0x7fffffffffffffd9362665e08000000000000020554a773e7fffffffffffffaf9b36c395 <|
  consChunk 288 0x8000000000000005e4624bb5800000000000002e5c09ae837fffffffffffffca7c462ed8 <|
  consChunk 288 0x7fffffffffffffcceadf7afd800000000000000aa850e52d800000000000002196c732ed <|
  consChunk 288 0x8000000000000012714b9d4580000000000000043b32d79a80000000000000047711c4b0 <|
  consChunk 288 0x7ffffffffffffff96358c7757fffffffffffffd1cf8fe49b800000000000000c6ceac217 <|
  consChunk 288 0x7fffffffffffffda7ca18bc6800000000000000a816182667ffffffffffffff736b4a142 <|
  consChunk 288 0x80000000000a25eeb682e5d880000000043a935d52bbefa17fffffffffffffed3b437cb0 <|
  consChunk 288 0x80000000008e12b7dfe7ba938000000000068820064ef9ce800000000171a3c2de9c19ea <|
  consChunk 288 0x80000000000ba0b7ad822130800000000047d7a7dd124e41800000000012ad48587d7c1f <|
  consChunk 288 0x80000000001ab11dab2bc027800000000027ef89d03f61bc800000000011ce98f5d997ea <|
  consChunk 288 0x8000000000075127507f44fe80000000000e6f7238825a8d8000000000041cb0e67e57b0 <|
  consChunk 288 0x80000000000570a0d7821f7c80000000000b8418dda79c9380000000001d3ceda74eb7e9 <|
  consChunk 288 0x80000000001b3cbb39c5de38800000000002e2de7e54ae1b8000000000085ad95865128f <|
  consChunk 288 0x800000000004adf7af173f1580000000000340324f1ad2f3800000000009b381d5eb3352 <|
  consChunk 288 0x8000000000000002d047657c800000000007511e12d9fc4e80000000001677ec86956230 <|
  0x80000000000112f7e8325e248000000000008e16676902da80000000000000001565941d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `532` pass. -/
theorem node0532_first : firstCheck 532 node0532 = true := by
  cega

/-- The fields `13` to `24` of the node `532` pass. -/
theorem node0532_second : fieldsCheck 13 12 532 node0532 = true := by
  cega

/-- The stored value of the node `533`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0533 : ℕ :=
  consChunk 288 0x80000000000000bd012d536e8000000000000005d9d064408000000000000127e51e83ae <|
  consChunk 288 0x7fffffffffffffe0bdd8c317800000000000006a9a28fdbe7fffffffffffffef56f42e6d <|
  consChunk 288 0x7fffffffffffffda51dfc5a18000000000000020a6be8d7a7fffffffffffffadf6c9df5b <|
  consChunk 288 0x80000000000000071fac6ba4800000000000002dc84c7a057fffffffffffffc8f2bac0ff <|
  consChunk 288 0x7fffffffffffffcd04169ca8800000000000000ab41e170a80000000000000230f08e2c3 <|
  consChunk 288 0x8000000000000013d6a7b3a480000000000000031c2b0f2a80000000000000053997cd7c <|
  consChunk 288 0x7ffffffffffffffa0cd067d07fffffffffffffd1bc901eb3800000000000000c8fca8e2f <|
  consChunk 288 0x7fffffffffffffda741951a7800000000000000b6e4a0a847ffffffffffffff5896c1161 <|
  consChunk 288 0x800000000009b03fc472388780000000043984862acf86f47fffffffffffffed5beeafed <|
  consChunk 288 0x80000000008ed59ff10741f78000000000064570e37413fd800000000171cdf649e3f2d7 <|
  consChunk 288 0x80000000000b9697743e7f1980000000004916f690c60f5e80000000001184423807cfa4 <|
  consChunk 288 0x8000000000198f4cca7b711880000000002926cc7a2dbe388000000000109e810976eaa8 <|
  consChunk 288 0x8000000000073e16a8e83c7780000000000f440aab5609a8800000000004529fa911c935 <|
  consChunk 288 0x8000000000053d1f7ba4787180000000000bc59061bed0cd80000000001c6a6c5b3351a2 <|
  consChunk 288 0x80000000001aa80b6a7841c2800000000002ea97052953588000000000090135f480cfda <|
  consChunk 288 0x800000000004ef99c78b23ed8000000000037c48cd24a4c6800000000009b09e308f5884 <|
  consChunk 288 0x8000000000000002ddae1dd680000000000743faf1a07e7580000000001605001c7ef35e <|
  0x8000000000011312dad8c4508000000000008e26226885db800000000000000015a07b41

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `533` pass. -/
theorem node0533_first : firstCheck 533 node0533 = true := by
  cega

/-- The fields `13` to `24` of the node `533` pass. -/
theorem node0533_second : fieldsCheck 13 12 533 node0533 = true := by
  cega

/-- The stored value of the node `534`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0534 : ℕ :=
  consChunk 288 0x80000000000000bf1f382923800000000000000728797bf6800000000000012aac373cb2 <|
  consChunk 288 0x7fffffffffffffe20226c672800000000000006bfef39a377ffffffffffffff08cd52eef <|
  consChunk 288 0x7fffffffffffffdb7931c6488000000000000020f5d23d5d7fffffffffffffac52f13862 <|
  consChunk 288 0x80000000000000086256f24b800000000000002d2706a8967fffffffffffffc76c910667 <|
  consChunk 288 0x7fffffffffffffcd2bc6b79c800000000000000abe7c1984800000000000002484a919e0 <|
  consChunk 288 0x80000000000000153ad55bec8000000000000001f7bcfed98000000000000006038db6c0 <|
  consChunk 288 0x7ffffffffffffffabea20d1a7fffffffffffffd1bc0151ee800000000000000cb28a11d6 <|
  consChunk 288 0x7fffffffffffffda7cd4bc42800000000000000c56fe8b3a7ffffffffffffff3d674fdd3 <|
  consChunk 288 0x8000000000093fae73e7ba4f8000000004386cf691fc44fe7fffffffffffffed8a19fdea <|
  consChunk 288 0x80000000008f8a2f867aaa1d8000000000060e87e563d2d1800000000171f361bfd3dd7c <|
  consChunk 288 0x80000000000b8aa55f6a92b180000000004a4dfe3e5456ae800000000010665bf39079ab <|
  consChunk 288 0x8000000000186b9c902392a980000000002a55c6c94c5ddf80000000000f79e7d7e600c3 <|
  consChunk 288 0x8000000000072aa24ba9d4718000000000101781e42e2b5180000000000490781fb761ec <|
  consChunk 288 0x80000000000511ee2eda8abf80000000000c0a7155f51cd180000000001b8e2c8cde82d4 <|
  consChunk 288 0x80000000001a0306947fc8eb800000000002f2b1340b9ff6800000000009aab877993905 <|
  consChunk 288 0x80000000000532294363817c800000000003c71cc07d698e800000000009af639876de6d <|
  consChunk 288 0x8000000000000002eb552881800000000007335b6499beb180000000001584346d061dff <|
  0x800000000001132d0a2344558000000000008e34fa7ec76e800000000000000015dc0499

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `534` pass. -/
theorem node0534_first : firstCheck 534 node0534 = true := by
  cega

/-- The fields `13` to `24` of the node `534` pass. -/
theorem node0534_second : fieldsCheck 13 12 534 node0534 = true := by
  cega

/-- The stored value of the node `535`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0535 : ℕ :=
  consChunk 288 0x80000000000000c13f5ae38680000000000000087e55bbee800000000000012d76e5c6ae <|
  consChunk 288 0x7fffffffffffffe350a884e1800000000000006d6247c11f7ffffffffffffff1ca219aca <|
  consChunk 288 0x7fffffffffffffdcac987a3c8000000000000021424297f87fffffffffffffaab062b47c <|
  consChunk 288 0x8000000000000009ac0cb78d800000000000002c7868989a7fffffffffffffc5e9ca767f <|
  consChunk 288 0x7fffffffffffffcd625f3ed1800000000000000ac7634da28000000000000025f6e66ea0 <|
  consChunk 288 0x80000000000000169d5db23b8000000000000000ce0ded168000000000000006d4f54259 <|
  consChunk 288 0x7ffffffffffffffb7889b7007fffffffffffffd1ce1e1fb7800000000000000cd5300344 <|
  consChunk 288 0x7fffffffffffffda973e0013800000000000000d3ac643207ffffffffffffff21e906bce <|
  consChunk 288 0x800000000008d453254f73608000000004374cd48b0285467fffffffffffffedc5f6c299 <|
  consChunk 288 0x80000000009030436dc2ec66800000000005e351d896ca4b80000000017214081d84c3c1 <|
  consChunk 288 0x80000000000b7ce77a17bdb180000000004b7c52a07eff5b80000000000f53f0047c7fcf <|
  consChunk 288 0x80000000001746ea71d6b89080000000002b7bacc4d3451780000000000e61514b782ddd <|
  consChunk 288 0x80000000000716cc6cf225bd800000000010e8fe6255202a800000000004d633ee59a071 <|
  consChunk 288 0x800000000004eefd1dc1bb3480000000000c52cfa8f7f8e780000000001aa8fe6487cf0b <|
  consChunk 288 0x8000000000194e8f07b51f80800000000002fb29f2d1c94c80000000000a567ba2188cf7 <|
  consChunk 288 0x800000000005751c97e8d91c800000000004201572306056800000000009affdde51b2fc <|
  consChunk 288 0x8000000000000002f93dc3968000000000071fa569c6e10c800000000014f649cba15765 <|
  0x80000000000113467f7e51508000000000008e42f98c732c8000000000000000161830a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `535` pass. -/
theorem node0535_first : firstCheck 535 node0535 = true := by
  cega

/-- The fields `13` to `24` of the node `535` pass. -/
theorem node0535_second : fieldsCheck 13 12 535 node0535 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
