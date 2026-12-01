/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0068
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `640` to `647` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `640` to `647`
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

* `node0640` to `node0647`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0640_first`, `_second` to `node0647_first`, `_second`: the two tests of a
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

/-- The stored value of the node `640`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0640 : ℕ :=
  consChunk 288 0x80000000000001b9db145a4c80000000000001b7e7e0d52d800000000000029e704edc7c <|
  consChunk 288 0x8000000000000138bb29e5d580000000000000492fcce3e280000000000001265a3b3d87 <|
  consChunk 288 0x80000000000000ca10bb484c7fffffffffffffd33e94505e7fffffffffffffddee5a9e60 <|
  consChunk 288 0x800000000000003993357e707fffffffffffff7f7fe43064800000000000007f88ddb9cd <|
  consChunk 288 0x800000000000002ff8636a537fffffffffffffec182de7f77fffffffffffff6f114fc3b8 <|
  consChunk 288 0x7fffffffffffff6f156a43e3800000000000002439a1cb6e800000000000001911b64257 <|
  consChunk 288 0x7fffffffffffffb23e92ea7a800000000000001b75598b8a800000000000000adc1209df <|
  consChunk 288 0x7ffffffffffffffac78b20df7fffffffffffffc1bc57fe4e8000000000000040eb1986c3 <|
  consChunk 288 0x800000000046e863459eb96e8000000003c40e117e98b7dd7fffffffffffffbed564741e <|
  consChunk 288 0x8000000000171b6f6c0382578000000000ac8359e5f352fa8000000000dc358f87707fbd <|
  consChunk 288 0x800000000008bb0fc5b729c480000000000376ec775b01c080000000006dfec25fd94daa <|
  consChunk 288 0x80000000001530cad9b7fbde80000000001626a05f3b1cdc8000000000445ab6e9b6afbd <|
  consChunk 288 0x8000000000019802f195423e800000000028dc13f63dbd9980000000000480db9a911c6f <|
  consChunk 288 0x800000000006c33a0610a9a080000000000656fd9a1154ab80000000000af76283c15229 <|
  consChunk 288 0x80000000000595136c3586eb800000000005efc345b4e541800000000022f0f265f63e80 <|
  consChunk 288 0x800000000009812a988482338000000000087e9731b16eed800000000009ccc5925362f4 <|
  consChunk 288 0x800000000000001635e678f5800000000008decf77bc5af48000000000018cefdec109ca <|
  0x8000000000011c009ec2d8808000000000008f64761c81d3800000000000000044b63214

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `640` pass. -/
theorem node0640_first : firstCheck 640 node0640 = true := by
  cega

/-- The fields `13` to `24` of the node `640` pass. -/
theorem node0640_second : fieldsCheck 13 12 640 node0640 = true := by
  cega

/-- The stored value of the node `641`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0641 : ℕ :=
  consChunk 288 0x80000000000001bc498c80a880000000000001c110c9bf6580000000000002a254abf427 <|
  consChunk 288 0x800000000000013cf7fa16f8800000000000004539e4a45d800000000000012ad2c3c4a0 <|
  consChunk 288 0x80000000000000ca21f213f27fffffffffffffd16ce8eec77fffffffffffffe20739161d <|
  consChunk 288 0x80000000000000371582f58f7fffffffffffff80e14f258a800000000000008574e24a24 <|
  consChunk 288 0x800000000000002c87e727557fffffffffffffebd87678ad7fffffffffffff6b423faca8 <|
  consChunk 288 0x7fffffffffffff6d136c83da800000000000002674de876080000000000000168372bf87 <|
  consChunk 288 0x7fffffffffffffaf873716fb8000000000000016f3add6c4800000000000000a604c2219 <|
  consChunk 288 0x7ffffffffffffff75e42baa17fffffffffffffc41e4bb68180000000000000418eb95255 <|
  consChunk 288 0x8000000000485db50efb5bda8000000003c322a6c26097307fffffffffffffbb979b5b86 <|
  consChunk 288 0x800000000015e317a70d81ce8000000000aeaecdba908ab38000000000d9dff3a0166717 <|
  consChunk 288 0x800000000009021bd451a2788000000000036a23d7a159b180000000006e9edd8a8df947 <|
  consChunk 288 0x8000000000146eca65afc178800000000017801c776af6f080000000004362cb48429d32 <|
  consChunk 288 0x8000000000019503519b38e8800000000029cf9401f58892800000000004114ae14924f4 <|
  consChunk 288 0x8000000000070d2275c973d7800000000006055629d5ea1580000000000aaad021b0e836 <|
  consChunk 288 0x80000000000576c583fe1d97800000000005f0633ae16b1d800000000022f24ec449b1be <|
  consChunk 288 0x800000000008dfd45ada27888000000000089a9ac43d284980000000000a3436ee0ca1b8 <|
  consChunk 288 0x8000000000000016ac5df009800000000009594623f944e28000000000019b47430dbaa7 <|
  0x8000000000011c114dc5b26d8000000000008f5f0f1348de800000000000000045857f7a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `641` pass. -/
theorem node0641_first : firstCheck 641 node0641 = true := by
  cega

/-- The fields `13` to `24` of the node `641` pass. -/
theorem node0641_second : fieldsCheck 13 12 641 node0641 = true := by
  cega

/-- The stored value of the node `642`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0642 : ℕ :=
  consChunk 288 0x80000000000001beb7fc482a80000000000001ca6582c8ec80000000000002a634c7e100 <|
  consChunk 288 0x800000000000014130da5c2d8000000000000041267ea5e7800000000000012f4ec7757f <|
  consChunk 288 0x80000000000000ca11981ef07fffffffffffffcf99b38e897fffffffffffffe6333c22ad <|
  consChunk 288 0x800000000000003488eee20e7fffffffffffff8267fa2bf5800000000000008b6ab756d9 <|
  consChunk 288 0x8000000000000028ed28a55f7fffffffffffffeb9bc294b17fffffffffffff67874e0f39 <|
  consChunk 288 0x7fffffffffffff6b36ffeb4e8000000000000028a673af078000000000000013ea21990c <|
  consChunk 288 0x7fffffffffffffacde55e347800000000000001252e9e38f8000000000000009e036484d <|
  consChunk 288 0x7ffffffffffffff3f38172f27fffffffffffffc6a9feaaae8000000000000042082efa59 <|
  consChunk 288 0x800000000049d7cfb2fd76d48000000003c235619e5f1e0f7fffffffffffffb86746b2dd <|
  consChunk 288 0x800000000014b424435161838000000000b0d4d556dd4cac8000000000d78b6347818d0b <|
  consChunk 288 0x80000000000949a283c743cc8000000000036c1c64f500ec80000000006f32b7df07a501 <|
  consChunk 288 0x800000000013aadeb251f9b8800000000018e10e623eb53e8000000000425d0fcebf6915 <|
  consChunk 288 0x80000000000191feb4e24da380000000002ab6ddc95350de800000000003a8af389899c6 <|
  consChunk 288 0x800000000007580427a70c91800000000005b9ba5a74036780000000000a658c012b34c6 <|
  consChunk 288 0x8000000000056710e5271595800000000005f11f2b178802800000000022e296f4627912 <|
  consChunk 288 0x80000000000841e9ab69be29800000000008afed04cf6c6180000000000a9830be6d3b2a <|
  consChunk 288 0x80000000000000172590824d800000000009d20579407bfb800000000001b060648e4ff4 <|
  0x8000000000011c21bf99963c8000000000008f596099474280000000000000004656af89

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `642` pass. -/
theorem node0642_first : firstCheck 642 node0642 = true := by
  cega

/-- The fields `13` to `24` of the node `642` pass. -/
theorem node0642_second : fieldsCheck 13 12 642 node0642 = true := by
  cega

/-- The stored value of the node `643`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0643 : ℕ :=
  consChunk 288 0x80000000000001c1254e651680000000000001d3e5da507780000000000002aa1147d4c1 <|
  consChunk 288 0x800000000000014564936f1c800000000000003cf612a4e58000000000000133cf005c32 <|
  consChunk 288 0x80000000000000c9dfa2e8b57fffffffffffffcdc4f254887fffffffffffffea72ea290c <|
  consChunk 288 0x8000000000000031edaa5cd47fffffffffffff8414c24ed8800000000000009168e9dec5 <|
  consChunk 288 0x800000000000002528b905e17fffffffffffffeb621c8eb97fffffffffffff63e18a3efb <|
  consChunk 288 0x7fffffffffffff6981c07649800000000000002acd0e2dfc8000000000000011469c9859 <|
  consChunk 288 0x7fffffffffffffaa4530401e800000000000000d9454ac6b80000000000000095bc307ab <|
  consChunk 288 0x7ffffffffffffff0896f0a267fffffffffffffc95ef795b0800000000000004256870c09 <|
  consChunk 288 0x80000000004b562bafbb14028000000003c1486bd209000c7fffffffffffffb5468790fb <|
  consChunk 288 0x8000000000138f1436469b7e8000000000b2f608f9ca45978000000000d536f1bd2d3f57 <|
  consChunk 288 0x8000000000099193d76d72858000000000037cc948af93d380000000006fb9a0e0bbdfe4 <|
  consChunk 288 0x800000000012e5a2dd12dac880000000001a487fd9f279d18000000000414a616d257aeb <|
  consChunk 288 0x8000000000018ef5226359de80000000002b913ed4595f00800000000003471e5dbbeacc <|
  consChunk 288 0x800000000007a38ca556eb81800000000005742977fa059480000000000a28611d432283 <|
  consChunk 288 0x8000000000056628c0cc750e800000000005f1f8b88af774800000000022c1a72c87bd62 <|
  consChunk 288 0x800000000007a856951e9b1d800000000008beacef81733d80000000000af82bb146c111 <|
  consChunk 288 0x8000000000000017a19059bf80000000000a48300b4fbcb1800000000001cbd02c3d8140 <|
  0x8000000000011c3231600a498000000000008f53af19488c80000000000000004729a0c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `643` pass. -/
theorem node0643_first : firstCheck 643 node0643 = true := by
  cega

/-- The fields `13` to `24` of the node `643` pass. -/
theorem node0643_second : fieldsCheck 13 12 643 node0643 = true := by
  cega

/-- The stored value of the node `644`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0644 : ℕ :=
  consChunk 288 0x80000000000001c39078275e80000000000001dd91b42eb380000000000002adeac5ca1a <|
  consChunk 288 0x800000000000014991f4813c8000000000000038a90f952e8000000000000138541b0321 <|
  consChunk 288 0x80000000000000c98c0429857fffffffffffffcbeea6f88f7fffffffffffffeec6bf47f5 <|
  consChunk 288 0x800000000000002f43eea98f7fffffffffffff85e87ad10e80000000000000976e05e4e5 <|
  consChunk 288 0x80000000000000213b35db1b7fffffffffffffeb2b8c8b177fffffffffffff605208944e <|
  consChunk 288 0x7fffffffffffff67f5405b9c800000000000002ce75adfba800000000000000e99c4aa12 <|
  consChunk 288 0x7fffffffffffffa7bd0671258000000000000008b94c5d048000000000000008d2e4068e <|
  consChunk 288 0x7fffffffffffffed223b5cf37fffffffffffffcc3ca6c679800000000000004278dd7483 <|
  consChunk 288 0x80000000004cd81aaac35fcb8000000003c05e59a0fcdf947fffffffffffffb237816d92 <|
  consChunk 288 0x800000000012746a362851a48000000000b51334242e1d018000000000d2e1818b030fd5 <|
  consChunk 288 0x800000000009d9e19f4a30458000000000039c2076bb349d80000000007032ca7698134d <|
  consChunk 288 0x8000000000121faf2ecf88e780000000001bb5684e379b758000000000402bb503772705 <|
  consChunk 288 0x8000000000018be7164a6f4680000000002c5e17e85dd2ee800000000002eca9b92a8b7a <|
  consChunk 288 0x800000000007ef67796af160800000000005349b94549182800000000009f412c900d234 <|
  consChunk 288 0x8000000000057428571eabfa800000000005f2f20eec86fd8000000000228f6cf091fa34 <|
  consChunk 288 0x80000000000713ffbadfc128800000000008c70bbf9a867d80000000000b53a7a809f8f6 <|
  consChunk 288 0x80000000000000182070279880000000000abaea26ea0805800000000001ed1f8cd78dbd <|
  0x8000000000011c42e52148788000000000008f4e447d9104800000000000000047fe2d13

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `644` pass. -/
theorem node0644_first : firstCheck 644 node0644 = true := by
  cega

/-- The fields `13` to `24` of the node `644` pass. -/
theorem node0644_second : fieldsCheck 13 12 644 node0644 = true := by
  cega

/-- The stored value of the node `645`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0645 : ℕ :=
  consChunk 288 0x80000000000001c5f8b09ab480000000000001e7694179e480000000000002b1c19acf25 <|
  consChunk 288 0x800000000000014db7fe586f80000000000000343fae1c48800000000000013cde85197d <|
  consChunk 288 0x80000000000000c9168664987fffffffffffffca16e42dc27ffffffffffffff32f07322b <|
  consChunk 288 0x800000000000002c8c0d74787fffffffffffff87e3d40dd4800000000000009d78b6080f <|
  consChunk 288 0x800000000000001d25371bde7fffffffffffffeaf818e5e47fffffffffffff5cd9f7ac7b <|
  consChunk 288 0x7fffffffffffff6692f98201800000000000002ef4113094800000000000000be479667e <|
  consChunk 288 0x7fffffffffffffa5471eac1f8000000000000003c352ac138000000000000008458a5078 <|
  consChunk 288 0x7fffffffffffffe9c019b0bb7fffffffffffffcf426d361080000000000000426e57878f <|
  consChunk 288 0x80000000004e5ceda6e15cd48000000003bf799b9de9e2dd7fffffffffffffaf3c532cb9 <|
  consChunk 288 0x800000000011649c0a4ef9f58000000000b72d1f286e535d8000000000d08a09a6a944be <|
  consChunk 288 0x80000000000a227d7d9efbce800000000003ca1b322d5c7e8000000000709d6eeacc6f64 <|
  consChunk 288 0x80000000001159a23d13ab3380000000001d26b83eaaf9f380000000003f01fe618a29aa <|
  consChunk 288 0x80000000000188d583b1fc7580000000002d1cd3b1e347ce80000000000299602b5d28eb <|
  consChunk 288 0x8000000000083b3fbb0f9c28800000000004fb01364a3804800000000009c958399bf784 <|
  consChunk 288 0x80000000000591137ff1f208800000000005f40e0365877d8000000000224bed1fe847c8 <|
  consChunk 288 0x80000000000685bf98a5dd71800000000008c94abb28325980000000000baa2aba243286 <|
  consChunk 288 0x8000000000000018a24328a780000000000b295cd05e703880000000000213ccdb831ed9 <|
  0x8000000000011c540a11d3418000000000008f4955d6ca22800000000000000048d4370e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `645` pass. -/
theorem node0645_first : firstCheck 645 node0645 = true := by
  cega

/-- The fields `13` to `24` of the node `645` pass. -/
theorem node0645_second : fieldsCheck 13 12 645 node0645 = true := by
  cega

/-- The stored value of the node `646`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0646 : ℕ :=
  consChunk 288 0x80000000000001c85d9aaba780000000000001f16d2a043680000000000002b595b541db <|
  consChunk 288 0x8000000000000151d60464b6800000000000002fb9cd9b3280000000000001416e48273f <|
  consChunk 288 0x80000000000000c87eb166677fffffffffffffc83dd8184b7ffffffffffffff7abbfd234 <|
  consChunk 288 0x8000000000000029c67da25c7fffffffffffff8a0747c2b980000000000000a387dbf3b9 <|
  consChunk 288 0x8000000000000018e7411d0e7fffffffffffffeac7c6b9287fffffffffffff597ab0c8fe <|
  consChunk 288 0x7fffffffffffff655c41e18a8000000000000030f1fb6dcf800000000000000927921f41 <|
  consChunk 288 0x7fffffffffffffa2e4ca640e7ffffffffffffffeb41647488000000000000007b3a6d600 <|
  consChunk 288 0x7fffffffffffffe6653d0d567fffffffffffffd26fa243118000000000000042361f9b7a <|
  consChunk 288 0x80000000004fe41baeeb29508000000003be9bf93839077b7fffffffffffffac57115373 <|
  consChunk 288 0x80000000001060058be51ba08000000000b94459194a72688000000000ce2fd4a9a4cd28 <|
  consChunk 288 0x80000000000a6b56d4354ce380000000000406b38db7380d800000000070f8f5ae87aa1d <|
  consChunk 288 0x80000000001094288bb4bf4180000000001e9b65ff55692c80000000003dce194e024538 <|
  consChunk 288 0x80000000000185c1c42f440080000000002dccdd747f1ceb8000000000024d4ec501a529 <|
  consChunk 288 0x80000000000886c225b1b0a3800000000004c7438e867532800000000009a8d924e14264 <|
  consChunk 288 0x800000000005bcd675383d76800000000005f5500ab1dade800000000021f7495b5efe32 <|
  consChunk 288 0x800000000005fe645a1fc91a800000000008c5b8dcf03bbf80000000000bfb4027f8e93d <|
  consChunk 288 0x8000000000000019271d29d280000000000b92b8d4888ee88000000000023f4d72390913 <|
  0x8000000000011c65c259a58c8000000000008f4509c148e2800000000000000049aba733

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `646` pass. -/
theorem node0646_first : firstCheck 646 node0646 = true := by
  cega

/-- The fields `13` to `24` of the node `646` pass. -/
theorem node0646_second : fieldsCheck 13 12 646 node0646 = true := by
  cega

/-- The stored value of the node `647`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0647 : ℕ :=
  consChunk 288 0x80000000000001cabf5948f880000000000001fb9e9eb66c80000000000002b96683e5c2 <|
  consChunk 288 0x8000000000000155ebbcb0d9800000000000002b16e34afb800000000000014602f84f7d <|
  consChunk 288 0x80000000000000c7c3bca3787fffffffffffffc663d1916d7ffffffffffffffc3c8b070a <|
  consChunk 288 0x8000000000000026f3e1ef8c7fffffffffffff8c530ef44880000000000000a99a9c650e <|
  consChunk 288 0x800000000000001481bda2a27fffffffffffffea9a9a60987fffffffffffff5635bfadb2 <|
  consChunk 288 0x7fffffffffffff6452452fc18000000000000032dffb1341800000000000000663d9ec78 <|
  consChunk 288 0x7fffffffffffffa09768f5f67ffffffffffffff98d7736b480000000000000071d2b04a6 <|
  consChunk 288 0x7fffffffffffffe313d632637fffffffffffffd5c396c8fa8000000000000041cf6356a4 <|
  consChunk 288 0x8000000000516d6077c543e08000000003bdc63167b384527fffffffffffffa989c26c2c <|
  consChunk 288 0x80000000000f66e21db983648000000000bb590e3925f49a8000000000cbd2ac7d8108c0 <|
  consChunk 288 0x80000000000ab4591808ae7880000000000451dfb71827f6800000000071450eca9b6ddc <|
  consChunk 288 0x80000000000fd000e936922680000000002012790ef9cbf880000000003c90b9a6548923 <|
  consChunk 288 0x80000000000182ad7893e6ef80000000002e6d9a1a9615848000000000020880537df40e <|
  consChunk 288 0x800000000008d19f590d4fd3800000000004994528bdbbda800000000009932bf9e3435e <|
  consChunk 288 0x800000000005f744fbbea499800000000005f6bc0692098880000000002191c37e758d0c <|
  consChunk 288 0x8000000000057eae6f00d758800000000008bcb0c73eb0c180000000000c4677ac5b2ea0 <|
  consChunk 288 0x8000000000000019af128cc080000000000bf6398d285c2a8000000000026f0f84db60d8 <|
  0x8000000000011c7817c46e6f8000000000008f416bcf145780000000000000004a8472dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `647` pass. -/
theorem node0647_first : firstCheck 647 node0647 = true := by
  cega

/-- The fields `13` to `24` of the node `647` pass. -/
theorem node0647_second : fieldsCheck 13 12 647 node0647 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
