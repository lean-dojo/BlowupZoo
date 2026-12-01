/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0083
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `760` to `767` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `760` to `767`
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

* `node0760` to `node0767`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0760_first`, `_second` to `node0767_first`, `_second`: the two tests of a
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

/-- The stored value of the node `760`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0760 : ℕ :=
  consChunk 288 0x8000000000000377ac85610a80000000000014f97e3f8b737ffffffffffffc08d9ab7763 <|
  consChunk 288 0x80000000000001987d47524c7ffffffffffff9161bfc2b2d7ffffffffffffff516c90f00 <|
  consChunk 288 0x7ffffffffffffc6143f97b538000000000000121498f6c76800000000000001dbab9d95f <|
  consChunk 288 0x80000000000001366c55349180000000000000922c0ea7db800000000000006b11f033e3 <|
  consChunk 288 0x7fffffffffffffee77c3ff3e7fffffffffffff763af181d88000000000000214a8740047 <|
  consChunk 288 0x8000000000000028e5e0c63e7fffffffffffffa7ab89e93c800000000000007dc444d04e <|
  consChunk 288 0x8000000000000041b3ed363680000000000001a2f61ac6bb7fffffffffffff5688319873 <|
  consChunk 288 0x7fffffffffffffb2752d351d7fffffffffffff5fb3263664800000000000007249de8098 <|
  consChunk 288 0x80000000018336e0f01c3f658000000004171d160a0762af80000000000000399e2f293b <|
  consChunk 288 0x8000000000caec0a55ab47cf8000000000d6a8493d435c2b80000000000ad2b45037c4f6 <|
  consChunk 288 0x80000000000560d096699113800000000030cc252f38ce3e800000000015b2c5bf156987 <|
  consChunk 288 0x80000000001bb19f9dc3c3ce8000000000148725e3e4403d800000000052bdfed24ca0f1 <|
  consChunk 288 0x800000000001d5869d3e1c4f80000000001b28962ddac40180000000001ed2bb1e83b666 <|
  consChunk 288 0x80000000001df7a81e861b6e80000000000d320217afff328000000000034c2f32787daf <|
  consChunk 288 0x80000000001c3ef3a240124680000000000ba0a002159d4980000000000b7c22c78c244e <|
  consChunk 288 0x800000000007d4c94720f63580000000001023c0ed7dbe58800000000003f10158d6713a <|
  consChunk 288 0x80000000000001974a5845c1800000000002c6cea64ca281800000000006babc6920700d <|
  0x8000000000014325c5f5c9ae800000000000b024b32636fd800000000000000138514ffa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `760` pass. -/
theorem node0760_first : firstCheck 760 node0760 = true := by
  cega

/-- The fields `13` to `24` of the node `760` pass. -/
theorem node0760_second : fieldsCheck 13 12 760 node0760 = true := by
  cega

/-- The stored value of the node `761`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0761 : ℕ :=
  consChunk 288 0x800000000000038412467803800000000000157544bdab8a7ffffffffffffbb3ce632157 <|
  consChunk 288 0x800000000000019b46e021fd7ffffffffffff8f5d8fa2c677fffffffffffffd6215b4cc8 <|
  consChunk 288 0x7ffffffffffffc54e32031b880000000000001313faaa4bd800000000000000a60e137c3 <|
  consChunk 288 0x80000000000001406ebf89a1800000000000008355d7de20800000000000006744626e9d <|
  consChunk 288 0x7ffffffffffffff82225b8be7fffffffffffff71d791600a800000000000021949f51520 <|
  consChunk 288 0x800000000000001e5de645937fffffffffffffb2553d420e800000000000007e9fbcf1a4 <|
  consChunk 288 0x800000000000003c63db703f80000000000001a5e03c85367fffffffffffff54ff943c13 <|
  consChunk 288 0x7fffffffffffffa414c702967fffffffffffff5c8a982308800000000000007966e78833 <|
  consChunk 288 0x800000000187f44a9cdb09ff80000000041ad1a204accd29800000000000003232a8483c <|
  consChunk 288 0x8000000000cddaedaebb8a298000000000d4a8bd0a8b790580000000000a81925b292623 <|
  consChunk 288 0x8000000000054dda1ed9426380000000002f2e85defa4b7f800000000017514b1ee42331 <|
  consChunk 288 0x80000000001a22051fdca1068000000000160b3ff8d34dc98000000000530d2d621fe8a7 <|
  consChunk 288 0x800000000001da810830818980000000001af564091c648e80000000001fe609ae85486e <|
  consChunk 288 0x80000000001d0c02c12d4a5280000000000d45e631b7a5b1800000000003d0eb810cd70a <|
  consChunk 288 0x80000000001c2223c93d0ceb80000000000bb524ecaf794e80000000000bb304d5af9d44 <|
  consChunk 288 0x80000000000814e6d4c181e3800000000010f73a6604aaea8000000000040348c54b35ba <|
  consChunk 288 0x80000000000001a2c4b96744800000000002e1bb7472703f8000000000069218b22fff79 <|
  0x80000000000143980b02108f800000000000b11f53911caf80000000000000013cd99394

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `761` pass. -/
theorem node0761_first : firstCheck 761 node0761 = true := by
  cega

/-- The fields `13` to `24` of the node `761` pass. -/
theorem node0761_second : fieldsCheck 13 12 761 node0761 = true := by
  cega

/-- The stored value of the node `762`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0762 : ℕ :=
  consChunk 288 0x800000000000039105df271580000000000015f4020a39967ffffffffffffb5b73c10b3e <|
  consChunk 288 0x800000000000019e9804b88c7ffffffffffff8d5398d3bf17fffffffffffffb5edea7f79 <|
  consChunk 288 0x7ffffffffffffc48ae0c96d780000000000001419f84bed17ffffffffffffff6553fa47e <|
  consChunk 288 0x800000000000014a575f5cdf8000000000000073f6fcdfb78000000000000063f10b5035 <|
  consChunk 288 0x80000000000000018b87990d7fffffffffffff6d6018e204800000000000021d9a9109c6 <|
  consChunk 288 0x8000000000000013b56bb0387fffffffffffffbd92a07825800000000000007f34d3a620 <|
  consChunk 288 0x8000000000000036fe3c324780000000000001a832e4455e7fffffffffffff538547adc9 <|
  consChunk 288 0x7fffffffffffff958ba5fb3d7fffffffffffff59bf8f8bee8000000000000080091f4be1 <|
  consChunk 288 0x80000000018cc1505187df1e80000000041e94e0db233c2d800000000000002ac756b0fa <|
  consChunk 288 0x8000000000d0c2704e830d128000000000d29ddd9a39e43480000000000a3b3fc460c445 <|
  consChunk 288 0x8000000000053e59c8c6fbf880000000002d90c73cce6791800000000019091364af7c58 <|
  consChunk 288 0x800000000018962837164b1a8000000000179dadab76085180000000005344a7326a1816 <|
  consChunk 288 0x800000000001dfbe73fb1b0680000000001ab404e5343257800000000020fbbb07627c4a <|
  consChunk 288 0x80000000001c19419193c25380000000000d53e82b3574a5800000000004669210c28081 <|
  consChunk 288 0x80000000001bed7cebd8f05480000000000bc9c27af6eda380000000000bf910a3c5cb7a <|
  consChunk 288 0x800000000008503575d2661f800000000011cbbcce33a9cf8000000000041b22bb970210 <|
  consChunk 288 0x80000000000001ae9345282580000000000305d0c735291a8000000000067aca572de5ee <|
  0x800000000001440a6a77dc55800000000000b4167348d5dc80000000000000013ddc15f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `762` pass. -/
theorem node0762_first : firstCheck 762 node0762 = true := by
  cega

/-- The fields `13` to `24` of the node `762` pass. -/
theorem node0762_second : fieldsCheck 13 12 762 node0762 = true := by
  cega

/-- The stored value of the node `763`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0763 : ℕ :=
  consChunk 288 0x800000000000039e88d3beea8000000000001675c0acd94b7ffffffffffffaffb33f7627 <|
  consChunk 288 0x80000000000001a2757e7f8d7ffffffffffff8b441e9c9997fffffffffffff947830f57d <|
  consChunk 288 0x7ffffffffffffc3ca867cc16800000000000015268fe8d9d7fffffffffffffe19a00ef43 <|
  consChunk 288 0x8000000000000154209fdb14800000000000006413eb816a80000000000000611d74549e <|
  consChunk 288 0x800000000000000aad700a027fffffffffffff68d4e5a14e800000000000022199cae3e1 <|
  consChunk 288 0x8000000000000008f4fc1ce17fffffffffffffc9624edc12800000000000007f82fed107 <|
  consChunk 288 0x8000000000000031877fb83f80000000000001a9ec89da207fffffffffffff521a095524 <|
  consChunk 288 0x7fffffffffffff86e3e5c7d97fffffffffffff57517c18f9800000000000008627d71406 <|
  consChunk 288 0x8000000001919d03285bf1788000000004226866e6c0933e800000000000002363585bb9 <|
  consChunk 288 0x8000000000d3a1579ad28b218000000000d0886a39af5519800000000009ffd448e58c5a <|
  consChunk 288 0x8000000000053264e19db13980000000002bf41eab54fd9380000000001ada46fca168ea <|
  consChunk 288 0x8000000000170f89460140608000000000193d75b8f0881080000000005363bd09c73a71 <|
  consChunk 288 0x800000000001e53ec6607ee680000000001a64e32dbf960e800000000022130e295e6d2a <|
  consChunk 288 0x80000000001b204b49bc8b7380000000000d5be9f005ea488000000000050c2f58f69881 <|
  consChunk 288 0x80000000001ba12a85ab01ef80000000000bde769aef230f80000000000c4e93c4fd5eaa <|
  consChunk 288 0x80000000000886b342f110e38000000000129f89c456bf5080000000000438b3c70969b3 <|
  consChunk 288 0x80000000000001bab81dc57a80000000000332db0787b315800000000006752312899357 <|
  0x800000000001447cdf04d836800000000000b71b5035134780000000000000013ecff31a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `763` pass. -/
theorem node0763_first : firstCheck 763 node0763 = true := by
  cega

/-- The fields `13` to `24` of the node `763` pass. -/
theorem node0763_second : fieldsCheck 13 12 763 node0763 = true := by
  cega

/-- The stored value of the node `764`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0764 : ℕ :=
  consChunk 288 0x80000000000003ac9b309e7080000000000016fa898a52bc7ffffffffffffaa07760e5c1 <|
  consChunk 288 0x80000000000001a6e3195b8b7ffffffffffff892f7bc0c357fffffffffffff71bd49d7f8 <|
  consChunk 288 0x7ffffffffffffc30d6c4797880000000000001639b874c207fffffffffffffcc32aa625e <|
  consChunk 288 0x800000000000015dc4655e088000000000000053b2279dcb800000000000005ece5afbf9 <|
  consChunk 288 0x800000000000001381e54c967fffffffffffff64365826f7800000000000022546e72a5d <|
  consChunk 288 0x7ffffffffffffffe25cfdda07fffffffffffffd5c242daf8800000000000007f8a2c8532 <|
  consChunk 288 0x800000000000002c0404179b80000000000001ab0bdf811c7fffffffffffff50be977706 <|
  consChunk 288 0x7fffffffffffff7828086e147fffffffffffff553f1791de800000000000008bbac4ad77 <|
  consChunk 288 0x800000000196865c6324c7c18000000004264dea463a734a800000000000001c0df39b98 <|
  consChunk 288 0x8000000000d67653ba832aed8000000000ce692db676a467800000000009cf708d225247 <|
  consChunk 288 0x8000000000052a0e0c319c5980000000002a59c8e38338b980000000001cc511361d61b6 <|
  consChunk 288 0x8000000000158fa7c4f3cf5680000000001ae995af3b7a6380000000005369c70f5e641f <|
  consChunk 288 0x800000000001eb01889699f680000000001a088054da29cf8000000000232b3812711737 <|
  consChunk 288 0x80000000001a220f926b126080000000000d5dd6e51973d0800000000005c0bbdd9e0071 <|
  consChunk 288 0x80000000001b3d8823a6717e80000000000bf33fb44d6b7080000000000cb3bc86d61108 <|
  consChunk 288 0x800000000008b874e1f0474c80000000001370daf6bb16d58000000000045c12e82cce2e <|
  consChunk 288 0x80000000000001c7356d855b800000000003688f92e69551800000000006814995d74108 <|
  0x80000000000144ef6237d414800000000000ba2dd17e98b880000000000000013fb57d4f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `764` pass. -/
theorem node0764_first : firstCheck 764 node0764 = true := by
  cega

/-- The fields `13` to `24` of the node `764` pass. -/
theorem node0764_second : fieldsCheck 13 12 764 node0764 = true := by
  cega

/-- The stored value of the node `765`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0765 : ℕ :=
  consChunk 288 0x80000000000003bb3cc8d9cf8000000000001782650b08a07ffffffffffffa3daa743724 <|
  consChunk 288 0x80000000000001abe4991e2d7ffffffffffff8716124c08f7fffffffffffff4dbaa2d409 <|
  consChunk 288 0x7ffffffffffffc253dcfc2508000000000000175366d56ae7fffffffffffffb623489770 <|
  consChunk 288 0x80000000000001673c6f0c7c8000000000000042d7be3748800000000000005d0860a8cf <|
  consChunk 288 0x800000000000001c030af98a7fffffffffffff5f84d7322f8000000000000228a16aa083 <|
  consChunk 288 0x7ffffffffffffff351780bcd7fffffffffffffe2b00ebcaa800000000000007f4a94c406 <|
  consChunk 288 0x8000000000000026783b5d8c80000000000001ab901f5cc97fffffffffffff4f73b3ed19 <|
  consChunk 288 0x7fffffffffffff6962da3f297fffffffffffff53868de4ef8000000000000090b9e5c339 <|
  consChunk 288 0x80000000019b7c7afc7322a980000000042a46dc088e54428000000000000014ce6dfc4d <|
  consChunk 288 0x8000000000d940260289ee228000000000cc40d5ed046405800000000009aa41e37ca99b <|
  consChunk 288 0x8000000000052566314a22c1800000000028c2fb5dc66d6080000000001ec99618c5fffc <|
  consChunk 288 0x80000000001417fb6236444580000000001ca0fa372c609180000000005356378583af07 <|
  consChunk 288 0x800000000001f105dc7e63d28000000000199f7b382285488000000000244366a910d789 <|
  consChunk 288 0x8000000000191f83a572cc6780000000000d59a2d4d14f00800000000006831b10ff97b4 <|
  consChunk 288 0x80000000001ac324f3d48cf680000000000c081cb09e333380000000000d28991c7a2033 <|
  consChunk 288 0x800000000008e5a44edb64818000000000143de4957c3bd28000000000048549614e72e7 <|
  consChunk 288 0x80000000000001d40d66817b800000000003a68dc900f8f98000000000069f38871a493a <|
  0x8000000000014561ecba94b4800000000000bd4dd39b0b6b800000000000000140b6475b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `765` pass. -/
theorem node0765_first : firstCheck 765 node0765 = true := by
  cega

/-- The fields `13` to `24` of the node `765` pass. -/
theorem node0765_second : fieldsCheck 13 12 765 node0765 = true := by
  cega

/-- The stored value of the node `766`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0766 : ℕ :=
  consChunk 288 0x80000000000003ca6e97afa1800000000000180d5c635c967ffffffffffff9d7353517e5 <|
  consChunk 288 0x80000000000001b17ec90ca97ffffffffffff84f8399521c7fffffffffffff286ccfea0c <|
  consChunk 288 0x7ffffffffffffc19e16be1aa80000000000001873935c9f87fffffffffffff9f6f85d2e5 <|
  consChunk 288 0x800000000000017082c24f0980000000000000318aa876d7800000000000005bd0cc94fa <|
  consChunk 288 0x80000000000000242ab44a737fffffffffffff5ac0d3218c800000000000022ba9a53e83 <|
  consChunk 288 0x7fffffffffffffe881819ef07ffffffffffffff0291bebe1800000000000007ec4860318 <|
  consChunk 288 0x8000000000000020e8d6031380000000000001ab79601fd37fffffffffffff4e3a26b4e8 <|
  consChunk 288 0x7fffffffffffff5a9f5319897fffffffffffff5225a989c980000000000000951d5ed100 <|
  consChunk 288 0x8000000001a07ed8a0095b6380000000042e540f67e00d0c800000000000000dabdee6e1 <|
  consChunk 288 0x8000000000dbfdc356caaff48000000000ca0fd2a70901dc800000000009908270b3d7dd <|
  consChunk 288 0x800000000005247dc68f61bb80000000002730d9278223e9800000000020e7e70a84f0e5 <|
  consChunk 288 0x800000000012a9ef21d514eb80000000001e62773a453ec980000000005328aad60b38fa <|
  consChunk 288 0x800000000001f74a70fd80328000000000192a94fe37112d8000000000255ac3b8581a49 <|
  consChunk 288 0x800000000018199fbf535d2a80000000000d4f48e8327b9a8000000000075219c22f07d6 <|
  consChunk 288 0x80000000001a32c63018080580000000000c1d0cdcdbacd980000000000dad178d27bf26 <|
  consChunk 288 0x8000000000090e7f7bb9f14380000000001504d7e32c6515800000000004b4527aeec5a5 <|
  consChunk 288 0x80000000000001e142426daa800000000003ec60a09f2005800000000006cebe0156b403 <|
  0x80000000000145d476b3277a800000000000c07b321791f7800000000000000141d6ac1a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `766` pass. -/
theorem node0766_first : firstCheck 766 node0766 = true := by
  cega

/-- The fields `13` to `24` of the node `766` pass. -/
theorem node0766_second : fieldsCheck 13 12 766 node0766 = true := by
  cega

/-- The stored value of the node `767`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0767 : ℕ :=
  consChunk 288 0x80000000000003da33f7f7fe800000000000189b7ab5621f7ffffffffffff96cfd956910 <|
  consChunk 288 0x80000000000001b7b86a8dd17ffffffffffff82d62e65e137fffffffffffff01ce833c7a <|
  consChunk 288 0x7ffffffffffffc0ec3e5a82a8000000000000199a3e793ab7fffffffffffff8819dc8fbb <|
  consChunk 288 0x800000000000017992094792800000000000001fd0412d6e800000000000005b2e34ed57 <|
  consChunk 288 0x800000000000002bf20463e87fffffffffffff55eac8b09a800000000000022e612c0669 <|
  consChunk 288 0x7fffffffffffffddbf2338b87ffffffffffffffe2ae28e26800000000000007df8387e87 <|
  consChunk 288 0x800000000000001b5ae7630580000000000001aac8dfc86f7fffffffffffff4d12bfac67 <|
  consChunk 288 0x7fffffffffffff4be8799a307fffffffffffff5119f9bac38000000000000098dd5f3ebe <|
  consChunk 288 0x8000000001a58d6a56528a5080000000043275826a33d3918000000000000006ad05c880 <|
  consChunk 288 0x8000000000deae6ae6e99c108000000000c7d642ff3bd1528000000000098275ec92290c <|
  consChunk 288 0x80000000000527661bb1850b800000000025a46d6b9801b88000000000231ff902ca97f6 <|
  consChunk 288 0x80000000001146df31ccc6178000000000202cc1fb65c52d800000000052e0f182ebb9ae <|
  consChunk 288 0x800000000001fdcd778ed59d800000000018aab3456736d3800000000026707763634c81 <|
  consChunk 288 0x800000000017115db3a06a6980000000000d3ecaffa5d4da8000000000082c6cdbe6b847 <|
  consChunk 288 0x8000000000198d67c7a73f4680000000000c320fab50c5aa80000000000e41061c84ebe5 <|
  consChunk 288 0x80000000000933570b4d08e4800000000015c3e6327d6b9e800000000004e91b39e78ae3 <|
  consChunk 288 0x80000000000001eed6425a868000000000043980a3f779858000000000070f7b82e8a804 <|
  0x8000000000014646f837520f800000000000c3b5d0fc0c60800000000000000142eab457

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `767` pass. -/
theorem node0767_first : firstCheck 767 node0767 = true := by
  cega

/-- The fields `13` to `24` of the node `767` pass. -/
theorem node0767_second : fieldsCheck 13 12 767 node0767 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
