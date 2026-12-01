/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0856
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6944` to `6951` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6944` to `6951`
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

* `node6944` to `node6951`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6944_first`, `_second` to `node6951_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6944`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6944 : ℕ :=
  consChunk 288 0x7fffffffffffff72af7a21357ffffffffffff9b7b1b7a2f27ffffffffffffeae007cbf95 <|
  consChunk 288 0x7ffffffffffffdfc2cbf98a6800000000000002ae8abbb268000000000000353c1f4b807 <|
  consChunk 288 0x80000000000000c45b06812c7ffffffffffffe7cfc32779f7ffffffffffffff98fee0b43 <|
  consChunk 288 0x7ffffffffffffe9311024c1a7fffffffffffffd70143c9857fffffffffffff6e2e3ebf1b <|
  consChunk 288 0x8000000000000017cffd389e8000000000000077c8cf936480000000000000213af251fa <|
  consChunk 288 0x7fffffffffffffd9ccc5716c7fffffffffffff8134d0a35180000000000000924b968813 <|
  consChunk 288 0x7fffffffffffff92ede9fdad800000000000000593c51c1b80000000000000527edf3a6a <|
  consChunk 288 0x7ffffffffffffffdce2ffcdf8000000000000068da030f8b800000000000004f1c2d2202 <|
  consChunk 288 0x80000000196f1d12d70700798000000005d289cb9b8320d2800000000000003580e0f778 <|
  consChunk 288 0x80000000031c71688ce4cb46800000000451bf1582857f12800000000876f816a132ce0f <|
  consChunk 288 0x80000000002d7da95ba21d79800000000129d0fb05e5111d8000000001b689c116dffadc <|
  consChunk 288 0x80000000003b8de72bf383fe800000000071913a4aad51308000000000a3491b36afbcca <|
  consChunk 288 0x80000000000f344ee4ab10478000000000323bbb77c62099800000000011b16c44fd7ebe <|
  consChunk 288 0x800000000016004a0951384580000000000553a3c1a24d228000000000140c23bda06c27 <|
  consChunk 288 0x8000000000067ba153860fb0800000000007be0d71dbc0878000000000087fabf80cb3d8 <|
  consChunk 288 0x800000000002cba6702593f480000000000d141a932db5c680000000000445a2408662b8 <|
  consChunk 288 0x80000000000000f6c3662967800000000002f95b77ca1a398000000000039f76888fa9c8 <|
  0x800000000001ed9fae30b3c6800000000001d7503eed512380000000000000009d8fe791

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6944` pass. -/
theorem node6944_first : firstCheck 6944 node6944 = true := by
  cega

/-- The fields `13` to `24` of the node `6944` pass. -/
theorem node6944_second : fieldsCheck 13 12 6944 node6944 = true := by
  cega

/-- The stored value of the node `6945`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6945 : ℕ :=
  consChunk 288 0x7fffffffffffff9829891f727ffffffffffff9daed8ac2e67ffffffffffffe8867e1b85d <|
  consChunk 288 0x7ffffffffffffe049a47ec568000000000000014001059c880000000000003493d2cd43c <|
  consChunk 288 0x80000000000000bba22fb86e7ffffffffffffe7b2196b8c87fffffffffffffec9021e079 <|
  consChunk 288 0x7ffffffffffffe8c588951f87fffffffffffffcc56f1767a7fffffffffffff71dc58083a <|
  consChunk 288 0x80000000000000111d3ed92580000000000000778695b49f800000000000002557c01961 <|
  consChunk 288 0x7fffffffffffffd8cfc0b2c47fffffffffffff811e0d3ed98000000000000097094229d1 <|
  consChunk 288 0x7fffffffffffff8ddd07c7e2800000000000000ae7e1ad078000000000000052dce0dc97 <|
  consChunk 288 0x7ffffffffffffffa74d630f5800000000000006bab20b3f1800000000000004f96bb7d89 <|
  consChunk 288 0x8000000019f1ae0ee12052878000000005fe5ee58201fc0c8000000000000036b8c1da7c <|
  consChunk 288 0x8000000003302eb1987dede580000000046624b40568fe2b8000000008ac31616e67a5f1 <|
  consChunk 288 0x80000000002e0e61b59a10048000000001313983fdfd60e98000000001beba64e7194f10 <|
  consChunk 288 0x80000000003d0092b9dc7038800000000074347eb0c57a938000000000a698bad2cc5aea <|
  consChunk 288 0x80000000000f7d908040d3f88000000000337f78b4fbb21f800000000011f60fd4853c8e <|
  consChunk 288 0x800000000016759b7a9022908000000000057eb589c4b2238000000000147ea60eca6b66 <|
  consChunk 288 0x800000000006a8ae0fa0c001800000000007e1287b5e3852800000000008b37a4bc46ed3 <|
  consChunk 288 0x800000000002e26201fca4f580000000000d5a9c819b8041800000000004746cd8e88c43 <|
  consChunk 288 0x80000000000000fddf4206008000000000030e265900db67800000000003b67ebd132037 <|
  0x800000000001f0f42168d6ec800000000001ddfaf53a5b298000000000000000a026124f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6945` pass. -/
theorem node6945_first : firstCheck 6945 node6945 = true := by
  cega

/-- The fields `13` to `24` of the node `6945` pass. -/
theorem node6945_second : fieldsCheck 13 12 6945 node6945 = true := by
  cega

/-- The stored value of the node `6946`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6946 : ℕ :=
  consChunk 288 0x7fffffffffffffbfcaa86c337ffffffffffffa01368da5e07ffffffffffffe60d9ceb431 <|
  consChunk 288 0x7ffffffffffffe0dd6cb7b027ffffffffffffffbcea0e8bb800000000000033d943f5f7c <|
  consChunk 288 0x80000000000000b24cb2df787ffffffffffffe7971553fbd7fffffffffffffdede7e163d <|
  consChunk 288 0x7ffffffffffffe85867ed18e7fffffffffffffc11f91f86d7fffffffffffff75d43c40bd <|
  consChunk 288 0x800000000000000a07dc6e5e80000000000000772a81b0ae8000000000000029a27d7a4b <|
  consChunk 288 0x7fffffffffffffd7d190eca07fffffffffffff811dc977d4800000000000009bec03ceda <|
  consChunk 288 0x7fffffffffffff889a6c7168800000000000001086a65b118000000000000053322505d1 <|
  consChunk 288 0x7ffffffffffffff6ed88fdf7800000000000006e8c60759e80000000000000500a397ccf <|
  consChunk 288 0x800000001a7843795be7050980000000062bd3cbed65c4188000000000000037f57cef5d <|
  consChunk 288 0x800000000344997ea6bc839880000000047b241070318e6f8000000008e33bbd0ecf2435 <|
  consChunk 288 0x80000000002ea23c8e0d1284800000000138e1c645fe3e918000000001c72bf1e44cdd30 <|
  consChunk 288 0x80000000003e82224c1cb0cf800000000076ed34443749ed8000000000aa0527cecd697e <|
  consChunk 288 0x80000000000fc8c6ebcf252e800000000034cd66e7f98eb98000000000123b73584f57a2 <|
  consChunk 288 0x800000000016ee1d5e366d12800000000005ab2217c1d165800000000014f69582d5369b <|
  consChunk 288 0x800000000006d856879afd79800000000008051a81b56086800000000008e8bad52c273f <|
  consChunk 288 0x800000000002f9c116ead26c80000000000da2e696051b3f800000000004a5322d27049f <|
  consChunk 288 0x800000000000010538628c0a800000000003236c02367971800000000003ceb4263b76df <|
  0x800000000001f45504456d3e800000000001e4ca65002a2e8000000000000000a2ca997c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6946` pass. -/
theorem node6946_first : firstCheck 6946 node6946 = true := by
  cega

/-- The fields `13` to `24` of the node `6946` pass. -/
theorem node6946_second : fieldsCheck 13 12 6946 node6946 = true := by
  cega

/-- The stored value of the node `6947`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6947 : ℕ :=
  consChunk 288 0x7fffffffffffffe9ad9e39947ffffffffffffa2ab71c7dd87ffffffffffffe373e2d97bc <|
  consChunk 288 0x7ffffffffffffe17ee323e4f7fffffffffffffe2445ff4358000000000000330b651def5 <|
  consChunk 288 0x80000000000000a8520b40327ffffffffffffe77eec8b06f7fffffffffffffd07264eeb1 <|
  consChunk 288 0x7ffffffffffffe7e9b5e70ab7fffffffffffffb5545d120b7fffffffffffff7a1a17acec <|
  consChunk 288 0x80000000000000028ada566b8000000000000076b2f17e26800000000000002e1d38458d <|
  consChunk 288 0x7fffffffffffffd6d253c36b7fffffffffffff8135b205f280000000000000a0f4bfe3d4 <|
  consChunk 288 0x7fffffffffffff832474cebf800000000000001673b8bdc580000000000000537dff2a3f <|
  consChunk 288 0x7ffffffffffffff3362c4f5580000000000000717dfa4c00800000000000005075f3042d <|
  consChunk 288 0x800000001b03054bb6c73fe280000000065af9b1b4df09b4800000000000003936d6afe5 <|
  consChunk 288 0x800000000359b8177c78b087800000000490c24024b4445b80000000091c289350b78bc8 <|
  consChunk 288 0x80000000002f39529a4b0907800000000140cbcfcb948baa8000000001cfe07fbaf0e073 <|
  consChunk 288 0x800000000040132902fe6e1f800000000079bbe9bfb28cb38000000000ad8f52b18561eb <|
  consChunk 288 0x80000000001016061fe7e2e380000000003625c5db140f7a8000000000128186e8542900 <|
  consChunk 288 0x80000000001769e1f0470f67800000000005d8f4d80b4a2f80000000001574307fd9e833 <|
  consChunk 288 0x8000000000070abd0826b76e80000000000829eb22675fbd8000000000091f7144e10524 <|
  consChunk 288 0x80000000000311c775faa59780000000000ded013c12b9e2800000000004d806ad7546a4 <|
  consChunk 288 0x800000000000010cd12978df800000000003392e892e711c800000000003e8262969478e <|
  0x800000000001f7c29a8d0f15800000000001ebbf9950f02b8000000000000000a57de116

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6947` pass. -/
theorem node6947_first : firstCheck 6947 node6947 = true := by
  cega

/-- The fields `13` to `24` of the node `6947` pass. -/
theorem node6947_second : fieldsCheck 13 12 6947 node6947 = true := by
  cega

/-- The stored value of the node `6948`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6948 : ℕ :=
  consChunk 288 0x8000000000000015ef0c9cbb7ffffffffffffa579c5075ba7ffffffffffffe0b7b38d288 <|
  consChunk 288 0x7ffffffffffffe22ed7d17df7fffffffffffffc7500daabb80000000000003229120dc9a <|
  consChunk 288 0x800000000000009da8dd57f57ffffffffffffe769da9bea07fffffffffffffc142681077 <|
  consChunk 288 0x7ffffffffffffe7797e3eaee7fffffffffffffa8edead79b7fffffffffffff7eb2a30d09 <|
  consChunk 288 0x7ffffffffffffffaa0c81af780000000000000761e3029138000000000000032ca508e40 <|
  consChunk 288 0x7fffffffffffffd5d2020b1e7fffffffffffff8167ab1a3280000000000000a624458ca8 <|
  consChunk 288 0x7fffffffffffff7d798560b6800000000000001cb30da6dd8000000000000053bfbd5ad3 <|
  consChunk 288 0x7fffffffffffffef4c8675998000000000000074803a8bbe8000000000000050d912045e <|
  consChunk 288 0x800000001b921ba473ce714480000000068be235df739052800000000000003a7c7aa82e <|
  consChunk 288 0x80000000036f908f47abb7618000000004a703ec3b848518800000000957092761bc800a <|
  consChunk 288 0x80000000002fd3b686d3830c800000000148f98056a32f108000000001d8d9e5a824bad1 <|
  consChunk 288 0x800000000041b43193cc689180000000007ca10e96f78b398000000000b1380b9eadc017 <|
  consChunk 288 0x800000000010656378b635f280000000003788c79a19b689800000000012c83303394485 <|
  consChunk 288 0x800000000017e8f6c45b2b898000000000060839ee86fcec800000000015f7b20eab73bc <|
  consChunk 288 0x80000000000740034352716e8000000000084fa28fe1eb44800000000009579d66e0e1ea <|
  consChunk 288 0x8000000000032a7957d174ae80000000000e38f24a7487b68000000000050cffcae2ca89 <|
  consChunk 288 0x8000000000000114ac1391f78000000000034f707369200280000000000402e46e32cf74 <|
  0x800000000001fb3d1bce1d9f800000000001f2db8447f9258000000000000000a8405065

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6948` pass. -/
theorem node6948_first : firstCheck 6948 node6948 = true := by
  cega

/-- The fields `13` to `24` of the node `6948` pass. -/
theorem node6948_second : fieldsCheck 13 12 6948 node6948 = true := by
  cega

/-- The stored value of the node `6949`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6949 : ℕ :=
  consChunk 288 0x8000000000000044ad40356d7ffffffffffffa8815d3e38a7ffffffffffffddd75ab2cac <|
  consChunk 288 0x7ffffffffffffe2ee298fe057fffffffffffffaadf553c4080000000000003131132406a <|
  consChunk 288 0x8000000000000092471cd0017ffffffffffffe75820410227fffffffffffffb144734429 <|
  consChunk 288 0x7ffffffffffffe707cf9d5b97fffffffffffff9be44e765e7fffffffffffff83a2ff1429 <|
  consChunk 288 0x7ffffffffffffff243d445fb80000000000000756a7388718000000000000037ac5e4121 <|
  consChunk 288 0x7fffffffffffffd4d0816eed7fffffffffffff81b5c5f98d80000000000000ab7b584187 <|
  consChunk 288 0x7fffffffffffff7798012a51800000000000002348db27de8000000000000053f6a7230d <|
  consChunk 288 0x7fffffffffffffeb2e437e89800000000000007793783329800000000000005132a5a78a <|
  consChunk 288 0x800000001c25afd9f2379eb48000000006be9fc03c0a7f77800000000000003bc602b202 <|
  consChunk 288 0x8000000003862911b3bf0e968000000004bdedb579c84918800000000993ef3321367392 <|
  consChunk 288 0x80000000003071797a01b7238000000001516cb1598be7ae8000000001e219f0a02faebc <|
  consChunk 288 0x80000000004365c826ae996080000000007f9d080a2f79608000000000b5001d0095d871 <|
  consChunk 288 0x800000000010b6f58b5b79d4800000000038f6997e2635e18000000000130f5c13490634 <|
  consChunk 288 0x8000000000186b67d786867980000000000638fdef5d064e80000000001681561630bad1 <|
  consChunk 288 0x800000000007784bdd9c2550800000000008764972485298800000000009913d5cb61c87 <|
  consChunk 288 0x80000000000343db3821d48580000000000e86be96985f098000000000054433dc43821d <|
  consChunk 288 0x800000000000011ccbb9fec980000000000366348f2b0df38000000000041eff3a49032a <|
  0x800000000001fec4bd4a7645800000000001fa1f1c2a7a678000000000000000ab125218

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6949` pass. -/
theorem node6949_first : firstCheck 6949 node6949 = true := by
  cega

/-- The fields `13` to `24` of the node `6949` pass. -/
theorem node6949_second : fieldsCheck 13 12 6949 node6949 = true := by
  cega

/-- The stored value of the node `6950`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6950 : ℕ :=
  consChunk 288 0x800000000000007607e82fa67ffffffffffffabc55a0308f7ffffffffffffdad1104b7e2 <|
  consChunk 288 0x7ffffffffffffe3bdc2067887fffffffffffff8cdf0db6d58000000000000302221b6a8a <|
  consChunk 288 0x80000000000000862241d14d7ffffffffffffe74a02454817fffffffffffffa06e06de3a <|
  consChunk 288 0x7ffffffffffffe694ba2478c7fffffffffffff8e2f3cea487fffffffffffff88f0833156 <|
  consChunk 288 0x7fffffffffffffe96de88b17800000000000007495d9348b800000000000003cc60de66e <|
  consChunk 288 0x7fffffffffffffd3cdbbf87d7fffffffffffff8222320dc480000000000000b0fabcec19 <|
  consChunk 288 0x7fffffffffffff717e3d8ddc800000000000002a3985573b800000000000005421fb7353 <|
  consChunk 288 0x7fffffffffffffe6d8f92218800000000000007ab807a194800000000000005181acf409 <|
  consChunk 288 0x800000001cbdedc9c32cbd4a8000000006f345e9f245c7ce800000000000003d1300a49f <|
  consChunk 288 0x80000000039d883fba30f44f8000000004d584ad148f79858000000009d2eda1f29a8b23 <|
  consChunk 288 0x80000000003112b08360d07980000000015a2766895e77b38000000001eba2a438885420 <|
  consChunk 288 0x8000000000452885ef3b10f3800000000082b04af13492cc8000000000b8e86b60bda17c <|
  consChunk 288 0x8000000000110ad3eed3354880000000003a6f6f4833267d80000000001356e6c3d65c22 <|
  consChunk 288 0x800000000018f1434c9045b58000000000066b4d8f1ba28d800000000017115e585c6e4b <|
  consChunk 288 0x800000000007b3bc447d4fdc8000000000089de8c0b63d2f800000000009cc505916230f <|
  consChunk 288 0x8000000000035df19899dc3980000000000ed66be17c80f98000000000057db9fbe3530d <|
  consChunk 288 0x800000000000012532d3b5f08000000000037d7db8ffb9998000000000043c87de06e20d <|
  0x80000000000204b642403086800000000002018b6de5695f8000000000000000adf4546b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6950` pass. -/
theorem node6950_first : firstCheck 6950 node6950 = true := by
  cega

/-- The fields `13` to `24` of the node `6950` pass. -/
theorem node6950_second : fieldsCheck 13 12 6950 node6950 = true := by
  cega

/-- The stored value of the node `6951`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6951 : ℕ :=
  consChunk 288 0x80000000000000aa1fc9ee237ffffffffffffaf48fb955967ffffffffffffd7a2fd3b67e <|
  consChunk 288 0x7ffffffffffffe49e919eb3d7fffffffffffff6d3b7ee59480000000000002efaec9c53d <|
  consChunk 288 0x80000000000000792f814a087ffffffffffffe73fc83e8287fffffffffffff8eb47491ed <|
  consChunk 288 0x7ffffffffffffe6204deb0c77fffffffffffff7fc636b6fe7fffffffffffff8ea08a95bb <|
  consChunk 288 0x7fffffffffffffe018c7ba6980000000000000739e631a93800000000000004219fc2574 <|
  consChunk 288 0x7fffffffffffffd2c9b895d47fffffffffffff82af2cd94e80000000000000b6a347b36f <|
  consChunk 288 0x7fffffffffffff6b2a75b5178000000000000031898a537a800000000000005440ede1b0 <|
  consChunk 288 0x7fffffffffffffe24a2a2e7d800000000000007dee2c61678000000000000051c52288ac <|
  consChunk 288 0x800000001d5b05235f33e045800000000729e9de61023fcd800000000000003e630839d6 <|
  consChunk 288 0x8000000003b5b5893699dcde8000000004edcec9362341e6800000000a14194366e8b0e7 <|
  consChunk 288 0x800000000031b779d449a6628000000001632bfd245a330e8000000001f57678c15128df <|
  consChunk 288 0x800000000046fd1c167926b6800000000085db74cf874a2e8000000000bcf213c0299e2d <|
  consChunk 288 0x8000000000116117075f662c80000000003bf38df2c80b888000000000139ebc3634d9be <|
  consChunk 288 0x8000000000197a9d07f865ce8000000000069f355bfa6ba8800000000017a817293e7c89 <|
  consChunk 288 0x800000000007f27e6fcd3224800000000008c6899c53bff780000000000a08d947ce4787 <|
  consChunk 288 0x80000000000378c0c1ec4a6e80000000000f2802b485b0ce800000000005b9a9e6ca5c87 <|
  consChunk 288 0x800000000000012de436feb7800000000003954e996000208000000000045b911d3b0938 <|
  0x8000000000020c0aa57590e48000000000020921859d45268000000000000000b0e6c948

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6951` pass. -/
theorem node6951_first : firstCheck 6951 node6951 = true := by
  cega

/-- The fields `13` to `24` of the node `6951` pass. -/
theorem node6951_second : fieldsCheck 13 12 6951 node6951 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
