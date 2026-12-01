/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0799
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6488` to `6495` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6488` to `6495`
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

* `node6488` to `node6495`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6488_first`, `_second` to `node6495_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6488`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6488 : ℕ :=
  consChunk 288 0x7ffffffffffffffc1f6b63b87ffffffffffffff8c2b139298000000000000001392b9f1f <|
  consChunk 288 0x7ffffffffffffffde7ca607080000000000000023d164e1380000000000000034365edfd <|
  consChunk 288 0x800000000000000142e585247fffffffffffffff566d5da38000000000000001523d0155 <|
  consChunk 288 0x7fffffffffffffffafb948118000000000000000c23e61927fffffffffffffff2a0bc263 <|
  consChunk 288 0x80000000000000008291fc5380000000000000005cbd19557fffffffffffffff8965b45a <|
  consChunk 288 0x8000000000000000255581857fffffffffffffffa04bb0817ffffffffffffffff0118ca5 <|
  consChunk 288 0x800000000000000012a039507fffffffffffffffb3d7f3c880000000000000004457d3e6 <|
  consChunk 288 0x800000000000000038cf59d4800000000000000009e0391a80000000000000004434ae94 <|
  consChunk 288 0x80000000000d8030b37648de800000000000c1c744d6d0af7ffffffffffffffffe1d0dcc <|
  consChunk 288 0x8000000000013a875dd9bde380000000000290eacbda0a388000000000037a818774d435 <|
  consChunk 288 0x8000000000001bcad5e759108000000000006deaab0024c28000000000010911ca8ec42c <|
  consChunk 288 0x800000000000222ede0410548000000000002c54dfe96b848000000000005ff500f873d6 <|
  consChunk 288 0x8000000000000827d726199d8000000000000da53f95b32d800000000000065996bc017f <|
  consChunk 288 0x80000000000008df8ee5ade88000000000000038dd7f05d38000000000000f7aa0d44d7d <|
  consChunk 288 0x800000000000054f4a3e56538000000000000460415f9368800000000000015bb0807f0b <|
  consChunk 288 0x8000000000000019536fe594800000000000047ae50b137f800000000000004f31e6fa2d <|
  consChunk 288 0x8000000000000000138e93d180000000000000010ae4d00880000000000002f9d397d54c <|
  0x800000000000586b580269d28000000000000df2abfed51b8000000000000000286e40e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6488` pass. -/
theorem node6488_first : firstCheck 6488 node6488 = true := by
  cega

/-- The fields `13` to `24` of the node `6488` pass. -/
theorem node6488_second : fieldsCheck 13 12 6488 node6488 = true := by
  cega

/-- The stored value of the node `6489`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6489 : ℕ :=
  consChunk 288 0x7ffffffffffffffc107539d07ffffffffffffff8a687fb9c80000000000000013e4cb40e <|
  consChunk 288 0x7ffffffffffffffddfbc513a800000000000000245a92b19800000000000000350023baf <|
  consChunk 288 0x800000000000000147b35dbe7fffffffffffffff53d6e1018000000000000001573bd8d3 <|
  consChunk 288 0x7fffffffffffffffae8c38ec8000000000000000c51ea3b47fffffffffffffff26e86b80 <|
  consChunk 288 0x80000000000000008481b2fc80000000000000005e299eec7fffffffffffffff87affed0 <|
  consChunk 288 0x800000000000000025d637f77fffffffffffffff9ee000c27fffffffffffffffefcaedff <|
  consChunk 288 0x800000000000000012f2a1267fffffffffffffffb2b7e12a800000000000000045638b74 <|
  consChunk 288 0x800000000000000039abd4bd80000000000000000a0eb0718000000000000000453752de <|
  consChunk 288 0x80000000000db3e4446810bf800000000000c50325467e107ffffffffffffffffe0fc5aa <|
  consChunk 288 0x8000000000013f20509278088000000000029a9db23bafcb80000000000387b384ff879b <|
  consChunk 288 0x8000000000001c34bfc292f88000000000006f7d6c65d51c8000000000010cf0994eb685 <|
  consChunk 288 0x80000000000022aaee2921fa8000000000002cf488f706c480000000000061553dfdd804 <|
  consChunk 288 0x8000000000000847cf3084f68000000000000dd5493494ed800000000000067007f884c9 <|
  consChunk 288 0x80000000000009003d61c0c38000000000000039fe019bdd8000000000000fb2a7db3aba <|
  consChunk 288 0x80000000000005624df56f0c800000000000047161eecefd800000000000015ff25d85c1 <|
  consChunk 288 0x8000000000000019dc9cd771800000000000048b6c1c6a0f8000000000000050aef10b58 <|
  consChunk 288 0x800000000000000013de2bcc800000000000000115e6402980000000000003051bb4a1b6 <|
  0x80000000000058c23b32d13e8000000000000e0e1fa824b580000000000000002870a3eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6489` pass. -/
theorem node6489_first : firstCheck 6489 node6489 = true := by
  cega

/-- The fields `13` to `24` of the node `6489` pass. -/
theorem node6489_second : fieldsCheck 13 12 6489 node6489 = true := by
  cega

/-- The stored value of the node `6490`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6490 : ℕ :=
  consChunk 288 0x7ffffffffffffffc01240c907ffffffffffffff889d38e7b800000000000000143a641ea <|
  consChunk 288 0x7ffffffffffffffdd7735f5c80000000000000024e7a216580000000000000035cedc7a8 <|
  consChunk 288 0x80000000000000014cab6d227fffffffffffffff512d870f80000000000000015c66ef99 <|
  consChunk 288 0x7fffffffffffffffad4fb9178000000000000000c81b08647fffffffffffffff23a3e71f <|
  consChunk 288 0x800000000000000086856b3b80000000000000005f9a9d657fffffffffffffff85e50fc1 <|
  consChunk 288 0x800000000000000026627e387fffffffffffffff9d6827d67fffffffffffffffef8951e4 <|
  consChunk 288 0x80000000000000001340f2607fffffffffffffffb18acfe6800000000000000046727787 <|
  consChunk 288 0x80000000000000003a8db53580000000000000000a387c4f80000000000000004642548f <|
  consChunk 288 0x80000000000de8d21c4970af800000000000c86b114ed7bb7ffffffffffffffffe06ad31 <|
  consChunk 288 0x80000000000143ea63448b13800000000002a4a5f6bd0dcc80000000000395565fd53fe0 <|
  consChunk 288 0x8000000000001ca309cb0d1180000000000071260cd59a2a80000000000110f9a36b76c6 <|
  consChunk 288 0x800000000000232ec8fb7b5e8000000000002d9efc7781aa80000000000062c8a58dd780 <|
  consChunk 288 0x80000000000008681f1695a08000000000000e09474ad58780000000000006886c5adcbf <|
  consChunk 288 0x80000000000009229cfdc3c7800000000000003af833eb738000000000000fee70eff761 <|
  consChunk 288 0x8000000000000576c729215c8000000000000482afd01f788000000000000164ee803a1f <|
  consChunk 288 0x800000000000001a4e96e6ad800000000000049cc60a882e800000000000005205cdf22b <|
  consChunk 288 0x8000000000000000142ef28880000000000000011d30bb0f8000000000000310c77edeea <|
  0x80000000000059197db4150d8000000000000e29cd456d5780000000000000002872e75b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6490` pass. -/
theorem node6490_first : firstCheck 6490 node6490 = true := by
  cega

/-- The fields `13` to `24` of the node `6490` pass. -/
theorem node6490_second : fieldsCheck 13 12 6490 node6490 = true := by
  cega

/-- The stored value of the node `6491`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6491 : ℕ :=
  consChunk 288 0x7ffffffffffffffbf171e9507ffffffffffffff86c8d31e08000000000000001493d7d22 <|
  consChunk 288 0x7ffffffffffffffdceeaf5108000000000000002578e057d80000000000000036a2df29d <|
  consChunk 288 0x800000000000000151d170837fffffffffffffff4e6fdd0a800000000000000161c23eec <|
  consChunk 288 0x7fffffffffffffffac022b038000000000000000cb36370d7fffffffffffffff203af479 <|
  consChunk 288 0x8000000000000000889f12a1800000000000000061100c217fffffffffffffff8402abfd <|
  consChunk 288 0x800000000000000026fbbe5d7fffffffffffffff9be315707fffffffffffffffef4d8d5b <|
  consChunk 288 0x8000000000000000138a70957fffffffffffffffb04f7102800000000000000047848e8f <|
  consChunk 288 0x80000000000000003b75546280000000000000000a5cde2c800000000000000047566c54 <|
  consChunk 288 0x80000000000e1f109d4ce8fa800000000000cc02273ce2b87ffffffffffffffffe02642d <|
  consChunk 288 0x80000000000148eaa9f0a8ed800000000002af0ba58bf1af800000000003a3747dea26c1 <|
  consChunk 288 0x8000000000001d16233fa98180000000000072e70b311b9080000000000115314ca1a256 <|
  consChunk 288 0x80000000000023bb593077548000000000002e5585489be6800000000000645162d0b775 <|
  consChunk 288 0x8000000000000888c46e136a8000000000000e41b8cd67ea80000000000006a300b865ff <|
  consChunk 288 0x8000000000000946de05c942800000000000003bc5699170800000000000102e6dea8737 <|
  consChunk 288 0x800000000000058ce2cffde2800000000000049429767a8a800000000000016abe3c440f <|
  consChunk 288 0x800000000000001aa566899b80000000000004af0a2787d880000000000000532ffa5e4f <|
  consChunk 288 0x80000000000000001480ec5a80000000000000011ffad8b3800000000000031cdff2e369 <|
  0x8000000000005971255cc5dd8000000000000e45b8244e15800000000000000028750384

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6491` pass. -/
theorem node6491_first : firstCheck 6491 node6491 = true := by
  cega

/-- The fields `13` to `24` of the node `6491` pass. -/
theorem node6491_second : fieldsCheck 13 12 6491 node6491 = true := by
  cega

/-- The stored value of the node `6492`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6492 : ℕ :=
  consChunk 288 0x7ffffffffffffffbe16218df7ffffffffffffff84eb791df80000000000000014f0ecd2b <|
  consChunk 288 0x7ffffffffffffffdc625d08e800000000000000260e1f21e800000000000000377bfc7a3 <|
  consChunk 288 0x8000000000000001572309437fffffffffffffff4b9eb9cb8000000000000001674b4124 <|
  consChunk 288 0x7fffffffffffffffaaa4a9fb8000000000000000ce6e7c5f7fffffffffffffff1cafb46b <|
  consChunk 288 0x80000000000000008acd698f8000000000000000628a088d7fffffffffffffff820a5095 <|
  consChunk 288 0x800000000000000027a0fba47fffffffffffffff9a5175c47fffffffffffffffef1700a3 <|
  consChunk 288 0x800000000000000013cfa8a97fffffffffffffffaf06a1fe80000000000000004899e689 <|
  consChunk 288 0x80000000000000003c627c9780000000000000000a7c63458000000000000000487326ce <|
  consChunk 288 0x80000000000e5695b0f9fb3b800000000000cfc454aa690e7ffffffffffffffffe027a1a <|
  consChunk 288 0x8000000000014e1e344de2f8800000000002b9ca4d43c7aa800000000003b20816985adc <|
  consChunk 288 0x8000000000001d8dc864ebb280000000000074beee376b32800000000001199504b731f2 <|
  consChunk 288 0x80000000000024501071c4438000000000002f175a05254480000000000065ee27c549a5 <|
  consChunk 288 0x80000000000008a9c2e977c58000000000000e7e5115da3080000000000006bf9d555586 <|
  consChunk 288 0x800000000000096ce39247df800000000000003c69e62c298000000000001072582c161e <|
  consChunk 288 0x80000000000005a484414dd980000000000004a5d100d77980000000000001715248868e <|
  consChunk 288 0x800000000000001ae3a860ed80000000000004c22aac3328800000000000005432059f8a <|
  consChunk 288 0x800000000000000014d41da580000000000000011eba7c2980000000000003295f91b6ad <|
  0x80000000000059c904435d598000000000000e61cfe35fba80000000000000002877282e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6492` pass. -/
theorem node6492_first : firstCheck 6492 node6492 = true := by
  cega

/-- The fields `13` to `24` of the node `6492` pass. -/
theorem node6492_second : fieldsCheck 13 12 6492 node6492 = true := by
  cega

/-- The stored value of the node `6493`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6493 : ℕ :=
  consChunk 288 0x7ffffffffffffffbd10063d27ffffffffffffff8305e0a828000000000000001550e8514 <|
  consChunk 288 0x7ffffffffffffffdbd2d70ca80000000000000026a6be35480000000000000038598a373 <|
  consChunk 288 0x80000000000000015c9837397fffffffffffffff48bd101e80000000000000016cf9731b <|
  consChunk 288 0x7fffffffffffffffa93ad3298000000000000000d1be20ab7fffffffffffffff19093e75 <|
  consChunk 288 0x80000000000000008d0c426180000000000000006408d3f77fffffffffffffff8000e94e <|
  consChunk 288 0x8000000000000000284f01d47fffffffffffffff98b58ebb7fffffffffffffffeee3b405 <|
  consChunk 288 0x8000000000000000141257bf7fffffffffffffffadb3417a800000000000000049b2b353 <|
  consChunk 288 0x80000000000000003d54754680000000000000000a98cb1480000000000000004996fbf3 <|
  consChunk 288 0x80000000000e8f390d26ab55800000000000d3a7300cba247ffffffffffffffffe0582a4 <|
  consChunk 288 0x800000000001537aa2258fc6800000000002c4d1e53e72b5800000000003c0fc6171a464 <|
  consChunk 288 0x8000000000001e090fd464ac80000000000076a88c67272e8000000000011e1bc7eb5d4d <|
  consChunk 288 0x80000000000024eb01bde77a8000000000002fe1c2604c5a800000000000679a6c8a0503 <|
  consChunk 288 0x80000000000008cb240017d98000000000000ebe05b90c1080000000000006ddbd23cae8 <|
  consChunk 288 0x8000000000000994492bf241800000000000003cf3ed2b4180000000000010b93dae6be6 <|
  consChunk 288 0x80000000000005bd4a7e034e80000000000004b7ac123024800000000000017875383478 <|
  consChunk 288 0x800000000000001b11efb29a80000000000004d5f7808f2980000000000000551a999885 <|
  consChunk 288 0x800000000000000015288ae080000000000000011af6923e8000000000000336339f8d73 <|
  0x8000000000005a210674cf738000000000000e7e0d8307ea8000000000000000287969cb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6493` pass. -/
theorem node6493_first : firstCheck 6493 node6493 = true := by
  cega

/-- The fields `13` to `24` of the node `6493` pass. -/
theorem node6493_second : fieldsCheck 13 12 6493 node6493 = true := by
  cega

/-- The stored value of the node `6494`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6494 : ℕ :=
  consChunk 288 0x7ffffffffffffffbc05e75057ffffffffffffff81191fee980000000000000015b2b6601 <|
  consChunk 288 0x7ffffffffffffffdb41003898000000000000002741ce50a800000000000000393a88f1c <|
  consChunk 288 0x8000000000000001622512037fffffffffffffff45cf498d800000000000000172c028ee <|
  consChunk 288 0x7fffffffffffffffa7ca008f8000000000000000d51ca1d47fffffffffffffff15521c9c <|
  consChunk 288 0x80000000000000008f55668d8000000000000000658cc9877fffffffffffffff7dedc4a3 <|
  consChunk 288 0x80000000000000002901122f7fffffffffffffff9712c27a7fffffffffffffffeeb0c0b0 <|
  consChunk 288 0x800000000000000014550edf7fffffffffffffffac59925480000000000000004acf3e78 <|
  consChunk 288 0x80000000000000003e4a2bfa80000000000000000ab4aa0780000000000000004abfa3a9 <|
  consChunk 288 0x80000000000ec8bd0c853a1e800000000000d79c23b2bf5d7ffffffffffffffffe0961d8 <|
  consChunk 288 0x80000000000158f04e2e0b6e800000000002d00a31f23bc3800000000003d031fe2655ae <|
  consChunk 288 0x8000000000001e869b5c5818800000000000789c1bc2731280000000000122b8007fa795 <|
  consChunk 288 0x800000000000258945eed17580000000000030b0a485183d800000000000694f5deb638d <|
  consChunk 288 0x80000000000008ecf54170f28000000000000eff43ed686b80000000000006fc985c7382 <|
  consChunk 288 0x80000000000009bc77864341800000000000003d785d11158000000000001101b22f7356 <|
  consChunk 288 0x80000000000005d6a3bc8d5b80000000000004c9c2cdf58f800000000000017fd5899f28 <|
  consChunk 288 0x800000000000001b3ca6ef8180000000000004ea282e42418000000000000055ff189836 <|
  consChunk 288 0x8000000000000000157e3897800000000000000116bbc9478000000000000343401d9465 <|
  0x8000000000005a7927afdcf88000000000000e9a7011ada78000000000000000287bcb34

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6494` pass. -/
theorem node6494_first : firstCheck 6494 node6494 = true := by
  cega

/-- The fields `13` to `24` of the node `6494` pass. -/
theorem node6494_second : fieldsCheck 13 12 6494 node6494 = true := by
  cega

/-- The stored value of the node `6495`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6495 : ℕ :=
  consChunk 288 0x7ffffffffffffffbaf8fe6237ffffffffffffff7f266d1b5800000000000000161526549 <|
  consChunk 288 0x7ffffffffffffffdaadd436f80000000000000027de460668000000000000003a1ddd037 <|
  consChunk 288 0x800000000000000167bc65397fffffffffffffff42da4c2b800000000000000178915436 <|
  consChunk 288 0x7fffffffffffffffa6581f298000000000000000d8808f397fffffffffffffff1195ff2c <|
  consChunk 288 0x800000000000000091a1f1e4800000000000000067164e6b7fffffffffffffff7bd8fd5a <|
  consChunk 288 0x800000000000000029b1e9c77fffffffffffffff956cd1787fffffffffffffffee7aefc8 <|
  consChunk 288 0x8000000000000000149aa6a07fffffffffffffffaafe4dfd80000000000000004befda18 <|
  consChunk 288 0x80000000000000003f4271b780000000000000000ad2dbfb80000000000000004bea95ed <|
  consChunk 288 0x80000000000f02dc50fbb48e800000000000db9382150d5b7ffffffffffffffffe0bc018 <|
  consChunk 288 0x8000000000015e6da5471c25800000000002db57fd646f51800000000003df85b7e48a6b <|
  consChunk 288 0x8000000000001f04e3179e638000000000007a90d79d7b8d800000000001275a6d92b9bf <|
  consChunk 288 0x8000000000002627988574c9800000000000317f61b5d9f38000000000006b054f82b445 <|
  consChunk 288 0x800000000000090f45acaaa78000000000000f4044a0f19b800000000000071b4e194fbb <|
  consChunk 288 0x80000000000009e4c479ad48800000000000003e0de4a4cf800000000000114a1bdb2fb9 <|
  consChunk 288 0x80000000000005efebe801f580000000000004dc1e2e2b7e800000000000018716241110 <|
  consChunk 288 0x800000000000001b7126493e80000000000004fe6b20f3cb8000000000000056f6cb8c57 <|
  consChunk 288 0x800000000000000015d52b6b80000000000000011401012c800000000000035065b5a0ad <|
  0x8000000000005ad16f159a9d8000000000000eb6f9c8c5218000000000000000287e4686

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6495` pass. -/
theorem node6495_first : firstCheck 6495 node6495 = true := by
  cega

/-- The fields `13` to `24` of the node `6495` pass. -/
theorem node6495_second : fieldsCheck 13 12 6495 node6495 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
