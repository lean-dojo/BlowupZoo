/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0365
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3016` to `3023` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3016` to `3023`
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

* `node3016` to `node3023`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3016_first`, `_second` to `node3023_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3016`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3016 : ℕ :=
  consChunk 288 0x8000000000007159bd90e238800000000000afce3b8e2bf07fffffffffffa968d808ccbb <|
  consChunk 288 0x8000000000003e03a20473827fffffffffffc666617c1b017fffffffffffb066f82c44df <|
  consChunk 288 0x7fffffffffffd3d483a435a780000000000016987596bbb07fffffffffffe93ac57beae0 <|
  consChunk 288 0x8000000000000db6b14baeb77fffffffffffe02cad27403780000000000008c0d3ec3ac5 <|
  consChunk 288 0x7fffffffffffe690d06201397ffffffffffff66a160508997ffffffffffffbe650a45c28 <|
  consChunk 288 0x80000000000008f06789bf9b80000000000008e23e23d8597ffffffffffffbc063ae1f10 <|
  consChunk 288 0x80000000000000757654cd9b8000000000000fffc0a5dfad7ffffffffffffb817d4ff9d4 <|
  consChunk 288 0x7ffffffffffff8c08151f7807ffffffffffff6ee67ce79a47ffffffffffffbdb10d98b7a <|
  consChunk 288 0x80000001fc9d85f89588e19480000000dde28ac432aeb08f7ffffffffffff71e51c63846 <|
  consChunk 288 0x80000000472011c7a78f5c188000000047e7d79bf349668380000000b71537b72a273290 <|
  consChunk 288 0x8000000002b7b74da26b0a1080000000181d5fd4b73a67bf800000001eb2c542039c3b6b <|
  consChunk 288 0x80000000064fb08dff6afffb800000000804867d8e329806800000000d509b520e03fbac <|
  consChunk 288 0x8000000000fb30fefabf0bfe80000000032ae89afdbc87338000000000419e9cbf111602 <|
  consChunk 288 0x800000000152305e1a1c55ac800000000045b92ff90d9f0e8000000002c84540655ac3f2 <|
  consChunk 288 0x80000000014b63d97f69281780000000005f22903f626a5c8000000000588c2022e3b6a9 <|
  consChunk 288 0x80000000001719f1b10b26e580000000009a8f5c291cf90c800000000068a7fc3eff12bf <|
  consChunk 288 0x8000000000001697aa55d662800000000015a7aea00a54fd8000000000893d92fef823e1 <|
  0x800000000009f34f0327fb7180000000000afaac1feff74a80000000000000040744629e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3016` pass. -/
theorem node3016_first : firstCheck 3016 node3016 = true := by
  cega

/-- The fields `13` to `24` of the node `3016` pass. -/
theorem node3016_second : fieldsCheck 13 12 3016 node3016 = true := by
  cega

/-- The stored value of the node `3017`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3017 : ℕ :=
  consChunk 288 0x8000000000006d047c630e58800000000000a8cd434c0ca37fffffffffffb21472fd190b <|
  consChunk 288 0x8000000000003dc19dbb5ed47fffffffffffca2361907dba7fffffffffffb1b45d2d0f12 <|
  consChunk 288 0x7fffffffffffd4123f7e305780000000000017180250c9117fffffffffffec0c1d8a5aa0 <|
  consChunk 288 0x8000000000000ef66a16f6ba7fffffffffffe0bc66eac81a800000000000073bffb0a4ba <|
  consChunk 288 0x7fffffffffffe6b3e5e8363b7ffffffffffff66dd2d9376b7ffffffffffffa4339a2b589 <|
  consChunk 288 0x80000000000009c672bc4aeb80000000000008ca4f037d6a7ffffffffffffabdb9350621 <|
  consChunk 288 0x80000000000001663a524e438000000000000fab4d09c6f27ffffffffffffb8090f72dfe <|
  consChunk 288 0x7ffffffffffff92741fe990f7ffffffffffff607b7c794ba7ffffffffffffbeac984fc56 <|
  consChunk 288 0x8000000218fe38e65e4d394480000000ebbae2ae0b53bf737ffffffffffff666af169fec <|
  consChunk 288 0x800000004ae55e7270154c29800000004b8c85a2c0cdd34780000000c009523bb524c811 <|
  consChunk 288 0x8000000002e04b6e89546649800000001966041425b5efb38000000020361f240136e233 <|
  consChunk 288 0x80000000069af97126f62cce80000000087327800a70c850800000000df759a605f7d5e8 <|
  consChunk 288 0x800000000108a5d2a400d027800000000355f122d4c3fad9800000000046d20f61dd2471 <|
  consChunk 288 0x80000000016430d7e70b1e6a80000000004944aba32747228000000002ea9abcae71f33a <|
  consChunk 288 0x80000000015b0ad348ee8c5b8000000000642478911c7ec480000000005d16191fb4416f <|
  consChunk 288 0x800000000018c951015aaaaa8000000000a26362849d781880000000006cc4602b1ba8a8 <|
  consChunk 288 0x800000000000177db4cb4ce08000000000172079077f025880000000008feef74303f232 <|
  0x80000000000a3476b6e5d13d80000000000b3ce2dbc4d844800000000000000422ff1a3e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3017` pass. -/
theorem node3017_first : firstCheck 3017 node3017 = true := by
  cega

/-- The fields `13` to `24` of the node `3017` pass. -/
theorem node3017_second : fieldsCheck 13 12 3017 node3017 = true := by
  cega

/-- The stored value of the node `3018`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3018 : ℕ :=
  consChunk 288 0x8000000000006727d891a6a08000000000009f2d094260e27fffffffffffbcd38f8940a1 <|
  consChunk 288 0x8000000000003cf531105ebd7fffffffffffcee8f86fb94a7fffffffffffb3e24a12c951 <|
  consChunk 288 0x7fffffffffffd4aface4aa378000000000001777c47b3fbe7fffffffffffef7df3fb9297 <|
  consChunk 288 0x80000000000010420de62c0f7fffffffffffe198feb5407f800000000000056189eddda9 <|
  consChunk 288 0x7fffffffffffe70864cb5cd27ffffffffffff688b236b77e7ffffffffffff86392a093a8 <|
  consChunk 288 0x8000000000000aae957af87e8000000000000897a0a9217f7ffffffffffff9a023f1c3a7 <|
  consChunk 288 0x8000000000000274c146c9d28000000000000f304f3a3b347ffffffffffffb8c27cfe285 <|
  consChunk 288 0x7ffffffffffff9a8b1613c4c7ffffffffffff51323c604697ffffffffffffc0a76364d9a <|
  consChunk 288 0x8000000237a188386580265280000000fae218b4a034b8377ffffffffffff5a48b1c876e <|
  consChunk 288 0x800000004ef5bcb653527505800000004f72060035381cfe80000000c99a74bcc1d83991 <|
  consChunk 288 0x80000000030baf021a04b145800000001ac97f3bef5bbc768000000021d1f74b4784d445 <|
  consChunk 288 0x8000000006eafb4e7126f9988000000008eac81d6ce946e4800000000ea873f0612f83c4 <|
  consChunk 288 0x8000000001170a9260341205800000000384d02371fb7ce980000000004c934ab03b1787 <|
  consChunk 288 0x800000000177816c05bc70a680000000004d45980c9f143380000000030eebaebb3c549b <|
  consChunk 288 0x80000000016ba7036c94ca1a800000000069837391e5dca08000000000620741cb31ca08 <|
  consChunk 288 0x80000000001ab15305d75c9e8000000000aace3b93859baa80000000007156bacb3fff7f <|
  consChunk 288 0x8000000000001869d856fbf5800000000018c2efe1ce49658000000000971e18b8db0033 <|
  0x80000000000a74e01345da0280000000000b7e929975bce480000000000000043f64899d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3018` pass. -/
theorem node3018_first : firstCheck 3018 node3018 = true := by
  cega

/-- The fields `13` to `24` of the node `3018` pass. -/
theorem node3018_second : fieldsCheck 13 12 3018 node3018 = true := by
  cega

/-- The stored value of the node `3019`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3019 : ℕ :=
  consChunk 288 0x8000000000005f8adff0e7a48000000000009289c485d6377fffffffffffc9ece9416dd6 <|
  consChunk 288 0x8000000000003b8710cf6f9b7fffffffffffd4dbd7ee80427fffffffffffb714a9bc9148 <|
  consChunk 288 0x7fffffffffffd5bc81a8693e80000000000017b0dcce018b7ffffffffffff3a55d55b0e7 <|
  consChunk 288 0x80000000000011980e3dc42e7fffffffffffe2cdb67fc6798000000000000325e38a9f71 <|
  consChunk 288 0x7fffffffffffe795e7d17cc97ffffffffffff6bedb69feef7ffffffffffff6408f89c4b2 <|
  consChunk 288 0x8000000000000baa35e97369800000000000084573d178c67ffffffffffff865bae7d341 <|
  consChunk 288 0x80000000000003a365e0c6a68000000000000e8988b145f77ffffffffffffba6b1b46837 <|
  consChunk 288 0x7ffffffffffffa4816eb47df7ffffffffffff410abcf19f07ffffffffffffc3d1f7364c0 <|
  consChunk 288 0x8000000258d4587111b1eb22800000010b876459a26153a77ffffffffffff4d7c2a836f9 <|
  consChunk 288 0x80000000535b8150a0fcc2238000000053a0950f713628c580000000d3ddb6263a6e1e71 <|
  consChunk 288 0x80000000033a29ff00137cc8800000001c4b93566b55667c8000000023894596af62845a <|
  consChunk 288 0x800000000740649fa3f9405c80000000096c9cb6af7e4be3800000000f6536276107501d <|
  consChunk 288 0x8000000001267aef74b5f2738000000003b80d8fc7533c50800000000052e989ade123e0 <|
  consChunk 288 0x80000000018c4a14f5bfe3f1800000000051cd4639858f588000000003357d1df6b3147e <|
  consChunk 288 0x80000000017d5e2f3b11981b80000000006f49ff741f1a8d8000000000676ba26dcad5eb <|
  consChunk 288 0x80000000001cd5cdd41079708000000000b3e1cadf3e9c01800000000076734bf0ec7857 <|
  consChunk 288 0x800000000000195bdae9945580000000001a91c9cfd629da80000000009edebd17ac0b75 <|
  0x80000000000ab4300a5d40e080000000000bbf6341a9c42880000000000000045c72ac73

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3019` pass. -/
theorem node3019_first : firstCheck 3019 node3019 = true := by
  cega

/-- The fields `13` to `24` of the node `3019` pass. -/
theorem node3019_second : fieldsCheck 13 12 3019 node3019 = true := by
  cega

/-- The stored value of the node `3020`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3020 : ℕ :=
  consChunk 288 0x80000000000055eef865f1dd8000000000008275cd7b06357fffffffffffd9ad8c5d2eba <|
  consChunk 288 0x800000000000395d6d0938dd7fffffffffffdc24302bdfdd7fffffffffffbb732aae641e <|
  consChunk 288 0x7fffffffffffd74a1c4a62aa80000000000017bb935f16567ffffffffffff8995b77cd5c <|
  consChunk 288 0x80000000000012f66eddf2197fffffffffffe466e10db2d9800000000000007c6210f83d <|
  consChunk 288 0x7fffffffffffe864c48495f47ffffffffffff714f01f58dd7ffffffffffff3d2d67ca191 <|
  consChunk 288 0x8000000000000cbacf1687a880000000000007ce7b2dddf57ffffffffffff70c8e1821c3 <|
  consChunk 288 0x80000000000004f491c0b4968000000000000db14a55650c7ffffffffffffbd2ec334d82 <|
  consChunk 288 0x7ffffffffffffb08faef29cd7ffffffffffff30075c57bff7ffffffffffffc862fc421dd <|
  consChunk 288 0x800000027cf1cdb49c3d91c0800000011de20522f7f42c8c7ffffffffffff40044724c49 <|
  consChunk 288 0x800000005822f38beabbb5e780000000582219795865aabd80000000deec7c16b52ee71c <|
  consChunk 288 0x80000000036c11fa99799e9d800000001df0b0e8800d45b680000000255fa654806908ab <|
  consChunk 288 0x80000000079c0ae3cfd302da8000000009fa1037122b94b380000000102f35f585fd613c <|
  consChunk 288 0x800000000137181edd7ba6328000000003f047264be23214800000000059db56639a28b4 <|
  consChunk 288 0x8000000001a2ba79ccaf653c800000000056eee875126bc680000000035ea47bbe81ad43 <|
  consChunk 288 0x8000000001905e93e52d6dc1800000000075849a1587b5c480000000006d50b707af2f20 <|
  consChunk 288 0x80000000001f3a318a8f36988000000000bdb34206d22d7080000000007c30eb1b829981 <|
  consChunk 288 0x8000000000001a537a410de880000000001c8f983edc1d788000000000a7488cb79f746b <|
  0x80000000000af80edef4ae0d80000000000bfef26391d7d880000000000000047a260ec8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3020` pass. -/
theorem node3020_first : firstCheck 3020 node3020 = true := by
  cega

/-- The fields `13` to `24` of the node `3020` pass. -/
theorem node3020_second : fieldsCheck 13 12 3020 node3020 = true := by
  cega

/-- The stored value of the node `3021`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3021 : ℕ :=
  consChunk 288 0x8000000000004a0faa1ccf8d8000000000006e794b06abd77fffffffffffec68f0ed37ed <|
  consChunk 288 0x800000000000365bd41431227fffffffffffe4edcaba8ea37fffffffffffc129669a7818 <|
  consChunk 288 0x7fffffffffffd96b959bafab800000000000178f4ae954d97ffffffffffffe72ea00d88b <|
  consChunk 288 0x800000000000145ab8f3e8c37fffffffffffe671e8f464717ffffffffffffd573684e867 <|
  consChunk 288 0x7fffffffffffe97e0ffe71267ffffffffffff79012ff8e6b7ffffffffffff1127e079464 <|
  consChunk 288 0x8000000000000de1f089626c800000000000072cd371a48c7ffffffffffff592ab517675 <|
  consChunk 288 0x800000000000066ab85d28b08000000000000ca173eafb217ffffffffffffc13e79152a1 <|
  consChunk 288 0x7ffffffffffffbef266cbe197ffffffffffff1e2d32d05567ffffffffffffce97a1c1ea4 <|
  consChunk 288 0x80000002a465e2edea980a608000000132328986014593d77ffffffffffff31e13c81dc0 <|
  consChunk 288 0x800000005d5aa661d15b399b800000005d0279bccc08f50d80000000eae551d3fc6babbe <|
  consChunk 288 0x8000000003a1cd53dade51d4800000001fbe1446487ad1d08000000027597db32a2d4ee1 <|
  consChunk 288 0x8000000007fef246cee295db800000000a94cd4661012487800000001108628063d37803 <|
  consChunk 288 0x8000000001490a0fd223f5ca80000000042e338607a25bc58000000000616e727ac0ea72 <|
  consChunk 288 0x8000000001bb0b8a3805dec980000000005cbfa219342bf080000000038acb06dda8392c <|
  consChunk 288 0x8000000001a4e06c731b851180000000007c4234b020eb84800000000073c591199cc692 <|
  consChunk 288 0x800000000021e163666802c58000000000c85bd3dcd68fea800000000082a92b919d9a62 <|
  consChunk 288 0x8000000000001b506c9e34fb80000000001ebeb75a13ac588000000000b077b20f84c650 <|
  0x80000000000b4847540eee3880000000000c3cd27ea7d23f8000000000000004987b4ccf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3021` pass. -/
theorem node3021_first : firstCheck 3021 node3021 = true := by
  cega

/-- The fields `13` to `24` of the node `3021` pass. -/
theorem node3021_second : fieldsCheck 13 12 3021 node3021 = true := by
  cega

/-- The stored value of the node `3022`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3022 : ℕ :=
  consChunk 288 0x8000000000003ba2796d66dd8000000000005611fd52cb338000000000000278fe5eeafb <|
  consChunk 288 0x80000000000032631bce54097fffffffffffef681b0a88e57fffffffffffc86700017d2c <|
  consChunk 288 0x7fffffffffffdc35cdf939ff800000000000172275cb87f8800000000000054d046ce54c <|
  consChunk 288 0x80000000000015c1ee2f4ddc7fffffffffffe8fd54210beb7ffffffffffff9a7678419de <|
  consChunk 288 0x7fffffffffffeaeba152a1c37ffffffffffff835ed49d5887fffffffffffedf70d780299 <|
  consChunk 288 0x8000000000000f213d62fe7a8000000000000659fc8d271f7ffffffffffff3f623d27282 <|
  consChunk 288 0x800000000000080850e848958000000000000b53754838b47ffffffffffffc6d0b49b085 <|
  consChunk 288 0x7ffffffffffffcfea1cfc0aa7ffffffffffff0b8472ff1967ffffffffffffd6b3f92452a <|
  consChunk 288 0x80000002cfb05b02dd769e128000000148c43a0a245ce2217ffffffffffff2314b56513d <|
  consChunk 288 0x800000006313dd68106feeb080000000624ffeeb4958001580000000f7ecdea4db83a87b <|
  consChunk 288 0x8000000003dbd6fbd89754428000000021b9e67e8ac01bdf80000000297c211a84d29425 <|
  consChunk 288 0x80000000086a5658a72661ff800000000b3ec8ad7c1479e98000000011f316c3a88f3b5e <|
  consChunk 288 0x80000000015c80d89effcd43800000000472a590b761622b800000000069a7d20f19ef9f <|
  consChunk 288 0x8000000001d5816371486d64800000000063568f593e5bd18000000003ba71ab12847610 <|
  consChunk 288 0x8000000001bb27a2d22857c880000000008394bd87305a7e80000000007adafb55773281 <|
  consChunk 288 0x800000000024cd95bf931e068000000000d3f9896f5b791a800000000089f8781ead9202 <|
  consChunk 288 0x8000000000001c5261b52985800000000021213c5cb2311f8000000000ba8d885e364835 <|
  0x80000000000b98318ebf01cf80000000000c788a70b73a4a8000000000000004b76d40bc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3022` pass. -/
theorem node3022_first : firstCheck 3022 node3022 = true := by
  cega

/-- The fields `13` to `24` of the node `3022` pass. -/
theorem node3022_second : fieldsCheck 13 12 3022 node3022 = true := by
  cega

/-- The stored value of the node `3023`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3023 : ℕ :=
  consChunk 288 0x8000000000002a56d4297a8d80000000000038b32cef679a8000000000001c3df2dbd53f <|
  consChunk 288 0x8000000000002d5152baedd77ffffffffffffbc641c09cc27fffffffffffd15fb370632c <|
  consChunk 288 0x7fffffffffffdfbf7518c114800000000000166a8d43bfed8000000000000d44a4a0f7e1 <|
  consChunk 288 0x80000000000017287bf743137fffffffffffec18c332a9ab7ffffffffffff55ccf663972 <|
  consChunk 288 0x7fffffffffffecb81123de817ffffffffffff90cb317b3807fffffffffffea777f9870f5 <|
  consChunk 288 0x800000000000107a6b08aee8800000000000054ed470dada7ffffffffffff23512cb519b <|
  consChunk 288 0x80000000000009cfcf2571ea80000000000009c0519207e07ffffffffffffce219d6d13c <|
  consChunk 288 0x7ffffffffffffe3bb2738fc77fffffffffffef818cc90b0d7ffffffffffffe1034287d08 <|
  consChunk 288 0x80000002ff680f68f9c752178000000161eea7c20198cfe77ffffffffffff13a20082b58 <|
  consChunk 288 0x800000006962fdeb6858433880000000681bc58a6440f9e780000001062efd244fe8faeb <|
  consChunk 288 0x80000000041ac2eddcc1b4378000000023eb61f5477973b0800000002bce06edc36f8888 <|
  consChunk 288 0x8000000008dfb3de33cc7311800000000bfa4cfef3ea1be98000000012f22eb3937edbd1 <|
  consChunk 288 0x800000000171b65e64c6ef628000000004be901ae997848e8000000000728bb14e06823a <|
  consChunk 288 0x8000000001f26d85bfc4e66180000000006accc311aaa04c8000000003ee3561af316224 <|
  consChunk 288 0x8000000001d385ab5cfbae3b80000000008b91c1e1a5aeb4800000000082a39f90558018 <|
  consChunk 288 0x800000000028001d9fc696638000000000e0b03d203df8f68000000000923e23cc97f156 <|
  consChunk 288 0x8000000000001d5903d8d494800000000023b8e27c9f6fe28000000000c5b158b191dd3e <|
  0x80000000000be77b6164e06b80000000000cb194d71be7c78000000000000004d6f70bcf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3023` pass. -/
theorem node3023_first : firstCheck 3023 node3023 = true := by
  cega

/-- The fields `13` to `24` of the node `3023` pass. -/
theorem node3023_second : fieldsCheck 13 12 3023 node3023 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
