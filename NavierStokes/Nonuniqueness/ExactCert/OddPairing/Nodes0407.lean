/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0395
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3256` to `3263` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3256` to `3263`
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

* `node3256` to `node3263`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3256_first`, `_second` to `node3263_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3256`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3256 : ℕ :=
  consChunk 288 0x7fffffffffffff99943e3e33800000000000047664d6f3e77ffffffffffff5e5b0065c94 <|
  consChunk 288 0x8000000000000044316b4eef7ffffffffffffeecd3f5f6c8800000000000011b7dbcd240 <|
  consChunk 288 0x7ffffffffffffee031fa41ce80000000000000223c34b92f80000000000001265db70730 <|
  consChunk 288 0x80000000000000949ab2761980000000000000aa9df9adf37fffffffffffffb135af8863 <|
  consChunk 288 0x7fffffffffffffb336d83b1a7fffffffffffffcfe31dad128000000000000055db72125f <|
  consChunk 288 0x7fffffffffffffff10449bfb7ffffffffffffee47aec15a98000000000000037a9f2dbd6 <|
  consChunk 288 0x800000000000001ddb513c5d80000000000000ae7e4636877fffffffffffff5164989729 <|
  consChunk 288 0x800000000000001011140d688000000000000036b2e68ced8000000000000089bcc889d7 <|
  consChunk 288 0x80000002d65686367f072775800000028eb6b5e8891b5cc1800000000000009731784e83 <|
  consChunk 288 0x800000004bfef844c60abdba800000006630b0c92bc1737c8000000102c8fd0919f27378 <|
  consChunk 288 0x8000000003ce65edae75adf780000000168fb3462ec378dd800000003b7337c5f84eeab8 <|
  consChunk 288 0x8000000004177ff96c795f06800000000eab969ec37b7e058000000012b15fd99b5a1a8e <|
  consChunk 288 0x8000000001dae6a659bf384c8000000004c8edbb6a3e84df8000000001118c648f50f1a2 <|
  consChunk 288 0x8000000001fd8d58a333a2a9800000000033239a225969f58000000002dc62ff70bbfbcf <|
  consChunk 288 0x80000000012e38e47b1ed7848000000001b21095ef2ca0ba800000000039ea748c085819 <|
  consChunk 288 0x8000000000350bb9b19bd3228000000000d8f4e6b36049cd800000000035cd25cb122773 <|
  consChunk 288 0x80000000000001974a5845c1800000000053fd21af21fd2a8000000000d151129be07a40 <|
  0x800000000008af8b58667cbc800000000008cded999f30a08000000000000000d6e4acfa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3256` pass. -/
theorem node3256_first : firstCheck 3256 node3256 = true := by
  cega

/-- The fields `13` to `24` of the node `3256` pass. -/
theorem node3256_second : fieldsCheck 13 12 3256 node3256 = true := by
  cega

/-- The stored value of the node `3257`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3257 : ℕ :=
  consChunk 288 0x7fffffffffffff776b067d0b800000000000050b2666e76a7ffffffffffff589292519b2 <|
  consChunk 288 0x800000000000002de4b5b83a7ffffffffffffec45510a257800000000000012c8c6e6c7b <|
  consChunk 288 0x7ffffffffffffed46def64a3800000000000002b5b9d05788000000000000124c4b8e9aa <|
  consChunk 288 0x80000000000000928050727b80000000000000a16d0043307fffffffffffffa447e15a9c <|
  consChunk 288 0x7fffffffffffffb64243261b7fffffffffffffd326e074ad8000000000000058ba5e54ca <|
  consChunk 288 0x7ffffffffffffffd1242b28e7ffffffffffffeeae696c548800000000000003edc2676ce <|
  consChunk 288 0x8000000000000016fe96b99980000000000000ade1b8961b7fffffffffffff5c7743b254 <|
  consChunk 288 0x800000000000001756764c19800000000000003368bad2138000000000000081e5c60f42 <|
  consChunk 288 0x80000002d03cde4e01eb8482800000028dc4c928db799923800000000000008dc8d52174 <|
  consChunk 288 0x800000004b235c3a85e49b83800000006484508c8e50b5e280000000fdce64f24a1db923 <|
  consChunk 288 0x8000000003bd89586368550480000000164cdb8cf3070c50800000003a453f79f836fd2c <|
  consChunk 288 0x80000000040ed8605ada38c2800000000e624e2317e8d70780000000126fb43eb78f0187 <|
  consChunk 288 0x8000000001d32a0e8e569ea98000000004b309ed9d7caba880000000010c516950900826 <|
  consChunk 288 0x8000000001f6b7d4b00a4d478000000000343f62b7b8032c8000000002d0b2f3136ead51 <|
  consChunk 288 0x800000000128a7e11b55e5758000000001abcb37a38acd93800000000039fa02e58d41e4 <|
  consChunk 288 0x8000000000351b15443e630d8000000000d7365e15a6e1a6800000000034b12d29e858b2 <|
  consChunk 288 0x800000000000018c2207c0e58000000000530dad802334ce8000000000cc21c0372ce602 <|
  0x800000000008b351c76064a2800000000008d1d8de918d878000000000000000d29d3993

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3257` pass. -/
theorem node3257_first : firstCheck 3257 node3257 = true := by
  cega

/-- The fields `13` to `24` of the node `3257` pass. -/
theorem node3257_second : fieldsCheck 13 12 3257 node3257 = true := by
  cega

/-- The stored value of the node `3258`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3258 : ℕ :=
  consChunk 288 0x7fffffffffffff5f64e8b28680000000000005a65934e48c7ffffffffffff52a0be2e3a8 <|
  consChunk 288 0x800000000000001cf630fc377ffffffffffffe98d561135080000000000001383203d6ed <|
  consChunk 288 0x7ffffffffffffec67b92527e8000000000000035436ae290800000000000012190ea1cc4 <|
  consChunk 288 0x8000000000000091086e6dc3800000000000009837c583767fffffffffffff9a06a7d4c9 <|
  consChunk 288 0x7fffffffffffffb8480d6f317fffffffffffffd5ac1caae5800000000000005d1adea105 <|
  consChunk 288 0x7ffffffffffffffb566525547ffffffffffffef1bad436508000000000000045f433fd3e <|
  consChunk 288 0x8000000000000010abcd7cb580000000000000ae1eac3a547fffffffffffff66bb9335a4 <|
  consChunk 288 0x800000000000001dfd7e625a800000000000002fb4db56c98000000000000079c001e2c9 <|
  consChunk 288 0x80000002ca9d508a6c210e49800000028d010206327dfbd38000000000000084d928f3cd <|
  consChunk 288 0x800000004a5a6bfe78649a0f8000000062f5f3cf0eb3ee5280000000f92a8f6f463339b1 <|
  consChunk 288 0x8000000003adde2b6ee7900880000000160f822bcf1894bd80000000392ac1860cdc164a <|
  consChunk 288 0x8000000004070eabd06e1667800000000e1cdedf58f23fff800000001233c45ff7715e7c <|
  consChunk 288 0x8000000001cbff81078d075180000000049ee1a6ec5cc6708000000001079a759c1a24fb <|
  consChunk 288 0x8000000001f0700954dbd4048000000000354dd230dbf3728000000002c584c302437174 <|
  consChunk 288 0x8000000001239825ae860a8d8000000001a5e0dc1d6c894380000000003a148f9c2e9076 <|
  consChunk 288 0x8000000000353b017c6863568000000000d5950f7a6963838000000000338b14c531cf79 <|
  consChunk 288 0x800000000000018149b63d8880000000005206ece77edcc18000000000c74585161bea31 <|
  0x800000000008b67e808a8857800000000008d52886d1a5a58000000000000000ce630f88

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3258` pass. -/
theorem node3258_first : firstCheck 3258 node3258 = true := by
  cega

/-- The fields `13` to `24` of the node `3258` pass. -/
theorem node3258_second : fieldsCheck 13 12 3258 node3258 = true := by
  cega

/-- The stored value of the node `3259`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3259 : ℕ :=
  consChunk 288 0x7fffffffffffff50885740448000000000000646b19a59007ffffffffffff4c904f41ba0 <|
  consChunk 288 0x8000000000000010eed772ef7ffffffffffffe6ad85c5f94800000000000013f0108c757 <|
  consChunk 288 0x7ffffffffffffeb6a9039db4800000000000003fd0011dd2800000000000011cfcf93c3b <|
  consChunk 288 0x80000000000000901784d3a7800000000000008f132d7de27fffffffffffff924056de41 <|
  consChunk 288 0x7fffffffffffffb9580465bb7fffffffffffffd7870870298000000000000062d118a7f5 <|
  consChunk 288 0x7ffffffffffffff9e4472a4a7ffffffffffffef8e586eb9f800000000000004ceba48469 <|
  consChunk 288 0x800000000000000ae2c0c1c680000000000000af19bc9c5d7fffffffffffff703fc95df5 <|
  consChunk 288 0x8000000000000024170c98e0800000000000002ba4d64b55800000000000007151c39ec5 <|
  consChunk 288 0x80000002c56e79fe65000183800000028c68805fa4ffe7eb800000000000007c661f9785 <|
  consChunk 288 0x8000000049a2bd944b14931c800000006183dbc35d53edf980000000f4d8a05eba815959 <|
  consChunk 288 0x80000000039f4b82e9fbd2618000000015d75228b7df5fad800000003822be5ce3838c82 <|
  consChunk 288 0x8000000004001682dd11e14e800000000ddb2087d59c31568000000011fd2034032681cd <|
  consChunk 288 0x8000000001c55e48cfaeb6b780000000048c5691ab9f8af48000000001035bd80453d7f1 <|
  consChunk 288 0x8000000001eaad3f9ced34938000000000364dcc4ef7e8fc8000000002bad5725aec397e <|
  consChunk 288 0x80000000011efe2f4cf06e3e8000000001a04d5eaaa3c07780000000003a3b04415ed571 <|
  consChunk 288 0x800000000035689db615fe228000000000d40fa5551d457f8000000000325cf3d569c988 <|
  consChunk 288 0x8000000000000176bf5ab10c800000000050ead4b1644dd38000000000c2b85cebdcd5a2 <|
  0x800000000008b91a005ecdea800000000008d7e43c90d7948000000000000000ca3685d8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3259` pass. -/
theorem node3259_first : firstCheck 3259 node3259 = true := by
  cega

/-- The fields `13` to `24` of the node `3259` pass. -/
theorem node3259_second : fieldsCheck 13 12 3259 node3259 = true := by
  cega

/-- The stored value of the node `3260`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3260 : ℕ :=
  consChunk 288 0x7fffffffffffff49eb55bfe680000000000006eafdc887ea7ffffffffffff466b36d9140 <|
  consChunk 288 0x80000000000000095de6dc597ffffffffffffe3ad866920d800000000000014182b7cb39 <|
  consChunk 288 0x7ffffffffffffea53ff10851800000000000004ae0317c3e80000000000001173f9b8e83 <|
  consChunk 288 0x800000000000008f93c7f98e80000000000000861235b7ce7fffffffffffff8cc51c2604 <|
  consChunk 288 0x7fffffffffffffb981cbb9b97fffffffffffffd8ca48341f8000000000000069b2ee8e47 <|
  consChunk 288 0x7ffffffffffffff8c28944e27fffffffffffff00562e39ec8000000000000053bcada673 <|
  consChunk 288 0x8000000000000005a23f1b6c80000000000000b0b85f307b7fffffffffffff7911369ca2 <|
  consChunk 288 0x8000000000000029b27ebe4f800000000000002745a09e588000000000000068a10f800d <|
  consChunk 288 0x80000002c0a79d51eed9b2d6800000028bf896ebfdc08ae1800000000000007472c7f923 <|
  consChunk 288 0x8000000048fafe7227d9a48480000000602c63c36044fd4380000000f0d4001f27aa4828 <|
  consChunk 288 0x800000000391ba251970c1c78000000015a3fc450649ed2880000000372c42ebf046359e <|
  consChunk 288 0x8000000003f9e498d407aa92800000000d9cecad393c086b8000000011cb5dfb6bf71e98 <|
  consChunk 288 0x8000000001bf3e3c8341b4ee80000000047b4b4c9b4c80388000000000ff8adaf3138941 <|
  consChunk 288 0x8000000001e5675f65c654408000000000373e525ced5b3d8000000002b0a242b8b17b33 <|
  consChunk 288 0x80000000011acebec2ad82ac80000000019b0cce38947b9680000000003a6e654db06ffd <|
  consChunk 288 0x800000000035a112093294c48000000000d2a4ffe720121a80000000003128d83327ffb3 <|
  consChunk 288 0x800000000000016c80f4c62880000000004fbb6ebca65e068000000000be7693aebb4ebd <|
  0x800000000008bb3a019085ff800000000008da22f03e360f8000000000000000c617f54c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3260` pass. -/
theorem node3260_first : firstCheck 3260 node3260 = true := by
  cega

/-- The fields `13` to `24` of the node `3260` pass. -/
theorem node3260_second : fieldsCheck 13 12 3260 node3260 = true := by
  cega

/-- The stored value of the node `3261`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3261 : ℕ :=
  consChunk 288 0x7fffffffffffff4ab3b0c77b80000000000007922543f2d07ffffffffffff403a89381b5 <|
  consChunk 288 0x8000000000000005d9603cdb7ffffffffffffe094678626a8000000000000140369734ac <|
  consChunk 288 0x7ffffffffffffe92851da7268000000000000056555c816880000000000001108b17e006 <|
  consChunk 288 0x800000000000008f6563d91c800000000000007d45a124df7fffffffffffff89677de9f5 <|
  consChunk 288 0x7fffffffffffffb8d48bf3f37fffffffffffffd9870855b28000000000000071985dc900 <|
  consChunk 288 0x7ffffffffffffff7f69d9cd17fffffffffffff07fdf98d12800000000000005a62043e4b <|
  consChunk 288 0x8000000000000000e84fc84280000000000000b2e126d2997fffffffffffff813c48eaa7 <|
  consChunk 288 0x800000000000002eddb159948000000000000022a3b3ba49800000000000005fb3951704 <|
  consChunk 288 0x80000002bc4099434ce41371800000028baec8c30b06047d800000000000006d017a0aa9 <|
  consChunk 288 0x800000004861f21888b2f206800000005eedff8d59debbd180000000ed1857d7b7d2f244 <|
  consChunk 288 0x800000000385146b0a4cf622800000001575367abb0d5eeb80000000364667e5788dcb51 <|
  consChunk 288 0x8000000003f46e8bf8b6e1f9800000000d621e8e7ec8a6a980000000119e19f37a162ac1 <|
  consChunk 288 0x8000000001b997b706643dbf80000000046ba36b462fab8d8000000000fc1db358b952f4 <|
  consChunk 288 0x8000000001e096e0d483e7118000000000381e838f4c8b658000000002a6e8a7022f60d7 <|
  consChunk 288 0x800000000116fee2b6dbca8e8000000001961b6ab8c2e44a80000000003aafc7c163e370 <|
  consChunk 288 0x800000000035e19480807e608000000000d1542e52161fcc80000000002ff0c2c4f7370d <|
  consChunk 288 0x80000000000001628c8cfd5e80000000004e7ad4f84b6e718000000000ba7cbde839c99d <|
  0x800000000008bcd53199658d800000000008dbdba314ab3d8000000000000000c23534e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3261` pass. -/
theorem node3261_first : firstCheck 3261 node3261 = true := by
  cega

/-- The fields `13` to `24` of the node `3261` pass. -/
theorem node3261_second : fieldsCheck 13 12 3261 node3261 = true := by
  cega

/-- The stored value of the node `3262`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3262 : ℕ :=
  consChunk 288 0x7fffffffffffff52174d4e4b800000000000083b287f05f97ffffffffffff3a0679090c3 <|
  consChunk 288 0x8000000000000005fe976ddf7ffffffffffffdd689b3335b800000000000013b9202c62d <|
  consChunk 288 0x7ffffffffffffe7eb7de33c3800000000000006213978d3c80000000000001090cc3db9e <|
  consChunk 288 0x800000000000008f76bd51b08000000000000074bb9ba99f7fffffffffffff87fce4dad5 <|
  consChunk 288 0x7fffffffffffffb75e9ab0737fffffffffffffd9cd162d50800000000000007a5be4a58e <|
  consChunk 288 0x7ffffffffffffff7848fd4687fffffffffffff0fcfdfbd338000000000000060d6ac4a90 <|
  consChunk 288 0x7ffffffffffffffcb269ee1780000000000000b57c0a1e607fffffffffffff88cc9af45d <|
  consChunk 288 0x8000000000000033a5001769800000000000001dcb2ed20e80000000000000568e9ac0f2 <|
  consChunk 288 0x80000002b831e14e557dd347800000028b88c86ce820d507800000000000006613bc51ff <|
  consChunk 288 0x8000000047d6711bc7f1539e800000005dc739ccd349357e80000000e9a18e5872b3490f <|
  consChunk 288 0x800000000379463109ad56e380000000154abb944ce20f478000000035705140b1b00c9a <|
  consChunk 288 0x8000000003efaacfcc2f6e5e800000000d2a92f8ec4204df800000001174f630fd399b0f <|
  consChunk 288 0x8000000001b463906657361580000000045d43827e7973bf8000000000f90b714be6f585 <|
  consChunk 288 0x8000000001dc34c15dd4d98a800000000038ed9c7965cef880000000029da63a70ea6693 <|
  consChunk 288 0x8000000001138404e16bec3580000000019175a2cad5e55180000000003b004748b36f40 <|
  consChunk 288 0x800000000036276d207a45468000000000d01c691221506f80000000002eb6a46241b032 <|
  consChunk 288 0x8000000000000158e034c94480000000004d2b2c2ab654788000000000b6c7b1b946f788 <|
  0x800000000008bdf279541418800000000008dd14a22eda1e8000000000000000be6ec76e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3262` pass. -/
theorem node3262_first : firstCheck 3262 node3262 = true := by
  cega

/-- The fields `13` to `24` of the node `3262` pass. -/
theorem node3262_second : fieldsCheck 13 12 3262 node3262 = true := by
  cega

/-- The stored value of the node `3263`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3263 : ℕ :=
  consChunk 288 0x7fffffffffffff5f5c4c29f880000000000008e520537c387ffffffffffff33d6557f699 <|
  consChunk 288 0x8000000000000009729e54167ffffffffffffda2ff1aa73f8000000000000133ffdc669c <|
  consChunk 288 0x7ffffffffffffe6a11b4f038800000000000006e01c874c88000000000000100eca17d6b <|
  consChunk 288 0x800000000000008fb4a4d606800000000000006c7f7392bd7fffffffffffff885e0b24a1 <|
  consChunk 288 0x7fffffffffffffb52d32cde57fffffffffffffd9aaf7d62b8000000000000083dad47c80 <|
  consChunk 288 0x7ffffffffffffff76ed94bd77fffffffffffff17c0adf5d7800000000000006715d089f1 <|
  consChunk 288 0x7ffffffffffffff8fda49cd380000000000000b8729da85f7fffffffffffff8fcd0298e3 <|
  consChunk 288 0x8000000000000038134977bc8000000000000018c7f26c37800000000000004d36ee5643 <|
  consChunk 288 0x80000002b47477fa958660aa800000028b8477dca55fcc81800000000000005faa2fd143 <|
  consChunk 288 0x800000004757688b2deca935800000005cb6b2f7a1f7957880000000e66bc58c9d005595 <|
  consChunk 288 0x80000000036e3ccd417365b58000000015244ae1befa94718000000034a92ded9f646175 <|
  consChunk 288 0x8000000003eb90a186b75d80800000000cf628385d16491280000000114f9a9ac53dc878 <|
  consChunk 288 0x8000000001af9b16e4975893800000000450113e4eafb1928000000000f64bf2f681349b <|
  consChunk 288 0x8000000001d83a7c01e9404b800000000039aaf5e86cef42800000000294d8bc4e9ea198 <|
  consChunk 288 0x80000000011053f95cdb591480000000018d1811a5f8007f80000000003b60fd1aa65a3c <|
  consChunk 288 0x8000000000366ff9243e54e48000000000cefd0df4adaf4680000000002d7c5b0a9f37de <|
  consChunk 288 0x800000000000014f7a06a68780000000004bce9e8412c6e88000000000b3548080d963b1 <|
  0x800000000008bea1e49295f4800000000008dddc7e8f329d8000000000000000bab39ed0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3263` pass. -/
theorem node3263_first : firstCheck 3263 node3263 = true := by
  cega

/-- The fields `13` to `24` of the node `3263` pass. -/
theorem node3263_second : fieldsCheck 13 12 3263 node3263 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
