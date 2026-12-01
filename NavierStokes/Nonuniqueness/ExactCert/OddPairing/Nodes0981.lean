/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0969
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7848` to `7855` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7848` to `7855`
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

* `node7848` to `node7855`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7848_first`, `_second` to `node7855_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7848`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7848 : ℕ :=
  consChunk 288 0x7fffffffffffff6add7275d27fffffffffffff6625f297d68000000000000095d00d867f <|
  consChunk 288 0x7fffffffffffffb51b81523d80000000000000615b74aaf780000000000000798293da08 <|
  consChunk 288 0x800000000000002344f623fc7fffffffffffffef9306b9dd8000000000000032dbbee38a <|
  consChunk 288 0x7ffffffffffffff79a8f2a5b8000000000000010a890bb1a7fffffffffffffe88baf4d88 <|
  consChunk 288 0x800000000000000d4feda8ec800000000000000a538172467ffffffffffffff1f1340be8 <|
  consChunk 288 0x8000000000000006e5df3b2f7ffffffffffffff2918f52c180000000000000009b3b5693 <|
  consChunk 288 0x8000000000000001117b6cdc7ffffffffffffff44a6bf4e6800000000000000705fb5e2b <|
  consChunk 288 0x8000000000000007545bae2f7fffffffffffffffe862ee71800000000000000b0efa13e0 <|
  consChunk 288 0x80000001b3ce6c4e70e2fa7c80000001991654a4ba24a74e7fffffffffffffff02f7e7c8 <|
  consChunk 288 0x80000000c30f6612971631a1800000010bc6a62d3dac0e61800000017fa3c31045030f81 <|
  consChunk 288 0x800000000a3afa051c59ecff800000005942cd8de0b88313800000008f608c2e0045c07a <|
  consChunk 288 0x80000000110f29a1896780bd80000000228a33ff69ac5125800000003ba6a2d5e8ba4683 <|
  consChunk 288 0x8000000001b298b183a090af8000000008da819683b95d88800000000561d84143e130d3 <|
  consChunk 288 0x800000000462ab58821983cd8000000000248192f30b95ad8000000006396d7a6a8a22b2 <|
  consChunk 288 0x80000000023e5c341ac39c9580000000022d979e1accc9eb80000000011040bf9ecfd2b7 <|
  consChunk 288 0x800000000039c2db41aad0ef8000000002eaeb477d9610178000000000544dcd6a8edf65 <|
  consChunk 288 0x8000000000000000192c0cd180000000002e70667e9318228000000002080805d73d43bb <|
  0x8000000000048c0fc61ea16d8000000000048b6e88ebf588800000000000000001e1fbc4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7848` pass. -/
theorem node7848_first : firstCheck 7848 node7848 = true := by
  cega

/-- The fields `13` to `24` of the node `7848` pass. -/
theorem node7848_second : fieldsCheck 13 12 7848 node7848 = true := by
  cega

/-- The stored value of the node `7849`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7849 : ℕ :=
  consChunk 288 0x7fffffffffffff6a942eaa2b7fffffffffffff65f98755388000000000000095e3714613 <|
  consChunk 288 0x7fffffffffffffb45bb36cf68000000000000061fd87f6978000000000000079f95fbb73 <|
  consChunk 288 0x8000000000000023e61cbbeb7fffffffffffffef4f46b59e800000000000003393c1676d <|
  consChunk 288 0x7ffffffffffffff78278adf08000000000000010e7f598027fffffffffffffe819fd89f2 <|
  consChunk 288 0x800000000000000d57dd9b86800000000000000a77bcf4037ffffffffffffff1d822da3a <|
  consChunk 288 0x8000000000000006df38de607ffffffffffffff285843bc3800000000000000090cc9a15 <|
  consChunk 288 0x800000000000000113b7e0647ffffffffffffff43f0c891b80000000000000070f5501de <|
  consChunk 288 0x80000000000000077793ee007fffffffffffffffdc3fafca800000000000000b2b118a8a <|
  consChunk 288 0x80000001ad1c4a39a749a9558000000192aaf8923be259547fffffffffffffff14718d42 <|
  consChunk 288 0x80000000c0952350d57bde888000000108133504b1552e638000000179fcf39bb3a4184d <|
  consChunk 288 0x800000000a23bafb79cdeba6800000005866001cad06d47c800000008dc076fa980e8e25 <|
  consChunk 288 0x8000000010fc56c413403bf280000000225864be1df62a04800000003b31cb59b7d52e98 <|
  consChunk 288 0x8000000001ab5de03de0bbfa8000000008d254ef808b465a80000000055d295a6de8334c <|
  consChunk 288 0x800000000453ee91bb1b5d1a80000000002495af9cac40cc80000000062f31950f4742cf <|
  consChunk 288 0x8000000002382ae1e42d850f8000000002219df427b1067980000000011040266cbe9822 <|
  consChunk 288 0x8000000000391af04c0e777d8000000002ddbc03748123d5800000000052a2ec6f1b1fa6 <|
  consChunk 288 0x800000000000000019079f1180000000002e1ce83b6e1ce18000000001fe6d73dce28f0a <|
  0x80000000000481637c27d48480000000000480c257a47a68800000000000000001df7d82

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7849` pass. -/
theorem node7849_first : firstCheck 7849 node7849 = true := by
  cega

/-- The fields `13` to `24` of the node `7849` pass. -/
theorem node7849_second : fieldsCheck 13 12 7849 node7849 = true := by
  cega

/-- The stored value of the node `7850`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7850 : ℕ :=
  consChunk 288 0x7fffffffffffff6a576284f67fffffffffffff65d995ebaa8000000000000095eb2ce624 <|
  consChunk 288 0x7fffffffffffffb3a3c86db9800000000000006295fc1d1b800000000000007a6522199b <|
  consChunk 288 0x8000000000000024840d86cd7fffffffffffffef0d3eb94780000000000000344661e148 <|
  consChunk 288 0x7ffffffffffffff76a59774e800000000000001126f33f8b7fffffffffffffe7a9a9200b <|
  consChunk 288 0x800000000000000d5f536b01800000000000000a9aff7cf07ffffffffffffff1bf33da6f <|
  consChunk 288 0x8000000000000006d7ffdbcb7ffffffffffffff27a95eb7a800000000000000086a82d30 <|
  consChunk 288 0x8000000000000001160a44e77ffffffffffffff43543afa7800000000000000717becb72 <|
  consChunk 288 0x80000000000000079967f2847fffffffffffffffd067ec86800000000000000b4535ee69 <|
  consChunk 288 0x80000001a67490be5d918b90800000018c4aa4b11bf3ffde7fffffffffffffff25e10629 <|
  consChunk 288 0x80000000be1b5bf36cdda25c800000010462ac05d70e788180000001745d2ad7cbf458bf <|
  consChunk 288 0x800000000a0c4877b13e1927800000005787c37231973cd7800000008c1f6d3fdc62e79a <|
  consChunk 288 0x8000000010e93583af0fb372800000002225b5e3b9636300800000003abb8c947dbd1595 <|
  consChunk 288 0x8000000001a43862c94dcbaf8000000008ca2a8dc6569b6b80000000055869cc1d47ad78 <|
  consChunk 288 0x80000000044561bbe3a9e542800000000024b0ed4cb205c980000000062514b808b3f7a1 <|
  consChunk 288 0x8000000002321364c7e6b4c6800000000215c7999cc2bac5800000000110423114ce5d05 <|
  consChunk 288 0x8000000000386cd3fafe5a398000000002d0b63cceaea6b3800000000050f1f8cf01402b <|
  consChunk 288 0x800000000000000018e2eb6280000000002dc69657f977e88000000001f4dbe9567b08d1 <|
  0x80000000000476b7443d096d80000000000476163a7b81d5800000000000000001dcfd48

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7850` pass. -/
theorem node7850_first : firstCheck 7850 node7850 = true := by
  cega

/-- The fields `13` to `24` of the node `7850` pass. -/
theorem node7850_second : fieldsCheck 13 12 7850 node7850 = true := by
  cega

/-- The stored value of the node `7851`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7851 : ℕ :=
  consChunk 288 0x7fffffffffffff6a26c976ef7fffffffffffff65c5d338aa8000000000000095e78a1df1 <|
  consChunk 288 0x7fffffffffffffb2f3a790d8800000000000006324f7189f800000000000007ac60f7498 <|
  consChunk 288 0x80000000000000251ed0a8da7fffffffffffffeecceb0b628000000000000034f3ad9a70 <|
  consChunk 288 0x7ffffffffffffff75226de27800000000000001165961c9d7fffffffffffffe73aa9510d <|
  consChunk 288 0x800000000000000d66671ba2800000000000000abd49b9d47ffffffffffffff1a6534590 <|
  consChunk 288 0x8000000000000006d04941d77ffffffffffffff270b1df9a80000000000000007cd75975 <|
  consChunk 288 0x8000000000000001186b4a8e7ffffffffffffff42cfc5d7880000000000000071f3cbdcd <|
  consChunk 288 0x8000000000000007b9d4e8367fffffffffffffffc4d75b19800000000000000b5d7086a8 <|
  consChunk 288 0x800000019fd7428f09e6b21c8000000185f557b0083e7c7f7fffffffffffffff37464cec <|
  consChunk 288 0x80000000bba217084c3d23178000000100b513bcefa558b2800000016ec47095ef84fd5c <|
  consChunk 288 0x8000000009f4a22d6dcc97568000000056a816ee128d1467800000008a7d72db8506c930 <|
  consChunk 288 0x8000000010d5c03810e8d98c8000000021f2200dc0e7384d800000003a43e13e7dc94f7a <|
  consChunk 288 0x80000000019d282187477b7d8000000008c1fef4646249098000000005539776d2601cec <|
  consChunk 288 0x80000000043703d0e327b8e9800000000024d38c1646b4ab80000000061b150580dcd33c <|
  consChunk 288 0x80000000022c14ad8f5bdcfc80000000020a150e18df863580000000011046dab22aed79 <|
  consChunk 288 0x800000000037b844e316d9f58000000002c3da32570a9f3380000000004f3b54d5b492ab <|
  consChunk 288 0x800000000000000018bdf26480000000002d6d1b059cb7618000000001eb555f204ca942 <|
  0x8000000000046c0b46890b598000000000046b6a599e8fd2800000000000000001da7b1e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7851` pass. -/
theorem node7851_first : firstCheck 7851 node7851 = true := by
  cega

/-- The fields `13` to `24` of the node `7851` pass. -/
theorem node7851_second : fieldsCheck 13 12 7851 node7851 = true := by
  cega

/-- The stored value of the node `7852`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7852 : ℕ :=
  consChunk 288 0x7fffffffffffff6a01f351527fffffffffffff65bdc64a198000000000000095d8fec697 <|
  consChunk 288 0x7fffffffffffffb24b1a614c8000000000000063aabffbe3800000000000007b1c81b38e <|
  consChunk 288 0x8000000000000025b68409af7fffffffffffffee8e3f580d80000000000000359bcaa999 <|
  consChunk 288 0x7ffffffffffffff739cdefab8000000000000011a3f84e9d7fffffffffffffe6cce36466 <|
  consChunk 288 0x800000000000000d6d3a988f800000000000000ade9e84037ffffffffffffff18d621ff9 <|
  consChunk 288 0x8000000000000006c8306ae57ffffffffffffff267be648380000000000000007365c279 <|
  consChunk 288 0x80000000000000011ad1b6747ffffffffffffff4261a0c16800000000000000725d57ea5 <|
  consChunk 288 0x8000000000000007d8dcc4377fffffffffffffffb9874370800000000000000b73d0fd3b <|
  consChunk 288 0x8000000199443d40db2df7f0800000017faaedaea72cd72b7fffffffffffffff48a35740 <|
  consChunk 288 0x80000000b92949a2afa8aaed80000000fd0a5d3c1025a904800000016932abf3cfca6ae5 <|
  consChunk 288 0x8000000009dcc6b0c8c643d38000000055c6f0857ebe08df8000000088da7d89146ed1f6 <|
  consChunk 288 0x8000000010c1ef5145c1e03a8000000021bd97e6c3a76ca48000000039cabd63422601ec <|
  consChunk 288 0x8000000001962cce439b90078000000008b9cdd1f00f96f180000000054eafbe193b13e9 <|
  consChunk 288 0x800000000428d336ca411c88800000000024fdfc2f5eb309800000000611302ce2264d73 <|
  consChunk 288 0x8000000002262dae1ed339238000000001fe8689334906c78000000001104e8266ef2f3f <|
  consChunk 288 0x800000000036fd2eccd2ac778000000002b727b0631b6ab080000000004d7fa175227325 <|
  consChunk 288 0x80000000000000001898b4b480000000002d102b75e9f6a08000000001e1db729afe0514 <|
  0x800000000004615fac1bd46f80000000000460bede204ab7800000000000000001d7f70f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7852` pass. -/
theorem node7852_first : firstCheck 7852 node7852 = true := by
  cega

/-- The fields `13` to `24` of the node `7852` pass. -/
theorem node7852_second : fieldsCheck 13 12 7852 node7852 = true := by
  cega

/-- The stored value of the node `7853`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7853 : ℕ :=
  consChunk 288 0x7fffffffffffff69e85987987fffffffffffff65c0dea3c28000000000000095c017770f <|
  consChunk 288 0x7fffffffffffffb1a9db7afb800000000000006427aea80d800000000000007b68e5d661 <|
  consChunk 288 0x80000000000000264b5011b67fffffffffffffee512b0f1380000000000000363eeb6ce7 <|
  consChunk 288 0x7ffffffffffffff721380c938000000000000011e23a29a87fffffffffffffe660343ae3 <|
  consChunk 288 0x800000000000000d73f438fe800000000000000aff020dc87ffffffffffffff1743c7ff5 <|
  consChunk 288 0x8000000000000006bfd36dfa7ffffffffffffff25f9e449980000000000000006a5fcbd6 <|
  consChunk 288 0x80000000000000011d339bb17ffffffffffffff4207c89d980000000000000072b91547d <|
  consChunk 288 0x8000000000000007f68456847fffffffffffffffae6fdcff800000000000000b886a88d1 <|
  consChunk 288 0x8000000192bb4ac6f596d0d280000001796b3062867da2957fffffffffffffff59fafa37 <|
  consChunk 288 0x80000000b6b0dfab25e2536580000000f9626d80ad13f0378000000163a7b2fc37ab4fb5 <|
  consChunk 288 0x8000000009c4b403dd52b7ca8000000054e4416fc27239708000000087367bd945a3837c <|
  consChunk 288 0x8000000010adba51fd4129c980000000218810277c2bbbd380000000395011b8914d81d5 <|
  consChunk 288 0x80000000018f45f89d1a8b7d8000000008b1927688775fda800000000549afd0fc8bd7bc <|
  consChunk 288 0x80000000041ace0a64c051cf80000000002530cc7c0a29b880000000060763ba5fb3e12c <|
  consChunk 288 0x8000000002205d7cdcfd32b38000000001f31c122876668280000000011059e09ff72a17 <|
  consChunk 288 0x8000000000363ba60c77d10e8000000002aa9e4649fa6bfd80000000004bbfb0cbb50dd3 <|
  consChunk 288 0x8000000000000000187332f480000000002caf8a8de322918000000001d86f85528e96bf <|
  0x80000000000456b49fc0efed8000000000045613f2ceddba800000000000000001d57123

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7853` pass. -/
theorem node7853_first : firstCheck 7853 node7853 = true := by
  cega

/-- The fields `13` to `24` of the node `7853` pass. -/
theorem node7853_second : fieldsCheck 13 12 7853 node7853 = true := by
  cega

/-- The stored value of the node `7854`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7854 : ℕ :=
  consChunk 288 0x7fffffffffffff69d978fbce7fffffffffffff65ce8f536280000000000000959d5d76f0 <|
  consChunk 288 0x7fffffffffffffb10fa84d6280000000000000649c18233b800000000000007baba5cdf0 <|
  consChunk 288 0x8000000000000026dd5a334d7fffffffffffffee159ea0708000000000000036dd3f83e0 <|
  consChunk 288 0x7ffffffffffffff70850638c800000000000001220794c237fffffffffffffe5f47bb8eb <|
  consChunk 288 0x800000000000000d7ab83e44800000000000000b1e78cba47ffffffffffffff15ac0feeb <|
  consChunk 288 0x8000000000000006b74ef4b37ffffffffffffff25835397f800000000000000061d0ca48 <|
  consChunk 288 0x80000000000000011f87b4c27ffffffffffffff41c0481c180000000000000073078d4fb <|
  consChunk 288 0x800000000000000812d0e4ed7fffffffffffffffa389d825800000000000000b9b507988 <|
  consChunk 288 0x800000018c3c37184533f353800000017335eb245de70c9d7fffffffffffffff6b4faac8 <|
  consChunk 288 0x80000000b438c6b0d9903f9580000000f5bd2b71a28669e5800000015e235dea1caf8ba2 <|
  consChunk 288 0x8000000009ac68471494de898000000053fffbef454a5fb48000000085915dc647ff05c2 <|
  consChunk 288 0x800000001099190589fdb59f8000000021517c16dbcffca28000000038d3cfc77729dde6 <|
  consChunk 288 0x80000000018873298ce101b78000000008a9485f0dc34f1d80000000054494ffc18c29a2 <|
  consChunk 288 0x80000000040cf278e8ec8d7d8000000000256c91afd239c18000000005fdad6d122a3fa2 <|
  consChunk 288 0x80000000021aa36fdc8320d88000000001e7d5a04d2c4bba80000000011069e9296e24c4 <|
  consChunk 288 0x80000000003573da5452776b80000000029e3d832d8fa175800000000049fc6efb10b877 <|
  consChunk 288 0x8000000000000000184d6dca80000000002c4b072fa94f3a8000000001cf12e3b01eb6c5 <|
  0x8000000000044c0a52dfe8eb8000000000044b69c91467fc800000000000000001d2e963

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7854` pass. -/
theorem node7854_first : firstCheck 7854 node7854 = true := by
  cega

/-- The fields `13` to `24` of the node `7854` pass. -/
theorem node7854_second : fieldsCheck 13 12 7854 node7854 = true := by
  cega

/-- The stored value of the node `7855`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7855 : ℕ :=
  consChunk 288 0x7fffffffffffff69d4eaa9157fffffffffffff65e668ded78000000000000095713dc25b <|
  consChunk 288 0x7fffffffffffffb07c51f58c8000000000000065083be383800000000000007be5135a7d <|
  consChunk 288 0x80000000000000276cb837997fffffffffffffeddb906fe0800000000000003776e59892 <|
  consChunk 288 0x7ffffffffffffff6ef09132f80000000000000125ec840767fffffffffffffe589a78380 <|
  consChunk 288 0x800000000000000d81a2b86b800000000000000b3d06577b7ffffffffffffff140d7b20c <|
  consChunk 288 0x8000000000000006aeba5fbe7ffffffffffffff2516c2616800000000000000059c16572 <|
  consChunk 288 0x800000000000000121c691fa7ffffffffffffff41897bd73800000000000000734938d81 <|
  consChunk 288 0x80000000000000082dc5d5d67fffffffffffffff98cfbcc9800000000000000bac92e9ac <|
  consChunk 288 0x8000000185c6e54aa7e00308800000016d0afe89636bb9427fffffffffffffff7ca2611f <|
  consChunk 288 0x80000000b1c0f8619411bdd180000000f21a8d6a4f70efa38000000158a599dd4d9fd703 <|
  consChunk 288 0x800000000993e2660035567d80000000531a18f5e779cde88000000083eb1d07613ef906 <|
  consChunk 288 0x80000000108404b0bf81d6ab800000002119d200c7083541800000003855ee01fc3f902e <|
  consChunk 288 0x800000000181b40005eb52068000000008a0ebb97202a9b580000000053f5d0d710aa61c <|
  consChunk 288 0x8000000003ff3f15b2a475a5800000000025b1cba79c77288000000005f40b8270a503b7 <|
  consChunk 288 0x800000000214ff2a5c9f09758000000001dcb33d327849b28000000001107fa12c235de6 <|
  consChunk 288 0x800000000034a603e3075ce4800000000292052d0dcc9da680000000004836c65cdcc93e <|
  consChunk 288 0x8000000000000000182765e280000000002be276675d01068000000001c5c6ea12881b7c <|
  0x8000000000044160fe58bfb880000000000440c099d37210800000000000000001d05fda

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7855` pass. -/
theorem node7855_first : firstCheck 7855 node7855 = true := by
  cega

/-- The fields `13` to `24` of the node `7855` pass. -/
theorem node7855_second : fieldsCheck 13 12 7855 node7855 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
