/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0892
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7232` to `7239` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7232` to `7239`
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

* `node7232` to `node7239`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7232_first`, `_second` to `node7239_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7232`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7232 : ℕ :=
  consChunk 288 0x7fffffffffff8c5bfeea4f4d7ffffffffffe3960239713c280000000000187ab2065f833 <|
  consChunk 288 0x7fffffffffffd51c95cb25058000000000008c45bee91c8a80000000000061478c34869f <|
  consChunk 288 0x800000000000361adb74140a7fffffffffffde309a65a356800000000000425231bb2a3a <|
  consChunk 288 0x7ffffffffffff38fd2820ea98000000000002e1881f21eaf7fffffffffffefd3acc3a5c2 <|
  consChunk 288 0x8000000000000bf5b58d245c8000000000000c699ba0771e7ffffffffffff1561fd99231 <|
  consChunk 288 0x8000000000000c9701d55f717fffffffffffe5d2d09a23df7ffffffffffffb6efce39212 <|
  consChunk 288 0x8000000000000a67abc9d0f37ffffffffffffba0e1ee47dc80000000000002256e79b7a5 <|
  consChunk 288 0x80000000000006ef5e2983327ffffffffffffea60098c0be80000000000010140ec078a4 <|
  consChunk 288 0x800000066099b47e4da7f97c80000003e96af019794a8782800000000000044ac810cffb <|
  consChunk 288 0x80000000bb2f5e7c0c147ef680000000c25dd1961153f66a80000001d8f8ad4e12682a2b <|
  consChunk 288 0x800000000c169923b4e4d8d480000000345de62d5d60e19e800000005dd47d9988a75d70 <|
  consChunk 288 0x800000000e3b8c0830bb2c1980000000131ee22041f7eaab8000000029507ab0699270f8 <|
  consChunk 288 0x80000000039a895eae3bd17980000000078cfe89057d5f6d80000000040fc7765d76869f <|
  consChunk 288 0x800000000570246262dae750800000000023a57a0e2a604a80000000042e5f875ced1886 <|
  consChunk 288 0x8000000001ea722e88f08f668000000001e8989ceb3fd08f8000000001231e7d4eb27ad3 <|
  consChunk 288 0x80000000003f1f8ae858d72b80000000022850aefb085005800000000074db41586371c8 <|
  consChunk 288 0x80000000000004bdd307c65a800000000023c1930386762580000000019cd59c2c1d8bc2 <|
  0x80000000000fe77e7f8ec83580000000000fa47b97de24788000000000000001da76a97a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7232` pass. -/
theorem node7232_first : firstCheck 7232 node7232 = true := by
  cega

/-- The fields `13` to `24` of the node `7232` pass. -/
theorem node7232_second : fieldsCheck 13 12 7232 node7232 = true := by
  cega

/-- The stored value of the node `7233`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7233 : ℕ :=
  consChunk 288 0x7fffffffffff8647c76c89197ffffffffffe351af98e32dd8000000000018713a952b335 <|
  consChunk 288 0x7fffffffffffd20a12c76a188000000000008e7908357a47800000000000643b6d129715 <|
  consChunk 288 0x80000000000037e726dd82607fffffffffffdd6a48e308ad80000000000042f0bda02b9e <|
  consChunk 288 0x7ffffffffffff2bd6135df158000000000002e0af44d81367fffffffffffeeb6beec2915 <|
  consChunk 288 0x8000000000000c08b09191e08000000000000ce566c0dfda7ffffffffffff02a3a0cbd70 <|
  consChunk 288 0x8000000000000ccf0728f4017fffffffffffe58cc99304027ffffffffffffb42fde718ef <|
  consChunk 288 0x8000000000000a5de1670cc37ffffffffffffaeb9f01fd1d8000000000000292f95d936b <|
  consChunk 288 0x800000000000079728e1c3d77fffffffffffff0d25d6108a8000000000000fe903b35309 <|
  consChunk 288 0x800000065dc5e68de31f72b780000003ebc908430b550df6800000000000046fdaebdaa6 <|
  consChunk 288 0x80000000ba5c7a58efa1b0e380000000c08cc06405e9461d80000001d0de8b0463ab0106 <|
  consChunk 288 0x800000000bf140a64244861a80000000342d27f0b54d4509800000005c10869f34b44379 <|
  consChunk 288 0x800000000e349775dd575bf48000000012cea745e44c7fde8000000028ef47b58413de6c <|
  consChunk 288 0x80000000038ed250000350e080000000076f9b7616f424178000000003fdd6ab3d464c62 <|
  consChunk 288 0x8000000005665c3d06b4e4d9800000000024bac2a66dd8938000000004247d6ca0730544 <|
  consChunk 288 0x8000000001e248e70ffdff898000000001dedcacc684e64c80000000012488e17a7af156 <|
  consChunk 288 0x80000000003e46a543ab7a93800000000223997c90b7b2498000000000772245af8d9dd8 <|
  consChunk 288 0x800000000000049e8b32d3c0800000000024cb14d7722d8e800000000195d5a2fe9f654a <|
  0x80000000000fe91d9d601f1d80000000000fa9c726468fd48000000000000001d30f2e5f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7233` pass. -/
theorem node7233_first : firstCheck 7233 node7233 = true := by
  cega

/-- The fields `13` to `24` of the node `7233` pass. -/
theorem node7233_second : fieldsCheck 13 12 7233 node7233 = true := by
  cega

/-- The stored value of the node `7234`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7234 : ℕ :=
  consChunk 288 0x7fffffffffff80e672e017197ffffffffffe31f124f624ea80000000000185e17abd6901 <|
  consChunk 288 0x7fffffffffffcf45f1ac3a398000000000009040b04716d780000000000066c0ca6dc205 <|
  consChunk 288 0x800000000000397b1a75c9fc7fffffffffffdcc27a23803c800000000000435b61fa584c <|
  consChunk 288 0x7ffffffffffff201b9c1f1e08000000000002de1bc7414617fffffffffffedb718fb7834 <|
  consChunk 288 0x8000000000000c12900e57e08000000000000d5101f858627fffffffffffef1493d3947c <|
  consChunk 288 0x8000000000000cf9cb0708797fffffffffffe55bd96c65db7ffffffffffffb196711f6e6 <|
  consChunk 288 0x8000000000000a4db22d97357ffffffffffffa3f10494e1f80000000000002f6aa8ece16 <|
  consChunk 288 0x8000000000000830875b2dbf7fffffffffffff7357db8ddf8000000000000fb51cc639fd <|
  consChunk 288 0x800000065c13cb768f2f216e80000003ee3e3753cbaffd048000000000000490f03db703 <|
  consChunk 288 0x80000000b9c2e1423f9ee95680000000bf075d0c64aa82b880000001c9bcae321983dedf <|
  consChunk 288 0x800000000bd0204a036f6cd5800000003409170ebcd86818800000005a7e40257b99f58d <|
  consChunk 288 0x800000000e2f6223109f0a9380000000128668a36c1a5c288000000028a190d473bd7d11 <|
  consChunk 288 0x800000000384bdfb12fc6aa980000000075699b158c3c17a8000000003ee9f4b165adf98 <|
  consChunk 288 0x80000000055e11291d74511d800000000025e1299c4cff5480000000041b9915290b570e <|
  consChunk 288 0x8000000001db4a3bb3e03e2d8000000001d5fdd5e46448b080000000012638516f9c232a <|
  consChunk 288 0x80000000003d834e8a7238d080000000021f496a704f3cd58000000000795135edd21f26 <|
  consChunk 288 0x800000000000047ff707c278800000000025d1a90c0ab4bf80000000018fce7f6e7b7821 <|
  0x80000000000fe8e32d9d0c0c80000000000fad1daf4bca0d8000000000000001cbda2fd7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7234` pass. -/
theorem node7234_first : firstCheck 7234 node7234 = true := by
  cega

/-- The fields `13` to `24` of the node `7234` pass. -/
theorem node7234_second : fieldsCheck 13 12 7234 node7234 = true := by
  cega

/-- The stored value of the node `7235`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7235 : ℕ :=
  consChunk 288 0x7fffffffffff7c2e3f52bf6a7ffffffffffe2fd14ff1ba17800000000001841f8f58d934 <|
  consChunk 288 0x7fffffffffffcccc1e17747e80000000000091a3100061ea80000000000068de1096d882 <|
  consChunk 288 0x8000000000003ad991ddda587fffffffffffdc3785fe39438000000000004395a6822c13 <|
  consChunk 288 0x7ffffffffffff15bd75c5be68000000000002d9ee918b6887fffffffffffecd2fb3ddf91 <|
  consChunk 288 0x8000000000000c1447d47c3f8000000000000dad50e54a1b7fffffffffffee14685f0e4d <|
  consChunk 288 0x8000000000000d17e92217937fffffffffffe53ea4e230897ffffffffffffaf2516238bd <|
  consChunk 288 0x8000000000000a376260294d7ffffffffffff99b2414c52b800000000000035108777534 <|
  consChunk 288 0x80000000000008bbd4aca4127fffffffffffffd84bf16f4e8000000000000f7964e7847a <|
  consChunk 288 0x800000065b5b0040608eea4e80000003f0c00ce214b3775f80000000000004ade9521365 <|
  consChunk 288 0x80000000b95c3dc36aa537d480000000bdc69879a8df31ef80000001c37f91c7515950c2 <|
  consChunk 288 0x800000000bb2c9f4a17fbefb8000000033f01fc6c9add4b980000000591a06addbc4f631 <|
  consChunk 288 0x800000000e2b8b6acf2efe848000000012459126f753a5d1800000002865a17cf892da89 <|
  consChunk 288 0x80000000037c26ca0e6675eb800000000741b808cbf4ce958000000003e1e584fe6ad30c <|
  consChunk 288 0x8000000005570e29b72d2e7e80000000002717b203c528358000000004139b2d2a7af3f1 <|
  consChunk 288 0x8000000001d56df812628e2c8000000001cdec31cc11b5d98000000001281c8fb48dd484 <|
  consChunk 288 0x80000000003cd77126315bcd80000000021b539f59baf78a80000000007b64b57bebb38a <|
  consChunk 288 0x800000000000046213aa8b99800000000026d3d3df49caea80000000018aaa82c7440cb1 <|
  0x80000000000fe6dfd3c74cac80000000000fae9002326c878000000000000001c4ac29b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7235` pass. -/
theorem node7235_first : firstCheck 7235 node7235 = true := by
  cega

/-- The fields `13` to `24` of the node `7235` pass. -/
theorem node7235_second : fieldsCheck 13 12 7235 node7235 = true := by
  cega

/-- The stored value of the node `7236`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7236 : ℕ :=
  consChunk 288 0x7fffffffffff7815b0305ca17ffffffffffe2eaaafc40a7a80000000000181d87b67b2e0 <|
  consChunk 288 0x7fffffffffffca989f81d11480000000000092a64ff6c3ce8000000000006a997b04c529 <|
  consChunk 288 0x8000000000003c05580cb2327fffffffffffdbc7ce75c68780000000000043a2f36b0c0e <|
  consChunk 288 0x7ffffffffffff0cab710c1818000000000002d447749e8ed7fffffffffffec08b6c29ae9 <|
  consChunk 288 0x8000000000000c0ebca68cec8000000000000dfb31672dd57fffffffffffed28f52a7ed1 <|
  consChunk 288 0x8000000000000d29ff4beaa57fffffffffffe533d96f04977ffffffffffffacdd314f2c8 <|
  consChunk 288 0x8000000000000a1b38f089557ffffffffffff8ffc8d6d8dc80000000000003a295c10f3e <|
  consChunk 288 0x800000000000093971d26ce9800000000000003bb92a0eae8000000000000f36d951345d <|
  consChunk 288 0x800000065b7670163b9a7f8f80000003f3453932307c2ca980000000000004c6ae61403f <|
  consChunk 288 0x80000000b922b1e7015f0e4580000000bcc3e25e6938d82680000001be14e90a699c11ed <|
  consChunk 288 0x800000000b98d74b926d0b208000000033e0d0b4059f430e8000000057e06e7430980309 <|
  consChunk 288 0x800000000e28bcac10699a6d80000000120b96312001ae3e800000002839df474a814ea0 <|
  consChunk 288 0x800000000374e999c0ff4e10800000000730b7a1cab150e48000000003d770ac108343ab <|
  consChunk 288 0x80000000055122dfeb9d3ade8000000000285d43ebb115ff80000000040c6ed250f0561a <|
  consChunk 288 0x8000000001d0abbfdcdefca48000000001c698ca71a11f0a80000000012a2685bcdb0188 <|
  consChunk 288 0x80000000003c44bfdb5e27d7800000000217acf6f6be05ff80000000007d59c2ccabc1da <|
  consChunk 288 0x8000000000000444de49e79d800000000027d017a4bc2329800000000186547a742c6420 <|
  0x80000000000febb3d86fb4f180000000000fae31ed527b7a8000000000000001bd82ded4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7236` pass. -/
theorem node7236_first : firstCheck 7236 node7236 = true := by
  cega

/-- The fields `13` to `24` of the node `7236` pass. -/
theorem node7236_second : fieldsCheck 13 12 7236 node7236 = true := by
  cega

/-- The stored value of the node `7237`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7237 : ℕ :=
  consChunk 288 0x7fffffffffff749392bf72637ffffffffffe2e6d096a58fe8000000000017f1669c368b0 <|
  consChunk 288 0x7fffffffffffc8a79c23ecfc80000000000093506546fd2e8000000000006bf910f764a5 <|
  consChunk 288 0x8000000000003d0124da6b107fffffffffffdb71c0d5fae680000000000043868f3a75d4 <|
  consChunk 288 0x7ffffffffffff04d592981968000000000002cd450e35f307fffffffffffeb56aeebefc0 <|
  consChunk 288 0x8000000000000c02c3a2ed8c8000000000000e3b7b6d5ee47fffffffffffec517b2859d1 <|
  consChunk 288 0x8000000000000d30ac2a995d7fffffffffffe53a2e4776cc7ffffffffffffaabff2b1f9f <|
  consChunk 288 0x80000000000009f97f8af9d67ffffffffffff86ced668b7a80000000000003ebd13d5c9f <|
  consChunk 288 0x80000000000009a9c50b1cdb800000000000009d592734c08000000000000eee691bb026 <|
  consChunk 288 0x800000065c4419aea9a3bc9f80000003f5c570e0b319761480000000000004db2e21e891 <|
  consChunk 288 0x80000000b910ce05663743c880000000bbf92044b0310fc480000001b96b8da3b8f082f4 <|
  consChunk 288 0x800000000b81e91f1b8d0fc08000000033d9d794924ca4418000000056ce3fbe94d583ec <|
  consChunk 288 0x800000000e26a8299a92bb858000000011d7f6a56a20b68c80000000281cc7e25721c6c0 <|
  consChunk 288 0x80000000036ee59f509978088000000007235bad5e0ef4518000000003cf0b0856fd2f18 <|
  consChunk 288 0x80000000054c23307a905de7800000000029b0b4e06654c9800000000406014626cc6e8a <|
  consChunk 288 0x8000000001ccfaf8dacfaa508000000001bff58f5369700a80000000012c482e9aaae243 <|
  consChunk 288 0x80000000003bccb3e9f419948000000002144bcb4b7a33b680000000007f2dc1024208a1 <|
  consChunk 288 0x8000000000000428541dcc60800000000028c4f5b3967e80800000000182b7bfa378455e <|
  0x80000000001000600b8208a480000000000fbc5b707416828000000000000001b65f1d75

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7237` pass. -/
theorem node7237_first : firstCheck 7237 node7237 = true := by
  cega

/-- The fields `13` to `24` of the node `7237` pass. -/
theorem node7237_second : fieldsCheck 13 12 7237 node7237 = true := by
  cega

/-- The stored value of the node `7238`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7238 : ℕ :=
  consChunk 288 0x7fffffffffff719f0182713b7ffffffffffe2f08b4d0c8198000000000017be319f048ca <|
  consChunk 288 0x7fffffffffffc6f55b1ac90280000000000093a70f45ccb58000000000006d02a3099946 <|
  consChunk 288 0x8000000000003dcf9b2425737fffffffffffdb33d694037680000000000043439d4c3d21 <|
  consChunk 288 0x7fffffffffffefe2c25502338000000000002c504b6eb0df7fffffffffffeabb5a7b0acd <|
  consChunk 288 0x8000000000000bf121fc6baf8000000000000e6f00cbc5367fffffffffffeb8d3f9d0a80 <|
  consChunk 288 0x8000000000000d2c8e245d7a7fffffffffffe5506521aa7b7ffffffffffffa8ce512551d <|
  consChunk 288 0x80000000000009d28284db3c7ffffffffffff7e2811a3a4b800000000000042d35d2e5a2 <|
  consChunk 288 0x8000000000000a0d393dcd7880000000000000fce8be3dac8000000000000ea0f4fab9fb <|
  consChunk 288 0x800000065da4d9aeca56bef780000003f83954dcf0248d2780000000000004eb5d6ac86d <|
  consChunk 288 0x80000000b921889e6ce3269980000000bb60a57965c07bbb80000001b5736efd0ba0b690 <|
  consChunk 288 0x800000000b6da6e4c1ecc3f08000000033d9fe7c6134cfd28000000055e07381219fcdd0 <|
  consChunk 288 0x800000000e25081a18d3cfe38000000011aa3a0ea3837a5680000000280cef46ec5ead55 <|
  consChunk 288 0x800000000369fc4edca4fb2980000000071969245bc729af8000000003c881ab099ee7e7 <|
  consChunk 288 0x800000000547e6f39aa992e980000000002b10cfe04bb44780000000040041ac8534e8f6 <|
  consChunk 288 0x8000000001ca52b66ebf1d7d8000000001b9f54bcc29de0f80000000012e7485c00edb4a <|
  consChunk 288 0x80000000003b708cec86cd1b80000000021127c602749012800000000080de7e29a3edb9 <|
  consChunk 288 0x800000000000040c72661aef800000000029b0f0177d22c780000000017fc046716cf4c1 <|
  0x80000000001012dd76a2d0c080000000000fd272ebcda8dd8000000000000001af41ccff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7238` pass. -/
theorem node7238_first : firstCheck 7238 node7238 = true := by
  cega

/-- The fields `13` to `24` of the node `7238` pass. -/
theorem node7238_second : fieldsCheck 13 12 7238 node7238 = true := by
  cega

/-- The stored value of the node `7239`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7239 : ℕ :=
  consChunk 288 0x7fffffffffff6f2f66158ae27ffffffffffe306e9e4a30138000000000017847dfa7cbf0 <|
  consChunk 288 0x7fffffffffffc57e457b684b80000000000093afd661e7598000000000006dbbca09cc0e <|
  consChunk 288 0x8000000000003e7347cc9f037fffffffffffdb0c95d579b180000000000042dd1d499ae3 <|
  consChunk 288 0x7fffffffffffef89fc662d898000000000002bba27a22e7f7fffffffffffea3543dcbcbe <|
  consChunk 288 0x8000000000000bda8d2315dd8000000000000e968d1404577fffffffffffeadb8c7f3f9c <|
  consChunk 288 0x8000000000000d1e429d93fc7fffffffffffe5754ab5e55f7ffffffffffffa7090827d4a <|
  consChunk 288 0x80000000000009a690a057b67ffffffffffff76073a2e45380000000000004673a6c63f8 <|
  consChunk 288 0x8000000000000a643d714846800000000000015a286bb6258000000000000e4f4f30a899 <|
  consChunk 288 0x800000065f7c3bfbb8e4726c80000003fa9a5fa048dc562d80000000000004f736ef02cf <|
  consChunk 288 0x80000000b95037c7efcfa3be80000000baf52c517f41aed680000001b21d83b628d2ce5d <|
  consChunk 288 0x800000000b5bbe4dd19570358000000033e029a47f9b12e3800000005514309b07452521 <|
  consChunk 288 0x800000000e239dfa73f916ca800000001181efeb2db5206a800000002808fe6374171f64 <|
  consChunk 288 0x8000000003661142bd1cc98a800000000712a699afd4ec518000000003c3a44e3d7ba8d2 <|
  consChunk 288 0x80000000054449b43c6e2e0380000000002c7c5b3e482cd68000000003fb20d9a75b00f0 <|
  consChunk 288 0x8000000001c8a9aaaa7b7cc68000000001b48b9e667f9cf18000000001309f7e0dd53dc4 <|
  consChunk 288 0x80000000003b315163812f5880000000020e39bae529adeb8000000000826a34af95c119 <|
  consChunk 288 0x80000000000003f1366979f380000000002a928cde583f3a80000000017d5aada511d8a3 <|
  0x800000000010233a1903f6fb80000000000fe64f410b2eeb8000000000000001a82bcb23

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7239` pass. -/
theorem node7239_first : firstCheck 7239 node7239 = true := by
  cega

/-- The fields `13` to `24` of the node `7239` pass. -/
theorem node7239_second : fieldsCheck 13 12 7239 node7239 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
