/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0371
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3064` to `3071` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3064` to `3071`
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

* `node3064` to `node3071`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3064_first`, `_second` to `node3071_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3064`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3064 : ℕ :=
  consChunk 288 0x7fffffffffe8a375abc966fb7fffffffffd923dd26f7f0d3800000000019a74eeaee89fd <|
  consChunk 288 0x7ffffffffff664a21b3bb01080000000000e97cd88342b8980000000000e95853aee6560 <|
  consChunk 288 0x8000000000065402dd29a9a87ffffffffffcfe2c4524bdf4800000000008532d51e11865 <|
  consChunk 288 0x7ffffffffffed34825632ce2800000000004281e6f1f8aaf7ffffffffffb37d29e00f4e3 <|
  consChunk 288 0x800000000002b6dcb0bbfe9c800000000001d213d91b54e77ffffffffffd3b012d5feb03 <|
  consChunk 288 0x800000000000b44effd2d95d7ffffffffffdd94e1f6b1abe7fffffffffff7fa74e7a2044 <|
  consChunk 288 0x8000000000009a5e8fb3c3527ffffffffffe498c5168320e80000000000129377136ac69 <|
  consChunk 288 0x8000000000011c744fc086bc80000000000022f8fc55ed828000000000017d09610d1dc2 <|
  consChunk 288 0x80000081844a23c0e3c0b2e08000003c1c0d09a1efe9e2b07fffffffffffe5926021bb6e <|
  consChunk 288 0x80000011533d0e3ecce56a20800000117218b2b44f5d2ed48000002aaf70a92f62918bd8 <|
  consChunk 288 0x80000000c6b6800312e4c8b080000005ac769c4c7923b94c8000000764ca6cbccd30ab54 <|
  consChunk 288 0x800000015b66c464b3f041f180000001e6372da62ada642e800000032e1e90c996d45664 <|
  consChunk 288 0x8000000045a0e65361be3e9d80000000a2b50b09d255b2208000000021612a2e875107a9 <|
  consChunk 288 0x80000000606cdf56822edbcd800000000602cc6c2c0591c18000000095ee3b03cd2c04b4 <|
  consChunk 288 0x800000003c8a0dabc77c52b2800000001c9a1f6bd2e172ec800000000adf2c74073b9465 <|
  consChunk 288 0x80000000010af9dc47d97bb9800000002da95fce8b6c300080000000083751a82a9d0601 <|
  consChunk 288 0x8000000000005122ca822bc080000000008a08027468afec800000001a6267663d20b6bb <|
  0x80000000006542f53806b4ea80000000005f9055a96695e48000000000000009a6e56012

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3064` pass. -/
theorem node3064_first : firstCheck 3064 node3064 = true := by
  cega

/-- The fields `13` to `24` of the node `3064` pass. -/
theorem node3064_second : fieldsCheck 13 12 3064 node3064 = true := by
  cega

/-- The stored value of the node `3065`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3065 : ℕ :=
  consChunk 288 0x7fffffffffe7f9edd8750c8e7fffffffffd82473ff5eb63d80000000001a29200c6cc63a <|
  consChunk 288 0x7ffffffffff6183a856b40ce80000000000ef7958598fb3b80000000000f0252819a3a31 <|
  consChunk 288 0x80000000000684e395b9a6b87ffffffffffce279880b167d80000000000885f03f9c95d7 <|
  consChunk 288 0x7ffffffffffec01e016836c38000000000044343b45048007ffffffffffb186f0220e366 <|
  consChunk 288 0x800000000002c89cfdd0bf88800000000001e1692a3fd5fe7ffffffffffd2c4f9ed4b237 <|
  consChunk 288 0x800000000000b787ce88b0857ffffffffffdc7021509fe4d7fffffffffff8228ba177b31 <|
  consChunk 288 0x80000000000098aa277485287ffffffffffe40d1eaa1ade080000000000133ac420853be <|
  consChunk 288 0x800000000001220021e9b90d80000000000028718f5e62f98000000000018a65ebbfe466 <|
  consChunk 288 0x800000892cf4797c0e32d6c08000003f45ccf465b9bbad907fffffffffffe70ac68d35a6 <|
  consChunk 288 0x800000125b402c66dcd224c8800000128e134ca582e668d08000002d610e980631a6c910 <|
  consChunk 288 0x80000000d4a84efb5ca87ef780000005ffe611d97d15317480000007e1ec7c805cf0dd90 <|
  consChunk 288 0x800000016ff1efc1566c6e25800000020328cae3a7b4b9ad80000003631e229245f36698 <|
  consChunk 288 0x800000004a655df7b8076eaf80000000ab7a57f79d5ec9008000000024be3325af40bc76 <|
  consChunk 288 0x8000000067158b277bd230898000000006137fe704fe550f800000009eb526d324afa7e8 <|
  consChunk 288 0x800000003fa487c047ef8ccc800000001eaa43e383ed02da800000000b6ce5a3c9f52f51 <|
  consChunk 288 0x800000000123b86af434e5738000000030f063340e0617f48000000008598ced56740a7d <|
  consChunk 288 0x800000000000528dceab88b0800000000088b5334314886f800000001bc0a75a89a9ca84 <|
  0x8000000000678a661020ea04800000000061d1124d3166df8000000000000009b4b7291e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3065` pass. -/
theorem node3065_first : firstCheck 3065 node3065 = true := by
  cega

/-- The fields `13` to `24` of the node `3065` pass. -/
theorem node3065_second : fieldsCheck 13 12 3065 node3065 = true := by
  cega

/-- The stored value of the node `3066`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3066 : ℕ :=
  consChunk 288 0x7fffffffffe75f130246a3817fffffffffd73fe93fcc039580000000001a9715b45ff8b6 <|
  consChunk 288 0x7ffffffffff5d1c21af0c37980000000000f4da04a00ac6380000000000f65c382c8f6ee <|
  consChunk 288 0x800000000006b1c34c0c6bd77ffffffffffcc88466f168cd800000000008b306269122c6 <|
  consChunk 288 0x7ffffffffffead4be3a777d48000000000045b8190e885467ffffffffffafc28399b99ba <|
  consChunk 288 0x800000000002d867600893ec800000000001efa95489dc327ffffffffffd1f7633272dae <|
  consChunk 288 0x800000000000ba5f32ba99e17ffffffffffdb5f61e05fc7a7fffffffffff852c723aca69 <|
  consChunk 288 0x80000000000096647c3153617ffffffffffe396e905a44018000000000013d7abd6f8ee4 <|
  consChunk 288 0x80000000000126be5b70a1af8000000000002dde63b5e31080000000000196edaff3ef37 <|
  consChunk 288 0x80000090d8016884522190a080000042671df5b9b12f65f07fffffffffffe888b1bb083c <|
  consChunk 288 0x800000136400e7009156640080000013ac6e3756f4db4854800000301894a4ea1e7c70a0 <|
  consChunk 288 0x80000000e2d8237bd17ac7b68000000653522115e702df6d80000008609045892fbc4abc <|
  consChunk 288 0x80000001847dcef4119b662080000002203820914aaf94148000000398a8d0b4ff311d18 <|
  consChunk 288 0x800000004f3cca5d9d1f7c2280000000b43a226bd69101d280000000284819c350116d0b <|
  consChunk 288 0x800000006dda867c61c4b6e3800000000620a697fcbbeff880000000a7772c8ffdbc9cd7 <|
  consChunk 288 0x8000000042b32b363b44683b8000000020c568b1b848ebd2800000000bfb7a43c11e642c <|
  consChunk 288 0x80000000013e9caf744bb45480000000344816914cbec5fa80000000087715b35abcef80 <|
  consChunk 288 0x80000000000053f21a5d21698000000000875c5f03c3c53b800000001d1be7c698ccfd0b <|
  0x800000000069a57bfd34523e800000000063e637be3279898000000000000009c1307276

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3066` pass. -/
theorem node3066_first : firstCheck 3066 node3066 = true := by
  cega

/-- The fields `13` to `24` of the node `3066` pass. -/
theorem node3066_second : fieldsCheck 13 12 3066 node3066 = true := by
  cega

/-- The stored value of the node `3067`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3067 : ℕ :=
  consChunk 288 0x7fffffffffe6d42af2ce9e0e7fffffffffd6784c6081dfdb80000000001aefff94bc5a2f <|
  consChunk 288 0x7ffffffffff591c99ef2e78f80000000000f992cd669c37b80000000000fbf04697025b2 <|
  consChunk 288 0x800000000006da447e3c84f17ffffffffffcb080b41fcda8800000000008da066c1361bc <|
  consChunk 288 0x7ffffffffffe9af27ece3fa680000000000470a12d639d847ffffffffffae33d286032bd <|
  consChunk 288 0x800000000002e61785c7f170800000000001fcb73ec3ed287ffffffffffd149318f8fd79 <|
  consChunk 288 0x800000000000bccf4196ba9e7ffffffffffda64cff376ec97fffffffffff88af7c721fb4 <|
  consChunk 288 0x800000000000938fa71873b47ffffffffffe3374f3c70461800000000001468f440a1202 <|
  consChunk 288 0x8000000000012aa433709f9e8000000000003334fe3833d3800000000001a28704d35806 <|
  consChunk 288 0x800000987af8f5eb17b7fc40800000457b9351cb41d19bd07fffffffffffea094675302d <|
  consChunk 288 0x800000146c2193d72dee73ec80000014cbb33ecabf40079880000032d28f1158fa2e87f0 <|
  consChunk 288 0x80000000f133e4fb59e2b5d380000006a64c074562a003ad80000008e01498cfdba99c2e <|
  consChunk 288 0x8000000198ee3734f19aa879800000023d3f8393ecc15eca80000003ce7996f8a30ab016 <|
  consChunk 288 0x8000000054211f91a7e0b83d80000000bce97aca04599727800000002bfbdcad042a2e9e <|
  consChunk 288 0x8000000074b36c1a27b72d5780000000062a61631f94fc3a80000000b027d32b4ac047ce <|
  consChunk 288 0x8000000045b190761f8e3b4b8000000022e90e4cd0c54e63800000000c8a68567c5eed8e <|
  consChunk 288 0x80000000015b80f039554f2f8000000037ac57b02ef6aef380000000088ff9cc9626be4c <|
  consChunk 288 0x800000000000554e4ca1c95080000000008602931aacd415800000001e72754374fc69be <|
  0x80000000006b9182ffa3ab76800000000065cd116b17fb8c8000000000000009cc5320c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3067` pass. -/
theorem node3067_first : firstCheck 3067 node3067 = true := by
  cega

/-- The fields `13` to `24` of the node `3067` pass. -/
theorem node3067_second : fieldsCheck 13 12 3067 node3067 = true := by
  cega

/-- The stored value of the node `3068`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3068 : ℕ :=
  consChunk 288 0x7fffffffffe65a643db669ce7fffffffffd5cf807293872d80000000001b32cf8237f031 <|
  consChunk 288 0x7ffffffffff558d876faf8fd80000000000fd989f90a005a8000000000100d50676e2e07 <|
  consChunk 288 0x800000000006fe100db816fd7ffffffffffc9a9fab2701ec800000000008fa91c66391cb <|
  consChunk 288 0x7ffffffffffe89325735519080000000000482708f1cd1cb7ffffffffffacde7b2bf9376 <|
  consChunk 288 0x800000000002f18c7be1745e800000000002087775ee6dec7ffffffffffd0bc17fbf6011 <|
  consChunk 288 0x800000000000bed2929f3a5d7ffffffffffd9827a54426937fffffffffff8cade15f88da <|
  consChunk 288 0x800000000000902ed44a15347ffffffffffe2ef5570c46328000000000014ed72a15ccbd <|
  consChunk 288 0x8000000000012da84e6266de800000000000386afa946a27800000000001ad1967fe7865 <|
  consChunk 288 0x800000a00b5fde75e2a925a0800000487edf655e81f0e1807fffffffffffeb89c4cc4988 <|
  consChunk 288 0x800000157243336085e2e4f080000015ea657d19312cece0800000358b7af29953765ac0 <|
  consChunk 288 0x80000000ffa8a7848d17ecca80000006f865635bf8c2d73e800000095fd401b597a0fa1e <|
  consChunk 288 0x80000001ad271f3d3052366b800000025a18fc7121348c86800000040449fa78caacdd8d <|
  consChunk 288 0x80000000590c17e180ba2da480000000c57d8d2f2984833f800000002fd5e879e6eb978e <|
  consChunk 288 0x800000007b977d14d4babe9d800000000630dbd1fcf99bcb80000000b8bac020b3b686dd <|
  consChunk 288 0x80000000489b7f6d5653e7e280000000251293c57531545d800000000d192c5a6f27cb83 <|
  consChunk 288 0x80000000017a348435e34f5b800000003b18cc36b2b055d38000000008a4554948d2f518 <|
  consChunk 288 0x80000000000056a10204cf67800000000084ac4cdf0a28cf800000001fc2aad5137e6fed <|
  0x80000000006d4c025c6da7f180000000006783259798659b8000000000000009d6200b74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3068` pass. -/
theorem node3068_first : firstCheck 3068 node3068 = true := by
  cega

/-- The fields `13` to `24` of the node `3068` pass. -/
theorem node3068_second : fieldsCheck 13 12 3068 node3068 = true := by
  cega

/-- The stored value of the node `3069`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3069 : ℕ :=
  consChunk 288 0x7fffffffffe5f2d373d9ad7b7fffffffffd5473798fa482e80000000001b5e9bfe38e02c <|
  consChunk 288 0x7ffffffffff5276b6a0471808000000000100e17f1f56fff8000000000104ff38a310a90 <|
  consChunk 288 0x8000000000071cd60cbc31b07ffffffffffc870f79c07f3780000000000914531dd29fd2 <|
  consChunk 288 0x7ffffffffffe782b72b8e20280000000000490c30d19129b7ffffffffffabc5c3496e0cb <|
  consChunk 288 0x800000000002faa8fb70729880000000000212d06fe445577ffffffffffd05195a456870 <|
  consChunk 288 0x800000000000c064495b5ffc7ffffffffffd8ba4d558234c7fffffffffff9122b8e9677b <|
  consChunk 288 0x8000000000008c4636cd35767ffffffffffe2bfd6836049b8000000000015640e54ea7d2 <|
  consChunk 288 0x8000000000012fc2d1b3755b8000000000003d7629c440b4800000000001b68db988d965 <|
  consChunk 288 0x800000a77edc2972ec79ea608000004b6ce30d4da28a92907fffffffffffed079116d293 <|
  consChunk 288 0x80000016750a239bb4c2eb3080000017070670224c59e464800000383fd20624e722b680 <|
  consChunk 288 0x800000010e22ea73efb347b3800000074931b0747604da1880000009df26f5c442c42010 <|
  consChunk 288 0x80000001c10d024133f8fc1b80000002769ec7426ca968cd8000000439d2fa6283fcc5ec <|
  consChunk 288 0x800000005df748cc0032a56380000000cdebc4c1de00adfb8000000033d220813bf96bd5 <|
  consChunk 288 0x80000000827dbdb9845fe5a78000000006344ad5a715afde80000000c123e40e18046f7b <|
  consChunk 288 0x800000004b6cfe9aacccc16280000000273f3f57ca70ce2c800000000da74297baacf55d <|
  consChunk 288 0x80000000019a7c9b1d636ef9800000003e88effd674650a18000000008b4514fa94ed25a <|
  consChunk 288 0x80000000000057e8d80de0628000000000835d7c6cb10f3780000000210af724631295d5 <|
  0x80000000006ed2bfc76451678000000000690638aaa319358000000000000009dedb06a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3069` pass. -/
theorem node3069_first : firstCheck 3069 node3069 = true := by
  cega

/-- The fields `13` to `24` of the node `3069` pass. -/
theorem node3069_second : fieldsCheck 13 12 3069 node3069 = true := by
  cega

/-- The stored value of the node `3070`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3070 : ℕ :=
  consChunk 288 0x7fffffffffe59e70a6fa14467fffffffffd4e0ef1a1aec6c80000000001b72a2506a8021 <|
  consChunk 288 0x7ffffffffff4fdf38111271b8000000000103649e2129d74800000000010864c5a635c14 <|
  consChunk 288 0x800000000007364e752dcb9e7ffffffffffc75fad243968d80000000000927004ea6a024 <|
  consChunk 288 0x7ffffffffffe67fd0a7ae8218000000000049b71b44067557ffffffffffaaec9096c653e <|
  consChunk 288 0x8000000000030153ac2a38078000000000021baac7f5989e7ffffffffffd00af2ae0793c <|
  consChunk 288 0x800000000000c1801d9e9b417ffffffffffd80e0e496630c7fffffffffff9608391684bc <|
  consChunk 288 0x80000000000087daf9a047d57ffffffffffe2a982443a9348000000000015cbc372eafcf <|
  consChunk 288 0x80000000000130ed72b145b8800000000000424caf5f8c6e800000000001bece73aef19a <|
  consChunk 288 0x800000aecb58eed3d5278f608000004e41bc1d7634b8f6507fffffffffffee803bfccaac <|
  consChunk 288 0x800000177322bd863a0fdd8880000018201b0ff75f5d55788000003aec1685c4f5110860 <|
  consChunk 288 0x800000011c8eda22ec0ce4b2800000079847b55beac6ca7a8000000a5d660b65ddb80408 <|
  consChunk 288 0x80000001d4853fe59d6a8afe8000000292abd21c40e2f384800000046ece01f8641920bc <|
  consChunk 288 0x8000000062dc388c728f063980000000d629ed98ea3072d78000000037ebea4591264f57 <|
  consChunk 288 0x80000000895d139c2bfff707800000000634eb5925d051bf80000000c957a59538d7cd20 <|
  consChunk 288 0x800000004e2260b34d16d5dc80000000296c47686ceba937800000000e34286e446e460f <|
  consChunk 288 0x8000000001bc1547db88238e8000000041f82442aba8f46e8000000008c022b60e5dbb6a <|
  consChunk 288 0x800000000000592470a60aca800000000082198c1685bf1f800000002249e13bedb8443c <|
  0x80000000007023c11f9aa57580000000006a544eca11293c8000000000000009e690e3f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3070` pass. -/
theorem node3070_first : firstCheck 3070 node3070 = true := by
  cega

/-- The fields `13` to `24` of the node `3070` pass. -/
theorem node3070_second : fieldsCheck 13 12 3070 node3070 = true := by
  cega

/-- The stored value of the node `3071`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3071 : ℕ :=
  consChunk 288 0x7fffffffffe55e1543592faf7fffffffffd49dec11639d8d80000000001b6e482cc4f0af <|
  consChunk 288 0x7ffffffffff4dcd50b70f65c80000000001051a701be50c0800000000010afcd43836a92 <|
  consChunk 288 0x8000000000074a39c791d8737ffffffffffc678888c80e18800000000009325acab82a9c <|
  consChunk 288 0x7ffffffffffe58c53f67d63e800000000004a25b9a91e2f47ffffffffffaa556261c60d6 <|
  consChunk 288 0x80000000000305775ae3c6d080000000000222f174d3ddd97ffffffffffcfe93d96283e2 <|
  consChunk 288 0x800000000000c222628b5ebe7ffffffffffd77f576e7bdc57fffffffffff9b57c75d4af5 <|
  consChunk 288 0x80000000000082f32e23a9f57ffffffffffe2acdc2356f1c800000000001623a53195377 <|
  consChunk 288 0x800000000001312380cf7aaa80000000000046e51d4d47b7800000000001c5c7ddb8fb41 <|
  consChunk 288 0x800000b5e72899789109d26080000050f9d2a0f1ae9006207fffffffffffeff18993a6b4 <|
  consChunk 288 0x800000186b45c615db3ab198800000193430cb9a62a6a9bc8000003d8cdec0280f034dd0 <|
  consChunk 288 0x800000012ad89325be79d15f80000007e542e205558699908000000ad9ec2c27df249bbe <|
  consChunk 288 0x80000001e7767750e13908ca80000002ae1c3762c88140d280000004a2f5d711f1a17da2 <|
  consChunk 288 0x8000000067b473d2813f248e80000000de2e5492a8b95fdc800000003c1e3b4529433006 <|
  consChunk 288 0x80000000902c642fc7a38d4e80000000063300af7787160380000000d14b09ac9bb036b6 <|
  consChunk 288 0x8000000050b8509d1a539118800000002b96dbbf50c1e5ed800000000ebf5d9ec975c5b7 <|
  consChunk 288 0x8000000001deb2c55fea6183800000004561bf6cd1d9a9808000000008c8086adb69ee6c <|
  consChunk 288 0x8000000000005a52755a6ff7800000000080e36b82e9f9b480000000237e0cb2f45387ee <|
  0x8000000000713d4f34c449f280000000006b6baedd1bf3858000000000000009ecf20b44

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3071` pass. -/
theorem node3071_first : firstCheck 3071 node3071 = true := by
  cega

/-- The fields `13` to `24` of the node `3071` pass. -/
theorem node3071_second : fieldsCheck 13 12 3071 node3071 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
