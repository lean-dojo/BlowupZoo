/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0476
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3904` to `3911` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3904` to `3911`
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

* `node3904` to `node3911`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3904_first`, `_second` to `node3911_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3904`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3904 : ℕ :=
  consChunk 288 0x7ffffffffffffd7cdc4a0ff07ffffffffffffd3a2f7fc0e980000000000002b990a386e0 <|
  consChunk 288 0x7ffffffffffffe98f93f3f5480000000000001aca75eb26f80000000000002067722f066 <|
  consChunk 288 0x80000000000000e3b09a9de67fffffffffffffa233a317708000000000000116fff38bae <|
  consChunk 288 0x7fffffffffffffb89e19b029800000000000007e58c900137fffffffffffff50eff89eb9 <|
  consChunk 288 0x80000000000000555d72ac8a800000000000003485988e1b7fffffffffffffa13be7d5e6 <|
  consChunk 288 0x800000000000001eca7316a57fffffffffffffb264e24fb67ffffffffffffff5861b7934 <|
  consChunk 288 0x800000000000000eeecd4a3b7fffffffffffffcc51c561718000000000000036c6e6a775 <|
  consChunk 288 0x800000000000002bc381cdf0800000000000000a0102ff4080000000000000394ce5ca77 <|
  consChunk 288 0x80000002bf50a1db0c406fb780000002a2ad69a80bb542f47ffffffffffffff829e2548a <|
  consChunk 288 0x800000010fda8f778d11148080000001842788b3ee87336a80000002492e36188568a38c <|
  consChunk 288 0x800000000e1a2509ae456a80800000007ad509da2adbf5c680000000c43e3fc49dea34e8 <|
  consChunk 288 0x800000001ce8779f53bf3f1980000000352f97a5b6a70ad4800000005571df5a55572725 <|
  consChunk 288 0x8000000003833bea6b0cd79680000000114df98a686de4ff8000000009d393cbf25bc541 <|
  consChunk 288 0x80000000094deb025b5bb1f48000000000b9e96f4e46cfda800000000d8b6f61183a890c <|
  consChunk 288 0x800000000558d31fdfa29103800000000404e6b6e24d922680000000033019fcb70f9ef3 <|
  consChunk 288 0x80000000007429b2549f732f800000000544035249bfb66280000000009ce6187364749c <|
  consChunk 288 0x80000000000000000d08d116800000000047c7c166fdc3ac800000000309d030b5f8c782 <|
  0x800000000004a331aa7d9df8800000000004a2a11dcd510680000000000000000105dd0a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3904` pass. -/
theorem node3904_first : firstCheck 3904 node3904 = true := by
  cega

/-- The fields `13` to `24` of the node `3904` pass. -/
theorem node3904_second : fieldsCheck 13 12 3904 node3904 = true := by
  cega

/-- The stored value of the node `3905`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3905 : ℕ :=
  consChunk 288 0x7ffffffffffffd82b80f39087ffffffffffffd40f4e7d8d180000000000002b2c309350a <|
  consChunk 288 0x7ffffffffffffe9b9f11096d80000000000001a93c798c0e800000000000020206fffe5c <|
  consChunk 288 0x80000000000000e24c87359b7fffffffffffffa2cf9609bc80000000000001151edc7bce <|
  consChunk 288 0x7fffffffffffffb8efd94f5e800000000000007db1a4980b7fffffffffffff51e68352ce <|
  consChunk 288 0x8000000000000054e71eb3938000000000000033d970eeb17fffffffffffffa1afbf3e0b <|
  consChunk 288 0x800000000000001ec81df7f87fffffffffffffb2f9cdd0657ffffffffffffff5d9ca7975 <|
  consChunk 288 0x800000000000000eb29c17117fffffffffffffcc8ee349e0800000000000003643096c6f <|
  consChunk 288 0x800000000000002b9422e5b48000000000000009d5aae64e8000000000000038f9fdea40 <|
  consChunk 288 0x80000002b8cab4d4bf24765e800000029c4310e46ce669ba7ffffffffffffff847ed4e45 <|
  consChunk 288 0x800000010dbdae5f2dfebe2e8000000180ef44266d742c1b800000024403ba802caacbbe <|
  consChunk 288 0x800000000e020dde68fb5d438000000079fe1d15b02f3f2e80000000c2d007bea5762c2c <|
  consChunk 288 0x800000001cbe2d22b74ae5e68000000034dd4243918792418000000054e531d749026e57 <|
  consChunk 288 0x8000000003770156d44ebf71800000001137bc61b4119f818000000009c63de5d7da7ab3 <|
  consChunk 288 0x80000000093fbf8f8e13d5d78000000000b75395ac632b00800000000d7b232d9ae9db76 <|
  consChunk 288 0x80000000055765a2c548bb0b8000000003fbd74c5bf6261880000000032fa5bceddc55fb <|
  consChunk 288 0x800000000074fc7f992c5cbb80000000054133e657d034ca80000000009c7dfe2435a5c6 <|
  consChunk 288 0x80000000000000000cdac27c800000000048af8f8d28cb9680000000030a4015f5136932 <|
  0x800000000004992684e4d8218000000000049896f4727b3c800000000000000001039c50

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3905` pass. -/
theorem node3905_first : firstCheck 3905 node3905 = true := by
  cega

/-- The fields `13` to `24` of the node `3905` pass. -/
theorem node3905_second : fieldsCheck 13 12 3905 node3905 = true := by
  cega

/-- The stored value of the node `3906`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3906 : ℕ :=
  consChunk 288 0x7ffffffffffffd88a6d008aa7ffffffffffffd47cd51cf2a80000000000002abe3be8d91 <|
  consChunk 288 0x7ffffffffffffe9e52ad89c680000000000001a5c23bc00780000000000001fd85e378a2 <|
  consChunk 288 0x80000000000000e0dedd45267fffffffffffffa36f6932588000000000000113326b55e0 <|
  consChunk 288 0x7fffffffffffffb944c31b39800000000000007d05277f5a7fffffffffffff52e4924bd5 <|
  consChunk 288 0x80000000000000546d6729c880000000000000332c782c047fffffffffffffa227865f6c <|
  consChunk 288 0x800000000000001ec4429b7f7fffffffffffffb391a671657ffffffffffffff62d595ba3 <|
  consChunk 288 0x800000000000000e75a545957fffffffffffffccce81769e8000000000000035bccc2523 <|
  consChunk 288 0x800000000000002b61896c6d8000000000000009a9be01f88000000000000038a3bc8024 <|
  consChunk 288 0x80000002b2396e5a7ba2893b8000000295ce6ab6daf70c6b7ffffffffffffff8667e6a21 <|
  consChunk 288 0x800000010b9b8782d48a0eb4800000017dafbe9ad2b92a24800000023ecf03e668582943 <|
  consChunk 288 0x800000000de9ae809780a0f6800000007924c08a19d697fb80000000c15df3827b475b52 <|
  consChunk 288 0x800000001c930ec760b5a378800000003489af3517814e27800000005456bffff154af5d <|
  consChunk 288 0x80000000036abc3a7afa4abd800000001120c9af6ea952b48000000009b89266201abeb5 <|
  consChunk 288 0x8000000009312a20598d75458000000000b4a67b6e510ba0800000000d6a2c077dbc4ba7 <|
  consChunk 288 0x8000000005557b6d5add02318000000003f29e47d1e25daa80000000032ed4f9edb6f9d6 <|
  consChunk 288 0x800000000075bc5c3e84a2d080000000053df86f48a6d0d380000000009bfbfd51d03316 <|
  consChunk 288 0x80000000000000000cacc1a380000000004991d78c75830f80000000030a67049dc2f311 <|
  0x8000000000048f193e52b3ab8000000000048e8aac3ba319800000000000000001015ae5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3906` pass. -/
theorem node3906_first : firstCheck 3906 node3906 = true := by
  cega

/-- The fields `13` to `24` of the node `3906` pass. -/
theorem node3906_second : fieldsCheck 13 12 3906 node3906 = true := by
  cega

/-- The stored value of the node `3907`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3907 : ℕ :=
  consChunk 288 0x7ffffffffffffd8ea814e4987ffffffffffffd4eb83951e980000000000002a4f3458c0d <|
  consChunk 288 0x7ffffffffffffea113d9ab0a80000000000001a238f0993380000000000001f8f42c0afc <|
  consChunk 288 0x80000000000000df67bab23c7fffffffffffffa4130f2a9c80000000000001113ac9d40c <|
  consChunk 288 0x7fffffffffffffb99cd03cf3800000000000007c535ee3817fffffffffffff53ea119fcb <|
  consChunk 288 0x8000000000000053f057899180000000000000327ebc6a4c7fffffffffffffa2a3338924 <|
  consChunk 288 0x800000000000001ebee29e6e7fffffffffffffb42c5bf49c7ffffffffffffff680c07bd1 <|
  consChunk 288 0x800000000000000e37ef51ed7fffffffffffffcd109672ed8000000000000035343e3f16 <|
  consChunk 288 0x800000000000002b2bbac39780000000000000097d41048f80000000000000384a2df6e1 <|
  consChunk 288 0x80000002ab9d1873f5eb8e1c800000028f4fbfa2918fa5eb7ffffffffffffff885910b31 <|
  consChunk 288 0x8000000109743655fdc3d627800000017a691eb744d221b98000000239904e226d0cb267 <|
  consChunk 288 0x800000000dd1090ffd623a8780000000784904c62a51711080000000bfe818cbc81e8a54 <|
  consChunk 288 0x800000001c6726545592bb92800000003434ec328a27875b8000000053c6998fe8394193 <|
  consChunk 288 0x80000000035e6d44319d16fa80000000110928fcc8b500cd8000000009aa95568f7bcaa1 <|
  consChunk 288 0x8000000009222d0fbc8607478000000000b1e2dbc24ba0da800000000d588f738f973795 <|
  consChunk 288 0x8000000005531540c954a2de8000000003e93bccf472e17280000000032da93882f7ec15 <|
  consChunk 288 0x800000000076674fad92cd7c80000000053a50c24c2891c380000000009b5efab1357651 <|
  consChunk 288 0x80000000000000000c7ed01780000000004a6cb29f913b4380000000030a438b729a5330 <|
  0x800000000004850acc1dc8a0800000000004847d3a7a9600800000000000000000ff18ce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3907` pass. -/
theorem node3907_first : firstCheck 3907 node3907 = true := by
  cega

/-- The fields `13` to `24` of the node `3907` pass. -/
theorem node3907_second : fieldsCheck 13 12 3907 node3907 = true := by
  cega

/-- The stored value of the node `3908`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3908 : ℕ :=
  consChunk 288 0x7ffffffffffffd94bb86a5427ffffffffffffd55b53c4f17800000000000029df1ff0ee2 <|
  consChunk 288 0x7ffffffffffffea3e27047ed800000000000019ea0cafcc180000000000001f4521cb7ed <|
  consChunk 288 0x80000000000000dde72cc3577fffffffffffffa4ba80ffa1800000000000010f380f2c32 <|
  consChunk 288 0x7fffffffffffffb9f800b821800000000000007b9c4cd1437fffffffffffff54f6fb8bb4 <|
  consChunk 288 0x80000000000000536ff315bd8000000000000031d04a494d7fffffffffffffa322c66620 <|
  consChunk 288 0x800000000000001eb7fa6f307fffffffffffffb4c9e3ba8c7ffffffffffffff6d3f5fd1e <|
  consChunk 288 0x800000000000000df9825f1b7fffffffffffffcd551e52c38000000000000034a96d8a26 <|
  consChunk 288 0x800000000000002af2b9ee368000000000000009503a6bf48000000000000037ed5ac83b <|
  consChunk 288 0x80000002a4f5d4cc248059d48000000288c7332fe95155587ffffffffffffff8a51f36c6 <|
  consChunk 288 0x800000010747bef469c2271780000001771b6e33bc2cbf00800000023447af13d1edc1bf <|
  consChunk 288 0x800000000db81e090df05d0780000000776aecb6951de43180000000be6e7a1e6eb3143f <|
  consChunk 288 0x800000001c3a79b8d763e6258000000033deffe91ffe9ad8800000005334c3b8b2388940 <|
  consChunk 288 0x800000000352152fbc5f5b9f8000000010f0dfb5eae5f37c80000000099c496b7a1418e7 <|
  consChunk 288 0x800000000912ca0beb5245ff8000000000af09aec80411b7800000000d465196b6291c9d <|
  consChunk 288 0x80000000055033b76e197f118000000003dfb01964ea63dd80000000032c24027edec06b <|
  consChunk 288 0x800000000076fbd41c94016a8000000005363c8d2c56901480000000009aa64ad2348ce9 <|
  consChunk 288 0x80000000000000000c50ef6980000000004b3e89636b33e1800000000309d43e91c53cac <|
  0x8000000000047afb92d102658000000000047a6f03b6079a800000000000000000fcd60d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3908` pass. -/
theorem node3908_first : firstCheck 3908 node3908 = true := by
  cega

/-- The fields `13` to `24` of the node `3908` pass. -/
theorem node3908_second : fieldsCheck 13 12 3908 node3908 = true := by
  cega

/-- The stored value of the node `3909`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3909 : ℕ :=
  consChunk 288 0x7ffffffffffffd9ae0ee20057ffffffffffffd5cc41a4fe68000000000000296e02b8839 <|
  consChunk 288 0x7ffffffffffffea6be6249d8800000000000019af9e5738480000000000001ef9fdd126a <|
  consChunk 288 0x80000000000000dc5d2fca307fffffffffffffa565be4cfb800000000000010d2a3fd394 <|
  consChunk 288 0x7fffffffffffffba565baaa5800000000000007adfe7da477fffffffffffff560b58d59a <|
  consChunk 288 0x8000000000000052ec3495c58000000000000031212d1e627fffffffffffffa3a648559b <|
  consChunk 288 0x800000000000001eaf80f8a77fffffffffffffb56a38c3527ffffffffffffff726ed765e <|
  consChunk 288 0x800000000000000dba688a8b7fffffffffffffcd9c1adec680000000000000341c667f91 <|
  consChunk 288 0x800000000000002ab687c201800000000000000922b2cda580000000000000378d4793eb <|
  consChunk 288 0x800000029e4396d7ae66769a800000028234be90084facea7ffffffffffffff8c521590f <|
  consChunk 288 0x8000000105160ae38a3692ae8000000173c695d76372a34d800000022ef5114dfab21701 <|
  consChunk 288 0x800000000d9eec03921fa83480000000768a6b97a8eb6dbf80000000bcf104068d05d196 <|
  consChunk 288 0x800000001c0d0a37e3742217800000003387e8ab145c2fa48000000052a137653eea9127 <|
  consChunk 288 0x800000000345b4c52c3d11ed8000000010d7f0904f0b435a80000000098dafb113c52590 <|
  consChunk 288 0x80000000090301eadc8a70008000000000ac1c1a9be5cbcb800000000d3374c3603f361e <|
  consChunk 288 0x80000000054cd70fb61b716e8000000003d5fb84b565c0f280000000032a46aff7ef96cb <|
  consChunk 288 0x80000000007778cfb69905a5800000000531bb3f5df557be800000000099d1aa7a87efe4 <|
  consChunk 288 0x80000000000000000c23212e80000000004c06111248a70280000000030917afd1123f4a <|
  0x80000000000470eb466811b1800000000004705fbbe2dedd800000000000000000fa92a7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3909` pass. -/
theorem node3909_first : firstCheck 3909 node3909 = true := by
  cega

/-- The fields `13` to `24` of the node `3909` pass. -/
theorem node3909_second : fieldsCheck 13 12 3909 node3909 = true := by
  cega

/-- The stored value of the node `3910`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3910 : ℕ :=
  consChunk 288 0x7ffffffffffffda1182c56a27ffffffffffffd63e4ac2038800000000000028fbdf31954 <|
  consChunk 288 0x7ffffffffffffea9a7b1ac6280000000000001974447d5da80000000000001eadd7fcc17 <|
  consChunk 288 0x80000000000000dac9b2b46d7fffffffffffffa614cbd407800000000000010b1151982b <|
  consChunk 288 0x7fffffffffffffbab7edf3d2800000000000007a1e1d52df7fffffffffffff57273ddd90 <|
  consChunk 288 0x8000000000000052650ff5598000000000000030716f79e07fffffffffffffa42dca98dd <|
  consChunk 288 0x800000000000001ea56885107fffffffffffffb60d5a6a117ffffffffffffff779982a70 <|
  consChunk 288 0x800000000000000d7aadd6617fffffffffffffcde59271de80000000000000338d34e384 <|
  consChunk 288 0x800000000000002a7723c4358000000000000008f4b4ac50800000000000003729f63084 <|
  consChunk 288 0x8000000297862881da9f93d9800000027b9834e8daf9903b7ffffffffffffff8e58e6a12 <|
  consChunk 288 0x8000000102deebc3821484c280000001706a60e0c01831ab80000002299838943fc96c1d <|
  consChunk 288 0x800000000d856fdaf049ee068000000075a76655bf2531ca80000000bb6f8f33e62903c4 <|
  consChunk 288 0x800000001bded4973f9088d680000000332f9ced3bf818ca80000000520be22677b7704b <|
  consChunk 288 0x8000000003394cd6bf1df3b58000000010be5b8c8e10f92680000000097ec79595e8b2b5 <|
  consChunk 288 0x8000000008f2d4b2d038c37c8000000000a91b5deccf421b800000000d1ff973d387ac79 <|
  consChunk 288 0x800000000548ff16fcc4bb9c8000000003cc1e7dbc9ff82e8000000003281244f0d0b0f2 <|
  consChunk 288 0x800000000077dd79e95d169180000000052ccc0a951dc8ec800000000098e124fececb7c <|
  consChunk 288 0x80000000000000000bf5670180000000004cc238bd791ffc8000000003080c6fcf5eae28 <|
  0x80000000000466d8fa53d9b0800000000004664e766d8c61800000000000000000f84ea0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3910` pass. -/
theorem node3910_first : firstCheck 3910 node3910 = true := by
  cega

/-- The fields `13` to `24` of the node `3910` pass. -/
theorem node3910_second : fieldsCheck 13 12 3910 node3910 = true := by
  cega

/-- The stored value of the node `3911`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3911 : ℕ :=
  consChunk 288 0x7ffffffffffffda7612d1cbb7ffffffffffffd6b16d5b29780000000000002888b7336a9 <|
  consChunk 288 0x7ffffffffffffeac9e688ee180000000000001937ff1483780000000000001e60b0e11d5 <|
  consChunk 288 0x80000000000000d92c9dada37fffffffffffffa6c7b0e3e28000000000000108ed331b15 <|
  consChunk 288 0x7fffffffffffffbb1cc79372800000000000007956d5a1d77fffffffffffff584ac50d1a <|
  consChunk 288 0x8000000000000051da7565a1800000000000002fc11bd9257fffffffffffffa4b962c375 <|
  consChunk 288 0x800000000000001e99a0a26e7fffffffffffffb6b34a26d17ffffffffffffff7cbe5be4e <|
  consChunk 288 0x800000000000000d3a5fb0cb7fffffffffffffce318dcd4d8000000000000032fbe49c0e <|
  consChunk 288 0x800000000000002a348d7e858000000000000008c64be21f8000000000000036c367760f <|
  consChunk 288 0x8000000290bd383df6fbcc8b8000000274f1503e29f82da97ffffffffffffff9065c6951 <|
  consChunk 288 0x8000000100a2234cbed77c5a800000016d06870881105c6e800000022430cf129ee3d716 <|
  consChunk 288 0x800000000d6ba536cebdc6d18000000074c1b80ad5c2136a80000000b9e9e6f25648c430 <|
  consChunk 288 0x800000001bafd24812a29cbd8000000032d60d762ae45622800000005174a992eddd6892 <|
  consChunk 288 0x80000000032cde3dd011b9cd8000000010a41e940a05399680000000096f8f4e4bafbe9b <|
  consChunk 288 0x8000000008e241d4d53296948000000000a608b98b7d5fda800000000d0bdeb333ec500b <|
  consChunk 288 0x800000000544ab3a1621058c8000000003c21985f4d951e4800000000325876c37dbfa12 <|
  consChunk 288 0x8000000000782933fa2272868000000005276dfb0b026c54800000000097d4ef3da21259 <|
  consChunk 288 0x80000000000000000bc7c27b80000000004d720bb3978869800000000306b117ddd262df <|
  0x8000000000045cc34a80bf968000000000045c39cf3d0a4c800000000000000000f609fa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3911` pass. -/
theorem node3911_first : firstCheck 3911 node3911 = true := by
  cega

/-- The fields `13` to `24` of the node `3911` pass. -/
theorem node3911_second : fieldsCheck 13 12 3911 node3911 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
