/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0588
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4800` to `4807` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4800` to `4807`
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

* `node4800` to `node4807`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4800_first`, `_second` to `node4807_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4800`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4800 : ℕ :=
  consChunk 288 0x7fffffffffff55397b4d2ce07ffffffffffe749872d9a1be80000000000118a25b7d5fa1 <|
  consChunk 288 0x7fffffffffffb5b6b4b330938000000000008544c65df7b280000000000070820843a7bc <|
  consChunk 288 0x8000000000003f316d42cf1f7fffffffffffdf55d1ea1b328000000000003b6c6a976adb <|
  consChunk 288 0x7fffffffffffed4f050a564980000000000021424d63e8b27fffffffffffe2bcb8d85a1e <|
  consChunk 288 0x8000000000000cc400c5c1468000000000000fcc727a0d317fffffffffffe5e911a66ddf <|
  consChunk 288 0x8000000000000a7cd88e0aca7fffffffffffea68336970907ffffffffffffad582aa42bf <|
  consChunk 288 0x80000000000005bed8bb2bac7ffffffffffff2c271b42748800000000000085eb22e0112 <|
  consChunk 288 0x8000000000000c8b6ccaba238000000000000405598716998000000000000a6f59c5260c <|
  consChunk 288 0x8000000bd97b394ae4c9723e80000006347378f5d2f6e376800000000000028cf38c206a <|
  consChunk 288 0x800000018a544611fed14a7780000001b358322546b96feb800000042d1af776353ff83e <|
  consChunk 288 0x8000000013ec474e055748bc800000006eca4794d08bbab180000000d3a65c05ff63530a <|
  consChunk 288 0x80000000188168aed089d24b800000002b6cb0591b272af3800000005dfe5672eab9c405 <|
  consChunk 288 0x800000000811e90b4ecb139880000000129244710426e8388000000008431e396ef1038d <|
  consChunk 288 0x800000000a553fc62df4abfb80000000004bdb8f54d64d848000000008cd49d861e073e6 <|
  consChunk 288 0x8000000004f6915a7c67d8068000000004533835cd8eae188000000001daba74c48783ce <|
  consChunk 288 0x80000000005603960cd34f5880000000039443d524a5cbfa800000000052f0388a3e954d <|
  consChunk 288 0x800000000000031784034cc98000000000231d86805b94798000000003828af7a3759a1d <|
  0x80000000001be63a12b22ffe80000000001be1fb6152993380000000000000016b58cd17

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4800` pass. -/
theorem node4800_first : firstCheck 4800 node4800 = true := by
  cega

/-- The fields `13` to `24` of the node `4800` pass. -/
theorem node4800_second : fieldsCheck 13 12 4800 node4800 = true := by
  cega

/-- The stored value of the node `4801`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4801 : ℕ :=
  consChunk 288 0x7fffffffffff505ec509b36f7ffffffffffe6ab3797d68c18000000000011fe984ed66b3 <|
  consChunk 288 0x7fffffffffffb3d205e3daf680000000000088cc1d1de1a480000000000073e283a7f958 <|
  consChunk 288 0x80000000000040afbc31ae6c7fffffffffffde8a8086551d8000000000003d778ba99127 <|
  consChunk 288 0x7fffffffffffecce8446d8bf800000000000227957184bda7fffffffffffe1f0390f56f5 <|
  consChunk 288 0x8000000000000d36c7b8e56a80000000000010428c453b037fffffffffffe584dcfdf822 <|
  consChunk 288 0x8000000000000ae4514df65f7fffffffffffe9b64673290e7ffffffffffffacf92cc1e97 <|
  consChunk 288 0x8000000000000600b6f9cb707ffffffffffff2a8749c1ad1800000000000089fdc9f33e9 <|
  consChunk 288 0x8000000000000cd41b2e711280000000000003e32eb385cc8000000000000ade72b1bafb <|
  consChunk 288 0x8000000bfd29370f3a0f4a328000000646b946e7afd8a486800000000000029a7d0e64d6 <|
  consChunk 288 0x800000018e74ec1a42447e5c80000001b6c31066256e35728000000433a08bef471dbd8c <|
  consChunk 288 0x800000001431370ff0f79275800000006ff533c7568c24c880000000d4a9d9fb8737eec9 <|
  consChunk 288 0x8000000018ef650608318d25800000002b9524f02b6af99f800000005eb806c58c1a3090 <|
  consChunk 288 0x80000000082242484e0c322180000000129c0725b7030ce180000000085839683b0ca019 <|
  consChunk 288 0x800000000a7fe522ae2cdc6680000000004b77a3e4615ec68000000008d55ac00f0c6a93 <|
  consChunk 288 0x8000000004f1e6d06ae6293580000000045793fe4e95968b8000000001e6d49ebdbb33f4 <|
  consChunk 288 0x8000000000536a46fe7c0e8080000000039fe2a556f71f53800000000057400d820110c2 <|
  consChunk 288 0x800000000000032d641fd13480000000002400ed09b5e0e480000000038ca7082a548c3d <|
  0x80000000001c1d4eedc2cf5c80000000001c170bc05fdc99800000000000000171e15dc6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4801` pass. -/
theorem node4801_first : firstCheck 4801 node4801 = true := by
  cega

/-- The fields `13` to `24` of the node `4801` pass. -/
theorem node4801_second : fieldsCheck 13 12 4801 node4801 = true := by
  cega

/-- The stored value of the node `4802`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4802 : ℕ :=
  consChunk 288 0x7fffffffffff4b7a5f73904b7ffffffffffe60bb036d197e8000000000012747255153a8 <|
  consChunk 288 0x7fffffffffffb1eab40b452d8000000000008c5a46d790de800000000000774ace3a61a2 <|
  consChunk 288 0x800000000000422e42c3870b7fffffffffffddbf4e6d1cc48000000000003f8a2c490918 <|
  consChunk 288 0x7fffffffffffec4f39df5ab780000000000023b4f0182c967fffffffffffe12096598e2f <|
  consChunk 288 0x8000000000000dad93770f0780000000000010b97da464547fffffffffffe522d576a801 <|
  consChunk 288 0x8000000000000b4b300fe4727fffffffffffe90283a7a6c27ffffffffffffacb48709d83 <|
  consChunk 288 0x800000000000064201d837af7ffffffffffff290c850ee7180000000000008e1e8d2447b <|
  consChunk 288 0x8000000000000d1ad4d0707880000000000003be921636858000000000000b516e336b11 <|
  consChunk 288 0x8000000c2085ac35861508d08000000658ffb9577af49a2e80000000000002a5705e6d28 <|
  consChunk 288 0x80000001928b9735ac095eef80000001ba2b4e5632c59db3800000043a185f4fe7606cc4 <|
  consChunk 288 0x800000001474e5abc4df45f4800000007122b7e2c83fdeb880000000d5a94a089f1a884a <|
  consChunk 288 0x80000000195eb67f05832740800000002bbe14e63f70a8d1800000005f6c89dc1bef4b00 <|
  consChunk 288 0x800000000832784019fe54e08000000012a43a746e4db07280000000086c8d38eb630250 <|
  consChunk 288 0x800000000aaab313ae1776e380000000004af712c7f30cfe8000000008de16916ceef5c4 <|
  consChunk 288 0x8000000004ecb0228d42d3af80000000045bea708a15f9da8000000001f2c1d1befc9cab <|
  consChunk 288 0x800000000050cc3c762661c98000000003ac31a076d2947780000000005b8f7d9d3bc25a <|
  consChunk 288 0x8000000000000343d22d6f99800000000024d2d0557ba9a68000000003962482026f1116 <|
  0x80000000001c54cb5ce805ef80000000001c4c707d5127ff800000000000000178758d7f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4802` pass. -/
theorem node4802_first : firstCheck 4802 node4802 = true := by
  cega

/-- The fields `13` to `24` of the node `4802` pass. -/
theorem node4802_second : fieldsCheck 13 12 4802 node4802 = true := by
  cega

/-- The stored value of the node `4803`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4803 : ℕ :=
  consChunk 288 0x7fffffffffff468d8e8e577b7ffffffffffe56b1796544e48000000000012eb9c543e325 <|
  consChunk 288 0x7fffffffffffb0014a6cc3db8000000000008fee5efeef7e8000000000007aba0f786d56 <|
  consChunk 288 0x80000000000043ac839c77d87fffffffffffdcf48651c3fe80000000000041a3e0e174db <|
  consChunk 288 0x7fffffffffffebd16bbc855680000000000024f4caa07a907fffffffffffe04df0fe631f <|
  consChunk 288 0x8000000000000e286c9f414b800000000000113124f3e6787fffffffffffe4c31f51194a <|
  consChunk 288 0x8000000000000bb1321981d97fffffffffffe84d279968b07ffffffffffffac8a9994640 <|
  consChunk 288 0x80000000000006828f26fe4c7ffffffffffff27b6bde9d678000000000000924c8f625e8 <|
  consChunk 288 0x8000000000000d5f6270a305800000000000039797dca6c28000000000000bc8441a8ef7 <|
  consChunk 288 0x8000000c4380c9fe6e7335ee800000066b3fa5197e5d33d380000000000002ada92e69af <|
  consChunk 288 0x8000000196966393d738ed8480000001bd8f70aadedde6dc80000004407fa85dd62b7862 <|
  consChunk 288 0x8000000014b72c7a93238e6e8000000072525d5d5b58e5b080000000d6a44121c21f2a5f <|
  consChunk 288 0x8000000019cf2922bffc7b7c800000002be77a555f44020980000000601b7d49dc73ec42 <|
  consChunk 288 0x800000000842831066627ce78000000012aae1daa4ac9b1a80000000088008ae81faaf90 <|
  consChunk 288 0x800000000ad59089c67ce41b80000000004a5b02badd057b8000000008e78077200cd385 <|
  consChunk 288 0x8000000004e6f7333816458a8000000004603abd571f48bd8000000001fe73e9c5ff6009 <|
  consChunk 288 0x80000000004e2e526e4522388000000003b9311b77af859f80000000005fd8c4155daf89 <|
  consChunk 288 0x800000000000035ad0c554eb800000000025917f6946710180000000039efad6175f3855 <|
  0x80000000001c8cab28d40f5280000000001c8224e7d15aa280000000000000017f14b839

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4803` pass. -/
theorem node4803_first : firstCheck 4803 node4803 = true := by
  cega

/-- The fields `13` to `24` of the node `4803` pass. -/
theorem node4803_second : fieldsCheck 13 12 4803 node4803 = true := by
  cega

/-- The stored value of the node `4804`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4804 : ℕ :=
  consChunk 288 0x7fffffffffff4199a078dba87ffffffffffe4c995e2bc6ab800000000001363fd8c81be3 <|
  consChunk 288 0x7fffffffffffae1656e19fbb80000000000093877977c8f68000000000007e2f67c48a7e <|
  consChunk 288 0x8000000000004529ffc4b8ed7fffffffffffdc2a74780e9680000000000043c4391e5f28 <|
  consChunk 288 0x7fffffffffffeb55605c01f28000000000002638951df07f7fffffffffffdf7869bec489 <|
  consChunk 288 0x8000000000000ea75a94cca580000000000011a95f2247a87fffffffffffe465dc6a92ec <|
  consChunk 288 0x8000000000000c1613d95eb77fffffffffffe79671a7d90e7ffffffffffffac7bb537fef <|
  consChunk 288 0x80000000000006c233b430b77ffffffffffff2685a9d930a80000000000009686e60f942 <|
  consChunk 288 0x8000000000000da18d98e190800000000000036e570b2ce28000000000000c42e8a76db6 <|
  consChunk 288 0x8000000c660a7bd697f3a2fa800000067d7194a290da6ad280000000000002b30523c882 <|
  consChunk 288 0x800000019a936923e7ec1ab880000001c0edf9a68d3414cb8000000446d3a5e517c1a5ad <|
  consChunk 288 0x8000000014f7e53d72c003a9800000007383a8b9a2f7a2f580000000d79a5895f23c5371 <|
  consChunk 288 0x800000001a40860bfe4ef5a1800000002c114f82a6979a678000000060c481ac15cace2e <|
  consChunk 288 0x8000000008525ad1cd282c4f8000000012b002c2d5dd342b8000000008929b8dba9eb0d5 <|
  consChunk 288 0x800000000b00637ecf0cc354800000000049a4b5e842869d8000000008f19b38864ca375 <|
  consChunk 288 0x8000000004e0c6890e904bb580000000046484202c860077800000000209dcc218a6c0f3 <|
  consChunk 288 0x80000000004b9539d71395d78000000003c6e09b8ee161b080000000006416079cce78f2 <|
  consChunk 288 0x80000000000003726283093f8000000000263b9e7603defe8000000003a7227732a5fe2b <|
  0x80000000001cc4e9c29a005a80000000001cb823f656d34c800000000000000185be31d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4804` pass. -/
theorem node4804_first : firstCheck 4804 node4804 = true := by
  cega

/-- The fields `13` to `24` of the node `4804` pass. -/
theorem node4804_second : fieldsCheck 13 12 4804 node4804 = true := by
  cega

/-- The stored value of the node `4805`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4805 : ℕ :=
  consChunk 288 0x7fffffffffff3c9feab42e4e7ffffffffffe42754b8087c88000000000013dd7c1770557 <|
  consChunk 288 0x7fffffffffffac2a67edfdcc8000000000009724a4a63eed80000000000081a9f2a4736a <|
  consChunk 288 0x80000000000046a638439a3e7fffffffffffdb6166142fd180000000000045eac1720967 <|
  consChunk 288 0x7fffffffffffeadb5e07ecb5800000000000277ffb26970f7fffffffffffdea020a054d9 <|
  consChunk 288 0x8000000000000f2a6405ec26800000000000122207bdb4ba7fffffffffffe40b2b40e0ab <|
  consChunk 288 0x8000000000000c7991a083877fffffffffffe6dea38853a57ffffffffffffac881f20eeb <|
  consChunk 288 0x8000000000000700c330095c7ffffffffffff2578ba2782c80000000000009acc99450c2 <|
  consChunk 288 0x8000000000000de1210c5b3b8000000000000342e93fe5398000000000000cc14ca03f1e <|
  consChunk 288 0x8000000c8812812306cd9eca800000068f8dd2f263c2924480000000000002b56450b4a7 <|
  consChunk 288 0x800000019e80c07beae1b3cd80000001c4456e123af37c14800000044d11a8ede105a2d7 <|
  consChunk 288 0x800000001536ea835253353c8000000074b61afbaf84cadf80000000d88b30879b586fc5 <|
  consChunk 288 0x800000001ab293e90daa4b8a800000002c3b8f54da913ad78000000061673c3e3d3d7a6e <|
  consChunk 288 0x800000000861f7a80d7ad7648000000012b3a4c2127647d68000000008a436a2937e4882 <|
  consChunk 288 0x800000000b2b112b18cba710800000000048d583ba9609848000000008fc69490ca3ad9f <|
  consChunk 288 0x8000000004da294c91fe5008800000000468c5e5feb168d6800000000214ee635b256f97 <|
  consChunk 288 0x800000000049056c41f73c9e8000000003d53ecf6b20eab68000000000684160176a662c <|
  consChunk 288 0x800000000000038a8a0486f2800000000026d02d57c220fa8000000003ae94f95e38497b <|
  0x80000000001cfd8240d58d9c80000000001cee684354614f80000000000000018c71e5ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4805` pass. -/
theorem node4805_first : firstCheck 4805 node4805 = true := by
  cega

/-- The fields `13` to `24` of the node `4805` pass. -/
theorem node4805_second : fieldsCheck 13 12 4805 node4805 = true := by
  cega

/-- The stored value of the node `4806`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4806 : ℕ :=
  consChunk 288 0x7fffffffffff37a1c8482c1e7ffffffffffe3847efc9812f800000000001457fcfd4647f <|
  consChunk 288 0x7fffffffffffaa3e0b8b70948000000000009ac4eac3512b8000000000008528c839602b <|
  consChunk 288 0x8000000000004820af227da57fffffffffffda99a8e607af800000000000481703fb3af5 <|
  consChunk 288 0x7fffffffffffea63aa55222c80000000000028caa6093bab7fffffffffffddc53443fac9 <|
  consChunk 288 0x8000000000000fb18f2000e8800000000000129af9073d187fffffffffffe3b32656b63b <|
  consChunk 288 0x8000000000000cdb68218dfb7fffffffffffe62600f786547ffffffffffffacb011f9d23 <|
  consChunk 288 0x800000000000073e103679887ffffffffffff248f16ab1cd80000000000009f1ca452438 <|
  consChunk 288 0x8000000000000e1de92986a980000000000003156a93f3a28000000000000d435d4c9a42 <|
  consChunk 288 0x8000000ca98884cf7c0e571a80000006a18c7481a195303480000000000002b4a9940070 <|
  consChunk 288 0x80000001a25c870345a675ef80000001c79459c8266546a38000000453371e7cc9b38c9f <|
  consChunk 288 0x80000000157417fa94b7d1308000000075e932ed72ea12f880000000d9767219aa9defd0 <|
  consChunk 288 0x800000001b251765592a03b6800000002c6635b89c159d02800000006203581bd49603cf <|
  consChunk 288 0x80000000087151d4195d17ca8000000012b5d1bae8c38ad58000000008b4cbfc6a8f8283 <|
  consChunk 288 0x800000000b557e357e284c70800000000047eed5b280f922800000000907ecd3a8ea8cd9 <|
  consChunk 288 0x8000000004d32b3d901d5d2c80000000046cff74b13124a180000000021f9b2ccf956989 <|
  consChunk 288 0x800000000046832301a30f498000000003e4498704af0fbd80000000006c54dee7abc4d2 <|
  consChunk 288 0x80000000000003a349ea65c48000000000274e8b1d19b6478000000003b54d2e322d45d0 <|
  0x80000000001d366f5d0d185280000000001d24ec0aa54e598000000000000001932ebc80

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4806` pass. -/
theorem node4806_first : firstCheck 4806 node4806 = true := by
  cega

/-- The fields `13` to `24` of the node `4806` pass. -/
theorem node4806_second : fieldsCheck 13 12 4806 node4806 = true := by
  cega

/-- The stored value of the node `4807`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4807 : ℕ :=
  consChunk 288 0x7fffffffffff32a09900e7f77ffffffffffe2e140cbad9e28000000000014d364393b0eb <|
  consChunk 288 0x7fffffffffffa851ceda5bde8000000000009e675242995b80000000000088aafdb8980b <|
  consChunk 288 0x8000000000004998e7af086e7fffffffffffd9d38b1c97fa8000000000004a48889d780c <|
  consChunk 288 0x7fffffffffffe9ee89fa755f8000000000002a183cd633827fffffffffffdce7c1ec9239 <|
  consChunk 288 0x800000000000103ce15c2e9d80000000000013140c0cdd5a7fffffffffffe35de41238df <|
  consChunk 288 0x8000000000000d3b54a5198e7fffffffffffe56ccf9e50eb7ffffffffffffacf3bc0baf3 <|
  consChunk 288 0x8000000000000779ec8678357ffffffffffff23c79d4e7108000000000000a375f67eff6 <|
  consChunk 288 0x8000000000000e57b439fba380000000000002e5f9a2f54d8000000000000dc9044f3614 <|
  consChunk 288 0x8000000cca5c3155a45ebbca80000006b3655d3706c0466d80000000000002b0bad6c8c0 <|
  consChunk 288 0x80000001a624e2022d9ea23f80000001cad95363c23056d8800000045941982d000791c8 <|
  consChunk 288 0x8000000015af4aa9708f2b7780000000771c6e05f36d2d1980000000da5bd11de12920f2 <|
  consChunk 288 0x800000001b97d36ad5cb6267800000002c913fe44f4f20c18000000062988711a07d6ddb <|
  consChunk 288 0x80000000088061c77f4e7a098000000012b695e17302809e8000000008c44f1c2c019ddf <|
  consChunk 288 0x800000000b7f8eda71bf3184800000000046f227552ddeb880000000091427be1c274321 <|
  consChunk 288 0x8000000004cbd89fea09fe9580000000047130528b3581bf800000000229d5f564697d1c <|
  consChunk 288 0x80000000004412512ce458f08000000003f3fda87c9050d98000000000704a9abd828849 <|
  consChunk 288 0x80000000000003bca4d81c31800000000027b67658f244738000000003bb473cdd0a96ff <|
  0x80000000001d6fab714dc14780000000001d5ba92734471080000000000000019a19082a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4807` pass. -/
theorem node4807_first : firstCheck 4807 node4807 = true := by
  cega

/-- The fields `13` to `24` of the node `4807` pass. -/
theorem node4807_second : fieldsCheck 13 12 4807 node4807 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
