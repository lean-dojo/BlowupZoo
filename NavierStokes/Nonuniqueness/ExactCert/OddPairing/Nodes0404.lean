/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0392
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3232` to `3239` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3232` to `3239`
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

* `node3232` to `node3239`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3232_first`, `_second` to `node3239_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3232`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3232 : ℕ :=
  consChunk 288 0x8000000000001eb5372d7542800000000000155d8a3400db7fffffffffffeef98ac4dd66 <|
  consChunk 288 0x8000000000000ff22b6c833e7ffffffffffff6442f44e6fa7fffffffffffef870fd675a9 <|
  consChunk 288 0x7ffffffffffff87cac1e6261800000000000029cc8af9ca47ffffffffffffb4059f87738 <|
  consChunk 288 0x800000000000035502e433b07fffffffffffffb2c0d22f8780000000000006f0961881f7 <|
  consChunk 288 0x7ffffffffffffd5121227ae27ffffffffffffd416025e40c800000000000043fe065ec1a <|
  consChunk 288 0x7fffffffffffffbae60f6a3d80000000000000377b8220157fffffffffffffcd0a101198 <|
  consChunk 288 0x8000000000000119410680188000000000000314f7d91ce97ffffffffffffc6cd012f69f <|
  consChunk 288 0x7ffffffffffffd7a96f9cd677fffffffffffff752f7200f7800000000000006212189ab3 <|
  consChunk 288 0x80000004980870b533048af8800000030f88504e1672e91a80000000000001b4956df481 <|
  consChunk 288 0x800000008e1719fa8e43467180000000ccffc8794f30f8cc800000022a2880eda3d04fef <|
  consChunk 288 0x80000000086aac8cbac9f7a98000000028fdb8eb831afd9c800000007d4a3d125ed92e30 <|
  consChunk 288 0x8000000006fa8e1b42c3c5d5800000001c61fa129918b3e7800000002663a465c69240fd <|
  consChunk 288 0x8000000003ca77722465df4a800000000a5f2964b7841a798000000002fa6fd187335736 <|
  consChunk 288 0x8000000003e9666cdb3a998880000000001873bf539f7b2b8000000004cf283bd04c615e <|
  consChunk 288 0x8000000002c5bcc9495f58bb8000000002efe724a434c7b280000000005399416396a61a <|
  consChunk 288 0x80000000005c1a40177b60da80000000014c0e00ee687ec38000000000347be91553805b <|
  consChunk 288 0x800000000000031784034cc980000000004679aa8f6369568000000001f7c6659f4b62ad <|
  0x80000000000fa3cd3e63fdca80000000000f86ab417311ce8000000000000001550d397f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3232` pass. -/
theorem node3232_first : firstCheck 3232 node3232 = true := by
  cega

/-- The fields `13` to `24` of the node `3232` pass. -/
theorem node3232_second : fieldsCheck 13 12 3232 node3232 = true := by
  cega

/-- The stored value of the node `3233`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3233 : ℕ :=
  consChunk 288 0x8000000000001b815dd048f28000000000001234e119a2b67ffffffffffff0917be25d7c <|
  consChunk 288 0x8000000000000e65d94089bc7ffffffffffff7969ebb66827ffffffffffff162d6ec76df <|
  consChunk 288 0x7ffffffffffff94c17ad65b78000000000000240474cce327ffffffffffffbf6e5cde4cb <|
  consChunk 288 0x800000000000030620f331147fffffffffffffebf4625db68000000000000641fe374c10 <|
  consChunk 288 0x7ffffffffffffd8be82cfc007ffffffffffffd85766ddbe980000000000003cfba5a9578 <|
  consChunk 288 0x7fffffffffffffce3d86d40f80000000000000009c6f201e7fffffffffffffcb13ec2e23 <|
  consChunk 288 0x8000000000000110c7763fa180000000000002d5bf76c71e7ffffffffffffca9da8beefa <|
  consChunk 288 0x7ffffffffffffdb84c2d50847fffffffffffff8c533ee0c48000000000000075c6722e0e <|
  consChunk 288 0x80000004713814312edff4db8000000303387f21cd15f88880000000000001aa98c7122a <|
  consChunk 288 0x80000000885d3d42c7a6795a80000000c4efd290b4182bef800000021376d6de1a95b3cd <|
  consChunk 288 0x8000000008062d813a370d638000000027736bff2a00ea018000000078677f622ee63479 <|
  consChunk 288 0x8000000006b6a0272a8ae635800000001b6f9e84e8d04a738000000024b6b7935d4a6dff <|
  consChunk 288 0x8000000003a2f036ecfb6ad48000000009f0e59970446a948000000002cd47f9dcd0405f <|
  consChunk 288 0x8000000003bf31da8d7933ad800000000018fad25424ef8f8000000004adf121707fd3d3 <|
  consChunk 288 0x8000000002a6420eef10dcd68000000002d954da6237855580000000004fbba1c75b9e4e <|
  consChunk 288 0x800000000058ad1f858cb5e3800000000141df1667516fa7800000000035c68380c3c346 <|
  consChunk 288 0x80000000000003022f410b2680000000004847a22c2079f98000000001e136be4a639d4e <|
  0x80000000000f2f5aea00389f80000000000f10a347cd3f8280000000000000014ed2cecb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3233` pass. -/
theorem node3233_first : firstCheck 3233 node3233 = true := by
  cega

/-- The fields `13` to `24` of the node `3233` pass. -/
theorem node3233_second : fieldsCheck 13 12 3233 node3233 = true := by
  cega

/-- The stored value of the node `3234`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3234 : ℕ :=
  consChunk 288 0x800000000000188f4901e9b08000000000000f6759ccb4747ffffffffffff1f7a3654dd1 <|
  consChunk 288 0x8000000000000cf7bda999b97ffffffffffff8c5ddb235ba7ffffffffffff3170c8f45c9 <|
  consChunk 288 0x7ffffffffffffa084a8c616e80000000000001ed3535c63f7ffffffffffffc9c22fad2ab <|
  consChunk 288 0x80000000000002be316ae131800000000000001d98bf84d0800000000000059ffc05b1a0 <|
  consChunk 288 0x7ffffffffffffdc24798f7167ffffffffffffdc3f154f08e8000000000000368a869fa01 <|
  consChunk 288 0x7fffffffffffffdec0f1f97c7fffffffffffffcfd4b174f47fffffffffffffc9fdd9ecb6 <|
  consChunk 288 0x80000000000001077e042fd9800000000000029b21693d807ffffffffffffce2f9a9b12e <|
  consChunk 288 0x7ffffffffffffdf17069d8147fffffffffffffa1e147b1c58000000000000086acc75f79 <|
  consChunk 288 0x800000044d13fcc385380c5f80000002f7d6dfad72f7fce080000000000001a01042a402 <|
  consChunk 288 0x800000008307a285cdbf855980000000bd595a08bf67c70480000001fe0dc8ce0be171d9 <|
  consChunk 288 0x8000000007a8764825be99d88000000026030c6a80d1c04f8000000073c6e179bad6563f <|
  consChunk 288 0x800000000677fb48ddb7be6b800000001a88a21bc0bfedf7800000002325bbe6c7d0d69a <|
  consChunk 288 0x80000000037dcb9186f83f858000000009887801f901aa698000000002a36e165044eea6 <|
  consChunk 288 0x800000000397efb1a24cd4df80000000001999ab354ceecf80000000048e4e46e3b9c204 <|
  consChunk 288 0x8000000002884d91e8bdb2458000000002c3df0f268975c180000000004c5eed12429c58 <|
  consChunk 288 0x8000000000556145ffcfa2838000000001387bb8d0b406b3800000000036fd1cb6253f8b <|
  consChunk 288 0x80000000000002ed6344953480000000004a04ba12fbda3a8000000001cbef81b14c43b5 <|
  0x80000000000ebe37522b632380000000000e9dfb72085943800000000000000148a57553

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3234` pass. -/
theorem node3234_first : firstCheck 3234 node3234 = true := by
  cega

/-- The fields `13` to `24` of the node `3234` pass. -/
theorem node3234_second : fieldsCheck 13 12 3234 node3234 = true := by
  cega

/-- The stored value of the node `3235`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3235 : ℕ :=
  consChunk 288 0x80000000000015dad5b5fbb18000000000000cee5f1506c87ffffffffffff32fd2893fd1 <|
  consChunk 288 0x8000000000000ba607686c2a7ffffffffffff9d4691773737ffffffffffff4a64a8c569f <|
  consChunk 288 0x7ffffffffffffab287333a9b80000000000001a2e907d38d7ffffffffffffd3158befe65 <|
  consChunk 288 0x800000000000027cbd5b4aea8000000000000048588e306f8000000000000509d14c0b66 <|
  consChunk 288 0x7ffffffffffffdf48aef29ff7ffffffffffffdfd2dfd4c9c800000000000030a2acbe55e <|
  consChunk 288 0x7fffffffffffffecb17f21b17fffffffffffffa4ab3c5b1b7fffffffffffffc9be4c5eaa <|
  consChunk 288 0x80000000000000fd810405518000000000000264e88376c47ffffffffffffd18677d90fd <|
  consChunk 288 0x7ffffffffffffe26471f8b1b7fffffffffffffb5ddd2a7f880000000000000950632b407 <|
  consChunk 288 0x800000042b72213492c836df80000002ed54337d27451065800000000000019509720c1c <|
  consChunk 288 0x800000007e104d9e1be259e080000000b635ebba7e49f1c280000001e9dcba041a133e6c <|
  consChunk 288 0x8000000007511ff87fd9cead8000000024ab08744427245d800000006f654b674f987f1a <|
  consChunk 288 0x80000000063e3a54aa7ef22f8000000019ac80d826a912298000000021af30063de419af <|
  consChunk 288 0x80000000035ae8af600b321b800000000925aa35728594f180000000027cb07c8c72bde8 <|
  consChunk 288 0x8000000003736df8e4d30b3980000000001a4f340c944693800000000470272a3b091ae1 <|
  consChunk 288 0x80000000026bd88983ff41b98000000002af78c11a5f4e6b800000000049759b499c8328 <|
  consChunk 288 0x800000000052392d8b90287580000000012fd36f569f10de8000000000381d0c81e9094c <|
  consChunk 288 0x80000000000002d91d7bec1580000000004baeb6bf04d6a78000000001b7e0cdaa24164c <|
  0x80000000000e50555a9ccaa780000000000e2ea69e652ce8800000000000000142afd4f1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3235` pass. -/
theorem node3235_first : firstCheck 3235 node3235 = true := by
  cega

/-- The fields `13` to `24` of the node `3235` pass. -/
theorem node3235_second : fieldsCheck 13 12 3235 node3235 = true := by
  cega

/-- The stored value of the node `3236`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3236 : ℕ :=
  consChunk 288 0x8000000000001360175ecddd8000000000000ac3b7da64497ffffffffffff43da0b61622 <|
  consChunk 288 0x8000000000000a6efcefd8e57ffffffffffffac49ae587e97ffffffffffff61306dc92a0 <|
  consChunk 288 0x7ffffffffffffb4bff90ec888000000000000160c25ce4037ffffffffffffdb7ba959c1c <|
  consChunk 288 0x8000000000000241539a3bf8800000000000006cd32a269f800000000000047eca8b6f91 <|
  consChunk 288 0x7ffffffffffffe22f7faaa647ffffffffffffe3184e050d680000000000002b3c71ec855 <|
  consChunk 288 0x7ffffffffffffff84cebd3287fffffffffffff7eae2f811e7fffffffffffffca4b231db1 <|
  consChunk 288 0x80000000000000f2ebc99cfc8000000000000232e11695537ffffffffffffd4a5b4357c5 <|
  consChunk 288 0x7ffffffffffffe5711a022ac7fffffffffffffc84e700bf980000000000000a10e767b9e <|
  consChunk 288 0x800000040c2a959da3b68f5080000002e3a21754825e683980000000000001899228182d <|
  consChunk 288 0x8000000079718c4152eb65c480000000af7f5f59e2cd852780000001d6d3c4c9a65a93ca <|
  consChunk 288 0x8000000006ffc845816c162d800000002369e3fe733dad30800000006b3fc4895c140da6 <|
  consChunk 288 0x800000000608fecfc631fc0c8000000018dabca6b0bc9284800000002051a1c17a31e7e6 <|
  consChunk 288 0x80000000033a28373f57466f8000000008c84675cb589c10800000000258df53d7bb2571 <|
  consChunk 288 0x8000000003517d9a9e274b3080000000001b1a3e389b78c780000000045364f9f10c799a <|
  consChunk 288 0x800000000250dba143de44f780000000029c157962ee8f9c800000000046f30475790b94 <|
  consChunk 288 0x80000000004f370d21e1f5e9800000000127d6f9928349a180000000003924020d46e735 <|
  consChunk 288 0x80000000000002c55b57ad2680000000004d436ec43cba6e8000000001a4fb0aec00cc73 <|
  0x80000000000de5a95a92f5fc80000000000dc298384fa89980000000000000013cd46cbc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3236` pass. -/
theorem node3236_first : firstCheck 3236 node3236 = true := by
  cega

/-- The fields `13` to `24` of the node `3236` pass. -/
theorem node3236_second : fieldsCheck 13 12 3236 node3236 = true := by
  cega

/-- The stored value of the node `3237`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3237 : ℕ :=
  consChunk 288 0x800000000000111b5730939680000000000008e184b4d7347ffffffffffff5246cbfb597 <|
  consChunk 288 0x8000000000000950fc7bf1d37ffffffffffffb98aa774f067ffffffffffff75f93f46a77 <|
  consChunk 288 0x7ffffffffffffbd5d4d15271800000000000012629cedbaa7ffffffffffffe30683897ff <|
  consChunk 288 0x800000000000020b89010a0f800000000000008b9c919a7380000000000003fe3f34dd4d <|
  consChunk 288 0x7ffffffffffffe4dcebbe7f27ffffffffffffe6149f92424800000000000026508b6dde0 <|
  consChunk 288 0x8000000000000001cd3daf667fffffffffffff5d72d1a1017fffffffffffffcb99872403 <|
  consChunk 288 0x80000000000000e7d8c843198000000000000204d928a4eb7ffffffffffffd79097d2f56 <|
  consChunk 288 0x7ffffffffffffe840efe04367fffffffffffffd93a1ace5380000000000000aafc21fe56 <|
  consChunk 288 0x80000003ef177ab26d06976780000002dab2fcb4ae57a548800000000000017db841c099 <|
  consChunk 288 0x800000007525f3f68943016380000000a92fd4e6a62f1a6a80000001c4e3b5132e1595d3 <|
  consChunk 288 0x8000000006b4116ae443084980000000223e37970c3fdae780000000675372b152a86014 <|
  consChunk 288 0x8000000005d7f0ac3587d978800000001812dd0adef00bd1800000001f0badeaef10de17 <|
  consChunk 288 0x80000000031b6c3f6eaa507780000000087017bceae8a05d800000000237cc989c34b90f <|
  consChunk 288 0x800000000331f24c4a60c31780000000001bf982378e1f4a800000000437f275bbabfa2c <|
  consChunk 288 0x8000000002374efacf390eeb800000000289a9489094c926800000000044cb641bc1ac5d <|
  consChunk 288 0x80000000004c5cd3410cc420800000000120783ad8ba28fd80000000003a100332fc0144 <|
  consChunk 288 0x80000000000002b21a4b403280000000004ec0d1bacff0a78000000001932efb889c1df9 <|
  0x80000000000d7e245848aca680000000000d59c0b58df92f800000000000000137051063

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3237` pass. -/
theorem node3237_first : firstCheck 3237 node3237 = true := by
  cega

/-- The fields `13` to `24` of the node `3237` pass. -/
theorem node3237_second : fieldsCheck 13 12 3237 node3237 = true := by
  cega

/-- The stored value of the node `3238`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3238 : ℕ :=
  consChunk 288 0x8000000000000f0912a815ca80000000000007423cd7f60d7ffffffffffff5e75eda576d <|
  consChunk 288 0x800000000000084a7b98f54b7ffffffffffffc52ad7552857ffffffffffff88e21b27613 <|
  consChunk 288 0x7ffffffffffffc51179cf81180000000000000f290cbce5f7ffffffffffffe9c6e20d395 <|
  consChunk 288 0x80000000000001daf86fde4a80000000000000a53da59510800000000000038791791cf5 <|
  consChunk 288 0x7ffffffffffffe754997811e7ffffffffffffe8ccced85ce800000000000021d80a614e4 <|
  consChunk 288 0x800000000000000968ac740a7fffffffffffff40956706507fffffffffffffcd9de61239 <|
  consChunk 288 0x80000000000000dc61992b2f80000000000001daa08358277ffffffffffffda4a40e365c <|
  consChunk 288 0x7ffffffffffffead7bf857507fffffffffffffe8a93dd85d80000000000000b300cddd68 <|
  consChunk 288 0x80000003d414ed84b24704b180000002d27a233cf6f5048b800000000000017189829e76 <|
  consChunk 288 0x800000007128602d6e708f9980000000a341b2659ff60c3180000001b3fe036d3132dc63 <|
  consChunk 288 0x80000000066da2197b21a7a7800000002126afa4e3ce0a4d80000000639d99680bcf020a <|
  consChunk 288 0x8000000005aabe095e6b40618000000017546edbf0f78d58800000001ddc003a054b52ef <|
  consChunk 288 0x8000000002fe98436c3024a380000000081ce9cff763cbc88000000002194c201d8ff03b <|
  consChunk 288 0x800000000314a276a521bd3180000000001ceb9fa7e5a69580000000041dbbd4b1cb7f06 <|
  consChunk 288 0x80000000021f2a33038db51980000000027828c2fa0c3693800000000042f3db61daf68c <|
  consChunk 288 0x800000000049ac20f7f1557d800000000119aa27c554e60b80000000003adf6b17503e84 <|
  consChunk 288 0x800000000000029f57cd0e4280000000005024eee40cea428000000001826dc866be5f2b <|
  0x80000000000d19b87a1d9c8a80000000000cf4127332640980000000000000013142f4ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3238` pass. -/
theorem node3238_first : firstCheck 3238 node3238 = true := by
  cega

/-- The fields `13` to `24` of the node `3238` pass. -/
theorem node3238_second : fieldsCheck 13 12 3238 node3238 = true := by
  cega

/-- The stored value of the node `3239`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3239 : ℕ :=
  consChunk 288 0x8000000000000d25f94741a180000000000005e0aa4e31e27ffffffffffff6896b514ea6 <|
  consChunk 288 0x800000000000075a060ec3357ffffffffffffcf499670e507ffffffffffff9a0bef8649f <|
  consChunk 288 0x7ffffffffffffcbec8dc41b280000000000000c57136b8107ffffffffffffefcc68c63c1 <|
  consChunk 288 0x80000000000001af4291cd3f80000000000000ba34c5a6ce800000000000031a2da8f05a <|
  consChunk 288 0x7ffffffffffffe999dc560707ffffffffffffeb45934976380000000000001dcc576a714 <|
  consChunk 288 0x800000000000000f51c13f057fffffffffffff27b8e182177fffffffffffffd04c0e2576 <|
  consChunk 288 0x80000000000000d09ee7588780000000000001b4089757617ffffffffffffdcd5a536e2d <|
  consChunk 288 0x7ffffffffffffed392f535547ffffffffffffff6a59b8f9080000000000000b94970f6d2 <|
  consChunk 288 0x80000003bb00f723dc2c644f80000002caeb915a1ead22bf80000000000001651386472b <|
  consChunk 288 0x800000006d73f056446f8fa0800000009dafa1da7899765c80000001a414d01e6a827d6b <|
  consChunk 288 0x80000000062c2561dcba8c1d8000000020220bac5948736280000000601b994d1a04d35b <|
  consChunk 288 0x8000000005811af55d25503f80000000169f0414a12cd772800000001cc15329bcd62491 <|
  consChunk 288 0x8000000002e39119377601c28000000007ce895512ae6f588000000001fd339be90c5903 <|
  consChunk 288 0x8000000002f9671d4bb1d7d780000000001def1de644b265800000000404aeb0e99dbe8c <|
  consChunk 288 0x80000000020864692acbaf9180000000026788fcf14630fd800000000041627154ff9079 <|
  consChunk 288 0x8000000000472645eed00bf480000000011360b5d2d7dad980000000003b90e843dc86e9 <|
  consChunk 288 0x800000000000028d1156bf898000000000516dfb22eb10d2800000000172a90d5f6a66e0 <|
  0x80000000000cb859aa4388f080000000000c91806066745880000000000000012b8de655

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3239` pass. -/
theorem node3239_first : firstCheck 3239 node3239 = true := by
  cega

/-- The fields `13` to `24` of the node `3239` pass. -/
theorem node3239_second : fieldsCheck 13 12 3239 node3239 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
