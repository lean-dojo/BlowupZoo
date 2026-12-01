/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0087
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `792` to `799` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `792` to `799`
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

* `node0792` to `node0799`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0792_first`, `_second` to `node0799_first`, `_second`: the two tests of a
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

/-- The stored value of the node `792`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0792 : ℕ :=
  consChunk 288 0x8000000000000692fe557eb18000000000002b1f156b3fd97fffffffffffe8b0349e385c <|
  consChunk 288 0x80000000000003af9312f3ca7ffffffffffff48921a1ea8b7ffffffffffff926c775314a <|
  consChunk 288 0x7ffffffffffffb265d398da780000000000003f0c1a8d0377ffffffffffffc85d31a7f4d <|
  consChunk 288 0x80000000000001f0fe7848e67ffffffffffffe1aeeaca044800000000000017107730fc1 <|
  consChunk 288 0x800000000000002385908b747ffffffffffffecce8876aea800000000000025bcc0e0dd4 <|
  consChunk 288 0x7fffffffffffff3f2df893d280000000000001db8c969d66800000000000002507b32f11 <|
  consChunk 288 0x7fffffffffffffce686db736800000000000012bf48f53567fffffffffffff501998f101 <|
  consChunk 288 0x7ffffffffffffe5da8c46a0c7fffffffffffff6344d218827ffffffffffffff3bd867d0e <|
  consChunk 288 0x800000000235c621f8f69c048000000004aa10892d652df77fffffffffffffae6d0c4b18 <|
  consChunk 288 0x80000000010b69c4fdd76a5480000000008547bf4919f3998000000000198b20d3d6bcbf <|
  consChunk 288 0x80000000000aed3afc7073d4800000000012032acf6944f9800000000076615d2b53bb6b <|
  consChunk 288 0x8000000000084a0186b0723e800000000046061525ebc07880000000002f6bfb22ba04e0 <|
  consChunk 288 0x800000000002b55bcad3eed580000000000dc8d22900249f80000000003561ceea1c86de <|
  consChunk 288 0x80000000000520285f5c5789800000000006d629ace5292880000000001a7e0d20726c10 <|
  consChunk 288 0x8000000000046d077fc6cdce80000000000e2fb287259fad80000000002499085254bbf2 <|
  consChunk 288 0x80000000000eb9723db6905880000000001160c45ed0135b80000000000c95e4f7a41f1b <|
  consChunk 288 0x80000000000003d69d74595880000000000d54d6b23d05a68000000000142f066eb37d56 <|
  0x800000000000ddeda9b7159780000000000128e01456929e800000000000000188d21f4a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `792` pass. -/
theorem node0792_first : firstCheck 792 node0792 = true := by
  cega

/-- The fields `13` to `24` of the node `792` pass. -/
theorem node0792_second : fieldsCheck 13 12 792 node0792 = true := by
  cega

/-- The stored value of the node `793`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0793 : ℕ :=
  consChunk 288 0x80000000000006c0072ea19a8000000000002c10e1bca2b57fffffffffffe7b1a7d2d6d4 <|
  consChunk 288 0x80000000000003d81d0ee8057ffffffffffff461ab2f718c7ffffffffffff8d212d0b2a0 <|
  consChunk 288 0x7ffffffffffffb1c77a6c67e800000000000040e0cdebdeb7ffffffffffffc6214be131b <|
  consChunk 288 0x80000000000001f08b9baeda7ffffffffffffe0743fdc3ff800000000000018b3396b666 <|
  consChunk 288 0x80000000000000196348d9f97ffffffffffffec70025ad56800000000000026173f9a24d <|
  consChunk 288 0x7fffffffffffff406041d41a80000000000001f0cdacc4cd8000000000000020d6da0e43 <|
  consChunk 288 0x7fffffffffffffcf45b9b516800000000000012810f1c2c07fffffffffffff51bcf997a7 <|
  consChunk 288 0x7ffffffffffffe5c677b6c437fffffffffffff61b189e1a67fffffffffffffe3538cf977 <|
  consChunk 288 0x80000000023c2364747ae6c98000000004af4138523da5bd7fffffffffffffae27cec4ca <|
  consChunk 288 0x80000000010bf7c8c46461468000000000824e4a50e576e380000000001af9d45c1c1113 <|
  consChunk 288 0x80000000000b6231da01cd8780000000001277c46060748e80000000007a819524dc9de8 <|
  consChunk 288 0x8000000000092f453a5e0ecf8000000000468dce8d608a8380000000002d444fd24ce6db <|
  consChunk 288 0x800000000002b9eec7ff030c80000000000e151a7e0717da80000000003521c1bdebcaed <|
  consChunk 288 0x8000000000050bcb268b2c648000000000069c07451dbf3780000000001a826c40167bba <|
  consChunk 288 0x8000000000045a9ca2ae0c3680000000000e41032d1e2f6280000000002512c6188a4197 <|
  consChunk 288 0x80000000000f45633cf1f8e9800000000010463da7506d0280000000000cb8627854b0d2 <|
  consChunk 288 0x80000000000003f1366979f380000000000d8db22f70881580000000001434b755ad3c12 <|
  0x800000000000de74d98f2d158000000000012d7b8d9fe49c80000000000000018fa2b6f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `793` pass. -/
theorem node0793_first : firstCheck 793 node0793 = true := by
  cega

/-- The fields `13` to `24` of the node `793` pass. -/
theorem node0793_second : fieldsCheck 13 12 793 node0793 = true := by
  cega

/-- The stored value of the node `794`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0794 : ℕ :=
  consChunk 288 0x80000000000006eeca777e2a8000000000002d06de5249747fffffffffffe6ab38a42cc9 <|
  consChunk 288 0x8000000000000402bccadf657ffffffffffff43a2f9ac89b7ffffffffffff87b5209c3d5 <|
  consChunk 288 0x7ffffffffffffb123dde4591800000000000042bb0545a647ffffffffffffc3e5591fb37 <|
  consChunk 288 0x80000000000001efb1a9e94b7ffffffffffffdf4148e199d80000000000001a6a74722e0 <|
  consChunk 288 0x800000000000000e8f503b447ffffffffffffec110683c5d8000000000000267df3903e2 <|
  consChunk 288 0x7fffffffffffff42471730a48000000000000205ef762c66800000000000001cdfed5b3b <|
  consChunk 288 0x7fffffffffffffd06c0fd7e38000000000000124d131305d7fffffffffffff537ee2c5a1 <|
  consChunk 288 0x7ffffffffffffe5bd3032b4b7fffffffffffff5f8e90e1f47fffffffffffffd271b285b1 <|
  consChunk 288 0x800000000242863ab8139f638000000004b4761a68cb9aff7fffffffffffffadf06ebed4 <|
  consChunk 288 0x80000000010c65d6dc2e4e1880000000007f5306aa6e60f280000000001c7a2b0b359ab3 <|
  consChunk 288 0x80000000000bdb3d201ab2fc8000000000130ca6283e1e3380000000007ea8e9d536ae53 <|
  consChunk 288 0x80000000000a2afd784745e4800000000046f6dfcacfd5da80000000002b1a92195ec933 <|
  consChunk 288 0x800000000002bdf5d7a9598e80000000000e7aad8cecdfd6800000000034cc5cadf12e40 <|
  consChunk 288 0x8000000000050640e26a71dd80000000000667c84dae98ae80000000001a72ad8e4d928b <|
  consChunk 288 0x800000000004658b54f8d0a680000000000e51da37259a5680000000002574ac4d36273d <|
  consChunk 288 0x80000000000fd8482edf111e80000000000f24d90564045280000000000cd2be1ba899c3 <|
  consChunk 288 0x800000000000040c72661aef80000000000dc4455d4992ca8000000000142496e26e74f9 <|
  0x800000000000defad346ff89800000000001321eb5989eee8000000000000001967c4831

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `794` pass. -/
theorem node0794_first : firstCheck 794 node0794 = true := by
  cega

/-- The fields `13` to `24` of the node `794` pass. -/
theorem node0794_second : fieldsCheck 13 12 794 node0794 = true := by
  cega

/-- The stored value of the node `795`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0795 : ℕ :=
  consChunk 288 0x800000000000071f5a928ce78000000000002e010f0993a87fffffffffffe59cb39aaf79 <|
  consChunk 288 0x800000000000042f858684c07ffffffffffff412afd61a1d7ffffffffffff8228088d62c <|
  consChunk 288 0x7ffffffffffffb07a06232758000000000000449aa63f4977ffffffffffffc1aa233e148 <|
  consChunk 288 0x80000000000001ee75af44307ffffffffffffde16b26ee3980000000000001c363900475 <|
  consChunk 288 0x800000000000000310a0e14a7ffffffffffffebb18d1d57b800000000000026f1f7efeda <|
  consChunk 288 0x7fffffffffffff44deec5fdb800000000000021aea3b5cd080000000000000192ccc057c <|
  consChunk 288 0x7fffffffffffffd1d66b99e4800000000000012247792c7d7fffffffffffff555ec0ede9 <|
  consChunk 288 0x7ffffffffffffe5be422ce647fffffffffffff5cd2117b587fffffffffffffc126bd525c <|
  consChunk 288 0x800000000248eeae8d75d3c08000000004b9ad1f669c6c707fffffffffffffadbb4135b7 <|
  consChunk 288 0x80000000010cb3b5161144b380000000007c56231bdfbe5b80000000001e0c3747a7ea25 <|
  consChunk 288 0x80000000000c584de3b6c234800000000013c25855726c02800000000082d5b991ce9976 <|
  consChunk 288 0x80000000000b3c1835154bc1800000000047405de803b41c800000000028f0cf6e28cd9e <|
  consChunk 288 0x800000000002c1675e9f2edc80000000000efa13b7720b3b80000000003461a3a244922c <|
  consChunk 288 0x8000000000050f2f97f5e6d380000000000639f1bd74a20a80000000001a4f0c7b445c9c <|
  consChunk 288 0x8000000000048e0c4279e9e380000000000e62306a4df646800000000025bd8a5765f048 <|
  consChunk 288 0x8000000000107163586af8b180000000000dfee8506a918d80000000000ce4c6b7270803 <|
  consChunk 288 0x8000000000000428541dcc6080000000000df937ea643d9d800000000013fe752583442d <|
  0x800000000000df7f8270383880000000000136c8fe0cef9280000000000000019d5e0e17

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `795` pass. -/
theorem node0795_first : firstCheck 795 node0795 = true := by
  cega

/-- The fields `13` to `24` of the node `795` pass. -/
theorem node0795_second : fieldsCheck 13 12 795 node0795 = true := by
  cega

/-- The stored value of the node `796`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0796 : ℕ :=
  consChunk 288 0x8000000000000751ce9125f88000000000002eff7b155d357fffffffffffe485e0366bde <|
  consChunk 288 0x800000000000045e8dd901fa7ffffffffffff3eb293ba3bb7ffffffffffff7c796a3f40e <|
  consChunk 288 0x7ffffffffffffafc8c2748538000000000000467fa53ef177ffffffffffffbf70516cc73 <|
  consChunk 288 0x80000000000001ecdeb839897ffffffffffffdcf509622b680000000000001e16ae27f87 <|
  consChunk 288 0x7ffffffffffffff6edf9d9e77ffffffffffffeb518ca6f698000000000000277484c2e10 <|
  consChunk 288 0x7fffffffffffff4821f07e28800000000000022fb741c1a48000000000000015c6f2d338 <|
  consChunk 288 0x7fffffffffffffd37f744bd5800000000000012086ab4d107fffffffffffff575be366bb <|
  consChunk 288 0x7ffffffffffffe5c91fb1bcf7fffffffffffff59734c4f237fffffffffffffaf81d88cec <|
  consChunk 288 0x80000000024f5d21719316b38000000004bee38eca9c64257fffffffffffffad7b716fd3 <|
  consChunk 288 0x80000000010ce16c6d72c8ab80000000007957aee0788c8480000000001fafef2a55b339 <|
  consChunk 288 0x80000000000cd959140db2b48000000000149955538b3c08800000000087062ccc421939 <|
  consChunk 288 0x80000000000c616c8d509f7780000000004769688a1def48800000000026c930086f54e2 <|
  consChunk 288 0x800000000002c43a1398f05180000000000f93aaf09fc23d800000000033e1b73751630a <|
  consChunk 288 0x80000000000526284fdd864580000000000612fdef089f7780000000001a17e90b36e379 <|
  consChunk 288 0x800000000004d40e763dc3dd80000000000e71fe2ab47957800000000025ec5f43351fe8 <|
  consChunk 288 0x8000000000110fd63dc8cd7e80000000000cd6ce00748eb980000000000cee5faee59ffa <|
  consChunk 288 0x8000000000000444de49e79d80000000000e2d415582dc52800000000013c25fedbd89d4 <|
  0x800000000000e002d39ecd988000000000013b79e45296c78000000000000001a4473d73

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `796` pass. -/
theorem node0796_first : firstCheck 796 node0796 = true := by
  cega

/-- The fields `13` to `24` of the node `796` pass. -/
theorem node0796_second : fieldsCheck 13 12 796 node0796 = true := by
  cega

/-- The stored value of the node `797`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0797 : ℕ :=
  consChunk 288 0x8000000000000786412a5a8780000000000030022c26e1f47fffffffffffe36681fbbe70 <|
  consChunk 288 0x800000000000048feee460117ffffffffffff3c3965ac7a67ffffffffffff76a8a781d63 <|
  consChunk 288 0x7ffffffffffffaf0eb35a57d8000000000000486a00b62db7ffffffffffffbd38729a2ab <|
  consChunk 288 0x80000000000001eaf5893f447ffffffffffffdbdcc13f9928000000000000200c0782af4 <|
  consChunk 288 0x7fffffffffffffea2e3935ff7ffffffffffffeaf0f99df6d80000000000002806e7e7900 <|
  consChunk 288 0x7fffffffffffff4c084199d5800000000000024450a83c4c8000000000000012b79e3c0a <|
  consChunk 288 0x7fffffffffffffd56155f49c800000000000011fa20b56ea7fffffffffffff597576b6ad <|
  consChunk 288 0x7ffffffffffffe5dd210faa77fffffffffffff556a8924fe7fffffffffffff9d92a86e7f <|
  consChunk 288 0x800000000255d20fc26045838000000004c4165dca94059e7fffffffffffffad23217ca5 <|
  consChunk 288 0x80000000010cef26e8b1c61c80000000007657b45b4cc7f78000000000216533954c5449 <|
  consChunk 288 0x80000000000d5e555ddafbb98000000000159209e636e35780000000008b384af5c1e8e1 <|
  consChunk 288 0x80000000000d99b951ac2d0e8000000000477138885ab318800000000024a5e9caf2c6e8 <|
  consChunk 288 0x800000000002c6652203fc7780000000001047a3ddb45cbe8000000000334cd1745cf09d <|
  consChunk 288 0x8000000000054aa84391b3bc800000000005f35c0248bfeb800000000019cdcc65925845 <|
  consChunk 288 0x8000000000053735ea3601d980000000000e813b62c1369b80000000002600599fada632 <|
  consChunk 288 0x800000000011b2a2e91bc93180000000000baef8d2f474ba80000000000cef82878a9890 <|
  consChunk 288 0x800000000000046213aa8b9980000000000e6125972a914380000000001370a2a76d4f62 <|
  0x800000000000e084b472c8b48000000000014030f731bd388000000000000001ab3701eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `797` pass. -/
theorem node0797_first : firstCheck 797 node0797 = true := by
  cega

/-- The fields `13` to `24` of the node `797` pass. -/
theorem node0797_second : fieldsCheck 13 12 797 node0797 = true := by
  cega

/-- The stored value of the node `798`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0798 : ℕ :=
  consChunk 288 0x80000000000007bccf0036ce80000000000031092cf1b0117fffffffffffe23e5a31c0f2 <|
  consChunk 288 0x80000000000004c3c3016e907ffffffffffff39bf05604267ffffffffffff70b51598bb4 <|
  consChunk 288 0x7ffffffffffffae4a5bb868680000000000004a59b9c62e17ffffffffffffbb030f4af46 <|
  consChunk 288 0x80000000000001e8c421f3af7ffffffffffffdace3f87ba780000000000002216753e414 <|
  consChunk 288 0x7fffffffffffffdcd8f007bd7ffffffffffffea8fc60b273800000000000028aa79cd5aa <|
  consChunk 288 0x7fffffffffffff50884c57a58000000000000258b123bbe4800000000000001008079744 <|
  consChunk 288 0x7fffffffffffffd77582a273800000000000011facc299227fffffffffffff5baa7dcb99 <|
  consChunk 288 0x7ffffffffffffe5f986452ab7fffffffffffff50b0f0f1747fffffffffffff8b697279f4 <|
  consChunk 288 0x80000000025c4dcb27022a908000000004c94294ad196d5a7fffffffffffffaca39edc1b <|
  consChunk 288 0x80000000010cdd07afab9df18000000000735654fb30dd4c8000000000232bdc0854860c <|
  consChunk 288 0x80000000000de7382d12311c800000000016acd31646e74580000000008f6a14ac18967f <|
  consChunk 288 0x80000000000ee3a1cc8b730c800000000047572fff40293c80000000002289334a69739a <|
  consChunk 288 0x800000000002c7e04c548a6680000000001116006001eb9c800000000032a34202a5a8d0 <|
  consChunk 288 0x8000000000057c19900b2a2b800000000005db6f48078e58800000000019716d7a21d23f <|
  consChunk 288 0x800000000005b6dba741f47580000000000e8fdf83609aad800000000025f8d676ed9e6e <|
  consChunk 288 0x80000000001258ad6f23f88f80000000000a89df0b88012c80000000000ce8404e6fadc6 <|
  consChunk 288 0x800000000000047ff707c27880000000000e95b1703a85e080000000001309c5945b121f <|
  0x800000000000e105134d226f80000000000144edd6eb849c8000000000000001b22ca0cb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `798` pass. -/
theorem node0798_first : firstCheck 798 node0798 = true := by
  cega

/-- The fields `13` to `24` of the node `798` pass. -/
theorem node0798_second : fieldsCheck 13 12 798 node0798 = true := by
  cega

/-- The stored value of the node `799`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0799 : ℕ :=
  consChunk 288 0x80000000000007f5949316d78000000000003214875e59b27fffffffffffe10d29f11ee9 <|
  consChunk 288 0x80000000000004fa242bb1f67ffffffffffff3743084b6d47ffffffffffff6a9e18ce340 <|
  consChunk 288 0x7ffffffffffffad7a355e61180000000000004c4ecbda0107ffffffffffffb8d0bf08926 <|
  consChunk 288 0x80000000000001e65528316f7ffffffffffffd9c9e964b9c8000000000000243611431cd <|
  consChunk 288 0x7fffffffffffffcef711bfd97ffffffffffffea2de102224800000000000029609028dca <|
  consChunk 288 0x7fffffffffffff5597406267800000000000026cd3ad828b800000000000000dc1ae986b <|
  consChunk 288 0x7fffffffffffffd9b468bd0b8000000000000120b94edd137fffffffffffff5df9cb1a36 <|
  consChunk 288 0x7ffffffffffffe61d78e15c67fffffffffffff4b405e62dc7fffffffffffff79174df301 <|
  consChunk 288 0x800000000262d03b608a7ef58000000004ce65ad18ffcfd87fffffffffffffabeda3221f <|
  consChunk 288 0x80000000010cab064723e24480000000007053e01912012780000000002503c48985d225 <|
  consChunk 288 0x80000000000e73f2763a7478800000000017e9fa23a75534800000000093999d78d9d1a2 <|
  consChunk 288 0x8000000000103da9b64bc8988000000000471ae8962bc11b8000000000207539958705ee <|
  consChunk 288 0x800000000002c8a409aa7b15800000000011fe937b82e180800000000031e56ae2238ea7 <|
  consChunk 288 0x800000000005b9d377991af4800000000005cb8e9487406d80000000001903b48fb67fdf <|
  consChunk 288 0x800000000006520f4fe305f280000000000e9de19d8a0458800000000025d5605b18a973 <|
  consChunk 288 0x80000000001300bdbef17f6c80000000000969f90fb2590d80000000000cd8c2a3513781 <|
  consChunk 288 0x800000000000049e8b32d3c080000000000ecbb6830283ca8000000000128e8c94e975b2 <|
  0x800000000000e183debf258780000000000149b028edf1ee8000000000000001b92a6b5c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `799` pass. -/
theorem node0799_first : firstCheck 799 node0799 = true := by
  cega

/-- The fields `13` to `24` of the node `799` pass. -/
theorem node0799_second : fieldsCheck 13 12 799 node0799 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
