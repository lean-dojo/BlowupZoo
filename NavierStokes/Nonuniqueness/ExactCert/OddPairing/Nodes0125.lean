/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0113
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1000` to `1007` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1000` to `1007`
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

* `node1000` to `node1007`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1000_first`, `_second` to `node1007_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1000`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1000 : ℕ :=
  consChunk 288 0x80000000000034b5c950c349800000000000c7d096b1d1db7fffffffffff276bdb7320e2 <|
  consChunk 288 0x800000000000187c6133f2c07fffffffffffca5cd5dee1e57fffffffffffce2f0c71781b <|
  consChunk 288 0x7ffffffffffff0e3e5a9168d8000000000000bdc1530c55f7fffffffffffdeeb40727cae <|
  consChunk 288 0x8000000000000384657534247ffffffffffff6aa291497f080000000000014ca4a855c69 <|
  consChunk 288 0x7ffffffffffff8eb7ba552eb7ffffffffffff9fa208311e68000000000000c67ca172b27 <|
  consChunk 288 0x7ffffffffffffc7aca5ea05d80000000000006b2e124df9080000000000002ad8cce6583 <|
  consChunk 288 0x7ffffffffffffd0598753a0c800000000000061e7a5c21c27ffffffffffffc11ea28545d <|
  consChunk 288 0x7ffffffffffffa96fb8f2091800000000000001c4af27acb7ffffffffffffc69f63b7d97 <|
  consChunk 288 0x80000000009ce2726b1bf0288000000000e09935e2b1c5487fffffffffffff6eaaea0f1d <|
  consChunk 288 0x80000000002a7a2367069a60800000000038d79b8956522580000000004d07ed0f854390 <|
  consChunk 288 0x800000000016b0f3aa9b149f80000000001dcaeef6d34c5180000000001db4ecab6ce027 <|
  consChunk 288 0x800000000002fb8fa6c6d1958000000000043cb9b1710a1080000000000670d7666c3690 <|
  consChunk 288 0x800000000001af055ce8155080000000000c5af1235bcc4a8000000000254756ca3eddaf <|
  consChunk 288 0x800000000001e1a7acfa040580000000000d3b7433524b768000000000002b1f8fe64059 <|
  consChunk 288 0x800000000000fbf18ce8f3e080000000000138721b334c8f800000000004e8337621029b <|
  consChunk 288 0x80000000000f1b6f79cc476f800000000001555480d744a980000000000d52696362d732 <|
  consChunk 288 0x8000000000001697aa55d66280000000000ac65b03aa43a28000000000018ef85597ae50 <|
  0x80000000000068e0067592bb8000000000028f285dc4590680000000000000040744629e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1000` pass. -/
theorem node1000_first : firstCheck 1000 node1000 = true := by
  cega

/-- The fields `13` to `24` of the node `1000` pass. -/
theorem node1000_second : fieldsCheck 13 12 1000 node1000 = true := by
  cega

/-- The stored value of the node `1001`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1001 : ℕ :=
  consChunk 288 0x8000000000003292fb4b12bc800000000000c033f4d0cba07fffffffffff2fea1d3d1b43 <|
  consChunk 288 0x80000000000017921b5aadb07fffffffffffcc7fd4a900567fffffffffffd006b2a13a5a <|
  consChunk 288 0x7ffffffffffff18156d0e2978000000000000b6981937ea17fffffffffffe0343bcf255e <|
  consChunk 288 0x800000000000037ba45edb867ffffffffffff72909de4436800000000000140e3625d165 <|
  consChunk 288 0x7ffffffffffff954b91ac8497ffffffffffffa2f7ffbd4f68000000000000c00f4de5fe7 <|
  consChunk 288 0x7ffffffffffffc858d8ade9e80000000000006821bf1aba0800000000000028de2337e9c <|
  consChunk 288 0x7ffffffffffffd2ceee95d4380000000000005c0a11f00267ffffffffffffc324bee05c1 <|
  consChunk 288 0x7ffffffffffffae1274b12f780000000000000210c6919f17ffffffffffffc76cb12005d <|
  consChunk 288 0x8000000000964542275a23d78000000000d7a815644558277fffffffffffff80b61b56b0 <|
  consChunk 288 0x800000000028b39140a1a1d780000000003653fee33f3ec2800000000049a09f8466a802 <|
  consChunk 288 0x800000000015d7921a97521080000000001ce1ee42fc222780000000001c9caff5d55497 <|
  consChunk 288 0x800000000002ccdccd00b7938000000000044e768ccf0d3d8000000000065ba829464628 <|
  consChunk 288 0x8000000000019502059b7a3980000000000c53537c2fc60980000000002347728db4abc5 <|
  consChunk 288 0x800000000001b1bb752f3a3580000000000ca366b9fb75a380000000000035c19125d11d <|
  consChunk 288 0x800000000000cad8e530a0748000000000012184a5d13deb800000000004fa2e341d240c <|
  consChunk 288 0x80000000000e8ccaf615174680000000000124cc6914701980000000000c8ebc9fb64491 <|
  consChunk 288 0x80000000000015b7ea56cfc580000000000a8681a12fb9ff8000000000015cd8b13dbcc5 <|
  0x80000000000066986a41f87b8000000000027e584b7d79688000000000000003ec363101

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1001` pass. -/
theorem node1001_first : firstCheck 1001 node1001 = true := by
  cega

/-- The fields `13` to `24` of the node `1001` pass. -/
theorem node1001_second : fieldsCheck 13 12 1001 node1001 = true := by
  cega

/-- The stored value of the node `1002`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1002 : ℕ :=
  consChunk 288 0x8000000000003082fc96d518800000000000b8cb666454087fffffffffff3825320b63e9 <|
  consChunk 288 0x80000000000016ad688b75347fffffffffffce9121feff037fffffffffffd1d34ad1e2d7 <|
  consChunk 288 0x7ffffffffffff219c042d7ef8000000000000af930300d897fffffffffffe173015f033a <|
  consChunk 288 0x800000000000037112bb03527ffffffffffff7a1aeced92a80000000000013564fc004f6 <|
  consChunk 288 0x7ffffffffffff9b877400ea07ffffffffffffa63ca9b3ba08000000000000b9bb462a256 <|
  consChunk 288 0x7ffffffffffffc91cbe064258000000000000651a3e8e5c0800000000000026f637d512f <|
  consChunk 288 0x7ffffffffffffd52c2ce30638000000000000567aa99762d7ffffffffffffc52302a758f <|
  consChunk 288 0x7ffffffffffffb280d4a65138000000000000024fac6f6bf7ffffffffffffc849a521020 <|
  consChunk 288 0x80000000008fe83756c188b78000000000cf068265ae9cf87fffffffffffff9162baa68c <|
  consChunk 288 0x800000000026facb0037b621800000000033e86c9259c12780000000004659ff309cfa57 <|
  consChunk 288 0x800000000015076c423cb27480000000001bfab358200d1780000000001b8aab534b9bab <|
  consChunk 288 0x800000000002a5869a65f4fb8000000000045cd47a52869d8000000000064428417b8cba <|
  consChunk 288 0x8000000000017c56a39da32180000000000c45a0d43234b18000000000215ef7e2e7adab <|
  consChunk 288 0x800000000001859f46e9ab0580000000000c0f7d7906c59e80000000000044916b930775 <|
  consChunk 288 0x800000000000a2347b04ed818000000000010c18049d823d80000000000509eff1a4ca32 <|
  consChunk 288 0x80000000000dff23b7f22bd2800000000000f95e333a8a4380000000000bd276dcf12186 <|
  consChunk 288 0x80000000000014de9d38ee2f80000000000a4520d7b3d49e8000000000012f272550c217 <|
  0x80000000000064582e5b838f8000000000026ded1acdbcb18000000000000003d1d5605f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1002` pass. -/
theorem node1002_first : firstCheck 1002 node1002 = true := by
  cega

/-- The fields `13` to `24` of the node `1002` pass. -/
theorem node1002_second : fieldsCheck 13 12 1002 node1002 = true := by
  cega

/-- The stored value of the node `1003`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1003 : ℕ :=
  consChunk 288 0x8000000000002e85b38b8d34800000000000b19882d891c67fffffffffff401c849ef021 <|
  consChunk 288 0x80000000000015ce8ae1d5907fffffffffffd090af1bf6dd7fffffffffffd3944442e903 <|
  consChunk 288 0x7ffffffffffff2ad20902dc48000000000000a8b580311127fffffffffffe2a77b1277f3 <|
  consChunk 288 0x8000000000000364eb4c08a57ffffffffffff81456558ef780000000000012a2d92dbad4 <|
  consChunk 288 0x7ffffffffffffa16efc4d9cc7ffffffffffffa96ec5d46068000000000000b384236ffa5 <|
  consChunk 288 0x7ffffffffffffc9f4fdb0a4280000000000006219c6fd242800000000000025211cdf07c <|
  consChunk 288 0x7ffffffffffffd7712fc6fff800000000000051369e868997ffffffffffffc7186d9387a <|
  consChunk 288 0x7ffffffffffffb6bbc18068d80000000000000282c23950d7ffffffffffffc9341ff7b92 <|
  consChunk 288 0x800000000089ca934bca5d2e8000000000c6b4b034f987bc7fffffffffffffa0c4fa97e6 <|
  consChunk 288 0x800000000025505b7834ae4f80000000003194cbea7d33b6800000000043341cc654b924 <|
  consChunk 288 0x8000000000144022482972e480000000001b1611b34ecd3380000000001a7f56ccd24eff <|
  consChunk 288 0x80000000000284a842850eec80000000000468002d13258a8000000000062a9fd6fa7493 <|
  consChunk 288 0x80000000000164fb6d74074f80000000000c3249052f059a80000000001f8d9002cc5eac <|
  consChunk 288 0x8000000000015d262c3c9cd980000000000b7ff417343fee80000000000056cc4329ca56 <|
  consChunk 288 0x800000000000814367beb780800000000000f81dabd89110800000000005175904634175 <|
  consChunk 288 0x80000000000d72f4134c1f1e800000000000d2c5022d565180000000000b1dce41a660fb <|
  consChunk 288 0x800000000000140be25c90e680000000000a028b0e138c8380000000000105c121dbc9b4 <|
  0x800000000000622000f278318000000000025de792199ca48000000000000003b8224f0a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1003` pass. -/
theorem node1003_first : firstCheck 1003 node1003 = true := by
  cega

/-- The fields `13` to `24` of the node `1003` pass. -/
theorem node1003_second : fieldsCheck 13 12 1003 node1003 = true := by
  cega

/-- The stored value of the node `1004`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1004 : ℕ :=
  consChunk 288 0x8000000000002c9af63f09d7800000000000aa9c8be86f537fffffffffff47cfcde18e92 <|
  consChunk 288 0x80000000000014f5ba5628557fffffffffffd27e808994e37fffffffffffd549251bf501 <|
  consChunk 288 0x7ffffffffffff33b79d0d1dd8000000000000a2028a8af787fffffffffffe3d19ffa1a80 <|
  consChunk 288 0x800000000000035765ebd7337ffffffffffff8813df9373180000000000011f408b58948 <|
  consChunk 288 0x7ffffffffffffa705bb2c4947ffffffffffffac8d3ec6ec38000000000000ad6cf9714d7 <|
  consChunk 288 0x7ffffffffffffcade836197e80000000000005f225b201968000000000000235ec39887c <|
  consChunk 288 0x7ffffffffffffd99e0bf5cf480000000000004c3b139b7a67ffffffffffffc9041bf1315 <|
  consChunk 288 0x7ffffffffffffbac44fabaad800000000000002ab497b7ec7ffffffffffffca2a19d5b07 <|
  consChunk 288 0x800000000083eb240a757de98000000000beb2807509db8f7fffffffffffffaef0834af5 <|
  consChunk 288 0x800000000023b4b51e49f8e980000000002f58cc74ac7bb88000000000402eedc0799b69 <|
  consChunk 288 0x8000000000138152b06c19ce80000000001a34ccba48fe6c8000000000197b058c8ec8b9 <|
  consChunk 288 0x800000000002696db18a8480800000000004702f678305f98000000000060f4e944982e7 <|
  consChunk 288 0x8000000000014ee73e5061c180000000000c19c22a3e88b180000000001dd2c7a677c498 <|
  consChunk 288 0x8000000000013820ee1e6f8280000000000af4f999c177a38000000000006bc06a3030cf <|
  consChunk 288 0x8000000000006749821b52a3800000000000e585fddfd35380000000000522562a5827f3 <|
  consChunk 288 0x80000000000ce8aa8c855e29800000000000b0b79f5aaf6480000000000a70e5e742d28b <|
  consChunk 288 0x800000000000133fd02f4e35800000000009bf0ec44d0ed4800000000000e07c88e0e072 <|
  0x8000000000005ff07f1ecfe38000000000024e4813a4c94080000000000000039f1cc06f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1004` pass. -/
theorem node1004_first : firstCheck 1004 node1004 = true := by
  cega

/-- The fields `13` to `24` of the node `1004` pass. -/
theorem node1004_second : fieldsCheck 13 12 1004 node1004 = true := by
  cega

/-- The stored value of the node `1005`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1005 : ℕ :=
  consChunk 288 0x8000000000002ac28c9b8360800000000000a3d86efe940a7fffffffffff4f3f1070d6df <|
  consChunk 288 0x800000000000142324eea0b47fffffffffffd45aac66951d7fffffffffffd6f18a32709e <|
  consChunk 288 0x7ffffffffffff3c4d15a267680000000000009b7ca8a52e77fffffffffffe4f1731d1fb9 <|
  consChunk 288 0x8000000000000348b761e8047ffffffffffff8e8a1f1d733800000000000114a09c2b031 <|
  consChunk 288 0x7ffffffffffffac4f31313da7ffffffffffffaf972a724788000000000000a7785f2133e <|
  consChunk 288 0x7ffffffffffffcbd67b7330480000000000005c35ca5bdc9800000000000021aefeda18e <|
  consChunk 288 0x7ffffffffffffdbb2f9bfc358000000000000478523e647a7ffffffffffffcae5471e094 <|
  consChunk 288 0x7ffffffffffffbe9bb8a6ac8800000000000002ca67ef9f17ffffffffffffcb29a565f7d <|
  consChunk 288 0x80000000007e4870a72441098000000000b6ff7c0703befa7fffffffffffffbbf861f498 <|
  consChunk 288 0x800000000022282b3fa7149380000000002d33fa38166e9480000000003d4a4295a5cdac <|
  consChunk 288 0x800000000012ca9c5f5af0088000000000195791aed6e8508000000000187df05f071321 <|
  consChunk 288 0x80000000000253141af93764800000000004759cbf54d506800000000005f26e8094e931 <|
  consChunk 288 0x8000000000013a0fd736000280000000000bfc852e7e007f80000000001c2e1436814751 <|
  consChunk 288 0x800000000001165f169c14a780000000000a6eb15f8e271c80000000000082cd3b73376c <|
  consChunk 288 0x8000000000005390cb97e8bc800000000000d4409ab3d1b08000000000052adf3649d95d <|
  consChunk 288 0x80000000000c60a9dbb615b180000000000092ea41653a0e800000000009cbcf9fbcdff0 <|
  consChunk 288 0x800000000000127a746a1ecd8000000000097af5d893f838800000000000bf2920f9d8df <|
  0x8000000000005dca32d122a98000000000023f0ebfa056f3800000000000000386c3e597

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1005` pass. -/
theorem node1005_first : firstCheck 1005 node1005 = true := by
  cega

/-- The fields `13` to `24` of the node `1005` pass. -/
theorem node1005_second : fieldsCheck 13 12 1005 node1005 = true := by
  cega

/-- The stored value of the node `1006`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1006 : ℕ :=
  consChunk 288 0x80000000000028fc325786898000000000009d4cc803800b7fffffffffff566a9390ea5d <|
  consChunk 288 0x8000000000001356ef11e8687fffffffffffd62558a268017fffffffffffd88d266a6b79 <|
  consChunk 288 0x7ffffffffffff4492f77a9f780000000000009525f238fe17fffffffffffe607024396c5 <|
  consChunk 288 0x8000000000000339114813fc7ffffffffffff94abcd741a280000000000010a4fdb24fa0 <|
  consChunk 288 0x7ffffffffffffb14eca20fe37ffffffffffffb28bc9800b88000000000000a1a87802250 <|
  consChunk 288 0x7ffffffffffffccda4f72b3a80000000000005955b1b91768000000000000201185ac7f8 <|
  consChunk 288 0x7ffffffffffffddb0519fa2280000000000004311e920c187ffffffffffffccbb456c93a <|
  consChunk 288 0x7ffffffffffffc24354b5569800000000000002e12ae871c7ffffffffffffcc30f199b19 <|
  consChunk 288 0x800000000078e0e3588e90788000000000af9aca396b079e7fffffffffffffc7eef9a47b <|
  consChunk 288 0x800000000020aaeb9efd837080000000002b25d129550d2780000000003a85bcf4111724 <|
  consChunk 288 0x8000000000121ba096ed6d9e8000000000187ef1e3724ec98000000000178840382e0382 <|
  consChunk 288 0x80000000000240eac2c58e0a80000000000478834772bdb2800000000005d4372ac10bc5 <|
  consChunk 288 0x800000000001266a1b0ab82580000000000bdb0a6259e95180000000001a9ed87d9bb40b <|
  consChunk 288 0x800000000000f7afc467d432800000000009ed341fd1970c8000000000009b630c1fdd99 <|
  consChunk 288 0x800000000000456ab5301430800000000000c43ca77b538180000000000530f58ff12b7b <|
  consChunk 288 0x80000000000bdb4917d263eb800000000000791014d6bebc8000000000092e8db8bb4ee2 <|
  consChunk 288 0x80000000000011bbd4701df08000000000093684f60af1ad800000000000a191f0761e6d <|
  0x8000000000005bada1d7abe2800000000002303b6e74a49f80000000000000036f1685cd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1006` pass. -/
theorem node1006_first : firstCheck 1006 node1006 = true := by
  cega

/-- The fields `13` to `24` of the node `1006` pass. -/
theorem node1006_second : fieldsCheck 13 12 1006 node1006 = true := by
  cega

/-- The stored value of the node `1007`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1007 : ℕ :=
  consChunk 288 0x800000000000274798a0d99d80000000000096f9e55712f47fffffffffff5d52dde879cb <|
  consChunk 288 0x800000000000129133e1a9c07fffffffffffd7deb953c1f37fffffffffffda1bc1d0a07d <|
  consChunk 288 0x7ffffffffffff4c89f3b6e3c80000000000008f00152081b7fffffffffffe71264cc7c46 <|
  consChunk 288 0x8000000000000328a1f0d2777ffffffffffff9a7c772aa888000000000001004fca42bc4 <|
  consChunk 288 0x7ffffffffffffb607d99091e7ffffffffffffb56a8632a3680000000000009bfefd7f246 <|
  consChunk 288 0x7ffffffffffffcde7a2ff1d0800000000000056837d0092180000000000001e85f6751ed <|
  consChunk 288 0x7ffffffffffffdf9688840c680000000000003ede8140d187ffffffffffffce85898b0d7 <|
  consChunk 288 0x7ffffffffffffc5bc94f2a60800000000000002f089d97e87ffffffffffffcd3e4b2ff52 <|
  consChunk 288 0x800000000073b2ea6fc5b0808000000000a8832ace025b2a7fffffffffffffd2e5f4b558 <|
  consChunk 288 0x80000000001f3cfa7cdb818c8000000000292dcc9114db97800000000037e0c9336042ca <|
  consChunk 288 0x80000000001174049f07fbf6800000000017ab5eacc4c15d8000000000169a16e2ddc61c <|
  consChunk 288 0x8000000000023253ad48d2c3800000000004791ad6c28fb3800000000005b4e05b025f23 <|
  consChunk 288 0x80000000000113ea451c124780000000000bb5c677fb66cd8000000000192468bc726854 <|
  consChunk 288 0x800000000000dbe24c013b5d8000000000097090e214a296800000000000b5031abda065 <|
  consChunk 288 0x8000000000003c3147bbebae800000000000b5690cd8d03580000000000534a2a09204d2 <|
  consChunk 288 0x80000000000b58d40455b8c780000000000062dc7d5df9038000000000089914b131b6a0 <|
  consChunk 288 0x8000000000001103edc7c92b800000000008f1fb41005a9d800000000000877e83f1235b <|
  0x800000000000599b35ae7d2080000000000221cda1cef73b80000000000000035812e52b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1007` pass. -/
theorem node1007_first : firstCheck 1007 node1007 = true := by
  cega

/-- The fields `13` to `24` of the node `1007` pass. -/
theorem node1007_second : fieldsCheck 13 12 1007 node1007 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
