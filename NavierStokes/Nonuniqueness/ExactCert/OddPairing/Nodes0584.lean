/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0572
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4672` to `4679` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4672` to `4679`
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

* `node4672` to `node4679`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4672_first`, `_second` to `node4679_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4672`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4672 : ℕ :=
  consChunk 288 0x7ffffffffffffa70f599e4027fffffffffffeec647be327580000000000014da325e20ee <|
  consChunk 288 0x7ffffffffffffc28f87018ad80000000000002f805af3dbb800000000000010d317b3f30 <|
  consChunk 288 0x80000000000000b06cbe67cc7fffffffffffffaf269d1431800000000000011e74a1593b <|
  consChunk 288 0x800000000000002b939c2c1680000000000001264ee628257ffffffffffffe1e8bf4ef87 <|
  consChunk 288 0x8000000000000057b773abc98000000000000082b6f0b2d87fffffffffffffc6e29efae3 <|
  consChunk 288 0x800000000000005bf4d02b297fffffffffffff19c2bfbb2f800000000000008101c7d9ec <|
  consChunk 288 0x8000000000000008d3a2b1077fffffffffffffe9924087ba80000000000000be746115d4 <|
  consChunk 288 0x80000000000000adf404358a7fffffffffffffbda74b06f17fffffffffffffc79e121e1c <|
  consChunk 288 0x800000039f67b3ac115fe38780000002b4b28186c77e481880000000000000031b42362d <|
  consChunk 288 0x800000009a34bd1b7bc6928f800000011a8cf9664004cd5980000002968278c36143fc89 <|
  consChunk 288 0x8000000006979ef5fe5915a38000000049365431d07659a1800000007dbff0fbd45056b0 <|
  consChunk 288 0x800000000eafda2740f423cc800000001b604fead04378438000000025e83bb7ac283a27 <|
  consChunk 288 0x8000000004b036e3f36b1de58000000006e37148c640cda18000000004a7dc9eb44b06fb <|
  consChunk 288 0x8000000004f11961bef98ec680000000001f0bbf6b39b5c68000000005bf93254835d3d5 <|
  consChunk 288 0x800000000252d7094badd1c9800000000289437b3c6d2bbd80000000014f0d9ab157147d <|
  consChunk 288 0x80000000000f6290f224702e800000000242ba46e24d53e5800000000052c039ba728bea <|
  consChunk 288 0x800000000000001f10df20ee80000000000a73d8b2a22f988000000001588e217001a4fc <|
  0x80000000000da338cfd1ea4b80000000000db476379bc77e80000000000000002ffe62f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4672` pass. -/
theorem node4672_first : firstCheck 4672 node4672 = true := by
  cega

/-- The fields `13` to `24` of the node `4672` pass. -/
theorem node4672_second : fieldsCheck 13 12 4672 node4672 = true := by
  cega

/-- The stored value of the node `4673`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4673 : ℕ :=
  consChunk 288 0x7ffffffffffffa7f9e52e0ed7fffffffffffeea2b8f6790d80000000000015084ea6247e <|
  consChunk 288 0x7ffffffffffffc2824fdac3c80000000000002fa58e7ca8f80000000000000fe3dc74597 <|
  consChunk 288 0x80000000000000afa0b1dd747fffffffffffffb0f6ada8e880000000000001140cc654e0 <|
  consChunk 288 0x8000000000000031882021bd8000000000000121ff8e5bf37ffffffffffffe1a677edd43 <|
  consChunk 288 0x800000000000005a700c6921800000000000008164d7f1557fffffffffffffc856596cdc <|
  consChunk 288 0x80000000000000597f4f27d17fffffffffffff17d388d4e68000000000000083e8d17667 <|
  consChunk 288 0x8000000000000006c5d9d9a77fffffffffffffeea2fbf32680000000000000be9cf69953 <|
  consChunk 288 0x80000000000000b1b7b849687fffffffffffffbac569892d7fffffffffffffc7b496da2a <|
  consChunk 288 0x80000003a428e8ed3d571faf80000002b5d8655b7af761358000000000000001784b2d5f <|
  consChunk 288 0x800000009acaaa2345da95e8800000011af807922f8417cc80000002988e07f9cad7b647 <|
  consChunk 288 0x8000000006988e83bdca2b2880000000494e842ceb1f7bb3800000007e480c189dd2e80f <|
  consChunk 288 0x800000000eb37be7c79399e9800000001b8dab8cf48766dd80000000260142edbcaa14b7 <|
  consChunk 288 0x8000000004b39da87fd5ba2b8000000006e4103506a22c718000000004a6906a7fd1ba01 <|
  consChunk 288 0x8000000004f854b6317f049c80000000001efc7ac6434b698000000005c9e0d5afe4448d <|
  consChunk 288 0x80000000025030f38f04338680000000028c42220a61f5b580000000014ee77cd0839169 <|
  consChunk 288 0x80000000000f194ced74b64a8000000002442174c0523a3480000000005317ca594f6459 <|
  consChunk 288 0x800000000000001fbcd5767a80000000000a6e3951b9cd8380000000015cdcfa17d3073c <|
  0x80000000000db470a94ae2f980000000000dc5d9462de5d88000000000000000308c3c38

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4673` pass. -/
theorem node4673_first : firstCheck 4673 node4673 = true := by
  cega

/-- The fields `13` to `24` of the node `4673` pass. -/
theorem node4673_second : fieldsCheck 13 12 4673 node4673 = true := by
  cega

/-- The stored value of the node `4674`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4674 : ℕ :=
  consChunk 288 0x7ffffffffffffa8e7afeda567fffffffffffee7e651eb1a78000000000001536cff40abb <|
  consChunk 288 0x7ffffffffffffc2756e522fa80000000000002fcd61e833580000000000000ef2b0d5c68 <|
  consChunk 288 0x80000000000000aef78aa5a57fffffffffffffb2bd10c4e08000000000000109788160e4 <|
  consChunk 288 0x80000000000000379172733a800000000000011d8548c3b57ffffffffffffe163c46789f <|
  consChunk 288 0x800000000000005d43db40df80000000000000800b5ceec97fffffffffffffc9a9f431b5 <|
  consChunk 288 0x8000000000000056dd2cfeda7fffffffffffff15edd901e48000000000000086cdbacc1f <|
  consChunk 288 0x800000000000000498a1585c7ffffffffffffff3bc2bfa3280000000000000bebfbc9e55 <|
  consChunk 288 0x80000000000000b5705ce1727fffffffffffffb7dd044abe7fffffffffffffc7f0a5165e <|
  consChunk 288 0x80000003a8f83ed60ab0eef980000002b708923bcbdb4f7e7fffffffffffffffafe27352 <|
  consChunk 288 0x800000009b61efaf43aa6002800000011b627e63febebc59800000029a989288cfe899fb <|
  consChunk 288 0x8000000006998091c74ea68980000000496641a1ac666db4800000007ed005361172b7e6 <|
  consChunk 288 0x800000000eb6cd2a82624e3d800000001bbb10c4b4c9834780000000261adc0d22b3033f <|
  consChunk 288 0x8000000004b6ff3cd6d5d1e88000000006e4dc8f55e3b6b28000000004a53c707f654b13 <|
  consChunk 288 0x8000000004ff75015f8f1e9a80000000001eef0abfdd025b8000000005d46a553148d171 <|
  consChunk 288 0x80000000024d91a40de3d5de80000000028f452f47f1d67380000000014e9c862d729def <|
  consChunk 288 0x80000000000ed8d7e351934a800000000245a942d5c71d4e80000000005361803e3e2601 <|
  consChunk 288 0x80000000000000206cf3983b80000000000a62bdd46704358000000001611da137677afb <|
  0x80000000000dc5b43995b00280000000000dd74837270c138000000000000000311b1ea9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4674` pass. -/
theorem node4674_first : firstCheck 4674 node4674 = true := by
  cega

/-- The fields `13` to `24` of the node `4674` pass. -/
theorem node4674_second : fieldsCheck 13 12 4674 node4674 = true := by
  cega

/-- The stored value of the node `4675`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4675 : ℕ :=
  consChunk 288 0x7ffffffffffffa9d84fcbf987fffffffffffee593dcf33eb8000000000001565bdb2db05 <|
  consChunk 288 0x7ffffffffffffc268aca6d3080000000000002ff82e9c99480000000000000dffe2d3f51 <|
  consChunk 288 0x80000000000000ae74e0ea8e7fffffffffffffb477ffbb3e80000000000000feba016ede <|
  consChunk 288 0x800000000000003dae7848478000000000000118e0c901f27ffffffffffffe1208f1e1d4 <|
  consChunk 288 0x800000000000006033b67736800000000000007eaae5a7fa7fffffffffffffcadac7120d <|
  consChunk 288 0x80000000000000540de83c377fffffffffffff1411a458388000000000000089afe46ff9 <|
  consChunk 288 0x80000000000000024af86b9f7ffffffffffffff8dbcb683680000000000000bedccf3904 <|
  consChunk 288 0x80000000000000b91ccebf457fffffffffffffb4ef0f23ac7fffffffffffffc8535f72bd <|
  consChunk 288 0x80000003add5e821d829d3f980000002b8431f4b26adc4737ffffffffffffffdc0e8af7c <|
  consChunk 288 0x800000009bfa925f2bcac1b1800000011bcc5d74fb7875e7800000029ca20f4c6c100e77 <|
  consChunk 288 0x80000000069a759703cdae7180000000497d8dffb588939b800000007f57db166f8f3b47 <|
  consChunk 288 0x800000000eb9cfa62783f709800000001be87c44b5e75a1f800000002635098aa316e750 <|
  consChunk 288 0x8000000004ba5b95ef3e813d8000000006e5d8163a81ce548000000004a3e14c079412de <|
  consChunk 288 0x80000000050679089fa3067080000000001ee333d40dec1a8000000005df2e6f2055e7d7 <|
  consChunk 288 0x80000000024afa097475dffa8000000002924c8635bd7bd680000000014e2dab122ccc01 <|
  consChunk 288 0x80000000000ea132907611878000000002475234c693b5928000000000539d5ccf9a7960 <|
  consChunk 288 0x800000000000002121568c2680000000000a51a3de9385048000000001654dec1305cafd <|
  0x80000000000dd703a528e9c780000000000de8c32c447fe8800000000000000031ab07f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4675` pass. -/
theorem node4675_first : firstCheck 4675 node4675 = true := by
  cega

/-- The fields `13` to `24` of the node `4675` pass. -/
theorem node4675_second : fieldsCheck 13 12 4675 node4675 = true := by
  cega

/-- The stored value of the node `4676`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4676 : ℕ :=
  consChunk 288 0x7ffffffffffffaacb4da494c7fffffffffffee333383846580000000000015952019bc13 <|
  consChunk 288 0x7ffffffffffffc25bccec45280000000000003026581c92980000000000000d0bcabaf54 <|
  consChunk 288 0x80000000000000ae1cbdc38e7fffffffffffffb62582b45f80000000000000f3d3e48e19 <|
  consChunk 288 0x8000000000000043dde50468800000000000011413092ada7ffffffffffffe0dcbd803ab <|
  consChunk 288 0x8000000000000063409d9059800000000000007d43dda1ea7fffffffffffffcbe5e65f39 <|
  consChunk 288 0x8000000000000051112321a37fffffffffffff123ec349ed800000000000008c8eba34f6 <|
  consChunk 288 0x7fffffffffffffffdbcdd21a7ffffffffffffffdffa3682480000000000000bef44b6acf <|
  consChunk 288 0x80000000000000bcbbeeb2797fffffffffffffb1fc7da0197fffffffffffffc8ddf60002 <|
  consChunk 288 0x80000003b2c223f73649b4ef80000002b9882b18d0a411c87ffffffffffffffbaa4d9c1e <|
  consChunk 288 0x800000009c949a5ce9090477800000011c35a9accef288c1800000029eaa7e86e5d961d3 <|
  consChunk 288 0x80000000069b6e3c5929cc1a8000000049946c6527c3a237800000007fdf8f38d74c5653 <|
  consChunk 288 0x800000000ebc8585d436dce0800000001c15eb94489c6b6c80000000264fcf03b328b2dc <|
  consChunk 288 0x8000000004bdb2b4c377c1fe8000000006e704cce266d6748000000004a27fb844e3e85f <|
  consChunk 288 0x80000000050d5fc0cd56f67880000000001ed8b6c5f630068000000005ea2c12367a9734 <|
  consChunk 288 0x8000000002486b12c5e8ad6b8000000002955812a1bd6c4c80000000014d9c064f737657 <|
  consChunk 288 0x80000000000e724c2e8b19c38000000002491cd77c28d4ff800000000053cb6c02a173ac <|
  consChunk 288 0x8000000000000021da1c3a6180000000000a3b3cdb7b15f08000000001696bc7d0261e6a <|
  0x80000000000de85f13ee799c80000000000dfa4a4a93bb798000000000000000323bf59a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4676` pass. -/
theorem node4676_first : firstCheck 4676 node4676 = true := by
  cega

/-- The fields `13` to `24` of the node `4676` pass. -/
theorem node4676_second : fieldsCheck 13 12 4676 node4676 = true := by
  cega

/-- The stored value of the node `4677`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4677 : ℕ :=
  consChunk 288 0x7ffffffffffffabc02a451d67fffffffffffee0c35e669e780000000000015c4ffdd7eb1 <|
  consChunk 288 0x7ffffffffffffc24e8d1e75c8000000000000305847c845b80000000000000c16c6a15c5 <|
  consChunk 288 0x80000000000000adf3649db87fffffffffffffb7c385759780000000000000e8c8fe0ef3 <|
  consChunk 288 0x800000000000004a1e534f5c800000000000010f1d22e4d77ffffffffffffe098331c153 <|
  consChunk 288 0x80000000000000666b9c3615800000000000007bd6b7c7e37fffffffffffffccc8448c59 <|
  consChunk 288 0x800000000000004de68de1347fffffffffffff1075022703800000000000008f69a4f580 <|
  consChunk 288 0x7ffffffffffffffd4a0c677e8000000000000003255eb14b80000000000000bf06508f80 <|
  consChunk 288 0x80000000000000c04c9d10547fffffffffffffaf064fc0aa7fffffffffffffc9919b5c8b <|
  consChunk 288 0x80000003b7bd364cfe69524380000002bad7d3982bec1dc97ffffffffffffff96b06eaef <|
  consChunk 288 0x800000009d3011f7f7e8470a800000011c9e6bdc2a516d4a80000002a0b1e66ee81cc9c4 <|
  consChunk 288 0x80000000069c6b50cbf2eda58000000049aae10a98ec5b078000000080672470119ebd63 <|
  consChunk 288 0x800000000ebef12bf3b40280800000001c435c9753c57b9c80000000266b30e923d2be34 <|
  consChunk 288 0x8000000004c104a3998e19bd8000000006e864eb3d76c6428000000004a1188bba5a9432 <|
  consChunk 288 0x800000000514283b724b0e8d80000000001ecf4bf07e67448000000005f5623e8fc1ddf5 <|
  consChunk 288 0x800000000245e5ab0fe1a8bf80000000029867c6996b2b2380000000014ce8ccd98abd31 <|
  consChunk 288 0x80000000000e4c00e08a715a80000000024b09be5ac3e6ee800000000053ebc49e9f408e <|
  consChunk 288 0x8000000000000022976374c380000000000a1fed914dbe2280000000016d7535ee9d1898 <|
  0x80000000000df9c6b174896780000000000e0bddbaa22727800000000000000032cde4dc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4677` pass. -/
theorem node4677_first : firstCheck 4677 node4677 = true := by
  cega

/-- The fields `13` to `24` of the node `4677` pass. -/
theorem node4677_second : fieldsCheck 13 12 4677 node4677 = true := by
  cega

/-- The stored value of the node `4678`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4678 : ℕ :=
  consChunk 288 0x7ffffffffffffacb66410b927fffffffffffede43427b1e080000000000015f565d8e6f1 <|
  consChunk 288 0x7ffffffffffffc240abb3ada8000000000000308e6817f7480000000000000b213556a59 <|
  consChunk 288 0x80000000000000adfd15df3a7fffffffffffffb94feea81f80000000000000dd9c15a387 <|
  consChunk 288 0x80000000000000506e610eeb800000000000010a0023909b7ffffffffffffe052d50ef11 <|
  consChunk 288 0x8000000000000069b5a987ab800000000000007a63f09c927fffffffffffffcd7ed7d23f <|
  consChunk 288 0x800000000000004a8dce29be7fffffffffffff0eb4328a4f80000000000000923ffaa10a <|
  consChunk 288 0x7ffffffffffffffa94a9583b80000000000000084a9f0c1580000000000000bf130213fa <|
  consChunk 288 0x80000000000000c3cdb4c4f27fffffffffffffac0da0478d7fffffffffffffca6f7867cb <|
  consChunk 288 0x80000003bcc75feeb236705580000002bc322e9c41c119e77ffffffffffffff70205f12d <|
  consChunk 288 0x800000009dcd03dce4b1c616800000011d06ae97c17081d080000002a2b84eace0a717e7 <|
  consChunk 288 0x80000000069d6db73bd700988000000049c0f07c3c231aa48000000080ee9d3f0db40a8a <|
  consChunk 288 0x800000000ec114ef707f4059800000001c70cd0366c8583d80000000268733ff34dc6948 <|
  consChunk 288 0x8000000004c45171f03796958000000006e9fac56a261e2a80000000049facadfd8f0f4a <|
  consChunk 288 0x80000000051ad19159310f0680000000001ec69fc6d783c8800000000600cfe93932c9f1 <|
  consChunk 288 0x8000000002436ab403ae887580000000029b7b96b841547580000000014c1540f7bf31d0 <|
  consChunk 288 0x80000000000e2e18590ffeb180000000024d197c44f6c06f800000000053fe8914512762 <|
  consChunk 288 0x8000000000000023594bfe9e80000000000a002d6735f47e8000000001716847b04e7feb <|
  0x80000000000e0b3aacccc4dd80000000000e1d7da85b1c1b80000000000000003360d2ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4678` pass. -/
theorem node4678_first : firstCheck 4678 node4678 = true := by
  cega

/-- The fields `13` to `24` of the node `4678` pass. -/
theorem node4678_second : fieldsCheck 13 12 4678 node4678 = true := by
  cega

/-- The stored value of the node `4679`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4679 : ℕ :=
  consChunk 288 0x7ffffffffffffadad7beeed37fffffffffffedbb1d46be5180000000000016265ac0624c <|
  consChunk 288 0x7ffffffffffffc231eba197c800000000000030c9206b7dd80000000000000a2b71f2034 <|
  consChunk 288 0x80000000000000ae3dd8c6b17fffffffffffffbac8b43f3d80000000000000d24fae5074 <|
  consChunk 288 0x8000000000000056ccc7ebe78000000000000104bce5717c7ffffffffffffe00c8d0b87c <|
  consChunk 288 0x800000000000006d1f8b191f8000000000000078ec105bac7fffffffffffffce06bb557b <|
  consChunk 288 0x8000000000000047066997917fffffffffffff0cfc3ab478800000000000009510f009a6 <|
  consChunk 288 0x7ffffffffffffff7bab0dc49800000000000000d6d10380e80000000000000bf1a8920fe <|
  consChunk 288 0x80000000000000c73e073b577fffffffffffffa913b184227fffffffffffffcb78a133cc <|
  consChunk 288 0x80000003c1e0d7dc3f0b041a80000002bd9744745e6669c77ffffffffffffff46e2e8ecb <|
  consChunk 288 0x800000009e6b794b8c05e856800000011d6e7bc928eb9ba680000002a4bdbbbe3b7c1847 <|
  consChunk 288 0x80000000069e7651a26decbc8000000049d69ec9d7537900800000008175fa54e03be7f1 <|
  consChunk 288 0x800000000ec2f2e0fb8bd4a8800000001c9e39e04cdeb53e8000000026a3dcce6241617b <|
  consChunk 288 0x8000000004c7992ff86f34668000000006ebc8af71d4a64d80000000049e3d0998bb1dde <|
  consChunk 288 0x8000000005215acf60893a6880000000001ebe5169837bd680000000060c73db92df8043 <|
  consChunk 288 0x800000000240fb0086faf41b80000000029e9375e4e0df5b80000000014b22a7871211d7 <|
  consChunk 288 0x80000000000e184517f6e4cb80000000024f4c99a711e97a80000000005403e8b2b788b4 <|
  consChunk 288 0x80000000000000241ff694c2800000000009dc857fbb60e88000000001754319f3d23802 <|
  0x80000000000e1cbb3826a80f80000000000e2f2a42a0eaa8800000000000000033f4bc3a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4679` pass. -/
theorem node4679_first : firstCheck 4679 node4679 = true := by
  cega

/-- The fields `13` to `24` of the node `4679` pass. -/
theorem node4679_second : fieldsCheck 13 12 4679 node4679 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
