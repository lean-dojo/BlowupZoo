/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0981
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7944` to `7951` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7944` to `7951`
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

* `node7944` to `node7951`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7944_first`, `_second` to `node7951_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7944`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7944 : ℕ :=
  consChunk 288 0x7fffffffffffffd4550a83b77fffffffffffffd4ea8e326c80000000000000290d37f4e9 <|
  consChunk 288 0x7fffffffffffffdf3bc3b78d8000000000000023b586bfd38000000000000026f5c6eede <|
  consChunk 288 0x8000000000000018129a7e827ffffffffffffff61be00023800000000000001b70ea029e <|
  consChunk 288 0x7ffffffffffffff884396ea9800000000000000ebe7590bd7fffffffffffffec90a290f7 <|
  consChunk 288 0x800000000000000996a9c66a8000000000000009b8dc4b077ffffffffffffff43848706e <|
  consChunk 288 0x80000000000000035a4f5eae7ffffffffffffff70deb48dd80000000000000000e457167 <|
  consChunk 288 0x8000000000000000cb1ccab07ffffffffffffff9c1d2daf380000000000000036e4fe9cc <|
  consChunk 288 0x8000000000000003580fa4557ffffffffffffffed9a9d5298000000000000005475664c3 <|
  consChunk 288 0x800000001e39221814bbb712800000001bca53f83ac0d25780000000000000017c882999 <|
  consChunk 288 0x80000000107db2f5983191f18000000014c4c47e27bab5e8800000001bd4ee432c1f48c1 <|
  consChunk 288 0x80000000012ddd5c7230a2228000000009989d884bfa75da800000000d7f8afccf7cf8a1 <|
  consChunk 288 0x80000000033c7281c83ffc908000000005608f90610248e080000000079f9a44c2f118b1 <|
  consChunk 288 0x800000000042c2adc6ccd18a800000000235bff8d49e48258000000001293e5e2fe50f83 <|
  consChunk 288 0x8000000000c9615c1907b7b780000000002c31c0ebdcf58980000000019c663c036b327a <|
  consChunk 288 0x8000000000beafc906aa8a5480000000001b8c8f5296724a8000000000a3fd376e29bcf6 <|
  consChunk 288 0x800000000022024d950f1371800000000069e99647e9d05080000000001dac78516538a5 <|
  consChunk 288 0x800000000000000008d2e042800000000016a56e45ae42938000000000340608c89f676d <|
  0x80000000000168218cf985f6800000000000fcdfb0517898800000000000000000e36bbb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7944` pass. -/
theorem node7944_first : firstCheck 7944 node7944 = true := by
  cega

/-- The fields `13` to `24` of the node `7944` pass. -/
theorem node7944_second : fieldsCheck 13 12 7944 node7944 = true := by
  cega

/-- The stored value of the node `7945`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7945 : ℕ :=
  consChunk 288 0x7fffffffffffffd5cafffbe27fffffffffffffd65ebf6afa8000000000000027ac8111a3 <|
  consChunk 288 0x7fffffffffffffe0486c7f4580000000000000228a39ce618000000000000025aa138377 <|
  consChunk 288 0x80000000000000175815defd7ffffffffffffff668ae2960800000000000001a94f4db1e <|
  consChunk 288 0x7ffffffffffffff8be7bf3f8800000000000000e53c5d6e57fffffffffffffed2308ae8c <|
  consChunk 288 0x800000000000000956a0c62f80000000000000099d074fe87ffffffffffffff489c35db8 <|
  consChunk 288 0x80000000000000033578337d7ffffffffffffff73a2b92257ffffffffffffffffc91e410 <|
  consChunk 288 0x8000000000000000d93928eb7ffffffffffffff9ed937bd2800000000000000366d1b7fa <|
  consChunk 288 0x80000000000000033d98ffff7ffffffffffffffeef874cfd80000000000000052655176b <|
  consChunk 288 0x800000001cc01bbb75478ac8800000001a6f755c36d3c9898000000000000001669eb222 <|
  consChunk 288 0x800000000fb3d20a1c2281548000000013c41ed78a1c21fc800000001a7aff2a2d3de8b0 <|
  consChunk 288 0x80000000012002087166142b800000000926771490d5edb5800000000cdc6c95e5f4e179 <|
  consChunk 288 0x800000000319050b9cd450a9800000000523a81a647222fd800000000746f31a03104b34 <|
  consChunk 288 0x800000000041820d049976f680000000021eeda63a6de8c280000000011cacc93fb266d2 <|
  consChunk 288 0x8000000000c24ddc902a894080000000002ab49c8738669280000000018c92fd40738870 <|
  consChunk 288 0x8000000000b8d1f06184e95380000000001a81f795ca3b0d80000000009e84af0a89a0c0 <|
  consChunk 288 0x800000000021a8846e5cd09d800000000066a8fba35ee3da80000000001d3af45bd60589 <|
  consChunk 288 0x800000000000000008a7d69b8000000000169906e5e0b0eb800000000032804be5c811e1 <|
  0x80000000000163227d54af7f800000000000f5e5cc2edc36800000000000000000e70b6e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7945` pass. -/
theorem node7945_first : firstCheck 7945 node7945 = true := by
  cega

/-- The fields `13` to `24` of the node `7945` pass. -/
theorem node7945_second : fieldsCheck 13 12 7945 node7945 = true := by
  cega

/-- The stored value of the node `7946`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7946 : ℕ :=
  consChunk 288 0x7fffffffffffffd73cafd6237fffffffffffffd7ce8808f08000000000000026500498e2 <|
  consChunk 288 0x7fffffffffffffe15334a702800000000000002161a26b7d800000000000002461dd74f5 <|
  consChunk 288 0x80000000000000169db6e74b7ffffffffffffff6b542f9668000000000000019b9f3ea19 <|
  consChunk 288 0x7ffffffffffffff8f9515442800000000000000de850da337fffffffffffffedb5e7cb5f <|
  consChunk 288 0x80000000000000091596430f800000000000000980de63f47ffffffffffffff4dc4344d3 <|
  consChunk 288 0x80000000000000030fdb980d7ffffffffffffff7672062947fffffffffffffffea76db46 <|
  consChunk 288 0x8000000000000000e7d94f7b7ffffffffffffffa1a220f0380000000000000035f724653 <|
  consChunk 288 0x8000000000000003232447d27fffffffffffffff0615004b800000000000000505059bb6 <|
  consChunk 288 0x800000001b53a47311edb73d80000000192033df0ad5bddd80000000000000015001f545 <|
  consChunk 288 0x800000000ef03dc781193ffa8000000012cbba06d6f89b2380000000192c6d8a96688c67 <|
  consChunk 288 0x800000000112889bd5df69a78000000008b79126749a3ec9800000000c3e324301a72b13 <|
  consChunk 288 0x8000000002f657926fa8710b8000000004e837961cfd9b958000000006f0a4732ed332db <|
  consChunk 288 0x800000000040489a4c17f7b08000000002087a2697dbf9c58000000001105a5ec2622ce7 <|
  consChunk 288 0x8000000000bb5056db35443080000000002938b015e386f180000000017cf3223931267a <|
  consChunk 288 0x8000000000b2ece44d4da6c280000000001981bfd2c538c78000000000990b0a59181b0d <|
  consChunk 288 0x80000000002140a7559772348000000000636b79269fd03f80000000001cc1a5a95a1cfb <|
  consChunk 288 0x8000000000000000087d01b98000000000168117a0f3a901800000000030fd253b33f5a4 <|
  0x8000000000015e2001428564800000000000ef00323c0127800000000000000000eacdeb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7946` pass. -/
theorem node7946_first : firstCheck 7946 node7946 = true := by
  cega

/-- The fields `13` to `24` of the node `7946` pass. -/
theorem node7946_second : fieldsCheck 13 12 7946 node7946 = true := by
  cega

/-- The stored value of the node `7947`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7947 : ℕ :=
  consChunk 288 0x7fffffffffffffd8a9b5c16c7fffffffffffffd9398310088000000000000024f821d9f6 <|
  consChunk 288 0x7fffffffffffffe25bc7bf9880000000000000203c17a8be80000000000000231d804498 <|
  consChunk 288 0x8000000000000015e3c5b2487ffffffffffffff7018311c18000000000000018e0336b71 <|
  consChunk 288 0x7ffffffffffffff9349b71b4800000000000000d7c4832447fffffffffffffee4900c89c <|
  consChunk 288 0x8000000000000008d3ab339780000000000000096464bc5d7ffffffffffffff52f9f7704 <|
  consChunk 288 0x8000000000000002e98f8a4a7ffffffffffffff794b7324b7fffffffffffffffd8017275 <|
  consChunk 288 0x8000000000000000f6f240087ffffffffffffffa476a659a800000000000000358313320 <|
  consChunk 288 0x800000000000000308b8d9847fffffffffffffff1d4690468000000000000004e37304a7 <|
  consChunk 288 0x8000000019f345950274c04b8000000017dc1f8ed21d70d3800000000000000138bdbed3 <|
  consChunk 288 0x800000000e32c41fac81a2768000000011db5033e1f47fc88000000017e8d342c7cfa353 <|
  consChunk 288 0x8000000001056e76a848160f80000000084bd4d33987c107800000000ba4b76faac69654 <|
  consChunk 288 0x8000000002d4658e847cf2df8000000004ae34cd56b72fb880000000069c9eb3a175dbf8 <|
  consChunk 288 0x80000000003f15c3c9e703b18000000001f263584817a09780000000010445bcf37f7d3f <|
  consChunk 288 0x8000000000b46736161e5c27800000000027be4fbc66c70c80000000016d851d00afecf1 <|
  consChunk 288 0x8000000000ad001b75ccf0928000000000188b2acb1b1f9e8000000000939097d4414b74 <|
  consChunk 288 0x800000000020cad48d6b2f058000000000602fc36156979380000000001c40c7c20333f2 <|
  consChunk 288 0x8000000000000000085263458000000000165d865b7d10e580000000002f7b966504bac8 <|
  0x800000000001591a13e21a6a800000000000e82f0f573894800000000000000000eeb529

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7947` pass. -/
theorem node7947_first : firstCheck 7947 node7947 = true := by
  cega

/-- The fields `13` to `24` of the node `7947` pass. -/
theorem node7947_second : fieldsCheck 13 12 7947 node7947 = true := by
  cega

/-- The stored value of the node `7948`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7948 : ℕ :=
  consChunk 288 0x7fffffffffffffda11be54257fffffffffffffda9f5d059f8000000000000023a5276d91 <|
  consChunk 288 0x7fffffffffffffe361dd6bc5800000000000001f19e355e58000000000000021dd48b48d <|
  consChunk 288 0x80000000000000152a8148287ffffffffffffff74d56a280800000000000001807f561fc <|
  consChunk 288 0x7ffffffffffffff9703f9fe1800000000000000d0fd7c2257fffffffffffffeedc1c107a <|
  consChunk 288 0x800000000000000890fcd5cd8000000000000009479d27517ffffffffffffff583b3c701 <|
  consChunk 288 0x8000000000000002c2a7c3337ffffffffffffff7c2dfc8687fffffffffffffffc53da288 <|
  consChunk 288 0x80000000000000010679a5617ffffffffffffffa755a8d498000000000000003510d7fea <|
  consChunk 288 0x8000000000000002ee5cfcae7fffffffffffffff35103d078000000000000004c1a6ca4e <|
  consChunk 288 0x80000000189e953ec4a4cf458000000016a2d46dd338b8f0800000000000000120dd7102 <|
  consChunk 288 0x800000000d7b390bb47152c08000000010f2a36d55ff229f8000000016afd5542e501f20 <|
  consChunk 288 0x8000000000f8b164c9bc56dd8000000007e32ea5d3da2d01800000000b0fdc5f86b492ee <|
  consChunk 288 0x8000000002b32bc25b0b6253800000000475989ab6657fef80000000064ad50fab649bba <|
  consChunk 288 0x80000000003de9070960528f8000000001dca80710d7ddb58000000000f86dff955cea35 <|
  consChunk 288 0x8000000000ad914745da709080000000002645e2a4a8286080000000015e481b84baab85 <|
  consChunk 288 0x8000000000a70b72fd1c2de58000000000179d90797a127280000000008e15f6b391714f <|
  consChunk 288 0x800000000020474329b92b5d80000000005cf4d36ce241b080000000001bb8a8e22cda06 <|
  consChunk 288 0x80000000000000000827fced8000000000162e4c6d1a441e80000000002dfac90616494c <|
  0x8000000000015410bcb38e71800000000000e172a155eb5f800000000000000000f2c32f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7948` pass. -/
theorem node7948_first : firstCheck 7948 node7948 = true := by
  cega

/-- The fields `13` to `24` of the node `7948` pass. -/
theorem node7948_second : fieldsCheck 13 12 7948 node7948 = true := by
  cega

/-- The stored value of the node `7949`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7949 : ℕ :=
  consChunk 288 0x7fffffffffffffdb749009cf7fffffffffffffdbffdd6d908000000000000022574a05b1 <|
  consChunk 288 0x7fffffffffffffe4653f67c9800000000000001dfb3b44908000000000000020a16d2119 <|
  consChunk 288 0x8000000000000014721b20847ffffffffffffff798ab2c868000000000000017316c88f9 <|
  consChunk 288 0x7ffffffffffffff9ac286d71800000000000000ca322ca877fffffffffffffef6f0d5d30 <|
  consChunk 288 0x80000000000000084da28e3380000000000000092a8992757ffffffffffffff5d862f57a <|
  consChunk 288 0x80000000000000029b346cf77ffffffffffffff7f18dc0de7fffffffffffffffb235c4b3 <|
  consChunk 288 0x8000000000000001166626a87ffffffffffffffaa3e449ad80000000000000034a05018d <|
  consChunk 288 0x8000000000000002d414ffc27fffffffffffffff4d674c1580000000000000049fa79509 <|
  consChunk 288 0x80000000175543a0d51a996b80000000157406e635a78eaf8000000000000001086bb080 <|
  consChunk 288 0x800000000cc97ce14c24f73f80000000101185e979dd51718000000015812f8022c99328 <|
  consChunk 288 0x8000000000ec50150205925380000000077d925dfe89fe6d800000000a7f8b5434c8029d <|
  consChunk 288 0x800000000292a9d691493c2d80000000043e60583740493e8000000005fb40b5dc4975df <|
  consChunk 288 0x80000000003cc1ffdbf712888000000001c7492c749a00bd8000000000ecd35ed2a502ab <|
  consChunk 288 0x8000000000a6ce3ea5edb8cd800000000024cffe5a9e40b080000000014f3d0c4f3ed77f <|
  consChunk 288 0x8000000000a10fc1758319f6800000000016b8735b01caab8000000000889c8dada17b55 <|
  consChunk 288 0x80000000001fb660ee793f16800000000059ba3eb53236d580000000001b29c1a7578e9f <|
  consChunk 288 0x800000000000000007fdd05e800000000015f38b0130fae780000000002c7a3ccc28dafb <|
  0x8000000000014f04101505d4800000000000dacb36703ad6800000000000000000f6fa1b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7949` pass. -/
theorem node7949_first : firstCheck 7949 node7949 = true := by
  cega

/-- The fields `13` to `24` of the node `7949` pass. -/
theorem node7949_second : fieldsCheck 13 12 7949 node7949 = true := by
  cega

/-- The stored value of the node `7950`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7950 : ℕ :=
  consChunk 288 0x7fffffffffffffdcd20e860d7fffffffffffffdd5aea4aa480000000000000210ea0fdf3 <|
  consChunk 288 0x7fffffffffffffe565cb8c47800000000000001ce03ef733800000000000001f6a0acc42 <|
  consChunk 288 0x8000000000000013bab5bbca7ffffffffffffff7e374115480000000000000165cbab210 <|
  consChunk 288 0x7ffffffffffffff9e84626e1800000000000000c36430dad7ffffffffffffff001b4dc7d <|
  consChunk 288 0x800000000000000809ad482880000000000000090d2ac4f37ffffffffffffff62d976238 <|
  consChunk 288 0x80000000000000027341d6017ffffffffffffff820b913cd7fffffffffffffff9ef28b59 <|
  consChunk 288 0x800000000000000126af5f497ffffffffffffffad2fd835f800000000000000343140fde <|
  consChunk 288 0x8000000000000002b9e2d79c7fffffffffffffff66420a3180000000000000047d78ca98 <|
  consChunk 288 0x800000001617223387b15ec780000000144f8a8f0b907d1d8000000000000000ef726278 <|
  consChunk 288 0x800000000c1d7fb1d1aceae1800000000f37de71fef74ea280000000145cba8bf3b9fced <|
  consChunk 288 0x8000000000e04a5885d5f88680000000071afced0acf77f08000000009f3bb4817e5f995 <|
  consChunk 288 0x800000000272e340c27a4a548000000004088f32fbc9391e8000000005ade280d187902d <|
  consChunk 288 0x80000000003ba070381f51028000000001b24aaac3fc4d4f8000000000e17789087082b8 <|
  consChunk 288 0x8000000000a01f0984a4fa538000000000235d773a26f4ab800000000140673b5f3945c6 <|
  consChunk 288 0x80000000009b0f377f527000800000000015db8c37ee15aa80000000008326d69ee1ecec <|
  consChunk 288 0x80000000001f18e98c1d4f3c800000000056806ffd0ca17e80000000001a94c6146b9b60 <|
  consChunk 288 0x800000000000000007d3df4c800000000015ad9c406dc17f80000000002af9e54ea5f53a <|
  0x80000000000149f4193ba9ac800000000000d4390f964da1800000000000000000fb5c3c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7950` pass. -/
theorem node7950_first : firstCheck 7950 node7950 = true := by
  cega

/-- The fields `13` to `24` of the node `7950` pass. -/
theorem node7950_second : fieldsCheck 13 12 7950 node7950 = true := by
  cega

/-- The stored value of the node `7951`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7951 : ℕ :=
  consChunk 288 0x7fffffffffffffde2a378cec7fffffffffffffdeb085068e800000000000001fcb294656 <|
  consChunk 288 0x7fffffffffffffe6637177d8800000000000001bc8fa1ec2800000000000001e372891dd <|
  consChunk 288 0x800000000000001304668c1c7ffffffffffffff82da9d96a800000000000001589f2d319 <|
  consChunk 288 0x7ffffffffffffffa248dff77800000000000000bc94a259f7ffffffffffffff093fd837d <|
  consChunk 288 0x8000000000000007c5286f3f8000000000000008ef805b637ffffffffffffff68341e831 <|
  consChunk 288 0x80000000000000024ad92a367ffffffffffffff8505d87ca7fffffffffffffff8b7b6eb4 <|
  consChunk 288 0x8000000000000001374d80727ffffffffffffffb029f9bd580000000000000033c358555 <|
  consChunk 288 0x80000000000000029fc653d77fffffffffffffff7f976b4780000000000000045b1af16d <|
  consChunk 288 0x8000000014e4234476104be680000000133551cac19680ee8000000000000000d5fafa5b <|
  consChunk 288 0x800000000b7740f5c2fc98e2800000000e65a80380959e408000000013426bceb35f27f3 <|
  consChunk 288 0x8000000000d4a11ce54489f98000000006bb743ff52dd2b380000000096c6fa4550fb68d <|
  consChunk 288 0x800000000253df40c3bf3a278000000003d42e17f45aba1d800000000562c2d0f401761f <|
  consChunk 288 0x80000000003a843f788b2c3680000000019db35767621dee8000000000d65da2b5988c0c <|
  consChunk 288 0x80000000009985d9dd985cf8800000000021ef619e362947800000000131cc622c389588 <|
  consChunk 288 0x8000000000950d7639b8636080000000001506c9f5792bea80000000007db86c04f790cb <|
  consChunk 288 0x80000000001e6ff0b982469c80000000005348b412d94e8e800000000019faab1861f223 <|
  consChunk 288 0x800000000000000007aa2b6a8000000000155d1c690899398000000000297a30c9b98e73 <|
  0x80000000000144e0f46d90e2800000000000cdbc829e7314800000000000000000ffebf8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7951` pass. -/
theorem node7951_first : firstCheck 7951 node7951 = true := by
  cega

/-- The fields `13` to `24` of the node `7951` pass. -/
theorem node7951_second : fieldsCheck 13 12 7951 node7951 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
