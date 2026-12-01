/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0120
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1056` to `1063` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1056` to `1063`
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

* `node1056` to `node1063`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1056_first`, `_second` to `node1063_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1056`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1056 : ℕ :=
  consChunk 288 0x80000000000005e6d4380af180000000000016ccb1eb34a87fffffffffffe7275a64a83e <|
  consChunk 288 0x80000000000002c324e07db37ffffffffffff9f1abc0cc497ffffffffffffa3444714cee <|
  consChunk 288 0x7ffffffffffffe74b2c6c5b780000000000001328ae969127ffffffffffffc13610d632b <|
  consChunk 288 0x80000000000000d8ea4fc57b7fffffffffffff8ccaa4080680000000000002b6d3d333b7 <|
  consChunk 288 0x7fffffffffffffd90a9770227fffffffffffff323274a20a80000000000001c6de3a30ad <|
  consChunk 288 0x7fffffffffffff3bdc86733b8000000000000126612103e18000000000000025b4976a4c <|
  consChunk 288 0x7ffffffffffffff4e7477d5b8000000000000010d172192d7fffffffffffff708fc7038d <|
  consChunk 288 0x7fffffffffffffd54bd0171f7ffffffffffffffd8a4fa5707fffffffffffff1d92cb0d9f <|
  consChunk 288 0x800000000011432e3bb6712d80000000001c864fbdb345b1800000000000002645531f60 <|
  consChunk 288 0x8000000000042f785bb16c1780000000000534dfc82608a4800000000007614af7ede86c <|
  consChunk 288 0x8000000000038d96842d0fa68000000000046c98607fe3b880000000000376729aeb775a <|
  consChunk 288 0x800000000001a9ff2f4d6d94800000000001d8e3e31476438000000000016afb17227912 <|
  consChunk 288 0x8000000000000ea0daffe9108000000000036984b0e28f67800000000001de9db1ee6992 <|
  consChunk 288 0x80000000000032e17d406247800000000000b356a1829a4680000000000215b741cd5c50 <|
  consChunk 288 0x80000000000166bc18d884d2800000000000101b3c8ca56e80000000000209aad1f316cb <|
  consChunk 288 0x800000000000e08bcdba40548000000000008559a920434880000000000052584bf5fc16 <|
  consChunk 288 0x80000000000002936c8cea5080000000000168482f5774e08000000000006732b1369602 <|
  0x800000000000200e99ff2ba7800000000000b1f30a5f6bf4800000000000000114cf1c37

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1056` pass. -/
theorem node1056_first : firstCheck 1056 node1056 = true := by
  cega

/-- The fields `13` to `24` of the node `1056` pass. -/
theorem node1056_second : fieldsCheck 13 12 1056 node1056 = true := by
  cega

/-- The stored value of the node `1057`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1057 : ℕ :=
  consChunk 288 0x80000000000005b54ace74d1800000000000160ce5f463027fffffffffffe7f68b22de37 <|
  consChunk 288 0x80000000000002abc30eafb77ffffffffffffa24735bf7527ffffffffffffa64c404b689 <|
  consChunk 288 0x7ffffffffffffe822a981d038000000000000127f1590aa97ffffffffffffc33bcc018e8 <|
  consChunk 288 0x80000000000000d37c208b607fffffffffffff927778de3680000000000002a11471e3bb <|
  consChunk 288 0x7fffffffffffffdc56dcefb97fffffffffffff38831d500a80000000000001b8da3976e0 <|
  consChunk 288 0x7fffffffffffff4192930e49800000000000011e3657b6998000000000000023944c1abc <|
  consChunk 288 0x7ffffffffffffff68cbe6044800000000000000e594c30f37fffffffffffff74f9c10dcc <|
  consChunk 288 0x7fffffffffffffd82f7aa0f37ffffffffffffffd1e3f6b3c7fffffffffffff236d018576 <|
  consChunk 288 0x800000000010b11f62e3c2b780000000001ba28f8248c9fb8000000000000025a7091ba6 <|
  consChunk 288 0x80000000000409a47ceae64c800000000005055eb4de187e8000000000071e6fe2d91600 <|
  consChunk 288 0x8000000000037278cb1a97f4800000000004490cb445331c80000000000359012021d8bb <|
  consChunk 288 0x800000000001a45a0aa0648f800000000001cd9a6f26584680000000000160c7bc938df4 <|
  consChunk 288 0x8000000000000debc6a073aa80000000000350721fc57914800000000001c881cafbec2b <|
  consChunk 288 0x800000000000339e9f460008800000000000aa32fa8a339c8000000000020f231e27efd3 <|
  consChunk 288 0x800000000001643844f0acc38000000000000fc307e0493a800000000001fb3979746f0c <|
  consChunk 288 0x800000000000d4b62802a0b48000000000008585880775538000000000004e44f61d0952 <|
  consChunk 288 0x800000000000027dcddf678c8000000000015aa64581949c80000000000067a6a4f40868 <|
  0x8000000000001f790be5ca31800000000000ae876e209a7b80000000000000010f7c0521

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1057` pass. -/
theorem node1057_first : firstCheck 1057 node1057 = true := by
  cega

/-- The fields `13` to `24` of the node `1057` pass. -/
theorem node1057_second : fieldsCheck 13 12 1057 node1057 = true := by
  cega

/-- The stored value of the node `1058`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1058 : ℕ :=
  consChunk 288 0x8000000000000585a344f94e8000000000001554786010ea7fffffffffffe8bde145f429 <|
  consChunk 288 0x80000000000002954a0394877ffffffffffffa554c385e2f7ffffffffffffa9367e97dd4 <|
  consChunk 288 0x7ffffffffffffe8f181be004800000000000011dc83b63447ffffffffffffc52e420e250 <|
  consChunk 288 0x80000000000000ce3597b9087fffffffffffff97d8c0ab40800000000000028c1dd9538d <|
  consChunk 288 0x7fffffffffffffdf6c9f37b57fffffffffffff3e999db97f80000000000001ab52606936 <|
  consChunk 288 0x7fffffffffffff471d08dce180000000000001164e05b6aa80000000000000218defecf0 <|
  consChunk 288 0x7ffffffffffffff8177fcf12800000000000000c0ed285257fffffffffffff793c0b54b8 <|
  consChunk 288 0x7fffffffffffffdae70b26a87ffffffffffffffcb7efb8907fffffffffffff291e857f90 <|
  consChunk 288 0x8000000000102468bed99f1180000000001ac68a28718f7d800000000000002507dac785 <|
  consChunk 288 0x800000000003e54d56a5d421800000000004d7c6e5004f75800000000006de32506d7733 <|
  consChunk 288 0x800000000003582da0ac4a0e80000000000426b269a7f7578000000000033ca87cf1bde8 <|
  consChunk 288 0x8000000000019ea6e85f3c10800000000001c28ab2230dbc80000000000156e0ffeba32d <|
  consChunk 288 0x8000000000000d414cb6e88f800000000003380804e90eb4800000000001b37f4a2819d8 <|
  consChunk 288 0x800000000000344dc53df3f5800000000000a185fb7ef8f0800000000002086a4e54fba0 <|
  consChunk 288 0x800000000001617b3141c70f8000000000000f6de467ddc4800000000001ed158681f226 <|
  consChunk 288 0x800000000000c97b14162eae800000000000858f42fb644e8000000000004a7c0f4bad61 <|
  consChunk 288 0x800000000000026902d5c3448000000000014d8989222d2880000000000067fc5dca4224 <|
  0x8000000000001ee6baec5006800000000000ab319a97087680000000000000010a4b5915

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1058` pass. -/
theorem node1058_first : firstCheck 1058 node1058 = true := by
  cega

/-- The fields `13` to `24` of the node `1058` pass. -/
theorem node1058_second : fieldsCheck 13 12 1058 node1058 = true := by
  cega

/-- The stored value of the node `1059`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1059 : ℕ :=
  consChunk 288 0x8000000000000557c66cbc4a80000000000014a314abaf657fffffffffffe97db6bef7b6 <|
  consChunk 288 0x800000000000027fadf58b477ffffffffffffa844da8b45a7ffffffffffffac0467edd7e <|
  consChunk 288 0x7ffffffffffffe9b82ec8c1c800000000000011409c8a2297ffffffffffffc70e5af6b56 <|
  consChunk 288 0x80000000000000c914c19a817fffffffffffff9cf375f9b78000000000000277e6ad18a9 <|
  consChunk 288 0x7fffffffffffffe24fbafe037fffffffffffff44786099bc800000000000019e411d74c0 <|
  consChunk 288 0x7fffffffffffff4c7dbb1e66800000000000010ea5456cbb800000000000001fa0a593e9 <|
  consChunk 288 0x7ffffffffffffff988c141f58000000000000009eed2dd017fffffffffffff7d5834b8aa <|
  consChunk 288 0x7fffffffffffffdd751456247ffffffffffffffc56de5a987fffffffffffff2ea8ce9bba <|
  consChunk 288 0x80000000000f9caa984cd54b800000000019f20e1eece9288000000000000024682bda32 <|
  consChunk 288 0x800000000003c26de50859cd800000000004abf0bf31baef800000000006a086dd525693 <|
  consChunk 288 0x8000000000033eaad9d32e5a80000000000405892dd6edc680000000000321515941f5c0 <|
  consChunk 288 0x80000000000198e279ff6412800000000001b7ba472a77a68000000000014d3ea566281a <|
  consChunk 288 0x8000000000000ca0c08ddde680000000000320471cb62ed28000000000019f871e781cff <|
  consChunk 288 0x80000000000034efa50b66ce800000000000994997e8fec0800000000002018cbc73e0b6 <|
  consChunk 288 0x8000000000015e86905e1ed68000000000000f1b86e491ff800000000001df4002756688 <|
  consChunk 288 0x800000000000bed288b087a08000000000008578db93a85280000000000046f88da9031a <|
  consChunk 288 0x800000000000025502280c2380000000000140ec141af3638000000000006834c4fd5639 <|
  0x8000000000001e579bffa63c800000000000a7f0e06893c88000000000000001053c03f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1059` pass. -/
theorem node1059_first : firstCheck 1059 node1059 = true := by
  cega

/-- The fields `13` to `24` of the node `1059` pass. -/
theorem node1059_second : fieldsCheck 13 12 1059 node1059 = true := by
  cega

/-- The stored value of the node `1060`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1060 : ℕ :=
  consChunk 288 0x800000000000052b9ed2581380000000000013f86ac65f567fffffffffffea3660619bbc <|
  consChunk 288 0x800000000000026ae4111dff7ffffffffffffab18d6dc1a47ffffffffffffaeb74b364ab <|
  consChunk 288 0x7ffffffffffffea771e66f79800000000000010ab09edb3a7ffffffffffffc8dceebb6ad <|
  consChunk 288 0x80000000000000c417ebb3e47fffffffffffffa1cc0d1c0a8000000000000264663a2ef8 <|
  consChunk 288 0x7fffffffffffffe503acb9d17fffffffffffff4a21b396f48000000000000191a1465bbf <|
  consChunk 288 0x7fffffffffffff51b64aa7d48000000000000107396d73ea800000000000001dcb829ade <|
  consChunk 288 0x7ffffffffffffffae1b8cadc8000000000000007f65e88857fffffffffffff814fba4df7 <|
  consChunk 288 0x7fffffffffffffdfdc0098067ffffffffffffffbfaa545417fffffffffffff340d32bc99 <|
  consChunk 288 0x80000000000f199398b93c6280000000001924e63527d27d8000000000000023c85461d7 <|
  consChunk 288 0x800000000003a0fe74acbbb080000000000481bac4c9c62c800000000006655e7107ff50 <|
  consChunk 288 0x80000000000325e77b4a8710800000000003e58dfeb9035f80000000000306e7f5e73149 <|
  consChunk 288 0x800000000001930a970fcd70800000000001ad2d1474c11c80000000000143d9fabfa7bc <|
  consChunk 288 0x8000000000000c097fdd09d2800000000003092f051b9d9d8000000000018c8b210b0d39 <|
  consChunk 288 0x8000000000003584d96e285d80000000000091781f5eb83c800000000001fa8b151a0ed6 <|
  consChunk 288 0x8000000000015b5c699e4d258000000000000ecbadaa050f800000000001d1b98e35a61c <|
  consChunk 288 0x800000000000b4b4f069a353800000000000854431c0943d80000000000043b5bf0c4e9d <|
  consChunk 288 0x8000000000000241c303916f80000000000134c84f655b9f8000000000006850cd948aed <|
  0x8000000000001dcb975de5d2800000000000a4c49f1ace6f8000000000000001004cfbee

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1060` pass. -/
theorem node1060_first : firstCheck 1060 node1060 = true := by
  cega

/-- The fields `13` to `24` of the node `1060` pass. -/
theorem node1060_second : fieldsCheck 13 12 1060 node1060 = true := by
  cega

/-- The stored value of the node `1061`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1061 : ℕ :=
  consChunk 288 0x800000000000050118f323ab80000000000013542f1c79167fffffffffffeae82de00f45 <|
  consChunk 288 0x8000000000000256e2a496987ffffffffffffadd1f8ae7dc7ffffffffffffb1505d88f8b <|
  consChunk 288 0x7ffffffffffffeb2eb01b7808000000000000101b7d130c97ffffffffffffca9ac2ea414 <|
  consChunk 288 0x80000000000000bf3db6c1577fffffffffffffa66657815f800000000000025194993107 <|
  consChunk 288 0x7fffffffffffffe78b7b7ff27fffffffffffff4f97ca2a5a80000000000001856e2fa82d <|
  consChunk 288 0x7fffffffffffff56c81680e08000000000000100081c0b5e800000000000001c0d83a128 <|
  consChunk 288 0x7ffffffffffffffc23a88899800000000000000622d7f9cb7fffffffffffff852409c8b3 <|
  consChunk 288 0x7fffffffffffffe21e112f1c7ffffffffffffffba30283257fffffffffffff394cdd38a9 <|
  consChunk 288 0x80000000000e9ae54ee6b6f98000000000185ed44d38a14d800000000000002328998565 <|
  consChunk 288 0x80000000000380f2e4c629b1800000000004590bc7fda22f8000000000062ca36e2cedd2 <|
  consChunk 288 0x8000000000030ddc2591b5f2800000000003c6b98f5bb86c800000000002ed5dc802c908 <|
  consChunk 288 0x8000000000018d1f0b3032fa800000000001a2e45fa0d2fb8000000000013aaeb90339e6 <|
  consChunk 288 0x8000000000000b7af2ca5b94800000000002f2bd8be9031e8000000000017a7dfa962902 <|
  consChunk 288 0x800000000000360dbed223f68000000000008a0c324d6435800000000001f367629e5cd7 <|
  consChunk 288 0x80000000000157ff6a91cf528000000000000e7e212c6508800000000001c4821cde3658 <|
  consChunk 288 0x800000000000ab1b24bd4cbe80000000000084f2ecc9975b80000000000040af2bfe4c42 <|
  consChunk 288 0x800000000000022f3d048cca8000000000012918fa73015f80000000000068517e6b9af8 <|
  0x8000000000001d42974e6754800000000000a1ac30ffbdbd8000000000000000fb7d410b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1061` pass. -/
theorem node1061_first : firstCheck 1061 node1061 = true := by
  cega

/-- The fields `13` to `24` of the node `1061` pass. -/
theorem node1061_second : fieldsCheck 13 12 1061 node1061 = true := by
  cega

/-- The stored value of the node `1062`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1062 : ℕ :=
  consChunk 288 0x80000000000004d8233f239a80000000000012b61a84475d7fffffffffffeb9369fc32e0 <|
  consChunk 288 0x8000000000000243a128c68c7ffffffffffffb071641d2ac7ffffffffffffb3d0b98d2dc <|
  consChunk 288 0x7ffffffffffffebdf34c2acb80000000000000f91aec45127ffffffffffffcc488a021a5 <|
  consChunk 288 0x80000000000000ba8519cc647fffffffffffffaac57de1c8800000000000023f6ab97f30 <|
  consChunk 288 0x7fffffffffffffe9e9b3404f7fffffffffffff54dcc002d08000000000000179a3b48c59 <|
  consChunk 288 0x7fffffffffffff5bb437f4ed80000000000000f90f39160f800000000000001a65893563 <|
  consChunk 288 0x7ffffffffffffffd4fe2b850800000000000000471f7ab287fffffffffffff88d6837c24 <|
  consChunk 288 0x7fffffffffffffe43d5e82717ffffffffffffffb4fd9504c7fffffffffffff3e68cd3b28 <|
  consChunk 288 0x80000000000e207512533a4f8000000000179f8ef4689e8380000000000000228929aa53 <|
  consChunk 288 0x800000000003623a189c1e5080000000000431d380a69cbc800000000005f638b03e1e20 <|
  consChunk 288 0x800000000002f68333dab7b3800000000003a8ffbf9e7479800000000002d4aa068c4442 <|
  consChunk 288 0x8000000000018721eff065fe80000000000198de78f8c2a780000000000131bb5f5395e9 <|
  consChunk 288 0x8000000000000af48be268ec800000000002dcee6b6feb9580000000000169530bd14be7 <|
  consChunk 288 0x800000000000368a61050bb78000000000008300b82db628800000000001ec2551855322 <|
  consChunk 288 0x80000000000154730d0285d38000000000000e32b390c981800000000001b798d5266ef3 <|
  consChunk 288 0x800000000000a1fe69d551ee80000000000084866f91364a8000000000003de08422ed33 <|
  consChunk 288 0x800000000000021d683026c98000000000011dd92f04c0308000000000006837f78d869e <|
  0x8000000000001cbc7a00ad928000000000009ea6f80841bb8000000000000000f6cbdcc7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1062` pass. -/
theorem node1062_first : firstCheck 1062 node1062 = true := by
  cega

/-- The fields `13` to `24` of the node `1062` pass. -/
theorem node1062_second : fieldsCheck 13 12 1062 node1062 = true := by
  cega

/-- The stored value of the node `1063`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1063 : ℕ :=
  consChunk 288 0x80000000000004b0ade561de800000000000121dea0497c97fffffffffffec385aee727f <|
  consChunk 288 0x80000000000002311824351b7ffffffffffffb2f8238893b7ffffffffffffb639614c1c0 <|
  consChunk 288 0x7ffffffffffffec88f04436080000000000000f0d5ee68bc7ffffffffffffcde6e4e7c67 <|
  consChunk 288 0x80000000000000b5ed55e5767fffffffffffffaeec12cec2800000000000022de2522b50 <|
  consChunk 288 0x7fffffffffffffec206ff7857fffffffffffff59f29aac8e800000000000016e3e2d1699 <|
  consChunk 288 0x7fffffffffffff607b8ada2080000000000000f24cee23f18000000000000018d25d96aa <|
  consChunk 288 0x7ffffffffffffffe67c5f9718000000000000002e1c6cdc37fffffffffffff8c687baad0 <|
  consChunk 288 0x7fffffffffffffe63bda00177ffffffffffffffb012c3a7a7fffffffffffff4361db8fc9 <|
  consChunk 288 0x80000000000daa2938ddf172800000000016e6c245e2a2ad8000000000000021ea1ced83 <|
  consChunk 288 0x80000000000344bea571f4ef8000000000040c096e634f2e800000000005c1fa786e27ae <|
  consChunk 288 0x800000000002dfd888bfc4f78000000000038c5034c1d889800000000002bcc911eec674 <|
  consChunk 288 0x80000000000181177fe3fc7d8000000000018f17076198128000000000012900f428b300 <|
  consChunk 288 0x8000000000000a75c7f72bc7800000000002c7bb7e3efaeb80000000000158fe5a66dcbd <|
  consChunk 288 0x80000000000036fa7d53dd998000000000007c50d7a5ddbd800000000001e4ca101d085b <|
  consChunk 288 0x80000000000150bb895b61958000000000000de93f5d78d5800000000001aafc1e39a6fc <|
  consChunk 288 0x800000000000995869f1afc480000000000083ffdaa4d4f38000000000003b4596079aa1 <|
  consChunk 288 0x800000000000020c3ceed1d580000000000113045f90418b80000000000068057194ff45 <|
  0x8000000000001c393a8ccc598000000000009bb4727231ca8000000000000000f237e1a7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1063` pass. -/
theorem node1063_first : firstCheck 1063 node1063 = true := by
  cega

/-- The fields `13` to `24` of the node `1063` pass. -/
theorem node1063_second : fieldsCheck 13 12 1063 node1063 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
