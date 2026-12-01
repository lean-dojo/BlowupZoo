/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0036
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `384` to `391` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `384` to `391`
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

* `node0384` to `node0391`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0384_first`, `_second` to `node0391_first`, `_second`: the two tests of a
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

/-- The stored value of the node `384`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0384 : ℕ :=
  consChunk 288 0x8000000000000005bc5944e17ffffffffffffffbfc862327800000000000000c16767b77 <|
  consChunk 288 0x7ffffffffffffffc524e6ab97ffffffffffffffd2e1f28ff7ffffffffffffff816eb499c <|
  consChunk 288 0x8000000000000001a322d48b7ffffffffffffffeb2cb255a80000000000000056630a5da <|
  consChunk 288 0x8000000000000002607311d37ffffffffffffffba2bdaa3480000000000000036b336b0e <|
  consChunk 288 0x800000000000000287e7b7e380000000000000034a8895908000000000000001885f8d48 <|
  consChunk 288 0x80000000000000043b181aa17ffffffffffffffed2190f7e8000000000000000cb80409b <|
  consChunk 288 0x7ffffffffffffffe88c6d6c57ffffffffffffffee4d3361e7ffffffffffffffd35d7f8c7 <|
  consChunk 288 0x7ffffffffffffffefa5de1d580000000000000024c6415e87ffffffffffffffe33cf2fd7 <|
  consChunk 288 0x80000000012efa6b64b490aa800000000474b794e9061db37ffffffffffffffc874f5701 <|
  consChunk 288 0x800000000039360816d0c0648000000000d5ccef1cf045a2800000000046d5f2296e773d <|
  consChunk 288 0x800000000007f1023d3ee2f58000000000571ade67d7946d8000000000195a5b2db407eb <|
  consChunk 288 0x80000000002798ef5e4b172d80000000000e993f09a7f56680000000001a42cea6e604b5 <|
  consChunk 288 0x80000000000e9e04f0db8eaf80000000000da586a165833c80000000000e946e327331ed <|
  consChunk 288 0x80000000000490cbfd6cd038800000000009d76361e0ae59800000000009935e001912a9 <|
  consChunk 288 0x8000000000098f9e9912f90f80000000000d81d3b8c1cf0c800000000021280122128030 <|
  consChunk 288 0x80000000000bdc6037ca0388800000000006c7a84b7bdcf38000000000072086490c6790 <|
  consChunk 288 0x80000000000000003b4a35e6800000000013215785ededc0800000000005b5419f9fafec <|
  0x8000000000007af79097ed758000000000007a3bde910f50800000000000000003397486

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `384` pass. -/
theorem node0384_first : firstCheck 384 node0384 = true := by
  cega

/-- The fields `13` to `24` of the node `384` pass. -/
theorem node0384_second : fieldsCheck 13 12 384 node0384 = true := by
  cega

/-- The stored value of the node `385`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0385 : ℕ :=
  consChunk 288 0x80000000000000060b9d777a7ffffffffffffffb75067d52800000000000000d3b3dfd06 <|
  consChunk 288 0x7ffffffffffffffc1ed3e3d17ffffffffffffffd025045407ffffffffffffff79dcc49c7 <|
  consChunk 288 0x8000000000000001ad3579f17ffffffffffffffea02186a58000000000000005a99beef9 <|
  consChunk 288 0x800000000000000277bf464a7ffffffffffffffb7607d0f580000000000000039d4f7a4e <|
  consChunk 288 0x8000000000000002aa20ceeb80000000000000035691f039800000000000000182cd4833 <|
  consChunk 288 0x8000000000000004620552e37ffffffffffffffece4a40858000000000000000f430f557 <|
  consChunk 288 0x7ffffffffffffffea50aba297ffffffffffffffee9978cd37ffffffffffffffd270afad3 <|
  consChunk 288 0x7ffffffffffffffef2321ffa80000000000000027dc2af517ffffffffffffffe25361109 <|
  consChunk 288 0x80000000012beeaef3840b178000000004754e81032065a57ffffffffffffffc6caef6c6 <|
  consChunk 288 0x8000000000374e6cf504018c8000000000d5fdb8712fb6f3800000000048ddaabd93ff48 <|
  consChunk 288 0x800000000007de954083de0680000000005774ae936384a180000000001ac28fd189fb9b <|
  consChunk 288 0x800000000027dec402f61d7380000000000fb13be14d8b1f800000000018dfbc03529673 <|
  consChunk 288 0x80000000000e7aa26eb6eb7c80000000000cb4a48ba444a480000000000e50c62a351ffe <|
  consChunk 288 0x8000000000049e87c12c63b280000000000a0d793fa2de7280000000000a3ebb7a2b8767 <|
  consChunk 288 0x800000000008f853085fbf7280000000000d7fba2ab2fab180000000002140bf7152a3bb <|
  consChunk 288 0x80000000000c91332fb18127800000000006dc7a3f83eab1800000000006cf1f1897f693 <|
  consChunk 288 0x80000000000000003bfd16ae800000000012ffdfe863b131800000000005e9665af14c5a <|
  0x8000000000007b30571262128000000000007a702bcb038e80000000000000000339b7ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `385` pass. -/
theorem node0385_first : firstCheck 385 node0385 = true := by
  cega

/-- The fields `13` to `24` of the node `385` pass. -/
theorem node0385_second : fieldsCheck 13 12 385 node0385 = true := by
  cega

/-- The stored value of the node `386`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0386 : ℕ :=
  consChunk 288 0x80000000000000065ea366137ffffffffffffffaef110a2f800000000000000e6160b30e <|
  consChunk 288 0x7ffffffffffffffbe94cab4e7ffffffffffffffcd798b3337ffffffffffffff722d96793 <|
  consChunk 288 0x8000000000000001b47eb40e7ffffffffffffffe8dd837eb8000000000000005ed022cfb <|
  consChunk 288 0x80000000000000028e7964017ffffffffffffffb48ec13ef8000000000000003d241dbbe <|
  consChunk 288 0x8000000000000002ce1e5b298000000000000003620f265880000000000000017b13d2f0 <|
  consChunk 288 0x8000000000000004882c63677ffffffffffffffeca83943480000000000000011def485b <|
  consChunk 288 0x7ffffffffffffffec37c59e57ffffffffffffffef0d473d87ffffffffffffffd18d4c42f <|
  consChunk 288 0x7ffffffffffffffeea247d138000000000000002b00db4a57ffffffffffffffe15365097 <|
  consChunk 288 0x800000000128e283a318d6c4800000000475de5a2097045e7ffffffffffffffc536176b4 <|
  consChunk 288 0x8000000000356c59091cedf88000000000d623e2e9121ced80000000004aed62487f7fe7 <|
  consChunk 288 0x800000000007ca83134344c2800000000057bf03b882ba6680000000001c3454af8d8ac7 <|
  consChunk 288 0x8000000000281740ad4ea277800000000010d3a07527005680000000001783298d7b8dce <|
  consChunk 288 0x80000000000e579d0d09355780000000000bcb632c2a13ed80000000000e0857b3ca4973 <|
  consChunk 288 0x800000000004ab496a375dcb80000000000a466ac563252d80000000000af31914d41698 <|
  consChunk 288 0x8000000000086379a8cbc06880000000000d7ccd49a14f0b800000000021480d2a5e8397 <|
  consChunk 288 0x80000000000d44f1ce12ecfc800000000006f680cbaa858380000000000687668a3f7d80 <|
  consChunk 288 0x80000000000000003cb43c6a800000000012d14126d12a948000000000061ac732cb8629 <|
  0x8000000000007b688f6560fd8000000000007aa3e186958580000000000000000339edf7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `386` pass. -/
theorem node0386_first : firstCheck 386 node0386 = true := by
  cega

/-- The fields `13` to `24` of the node `386` pass. -/
theorem node0386_second : fieldsCheck 13 12 386 node0386 = true := by
  cega

/-- The stored value of the node `387`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0387 : ℕ :=
  consChunk 288 0x8000000000000006b4e87dc07ffffffffffffffa6a1d1ff6800000000000000f89682a69 <|
  consChunk 288 0x7ffffffffffffffbb15c7dc77ffffffffffffffcae6c12df7ffffffffffffff6a68efcd5 <|
  consChunk 288 0x8000000000000001b93129be7ffffffffffffffe7bdc382d8000000000000006309ea857 <|
  consChunk 288 0x8000000000000002a4737e3d7ffffffffffffffb1bb0c59f800000000000000409c9e2f2 <|
  consChunk 288 0x8000000000000002f3f91e5e80000000000000036d06032d800000000000000170fbee9e <|
  consChunk 288 0x8000000000000004ad7ff9547ffffffffffffffec6bf08b2800000000000000148b6bad1 <|
  consChunk 288 0x7ffffffffffffffee41476337ffffffffffffffefa8aac317ffffffffffffffd0b40ee06 <|
  consChunk 288 0x7ffffffffffffffee25ee1d18000000000000002e321775b7ffffffffffffffe03ec7d83 <|
  consChunk 288 0x800000000125d4044143de9880000000047662f528911c737ffffffffffffffc3b8ecfe3 <|
  consChunk 288 0x80000000003390e64744b7e88000000000d6417333432a5a80000000004d06916e195e08 <|
  consChunk 288 0x800000000007b4bd0ae6305a800000000057f8afbb9a8a7e80000000001dae8f8ddaee87 <|
  consChunk 288 0x80000000002842b11371a5d28000000000120018c292447e8000000000162d56a5f82d71 <|
  consChunk 288 0x80000000000e34fb352b713880000000000aeac91182f0da80000000000dbb84922a1db3 <|
  consChunk 288 0x800000000004b6d97edd508580000000000a81d617096c3f80000000000bafb04cc4c638 <|
  consChunk 288 0x800000000007d21a54c6e73580000000000d790a4f0793478000000000213da7acc35afa <|
  consChunk 288 0x80000000000df69c9cbf61608000000000071576a7989232800000000006497bb598c4c3 <|
  consChunk 288 0x80000000000000003d6fbd1e80000000001295ccaab7038e800000000006492a2eac6a4e <|
  0x8000000000007b9ff009f3da8000000000007ad6b6310bc48000000000000000033a16ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `387` pass. -/
theorem node0387_first : firstCheck 387 node0387 = true := by
  cega

/-- The fields `13` to `24` of the node `387` pass. -/
theorem node0387_second : fieldsCheck 13 12 387 node0387 = true := by
  cega

/-- The stored value of the node `388`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0388 : ℕ :=
  consChunk 288 0x80000000000000070dd5b16f7ffffffffffffff9e58cc7298000000000000010b3f26199 <|
  consChunk 288 0x7ffffffffffffffb769920d77ffffffffffffffc874dbe947ffffffffffffff6297b34f6 <|
  consChunk 288 0x8000000000000001bb8ae3687ffffffffffffffe6a1654db800000000000000674b88c02 <|
  consChunk 288 0x8000000000000002b97b22387ffffffffffffffaeea415788000000000000004439c8c00 <|
  consChunk 288 0x80000000000000031bcddebd8000000000000003777d36c580000000000000016448f9a0 <|
  consChunk 288 0x8000000000000004d1f5f6cb7ffffffffffffffec2f3a19f80000000000000017483c0f9 <|
  consChunk 288 0x7fffffffffffffff06c9387f7fffffffffffffff06b5f89b7ffffffffffffffcfe5bda4e <|
  consChunk 288 0x7ffffffffffffffedb0d6c2a800000000000000316d78fc27ffffffffffffffdf17982a4 <|
  consChunk 288 0x800000000122c23192891753800000000476d9ddf9deb1ba7ffffffffffffffc255ff129 <|
  consChunk 288 0x800000000031bcce882b8a168000000000d657a8a296b22e80000000004f2a325d910a9c <|
  consChunk 288 0x8000000000079d401d1d778880000000005820f09de45af580000000001f30565cc8a966 <|
  consChunk 288 0x800000000028613cc5f5318c8000000000133632937923d6800000000014deb831f66c5b <|
  consChunk 288 0x80000000000e12c2b0053b9c80000000000a13b9645bd91f80000000000d6aa040a8b623 <|
  consChunk 288 0x800000000004c10961f4287980000000000abf588a221f8680000000000c73b7d2bda970 <|
  consChunk 288 0x80000000000745458c6839eb80000000000d746ee73008d080000000002121775e19a962 <|
  consChunk 288 0x80000000000ea5319f12814c800000000007390bccb4f49a800000000006157518cc4ab6 <|
  consChunk 288 0x80000000000000003e2faf2c8000000000124de21569eb06800000000006745f967bda5f <|
  0x8000000000007bd6583f02118000000000007b0888fd87ee8000000000000000033a3286

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `388` pass. -/
theorem node0388_first : firstCheck 388 node0388 = true := by
  cega

/-- The fields `13` to `24` of the node `388` pass. -/
theorem node0388_second : fieldsCheck 13 12 388 node0388 = true := by
  cega

/-- The stored value of the node `389`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0389 : ℕ :=
  consChunk 288 0x800000000000000768e121b77ffffffffffffff960d03f228000000000000011e18fd1dc <|
  consChunk 288 0x7ffffffffffffffb38a154e57ffffffffffffffc62b7503e7ffffffffffffff5ac21342c <|
  consChunk 288 0x8000000000000001bbc410cf7ffffffffffffffe5871e1a48000000000000006b98f9305 <|
  consChunk 288 0x8000000000000002cd604abb7ffffffffffffffac210b3a980000000000000047f730bda <|
  consChunk 288 0x800000000000000345b5270a8000000000000003817ac4c5800000000000000154c26547 <|
  consChunk 288 0x8000000000000004f582600e7ffffffffffffffebf1b1c7f8000000000000001a151ab20 <|
  consChunk 288 0x7fffffffffffffff2b8fae1a7fffffffffffffff1552c26c7ffffffffffffffcf230cea7 <|
  consChunk 288 0x7ffffffffffffffed45b1ae880000000000000034b08afc77ffffffffffffffdddfe23d0 <|
  consChunk 288 0x80000000011fad2af5e82b7480000000047742e1391d40687ffffffffffffffc10fd30d7 <|
  consChunk 288 0x80000000002ff05a1e78a9908000000000d666b75f10c00b800000000051587ec43e77de <|
  consChunk 288 0x80000000000784179281c491800000000058379642df09de800000000020b91143d7f839 <|
  consChunk 288 0x80000000002872d6204e4aca800000000014754af1a4c3ce80000000001397ff8b24d63f <|
  consChunk 288 0x80000000000df0f88bedc98380000000000946f044cce94980000000000d15ec9c0f6adb <|
  consChunk 288 0x800000000004c9b6fa7ab5fa80000000000afe8f605f4d9a80000000000d3e6e5dfac432 <|
  consChunk 288 0x800000000006be13200cc46680000000000d6ef953282bff800000000020f39718451997 <|
  consChunk 288 0x80000000000f4faae0af35c380000000000760e435563be2800000000005eb60091d3727 <|
  consChunk 288 0x80000000000000003ef42959800000000011f9ed1263015f8000000000069c4114661c2c <|
  0x8000000000007c0bd806d7a78000000000007b3969e2925d8000000000000000033a40a4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `389` pass. -/
theorem node0389_first : firstCheck 389 node0389 = true := by
  cega

/-- The fields `13` to `24` of the node `389` pass. -/
theorem node0389_second : fieldsCheck 13 12 389 node0389 = true := by
  cega

/-- The stored value of the node `390`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0390 : ℕ :=
  consChunk 288 0x8000000000000007c5ad01e87ffffffffffffff8db868c23800000000000001312a44ddd <|
  consChunk 288 0x7ffffffffffffffaf73201d67ffffffffffffffc4101294c7ffffffffffffff52ede9145 <|
  consChunk 288 0x8000000000000001b9ff133e7ffffffffffffffe46e2ef328000000000000006ff4a2ae7 <|
  consChunk 288 0x8000000000000002dffbda727ffffffffffffffa9633419b8000000000000004bd185619 <|
  consChunk 288 0x800000000000000371bb9c1980000000000000038b02a3f98000000000000001423c84df <|
  consChunk 288 0x800000000000000518129a357ffffffffffffffebb37306f8000000000000001cf18a2e2 <|
  consChunk 288 0x7fffffffffffffff525d3bcb7fffffffffffffff266356677ffffffffffffffce6c847a4 <|
  consChunk 288 0x7ffffffffffffffece6ec5aa80000000000000037f8e66ee7ffffffffffffffdc996db88 <|
  consChunk 288 0x80000000011c962818dea3d8800000000477a017864652c97ffffffffffffffbfe8ccb95 <|
  consChunk 288 0x80000000002e2b68744258608000000000d66dbeca7cec0d80000000005390d878d88aa9 <|
  consChunk 288 0x800000000007695ca678a92e8000000000583d08f21a90ff800000000022488aaec3ad00 <|
  consChunk 288 0x8000000000287737b083fb49800000000015bc84f20358a98000000000125a12893e783e <|
  consChunk 288 0x80000000000dcfa11fe844fd80000000000885068e68ed5480000000000cbd9b7d49fd16 <|
  consChunk 288 0x800000000004d0ce61a302c380000000000b3f185c6d927c80000000000e0f21b40458d7 <|
  consChunk 288 0x8000000000063d9d8993f7ca80000000000d68a87f303f18800000000020b454790d3948 <|
  consChunk 288 0x80000000000ff4fede9bb6338000000000078c972353f546800000000005cb3f343cc5d8 <|
  consChunk 288 0x80000000000000003fbd42d18000000000119a6515a6be7a800000000006c0b175fd57c8 <|
  0x8000000000007c40a26963cf8000000000007b698bdc5abd8000000000000000033a4122

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `390` pass. -/
theorem node0390_first : firstCheck 390 node0390 = true := by
  cega

/-- The fields `13` to `24` of the node `390` pass. -/
theorem node0390_second : fieldsCheck 13 12 390 node0390 = true := by
  cega

/-- The stored value of the node `391`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0391 : ℕ :=
  consChunk 288 0x8000000000000008241d05f37ffffffffffffff85593fd5a8000000000000014475177f4 <|
  consChunk 288 0x7ffffffffffffffab23507817ffffffffffffffc225214297ffffffffffffff4b1d8e365 <|
  consChunk 288 0x8000000000000001b63d42937ffffffffffffffe356aa793800000000000000745e8eaca <|
  consChunk 288 0x8000000000000002f13437857ffffffffffffffa6b32d7568000000000000004fc72a9ff <|
  consChunk 288 0x80000000000000039fdc907d80000000000000039415dc4180000000000000012c9ecfdf <|
  consChunk 288 0x8000000000000005398a06857ffffffffffffffeb75533db8000000000000001fdcc2c5b <|
  consChunk 288 0x7fffffffffffffff7b28b97a7fffffffffffffff39f392ad7ffffffffffffffcdc26e1f8 <|
  consChunk 288 0x7ffffffffffffffec96904508000000000000003b44479347ffffffffffffffdb458fe5f <|
  consChunk 288 0x8000000001197f3528d50d92800000000477f56f32b836777ffffffffffffffbee31bd83 <|
  consChunk 288 0x80000000002c6d8f14cd5b428000000000d66afd3741bb87800000000055d1e1ffb1faff <|
  consChunk 288 0x8000000000074d332f2cb876800000000058322f02953e59800000000023dee8720a06ff <|
  consChunk 288 0x8000000000286df0863a24b98000000000170acc9d29eb5080000000001125f7297bb3d6 <|
  consChunk 288 0x80000000000daec029e9e94e800000000007ce7b4801abee80000000000c61d4aac5b85c <|
  consChunk 288 0x800000000004d6493787c50180000000000b8092007d887680000000000ee52ff6edfc67 <|
  consChunk 288 0x800000000005c4fae94c466980000000000d617c0796ffc38000000000206428fc35be64 <|
  consChunk 288 0x80000000001094232a2f6084800000000007bbaf6a228c76800000000005b508b2e63443 <|
  consChunk 288 0x8000000000000000408b132b8000000000112fcee2b22f7d800000000006e19d2848a994 <|
  0x8000000000007c75056696978000000000007b993cdf14888000000000000000033a33df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `391` pass. -/
theorem node0391_first : firstCheck 391 node0391 = true := by
  cega

/-- The fields `13` to `24` of the node `391` pass. -/
theorem node0391_second : fieldsCheck 13 12 391 node0391 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
