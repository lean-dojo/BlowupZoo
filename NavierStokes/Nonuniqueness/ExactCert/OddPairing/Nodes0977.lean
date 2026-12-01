/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0965
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7816` to `7823` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7816` to `7823`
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

* `node7816` to `node7823`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7816_first`, `_second` to `node7823_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7816`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7816 : ℕ :=
  consChunk 288 0x7fffffffffffff8c644171bc7fffffffffffff846dc80c09800000000000007c19f2b675 <|
  consChunk 288 0x7fffffffffffffda491ca5f9800000000000003bbb7223b78000000000000055bf57436e <|
  consChunk 288 0x800000000000000b65d5fe0b7ffffffffffffffa70ad4c998000000000000013e417d8a9 <|
  consChunk 288 0x7ffffffffffffffa4af47ed48000000000000008d3a55da77ffffffffffffff78c83cbf1 <|
  consChunk 288 0x800000000000000abf1856ed80000000000000040d2d006c7ffffffffffffff5783de9d8 <|
  consChunk 288 0x8000000000000005e5086da47ffffffffffffff6caf4c20580000000000000021d25606f <|
  consChunk 288 0x80000000000000010cd716c47ffffffffffffff940f495e28000000000000003fce506ba <|
  consChunk 288 0x8000000000000001583fd4a88000000000000001b5888b23800000000000000427b62486 <|
  consChunk 288 0x8000000299566ec7e7b401d78000000277dc55610ddada217ffffffffffffffd45bc5579 <|
  consChunk 288 0x800000010fe9e2784b06f69f8000000183afcdb6d623d17e800000023d0317eb3919e4c9 <|
  consChunk 288 0x800000000c98c9d8ecf4e2f78000000070a4be29e9562b3680000000befa6f6299c77e63 <|
  consChunk 288 0x8000000012f388b5b525ea7380000000270e5b00a638f84b8000000046f02a4853c93c09 <|
  consChunk 288 0x8000000002c0d27a2bb9a3778000000009fcf689a4fd47818000000005e76aa23f4776b2 <|
  consChunk 288 0x800000000697f79ff2f5824680000000002de0cdf4ef44ac8000000007c5e14d350b19f0 <|
  consChunk 288 0x8000000003424a8520abe5db8000000003dcbf6b2bd878c380000000011ad72819028d0b <|
  consChunk 288 0x8000000000497357e61ca2f28000000004b7cd42ad88378180000000007d2ffe406f4762 <|
  consChunk 288 0x80000000000000001d1f457e8000000000352a87a8b3d0588000000003094c618a095b5c <|
  0x800000000005dd629e3cca0c800000000005dcc246e279c48000000000000000022cc4c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7816` pass. -/
theorem node7816_first : firstCheck 7816 node7816 = true := by
  cega

/-- The fields `13` to `24` of the node `7816` pass. -/
theorem node7816_second : fieldsCheck 13 12 7816 node7816 = true := by
  cega

/-- The stored value of the node `7817`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7817 : ℕ :=
  consChunk 288 0x7fffffffffffff8aa0cc61487fffffffffffff82be19a659800000000000007d9c002fda <|
  consChunk 288 0x7fffffffffffffd8cb10b488800000000000003d606a252e800000000000005775592799 <|
  consChunk 288 0x800000000000000c34e7782f7ffffffffffffffa0d12992b800000000000001508e206d6 <|
  consChunk 288 0x7ffffffffffffffa34dd73dd800000000000000912aeae1a7ffffffffffffff713f637c0 <|
  consChunk 288 0x800000000000000ae78d792f80000000000000044ae1b1b37ffffffffffffff5523ed60d <|
  consChunk 288 0x8000000000000006002b91cd7ffffffffffffff6906fbe068000000000000002136a6fd4 <|
  consChunk 288 0x80000000000000010b0f94a97ffffffffffffff8fdbc63a8800000000000000422ade4b5 <|
  consChunk 288 0x80000000000000018a7f25b08000000000000001a80332fa800000000000000472512361 <|
  consChunk 288 0x8000000291d836f7bd5a59b080000002707fd66ddfaef90c7ffffffffffffffd4cb2bf3a <|
  consChunk 288 0x800000010da6557ddd52c0d7800000017ffcf7ee7ef529ed8000000236f7cf60b95cd105 <|
  consChunk 288 0x800000000c8a33d757d028ba80000000700d7927fd5e34b580000000bda99b1ff9461337 <|
  consChunk 288 0x8000000012e621313076453e8000000026f49a31e3b4ab7e8000000046ae387d4d804602 <|
  consChunk 288 0x8000000002b757a9556806ff8000000009f25d44c3e234368000000005e32d9567d558ee <|
  consChunk 288 0x8000000006839e72c934a2a880000000002d5d002c2e12eb8000000007b73fa26ecba07a <|
  consChunk 288 0x8000000003384efda862366a8000000003ce9d7a57d2fa59800000000119fda95a96743a <|
  consChunk 288 0x8000000000490af507b3e0998000000004a9ff35a70896d180000000007c3e936d10cd70 <|
  consChunk 288 0x80000000000000001d045b00800000000035296eb2aac4488000000003048b437bd79732 <|
  0x800000000005d3152fc0f44a800000000005d274b59ffef68000000000000000022a9b23

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7817` pass. -/
theorem node7817_first : firstCheck 7817 node7817 = true := by
  cega

/-- The fields `13` to `24` of the node `7817` pass. -/
theorem node7817_second : fieldsCheck 13 12 7817 node7817 = true := by
  cega

/-- The stored value of the node `7818`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7818 : ℕ :=
  consChunk 288 0x7fffffffffffff88e80176a57fffffffffffff8119a959b6800000000000007f1339fbcc <|
  consChunk 288 0x7fffffffffffffd750dc3c94800000000000003eff28f9fb800000000000005922e28f3a <|
  consChunk 288 0x800000000000000d04044aaf7ffffffffffffff9a9cac38480000000000000162c314263 <|
  consChunk 288 0x7ffffffffffffffa1ee4ddc6800000000000000951c9018e7ffffffffffffff69ae3da37 <|
  consChunk 288 0x800000000000000b0e7b2afa800000000000000488014ef27ffffffffffffff52d1c7212 <|
  consChunk 288 0x80000000000000061a0416f57ffffffffffffff65785574f8000000000000002096011c8 <|
  consChunk 288 0x8000000000000001094970c07ffffffffffffff8bbfa626f800000000000000447b8f6cc <|
  consChunk 288 0x8000000000000001bd4a441e80000000000000019a2375d98000000000000004bc565e6f <|
  consChunk 288 0x800000028a5c96f937ddb7b280000002692790f34ffd5bfc7ffffffffffffffd545ce8ec <|
  consChunk 288 0x800000010b5f39314ba91595800000017c4783c17b2cdbed8000000230ec17c312c5d0d0 <|
  consChunk 288 0x800000000c7b4fa5f000d0e0800000006f7393d99084963680000000bc55211167a11d97 <|
  consChunk 288 0x8000000012d8afce692a9f0d8000000026da4b2fd20da86f80000000466ab3ad6f857fcd <|
  consChunk 288 0x8000000002adeafa31c51bfc8000000009e7e2cc64ede23e8000000005def7578ff778eb <|
  consChunk 288 0x80000000066f6b53bd757a2e80000000002cdc656f3334368000000007a8c47591e9dda4 <|
  consChunk 288 0x80000000032e6b64471897568000000003c0782d1d85f07780000000011932517643b236 <|
  consChunk 288 0x8000000000489fd0db1f217b80000000049c036b2e40649580000000007b48b52c93983d <|
  consChunk 288 0x80000000000000001ce922c780000000003521716a49babd8000000002ff7b4f66328724 <|
  0x800000000005c8c20c4e4e87800000000005c8217105d3ea800000000000000002286e2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7818` pass. -/
theorem node7818_first : firstCheck 7818 node7818 = true := by
  cega

/-- The fields `13` to `24` of the node `7818` pass. -/
theorem node7818_second : fieldsCheck 13 12 7818 node7818 = true := by
  cega

/-- The stored value of the node `7819`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7819 : ℕ :=
  consChunk 288 0x7fffffffffffff873a618b8e7fffffffffffff7f80f7b4c180000000000000807f28715b <|
  consChunk 288 0x7fffffffffffffd5daeb45978000000000000040973c6c81800000000000005ac77be97c <|
  consChunk 288 0x800000000000000dd2e29d0d7ffffffffffffff946f5026c80000000000000174daad7cd <|
  consChunk 288 0x7ffffffffffffffa091b1e8d800000000000000990d47bfe7ffffffffffffff6218080c6 <|
  consChunk 288 0x800000000000000b33ce2ac18000000000000004c4839a457ffffffffffffff508eb56d8 <|
  consChunk 288 0x80000000000000063280803f7ffffffffffffff620484a828000000000000001ff02a8b1 <|
  consChunk 288 0x8000000000000001078e792e7ffffffffffffff87bcc41a780000000000000046bfd512c <|
  consChunk 288 0x8000000000000001f0877df380000000000000018bf786b7800000000000000505a53fc1 <|
  consChunk 288 0x8000000282e41e89d7f71f4a8000000261d406ea03790b9f7ffffffffffffffd5cb08871 <|
  consChunk 288 0x800000010914d18c717294c480000001788fcee07cf40d15800000022ae073bf2168c45a <|
  consChunk 288 0x800000000c6c1fce77e14ed5800000006ed726c14899558780000000bafd302380330ffe <|
  consChunk 288 0x8000000012cb367dc4f6e3b08000000026bf7216cfc1d200800000004625a72b347f9faa <|
  consChunk 288 0x8000000002a48d1030999cb28000000009dd88a05e682acd8000000005dac884bf888236 <|
  consChunk 288 0x80000000065b608f36fe71e080000000002c5ebde2b63d5580000000079a7136c154c88f <|
  consChunk 288 0x800000000324a22b38321a4f8000000003b25164e516263a80000000011874c9dc99810e <|
  consChunk 288 0x800000000048325efe42183c80000000048ddecbdca8c13680000000007a4e48966ebc6b <|
  consChunk 288 0x80000000000000001ccd9cb080000000003513106af276e48000000002fa1e9cf185e2d6 <|
  0x800000000005be6965b8f121800000000005bdc8aaec8d64800000000000000002263dea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7819` pass. -/
theorem node7819_first : firstCheck 7819 node7819 = true := by
  cega

/-- The fields `13` to `24` of the node `7819` pass. -/
theorem node7819_second : fieldsCheck 13 12 7819 node7819 = true := by
  cega

/-- The stored value of the node `7820`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7820 : ℕ :=
  consChunk 288 0x7fffffffffffff85987de5127fffffffffffff7df496bbf18000000000000081df42e7d4 <|
  consChunk 288 0x7fffffffffffffd469b501d480000000000000422825fffe800000000000005c629fbe98 <|
  consChunk 288 0x800000000000000ea12fca687ffffffffffffff8e4b3f03980000000000000186cea7564 <|
  consChunk 288 0x7ffffffffffffff9f393fbbe8000000000000009cfab8f2b7ffffffffffffff5a807786f <|
  consChunk 288 0x800000000000000b576fb6508000000000000005005f5e097ffffffffffffff4e5c478cd <|
  consChunk 288 0x8000000000000006498d9e697ffffffffffffff5eacdbc268000000000000001f44e043d <|
  consChunk 288 0x800000000000000105e8c2e47ffffffffffffff83d51b7c480000000000000048f70f843 <|
  consChunk 288 0x8000000000000002241b08ad80000000000000017d8e376180000000000000054e1b225c <|
  consChunk 288 0x800000027b6f6948edbd2c75800000025a85c55d70331fe07ffffffffffffffd65a29247 <|
  consChunk 288 0x8000000106c76881ecf8dc118000000174d63ea9e6388a348000000224d5708c7b752587 <|
  consChunk 288 0x800000000c5ca7327cf89f5e800000006e384d4d0f2ddbb580000000b9a1fbee4e12bc2c <|
  consChunk 288 0x8000000012bdb7256d44a2018000000026a41388f7ee6d6b8000000045df1ff6145c6057 <|
  consChunk 288 0x80000000029b3ea69d61b4438000000009d35000b73162a88000000005d6a190355d5e04 <|
  consChunk 288 0x80000000064780860bfed4f880000000002be3afc3f95f5380000000078c471f39e0aac3 <|
  consChunk 288 0x80000000031af5a1716cf6e48000000003a42b1ce0a53d41800000000117c4759d5917cf <|
  consChunk 288 0x800000000047c313460ca1aa80000000047f96632a340ce48000000000794f23f8cc24a3 <|
  consChunk 288 0x80000000000000001cb1c89e800000000034fedeaf2cc5c28000000002f477883799d74d <|
  0x800000000005b40b6f0e6436800000000005b36a96662030800000000000000002240a6a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7820` pass. -/
theorem node7820_first : firstCheck 7820 node7820 = true := by
  cega

/-- The fields `13` to `24` of the node `7820` pass. -/
theorem node7820_second : fieldsCheck 13 12 7820 node7820 = true := by
  cega

/-- The stored value of the node `7821`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7821 : ℕ :=
  consChunk 288 0x7fffffffffffff8402db88d47fffffffffffff7c750bca918000000000000083330cb1da <|
  consChunk 288 0x7fffffffffffffd2fda821008000000000000043b170be30800000000000005df3d34841 <|
  consChunk 288 0x800000000000000f6e9f412e7ffffffffffffff88327c05a80000000000000198992cb5f <|
  consChunk 288 0x7ffffffffffffff9de609e11800000000000000a0e2cc6067ffffffffffffff52eaef9ef <|
  consChunk 288 0x800000000000000b794ca75d80000000000000053b8bb00a7ffffffffffffff4c3bd0426 <|
  consChunk 288 0x80000000000000065f1b11ce7ffffffffffffff5b72853cc8000000000000001e93f4afd <|
  consChunk 288 0x800000000000000104613de87ffffffffffffff800a78bad8000000000000004b20a65d8 <|
  consChunk 288 0x800000000000000257e9bd3280000000000000016ef551c0800000000000000595972d9a <|
  consChunk 288 0x8000000273ff0895465ba5d480000002533d5000d58d142e7ffffffffffffffd6f28938f <|
  consChunk 288 0x800000010477430028cf3aaf80000001711b31c3b2cd4ee7800000021ecb921ced842644 <|
  consChunk 288 0x800000000c4ce86b7fd2fa03800000006d9720768ad36f7180000000b843b44560fdb1a0 <|
  consChunk 288 0x8000000012b032cb6f91d88580000000268832c9966ebdd980000000459729321ab3763a <|
  consChunk 288 0x8000000002920074eec70dff8000000009c9398d4994624c8000000005d2829150cfa359 <|
  consChunk 288 0x800000000633cd4b9badf04780000000002b6add91a9cc8b80000000077e46dfc1ca154c <|
  consChunk 288 0x80000000031167b054a35957800000000396074acae9817f80000000011720755f212a13 <|
  consChunk 288 0x80000000004752571c99d2738000000004712f13de2c0bcc8000000000784b13987cb1dc <|
  consChunk 288 0x80000000000000001c95a67f800000000034e5730dc12e118000000002ee888825d909b4 <|
  0x800000000005a9a85c8124f7800000000005a90767a9664080000000000000000221d3b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7821` pass. -/
theorem node7821_first : firstCheck 7821 node7821 = true := by
  cega

/-- The fields `13` to `24` of the node `7821` pass. -/
theorem node7821_second : fieldsCheck 13 12 7821 node7821 = true := by
  cega

/-- The stored value of the node `7822`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7822 : ℕ :=
  consChunk 288 0x7fffffffffffff8279d92ca67fffffffffffff7b02b4289b80000000000000847a2f85d5 <|
  consChunk 288 0x7fffffffffffffd19719047e800000000000004532c4f90b800000000000005f7abcc486 <|
  consChunk 288 0x80000000000000103af7e87a7ffffffffffffff822690578800000000000001aa35c8d6f <|
  consChunk 288 0x7ffffffffffffff9c98a30c4800000000000000a4c438e517ffffffffffffff4b59cdb45 <|
  consChunk 288 0x800000000000000b995bd40f8000000000000005760124b07ffffffffffffff4a2df124b <|
  consChunk 288 0x8000000000000006731f4b877ffffffffffffff58563cd878000000000000001ddd6a235 <|
  consChunk 288 0x800000000000000102fe7f327ffffffffffffff7c5e31fe58000000000000004d3c1f9eb <|
  consChunk 288 0x80000000000000028bdb9d788000000000000001603829eb8000000000000005dbfdd931 <|
  consChunk 288 0x800000026c936fa416f7d416800000024bfb0ec64b59a7117ffffffffffffffd7939ddf5 <|
  consChunk 288 0x800000010224971b0b97edbc800000016d5ef339a14e046c8000000218c3415891968c48 <|
  consChunk 288 0x800000000c3ce53b50bd71b8800000006cf3b1f2e4e7cc6b80000000b6e27da6ffdcab43 <|
  consChunk 288 0x8000000012a2a8e9c88d64e580000000266bd01c52387fbc80000000454dc904cd08cbca <|
  consChunk 288 0x800000000288d313a1b276d68000000009bf4506efbb42888000000005ce6b22595f0d9f <|
  consChunk 288 0x8000000006204852ffab274e80000000002af3fe7453b498800000000770706e6f82dafd <|
  consChunk 288 0x800000000307f9ac166a03d0800000000387e7c015f64a0c80000000011687bc1eebbe9a <|
  consChunk 288 0x800000000046e0810ad43585800000000462ad552c25c23b80000000007741e142b5aac4 <|
  consChunk 288 0x80000000000000001c793644800000000034c759fb2b38448000000002e854078b2f21d5 <|
  0x8000000000059f405d7fa8558000000000059e9f4e2921908000000000000000021f99df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7822` pass. -/
theorem node7822_first : firstCheck 7822 node7822 = true := by
  cega

/-- The fields `13` to `24` of the node `7822` pass. -/
theorem node7822_second : fieldsCheck 13 12 7822 node7822 = true := by
  cega

/-- The stored value of the node `7823`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7823 : ℕ :=
  consChunk 288 0x7fffffffffffff80fd9d72017fffffffffffff799db2523f8000000000000085b48d8f2d <|
  consChunk 288 0x7fffffffffffffd03635b8448000000000000046abf5afbc8000000000000060f732a2d6 <|
  consChunk 288 0x8000000000000011061d1d617ffffffffffffff7c2852c86800000000000001bba208ea4 <|
  consChunk 288 0x7ffffffffffffff9b50e4eb6800000000000000a89ee13617ffffffffffffff43cdf0051 <|
  consChunk 288 0x800000000000000bb7a24d138000000000000005afbaafb07ffffffffffffff48324d267 <|
  consChunk 288 0x8000000000000006859a2ca07ffffffffffffff55581fa1c8000000000000001d218363c <|
  consChunk 288 0x800000000000000101c403d17ffffffffffffff78d0f78418000000000000004f493076a <|
  consChunk 288 0x8000000000000002bfdd993a8000000000000001515eb8478000000000000006213b573a <|
  consChunk 288 0x80000002652ce625e967120b8000000244bf417951bb19d57ffffffffffffffd83d0448d <|
  consChunk 288 0x80000000ffcf8580f5f4ff268000000169a1b1ed35f2df0c8000000212bcc043ae6bb5b9 <|
  consChunk 288 0x800000000c2c9e2c15fa4185800000006c4e08ff72fdcd9f80000000b57e6c313b1d5647 <|
  consChunk 288 0x80000000129517117332ec3480000000264ee7c337e27fb7800000004502fe8768beb434 <|
  consChunk 288 0x80000000027fb6e7907b72888000000009b5713f1343a6dc8000000005ca5a580f2c6229 <|
  consChunk 288 0x80000000060cf23d3fe7471c80000000002a7ef375f8ab8f800000000762c2fe0884cebd <|
  consChunk 288 0x8000000002feac412532bdb9800000000379ce123ac116ad800000000115f93001c1248f <|
  consChunk 288 0x8000000000466dd04d5198d08000000004541506aabf1622800000000076335d18a2cfe1 <|
  consChunk 288 0x80000000000000001c5c77e2800000000034a50ab0d6fd478000000002e1dc490e444fd8 <|
  0x80000000000594d39326c8c080000000000594326b0669f38000000000000000021d5ced

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7823` pass. -/
theorem node7823_first : firstCheck 7823 node7823 = true := by
  cega

/-- The fields `13` to `24` of the node `7823` pass. -/
theorem node7823_second : fieldsCheck 13 12 7823 node7823 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
