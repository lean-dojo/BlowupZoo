/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0909
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7368` to `7375` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7368` to `7375`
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

* `node7368` to `node7375`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7368_first`, `_second` to `node7375_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7368`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7368 : ℕ :=
  consChunk 288 0x7ffffffffffff4002b36854b7fffffffffffe8b718f9ca658000000000001d08ff20afa0 <|
  consChunk 288 0x7ffffffffffff940479da30c80000000000005b5667ddb6680000000000005994986e05a <|
  consChunk 288 0x80000000000001fd3077307a7ffffffffffffefb963fe7df800000000000036e9f4c4ca9 <|
  consChunk 288 0x7fffffffffffffab127026d0800000000000025a137afb857ffffffffffffccb6aa6282b <|
  consChunk 288 0x80000000000000e90f932c17800000000000011e920c07057fffffffffffff5444abf535 <|
  consChunk 288 0x80000000000000e3be43366a7ffffffffffffe9902379e948000000000000087f689793b <|
  consChunk 288 0x8000000000000046d9ff4cf87fffffffffffff9b872174ef800000000000014c2f3b71ef <|
  consChunk 288 0x800000000000010c65801d727fffffffffffffb51737eba37ffffffffffffffda80d9349 <|
  consChunk 288 0x80000003ac544ec54d70c2fa8000000339e02ca98c4afcd28000000000000023b5fabf1c <|
  consChunk 288 0x800000007cf1121a8f8680c980000000b0a8abebf38bb9fc80000001c3ef9874291aa2c0 <|
  consChunk 288 0x8000000005309ce70c0d2cb6800000002c19cd9fe30c2796800000005fbdc222ff5701d8 <|
  consChunk 288 0x80000000097b0a36985b5f2b800000001663ff1d57de0194800000001cc936f7de7e4c2a <|
  consChunk 288 0x80000000031429040481f64080000000050be4995e39cc758000000002564273d78c0c65 <|
  consChunk 288 0x8000000004569289f514e275800000000024eea440e5139c8000000004db39fe097a8507 <|
  consChunk 288 0x800000000136d4a09664f1b58000000001b6aa0fc06868ff8000000000afbd6281913d29 <|
  consChunk 288 0x800000000014ec543550c8358000000001d7a5dfac266ac4800000000023d11336e9fa85 <|
  consChunk 288 0x8000000000000024eb84f5d2800000000008363ecd0578b780000000015bd8d1a380e861 <|
  0x80000000000bb261c80a27e880000000000bc4fcfa8630fc800000000000000034899dc5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7368` pass. -/
theorem node7368_first : firstCheck 7368 node7368 = true := by
  cega

/-- The fields `13` to `24` of the node `7368` pass. -/
theorem node7368_second : fieldsCheck 13 12 7368 node7368 = true := by
  cega

/-- The stored value of the node `7369`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7369 : ℕ :=
  consChunk 288 0x7ffffffffffff4005354f2217fffffffffffe8e9dec20a828000000000001cc201abd7fc <|
  consChunk 288 0x7ffffffffffff949f14c059480000000000005adf49a9b5e80000000000005a0bfef78e5 <|
  consChunk 288 0x80000000000001fc8e5f073f7ffffffffffffefa44cd22d18000000000000375955a7bca <|
  consChunk 288 0x7fffffffffffffa45a07409e800000000000025c567126b47ffffffffffffcd525685fa8 <|
  consChunk 288 0x80000000000000e3b9544bed800000000000011ebcd1a0387fffffffffffff5262281974 <|
  consChunk 288 0x80000000000000e57cdb4d7a7ffffffffffffe9d668388828000000000000083352bd0e3 <|
  consChunk 288 0x800000000000004873ef87307fffffffffffff94a959a6a2800000000000014a3ceffa9b <|
  consChunk 288 0x8000000000000105c18d66017fffffffffffffba450ede867ffffffffffffffd2ab5b075 <|
  consChunk 288 0x80000003a84e851c7d7c6e88800000033adb0b203b575bc6800000000000002540c493f4 <|
  consChunk 288 0x800000007c5a81929de3976880000000b0828c38f7f1eb4480000001c3a849fc1688ae68 <|
  consChunk 288 0x80000000052b57940e2a8ecb800000002c27c73364a97f04800000005fa7dc6bb77dfdb0 <|
  consChunk 288 0x800000000986e87c3ce11dfb800000001655432c38884341800000001c9e53e1fc51c9d4 <|
  consChunk 288 0x8000000003147d12d206221280000000050299b04d02a99c800000000257062d194447e9 <|
  consChunk 288 0x80000000045625f111fb853d8000000000249123d1d3bf368000000004d0b8957184671d <|
  consChunk 288 0x8000000001377d7afc1bfc0d8000000001b7318285b7dba08000000000b2be5b5146470d <|
  consChunk 288 0x800000000014588264ae03008000000001d19e8e1fdbd4bb800000000024d228d313b57f <|
  consChunk 288 0x80000000000000241ff694c28000000000087907478d75b480000000015c4913d654b36e <|
  0x80000000000b9d13b436e48780000000000baf82beb12725800000000000000033f4bc3a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7369` pass. -/
theorem node7369_first : firstCheck 7369 node7369 = true := by
  cega

/-- The fields `13` to `24` of the node `7369` pass. -/
theorem node7369_second : fieldsCheck 13 12 7369 node7369 = true := by
  cega

/-- The stored value of the node `7370`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7370 : ℕ :=
  consChunk 288 0x7ffffffffffff400467eb3337fffffffffffe91b1572fcc98000000000001c7c41f1bb44 <|
  consChunk 288 0x7ffffffffffff9535c241ef880000000000005a6f3c2502480000000000005a84cd1e7e2 <|
  consChunk 288 0x80000000000001fc35b8bfb57ffffffffffffef8dea8c281800000000000037c6a8fad7c <|
  consChunk 288 0x7fffffffffffff9dc175eba1800000000000025e6a329b087ffffffffffffcdea964efe5 <|
  consChunk 288 0x80000000000000dea3b64336800000000000011ee4a923177fffffffffffff504a306c8e <|
  consChunk 288 0x80000000000000e6f9fe6c837ffffffffffffea1c721b214800000000000007e7bb7b84e <|
  consChunk 288 0x8000000000000049dcd2afcb7fffffffffffff8de01aeeed80000000000001484ae4703c <|
  consChunk 288 0x80000000000000ff19296b887fffffffffffffbf59cac3d97ffffffffffffffcf3530558 <|
  consChunk 288 0x80000003a4653be3f09d77c6800000033be7cca3b1b9cc8b80000000000000268fcd8969 <|
  consChunk 288 0x800000007bc758a231ae7e1880000000b0601afcd57c43df80000001c3681be9a1d35500 <|
  consChunk 288 0x8000000005265267ee7fea84800000002c370af2af9242aa800000005f927c8c8d485f03 <|
  consChunk 288 0x80000000099306cab52cb327800000001646142d78730f22800000001c74b00e4c4ab7d2 <|
  consChunk 288 0x800000000314e1273a325dc58000000004f9c51dbe3f6523800000000257fb6a0e24f3d6 <|
  consChunk 288 0x8000000004558ddc30ccd2ac800000000024314d7adbf5428000000004c62cedcb9d1b0c <|
  consChunk 288 0x800000000138640f732812c18000000001b7ba6a1aecd89d8000000000b5c279d00cd1fb <|
  consChunk 288 0x800000000013c782fcd9f05b8000000001cbb1ca7c2aebe1800000000025d43dd9877e6e <|
  consChunk 288 0x8000000000000023594bfe9e800000000008c07f89bcff0380000000015c8823917c9380 <|
  0x80000000000b87d7fbaa1b6f80000000000b9a1af73872b480000000000000003360d2ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7370` pass. -/
theorem node7370_first : firstCheck 7370 node7370 = true := by
  cega

/-- The fields `13` to `24` of the node `7370` pass. -/
theorem node7370_second : fieldsCheck 13 12 7370 node7370 = true := by
  cega

/-- The stored value of the node `7371`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7371 : ℕ :=
  consChunk 288 0x7ffffffffffff4000d0c913d7fffffffffffe94ad29a456e8000000000001c37b385051c <|
  consChunk 288 0x7ffffffffffff95c8c25aecd80000000000005a05c6926cc80000000000005afeaa18dbe <|
  consChunk 288 0x80000000000001fc21ae5dc37ffffffffffffef7661a546780000000000003831d4c2ad0 <|
  consChunk 288 0x7fffffffffffff974996221780000000000002604f09efff7ffffffffffffce7f7fa5792 <|
  consChunk 288 0x80000000000000d9cd7e6911800000000000011f090e88157fffffffffffff4e00a8e301 <|
  consChunk 288 0x80000000000000e837b2e4597ffffffffffffea6239d5e618000000000000079cb60dcfe <|
  consChunk 288 0x800000000000004b169efb8e7fffffffffffff872e19677680000000000001465900fbdb <|
  consChunk 288 0x80000000000000f86edbe2487fffffffffffffc453d0c2fd7ffffffffffffffcff8b8373 <|
  consChunk 288 0x80000003a0984cf44423c782800000033d0645d6a6ab87258000000000000027a5cbba21 <|
  consChunk 288 0x800000007b37931bed4d107380000000b04157e43f905efa80000001c32f17d366fbe26e <|
  consChunk 288 0x8000000005218ccf50b9f868800000002c47941a3a10261b800000005f7da1df90b49e16 <|
  consChunk 288 0x80000000099f606ed6f36ffb8000000016367445b221ba50800000001c4c4b61e6a93c33 <|
  consChunk 288 0x80000000031555188235078d8000000004f166644f947f1480000000025921965f74bccf <|
  consChunk 288 0x800000000454c932ebf5bbb8800000000023cf549f79a1498000000004bb9a9c14c1fda0 <|
  consChunk 288 0x80000000013987f59fbeef8a8000000001b844b61fec27da8000000000b8c7af28a99267 <|
  consChunk 288 0x8000000000133a06840ae9fa8000000001c5e1d36c41d8d5800000000026d664541b4269 <|
  consChunk 288 0x8000000000000022976374c38000000000090bd04378f6a580000000015c958454ccd1f3 <|
  0x80000000000b72aed3eea0de80000000000b84c5dd1c3ea4800000000000000032cde4dc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7371` pass. -/
theorem node7371_first : firstCheck 7371 node7371 = true := by
  cega

/-- The fields `13` to `24` of the node `7371` pass. -/
theorem node7371_second : fieldsCheck 13 12 7371 node7371 = true := by
  cega

/-- The stored value of the node `7372`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7372 : ℕ :=
  consChunk 288 0x7ffffffffffff3ffafa603847fffffffffffe9792b8a55408000000000001bf449c3c033 <|
  consChunk 288 0x7ffffffffffff96585befe29800000000000059a26bbb77080000000000005b793708a90 <|
  consChunk 288 0x80000000000001fc4d1c6d547ffffffffffffef5dd7c86bb8000000000000389ab889981 <|
  consChunk 288 0x7fffffffffffff90f366803c800000000000026204f4a7f97ffffffffffffcf112f48ab1 <|
  consChunk 288 0x80000000000000d53528b3a5800000000000011f298c14807fffffffffffff4b89a16f0d <|
  consChunk 288 0x80000000000000e937cc39957ffffffffffffeaa7ba58a6c800000000000007525280d9e <|
  consChunk 288 0x800000000000004c2363a6077fffffffffffff80960a806c8000000000000144673345d7 <|
  consChunk 288 0x80000000000000f1c51013327fffffffffffffc931c8b5047ffffffffffffffd4ce7fe3b <|
  consChunk 288 0x800000039ce78297e0a6e7f9800000033e363dab974799fd8000000000000028855a4b1f <|
  consChunk 288 0x800000007aab2984b081321d80000000b0263f34ac730a4580000001c2fd3f006969b533 <|
  consChunk 288 0x80000000051d0619207fd4f7800000002c595c9841a18b75800000005f6948afa692de62 <|
  consChunk 288 0x8000000009abf038782a9dfd80000000162664b007d5eb4e800000001c2524e3642e762c <|
  consChunk 288 0x800000000315d8b6bbfaa3238000000004e97cd73085650d80000000025a78076ef5efee <|
  consChunk 288 0x800000000453d6ce66b6e4ab8000000000236b68121e62a38000000004b105002dedafa0 <|
  consChunk 288 0x80000000013ae8b2e4ecab948000000001b8d0508c81e5698000000000bbcbcfc4bacdf6 <|
  consChunk 288 0x800000000012b0b5de6f03368000000001c030c8fc51b5ec800000000027d7b37f85b6cd <|
  consChunk 288 0x8000000000000021da1c3a618000000000095a22c6f1a56680000000015c70d6bb3430b7 <|
  0x80000000000b5d9871343d8380000000000b6f83a7d97f688000000000000000323bf59a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7372` pass. -/
theorem node7372_first : firstCheck 7372 node7372 = true := by
  cega

/-- The fields `13` to `24` of the node `7372` pass. -/
theorem node7372_second : fieldsCheck 13 12 7372 node7372 = true := by
  cega

/-- The stored value of the node `7373`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7373 : ℕ :=
  consChunk 288 0x7ffffffffffff3ff371186187fffffffffffe9a6353152728000000000001bb1f80448b4 <|
  consChunk 288 0x7ffffffffffff96e4da49b4c80000000000005944ac7664580000000000005bf411afddc <|
  consChunk 288 0x80000000000001fcb2b3c2ea7ffffffffffffef447316c2c800000000000039012f927f5 <|
  consChunk 288 0x7fffffffffffff8abffb5bfe80000000000002638bbb64e27ffffffffffffcf9fc6e412c <|
  consChunk 288 0x80000000000000d0d8facb83800000000000011f45b89a577fffffffffffff48e9416f73 <|
  consChunk 288 0x80000000000000e9fbf846827ffffffffffffeaecf0378a6800000000000007089e4cb04 <|
  consChunk 288 0x800000000000004d054022bf7fffffffffffff7a1a9a16568000000000000142756d54ce <|
  consChunk 288 0x80000000000000eb1e16b7aa7fffffffffffffcdf293c2cf7ffffffffffffffdd8dc476f <|
  consChunk 288 0x800000039952a0bd0bd7c1f5800000033f7774f8f875f512800000000000002930fe3130 <|
  consChunk 288 0x800000007a22139f4813106780000000b00ecd30c7782d4f80000001c2d29062e31ef679 <|
  consChunk 288 0x800000000518bd9e0cfc5b3e800000002c6c5e3738c2e774800000005f556c34e52ad32b <|
  consChunk 288 0x8000000009b8b0d067cb4798800000001615e664a36438d7800000001bff3ba1b2e6f766 <|
  consChunk 288 0x8000000003166bce1df33d6d8000000004e207d45ab55bf480000000025bfe115113668f <|
  consChunk 288 0x800000000452b5935b5b343e80000000002305b30f9fdea48000000004a66f71eccb0165 <|
  consChunk 288 0x80000000013c85c6ecfd426d8000000001b95d20f3d1c1408000000000becc9e1cc38d7f <|
  consChunk 288 0x8000000000122c315a1d2fb38000000001baa0b95c57f3d5800000000028d74757880fc0 <|
  consChunk 288 0x800000000000002121568c26800000000009aaa20c80f03180000000015c19df6fe3131f <|
  0x80000000000b489507a35d9080000000000b5a548ebef3b9800000000000000031ab07f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7373` pass. -/
theorem node7373_first : firstCheck 7373 node7373 = true := by
  cega

/-- The fields `13` to `24` of the node `7373` pass. -/
theorem node7373_second : fieldsCheck 13 12 7373 node7373 = true := by
  cega

/-- The stored value of the node `7374`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7374 : ℕ :=
  consChunk 288 0x7ffffffffffff3feabe663df7fffffffffffe9d203d0d9818000000000001b70b1e03c87 <|
  consChunk 288 0x7ffffffffffff976e890cc59800000000000058ec0bc528280000000000005c6ed8de8e9 <|
  consChunk 288 0x80000000000001fd4d2f63cd7ffffffffffffef2a58f07ce80000000000003965146548d <|
  consChunk 288 0x7fffffffffffff84b06699358000000000000264e31858db7ffffffffffffd02b6a03654 <|
  consChunk 288 0x80000000000000ccb7217e68800000000000011f5d3540cd7fffffffffffff4623a6a0b3 <|
  consChunk 288 0x80000000000000ea85d486ac7ffffffffffffeb31d8b7d7b800000000000006bfa53bfbe <|
  consChunk 288 0x800000000000004dbe5710d27fffffffffffff73be584da3800000000000014083a409ce <|
  consChunk 288 0x80000000000000e47c29e3b77fffffffffffffd2953ea2d57ffffffffffffffea0d2f5e4 <|
  consChunk 288 0x8000000395d96f3ba22868248000000340c9af5d5bcf8ad08000000000000029ab2e98f7 <|
  consChunk 288 0x80000000799c4b174975526980000000affb017589e3e92e80000001c2af0ef0afcc1013 <|
  consChunk 288 0x800000000514b2e4d7e59a24800000002c8093ce7f9e5981800000005f4208ca587ce409 <|
  consChunk 288 0x8000000009c59d1637a5445c800000001604fad59f1f1d0e800000001bda8f90cc27001b <|
  consChunk 288 0x8000000003170e2b0b58dbf08000000004db06f86d9ba7b180000000025db31a7ac326aa <|
  consChunk 288 0x800000000451648f98f722938000000000229e60003a6f5480000000049bdd6dedd33eaa <|
  consChunk 288 0x80000000013e5eb712007ae38000000001b9eb104fcf0ed48000000000c1c7d92b890d76 <|
  consChunk 288 0x800000000011ad1090c4cf9a8000000001b533ac0395b3bc800000000029d43feab4c381 <|
  consChunk 288 0x80000000000000206cf3983b800000000009fc7c3a88d00780000000015b908f51a17b28 <|
  0x80000000000b33a4cbf1260c80000000000b4538c98282258000000000000000311b1ea9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7374` pass. -/
theorem node7374_first : firstCheck 7374 node7374 = true := by
  cega

/-- The fields `13` to `24` of the node `7374` pass. -/
theorem node7374_second : fieldsCheck 13 12 7374 node7374 = true := by
  cega

/-- The stored value of the node `7375`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7375 : ℕ :=
  consChunk 288 0x7ffffffffffff3fe16334ec07fffffffffffe9fcaaa9d6118000000000001b306b8a914c <|
  consChunk 288 0x7ffffffffffff97f5afa183880000000000005898138a78880000000000005ce93186cb0 <|
  consChunk 288 0x80000000000001fe1791adaf7ffffffffffffef0fac8e9fb800000000000039c644db4e6 <|
  consChunk 288 0x7fffffffffffff7ec59c156580000000000002660ae2c4e17ffffffffffffd0b43a9aaca <|
  consChunk 288 0x80000000000000c8cdd1e70d800000000000011f6fab33297fffffffffffff433cbf68fe <|
  consChunk 288 0x80000000000000ead70663b97ffffffffffffeb7670bb3e080000000000000677726ee2a <|
  consChunk 288 0x800000000000004e50bfc0617fffffffffffff6d83a4bc57800000000000013e91cd861a <|
  consChunk 288 0x80000000000000dde171dc547fffffffffffffd718f24c807fffffffffffffffa23a64b1 <|
  consChunk 288 0x80000003927bc2f66e22eab580000003422cbb865a6beb9e8000000000000029f65eae0e <|
  consChunk 288 0x800000007919cdb6e6d60a5080000000afeae195d9fb685380000001c292c6fbb3601adf <|
  consChunk 288 0x800000000510e5bba4c26e43800000002c95fa384a2fa1f2800000005f2f1de2bf5953e6 <|
  consChunk 288 0x8000000009d2b0723660c80d8000000015f3a4988dec0bca800000001bb7222c5389dc71 <|
  consChunk 288 0x800000000317bf9df4cf56598000000004d47a4136cc6d6e80000000025f96aa204e0a8e <|
  consChunk 288 0x80000000044fe3149337b616800000000022359c3d3aa9cb80000000049152b7b020108f <|
  consChunk 288 0x8000000001407316350f3e818000000001ba7a0c81868e8e8000000000c4bb4bdd80819f <|
  consChunk 288 0x80000000001133e2c984262c8000000001afeba8b122f31a80000000002acdc0cea467ea <|
  consChunk 288 0x800000000000001fbcd5767a80000000000a4ee4aca7977c80000000015ad50af91409ac <|
  0x80000000000b1ec7f31e6ad480000000000b303090016dba8000000000000000308c3c38

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7375` pass. -/
theorem node7375_first : firstCheck 7375 node7375 = true := by
  cega

/-- The fields `13` to `24` of the node `7375` pass. -/
theorem node7375_second : fieldsCheck 13 12 7375 node7375 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
