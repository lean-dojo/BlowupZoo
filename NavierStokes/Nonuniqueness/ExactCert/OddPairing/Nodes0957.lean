/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0945
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7656` to `7663` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7656` to `7663`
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

* `node7656` to `node7663`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7656_first`, `_second` to `node7663_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7656`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7656 : ℕ :=
  consChunk 288 0x80000000000000f017d93ab9800000000000011da3b3dba27ffffffffffffecfb581f5be <|
  consChunk 288 0x80000000000000722daa1f477fffffffffffff7477f5ea777fffffffffffff4e2ad9f130 <|
  consChunk 288 0x7fffffffffffffbbb531e406800000000000001d7656ece07fffffffffffffa9b6c6f53d <|
  consChunk 288 0x800000000000001213092da97fffffffffffffdc19d9336f80000000000000314bb5c0d8 <|
  consChunk 288 0x7fffffffffffffe4ee49c98c7fffffffffffffe91331b6b2800000000000001d3dcaf4d4 <|
  consChunk 288 0x7ffffffffffffff44400fe968000000000000018601b71928000000000000000556e4e54 <|
  consChunk 288 0x7ffffffffffffffcb20ce704800000000000001069b131cf7ffffffffffffff495a38909 <|
  consChunk 288 0x7ffffffffffffff551b257fd7ffffffffffffffcb301cd8c7ffffffffffffff1b75051e8 <|
  consChunk 288 0x80000005fa804352c9e007828000000636e4010050789f3680000000000000039cf5446f <|
  consChunk 288 0x80000001691bbe57fb7f25f5800000027a31eccee8929be680000004736fbbb4f7bf0292 <|
  consChunk 288 0x800000000cd13afc47dc31bc80000000746ee74c536fcc5480000000d58f8efd3b0db5e6 <|
  consChunk 288 0x800000001c2cbd80920851bc80000000325cef4fc8fbec9e800000004f23a0c6eaaa7142 <|
  consChunk 288 0x8000000008632bd5c5c14056800000000f5ddda648008d6a8000000008b317285dff975e <|
  consChunk 288 0x800000000adf32361dbf90608000000000dd566ad9128fdb800000000c9fdf8577588ab8 <|
  consChunk 288 0x8000000003c7dec74cb047598000000004345256746fcb8c800000000142bd4af031b24d <|
  consChunk 288 0x8000000000147171f33b9e358000000003e25b07818159c3800000000019b543c426293f <|
  consChunk 288 0x80000000000000003642ff6e80000000000c05280fdcf2cb8000000002a2c1bddfdbc8c5 <|
  0x80000000000a31abe192c70c80000000000a31305f1839fb8000000000000000033592c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7656` pass. -/
theorem node7656_first : firstCheck 7656 node7656 = true := by
  cega

/-- The fields `13` to `24` of the node `7656` pass. -/
theorem node7656_second : fieldsCheck 13 12 7656 node7656 = true := by
  cega

/-- The stored value of the node `7657`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7657 : ℕ :=
  consChunk 288 0x80000000000000f1c90d3bb1800000000000011ec6ee9d577ffffffffffffecf6bb21091 <|
  consChunk 288 0x80000000000000732580d0cb7fffffffffffff72fe16f2727fffffffffffff4c5ad78fb2 <|
  consChunk 288 0x7fffffffffffffbb36c9f860800000000000001dac3394c67fffffffffffffa924bf25b7 <|
  consChunk 288 0x80000000000000124d63598c7fffffffffffffdbab0c1e678000000000000031d272da03 <|
  consChunk 288 0x7fffffffffffffe4c638cef47fffffffffffffe8d81a0bf1800000000000001d7f2179c9 <|
  consChunk 288 0x7ffffffffffffff4443f433580000000000000188ec6e493800000000000000078535513 <|
  consChunk 288 0x7ffffffffffffffcc4ba114480000000000000108d6ca7c07ffffffffffffff46ff5d2a6 <|
  consChunk 288 0x7ffffffffffffff53385f3bd7ffffffffffffffcd0cbbafd7ffffffffffffff18d321724 <|
  consChunk 288 0x80000005f935919a3a4dc0e380000006345900c94296557380000000000000038e3e6837 <|
  consChunk 288 0x800000016a2495beea7a26bf800000027b3de4251056fd278000000473b874f49965bcf4 <|
  consChunk 288 0x800000000cd5dfdd3b31e91d8000000074a917d51ac6fae780000000d637b0ad46e6c2e8 <|
  consChunk 288 0x800000001c33443bdef5e292800000003256825e34ea2cce800000004f24d77d19e43156 <|
  consChunk 288 0x8000000008600bacd14f285a800000000f6d07ebed3b1c8a8000000008b8f85e1820eb66 <|
  consChunk 288 0x800000000aeadd8ee1012fd18000000000dd15d3be4fddb8800000000cac2914607dc446 <|
  consChunk 288 0x8000000003c8227cd3b4820d80000000043dbe13069a8e1f8000000001427011d529ff60 <|
  consChunk 288 0x80000000001444b963e421d28000000003e09b347746bb1c800000000019e27f427f8981 <|
  consChunk 288 0x800000000000000035b2e3c980000000000c30b5cabf587080000000029fe02d19eec677 <|
  0x80000000000a2f73a1bcc49b80000000000a2ef8b055fde780000000000000000334df7d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7657` pass. -/
theorem node7657_first : firstCheck 7657 node7657 = true := by
  cega

/-- The fields `13` to `24` of the node `7657` pass. -/
theorem node7657_second : fieldsCheck 13 12 7657 node7657 = true := by
  cega

/-- The stored value of the node `7658`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7658 : ℕ :=
  consChunk 288 0x80000000000000f35d1d26c7800000000000011fcb2672957ffffffffffffecf3da1e11f <|
  consChunk 288 0x8000000000000074137193e57fffffffffffff719304baf27fffffffffffff4aa0c5522b <|
  consChunk 288 0x7fffffffffffffbac0ddedc9800000000000001ddf15b89a7fffffffffffffa89a86e923 <|
  consChunk 288 0x800000000000001285ab01b47fffffffffffffdb4125108980000000000000325182be94 <|
  consChunk 288 0x7fffffffffffffe49fb2d5497fffffffffffffe89f993b80800000000000001dbe786b0e <|
  consChunk 288 0x7ffffffffffffff445eec0f98000000000000018bb3f5e7280000000000000009a430f3b <|
  consChunk 288 0x7ffffffffffffffcd63cdc998000000000000010ae11ff467ffffffffffffff44b46ee1d <|
  consChunk 288 0x7ffffffffffffff516bb1f117ffffffffffffffcee44ec6c7ffffffffffffff165b4d0f7 <|
  consChunk 288 0x80000005f7da46312d05cb858000000631be9a6e8069a13b80000000000000037e5fdec6 <|
  consChunk 288 0x800000016b2a131b9e1171d3800000027c4282168d4687c88000000473f3e5b8de763636 <|
  consChunk 288 0x800000000cda8343db324b408000000074e32bf333e92f1280000000d6ded47b9869cf75 <|
  consChunk 288 0x800000001c39152ab0a4bb3780000000324f67fbcc23eb27800000004f25d6f524fffaa7 <|
  consChunk 288 0x80000000085cc78df95310f8800000000f7bed1b870e462d8000000008be9d0e0db02b1e <|
  consChunk 288 0x800000000af68543f95b9fb48000000000dcc7089ba3c3f1800000000cb86b6ac7dc300a <|
  consChunk 288 0x8000000003c883bfa090a1d0800000000447336a6c0769b18000000001422b9216e90b0d <|
  consChunk 288 0x800000000014126830e3b49e8000000003def0375d6f6fae80000000001a18d8030156fd <|
  consChunk 288 0x80000000000000003526434880000000000c5d99889cbd8580000000029cdca4656aa2d4 <|
  0x80000000000a2d26e26c92d180000000000a2cac7cac7f82800000000000000003342062

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7658` pass. -/
theorem node7658_first : firstCheck 7658 node7658 = true := by
  cega

/-- The fields `13` to `24` of the node `7658` pass. -/
theorem node7658_second : fieldsCheck 13 12 7658 node7658 = true := by
  cega

/-- The stored value of the node `7659`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7659 : ℕ :=
  consChunk 288 0x80000000000000f4d4b041e58000000000000120b1215bf77ffffffffffffecf2a8deea6 <|
  consChunk 288 0x8000000000000074f7c94f157fffffffffffff70366c479a7fffffffffffff48fc3019ca <|
  consChunk 288 0x7fffffffffffffba531ea9a0800000000000001e0f1ae6257fffffffffffffa817ce6b10 <|
  consChunk 288 0x8000000000000012bbe94f6b7fffffffffffffdadc0cd7cb8000000000000032c91a04a9 <|
  consChunk 288 0x7fffffffffffffe47a9cecf07fffffffffffffe869a3c71e800000000000001dfbddc5eb <|
  consChunk 288 0x7ffffffffffffff448ec252b8000000000000018e5a2019e8000000000000000bb346e83 <|
  consChunk 288 0x7ffffffffffffffce69677e08000000000000010cbc4340f7ffffffffffffff4278f6b9c <|
  consChunk 288 0x7ffffffffffffff4fb54d6407ffffffffffffffd0b5c751f7ffffffffffffff140ca8f4e <|
  consChunk 288 0x80000005f66eaa3f579b8476800000062f1518a54fb1186a80000000000000036d6f6612 <|
  consChunk 288 0x800000016c2c489e89935a98800000027d3fe571bbab0f6080000004742244db77ce331d <|
  consChunk 288 0x800000000cdf26b497fd318a80000000751d2f2917840ca980000000d7850869e4343f3c <|
  consChunk 288 0x800000001c3e34fe9782c8e4800000003247ab50ba39c60b800000004f26ab88d26b7270 <|
  consChunk 288 0x8000000008595fe390e26634800000000f8a8ce9727bd53b8000000008c405e504634402 <|
  consChunk 288 0x800000000b022961421fb2e48000000000dc6a34d21757b7800000000cc4a691450bd711 <|
  consChunk 288 0x8000000003c9030304e0e521800000000450b1d8438ac0bd800000000141efc032cfcd2c <|
  consChunk 288 0x800000000013dae530e54f928000000003dd5cacd2ffc92680000000001a5892c2807bbb <|
  consChunk 288 0x8000000000000000349d0b9280000000000c8b2dbaa17eed800000000299b8e53e65925a <|
  0x80000000000a2ac5b87f3f8580000000000a2a4bd90f1083800000000000000003335594

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7659` pass. -/
theorem node7659_first : firstCheck 7659 node7659 = true := by
  cega

/-- The fields `13` to `24` of the node `7659` pass. -/
theorem node7659_second : fieldsCheck 13 12 7659 node7659 = true := by
  cega

/-- The stored value of the node `7660`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7660 : ℕ :=
  consChunk 288 0x80000000000000f630900aa3800000000000012179c8d8447ffffffffffffecf31912519 <|
  consChunk 288 0x8000000000000075d2ec541c7fffffffffffff6ee7e04c357fffffffffffff476c8706e9 <|
  consChunk 288 0x7fffffffffffffb9ed2ad86e800000000000001e3c67973b7fffffffffffffa79c322110 <|
  consChunk 288 0x8000000000000012f02f0dc27fffffffffffffda7b9f86828000000000000033397d6e0f <|
  consChunk 288 0x7fffffffffffffe456d42b2e7fffffffffffffe8362cd94f800000000000001e37696379 <|
  consChunk 288 0x7ffffffffffffff44d0ec5b880000000000000190e115b258000000000000000db1c44ce <|
  consChunk 288 0x7ffffffffffffffcf5caf8f58000000000000010e6acf7c47ffffffffffffff404c6712f <|
  consChunk 288 0x7ffffffffffffff4e15299087ffffffffffffffd2804a7f37ffffffffffffff11e5fe31f <|
  consChunk 288 0x80000005f4f310818fe0c7d0800000062c5ccee7fac7d2ce80000000000000035b80db34 <|
  consChunk 288 0x800000016d2b4b5b49c9fc90800000027e36327cd26aaa22800000047443d1ef2190e51f <|
  consChunk 288 0x800000000ce3cbc25485991f8000000075572d526def0e7c80000000d82a5b996411f7f8 <|
  consChunk 288 0x800000001c42a9233541843f80000000323f584ebfffe825800000004f27620fbc51d11a <|
  consChunk 288 0x800000000855d52957793db5800000000f98e760769694ae8000000008c933cafb1c7a5f <|
  consChunk 288 0x800000000b0dc9f4f5781a7d8000000000dbff898190c1da800000000cd0da952442e30e <|
  consChunk 288 0x8000000003c9a09b6803308080000000045a38e2547c90a5800000000141bc82fab7c61f <|
  consChunk 288 0x8000000000139ea43ecbecb88000000003dbe32cd2a0e93e80000000001aa1ef29c65629 <|
  consChunk 288 0x800000000000000034172aa180000000000cb8d52276cc6480000000029676e298d2f249 <|
  0x80000000000a285040637b2a80000000000a27d6e2026aca800000000000000003327f33

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7660` pass. -/
theorem node7660_first : firstCheck 7660 node7660 = true := by
  cega

/-- The fields `13` to `24` of the node `7660` pass. -/
theorem node7660_second : fieldsCheck 13 12 7660 node7660 = true := by
  cega

/-- The stored value of the node `7661`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7661 : ℕ :=
  consChunk 288 0x80000000000000f7718b82ec8000000000000122260b6eb77ffffffffffffecf51c211a5 <|
  consChunk 288 0x8000000000000076a54358167fffffffffffff6da6ee83ec7fffffffffffff45f133dcb6 <|
  consChunk 288 0x7fffffffffffffb98e9cf937800000000000001e6721b0b07fffffffffffffa7274aac4a <|
  consChunk 288 0x8000000000000013228f32c37fffffffffffffda1fb580568000000000000033a2f62bf3 <|
  consChunk 288 0x7fffffffffffffe4343439fa7fffffffffffffe80527ec3d800000000000001e7135894b <|
  consChunk 288 0x7ffffffffffffff4522c8da0800000000000001934b08fc38000000000000000f9ee9fae <|
  consChunk 288 0x7ffffffffffffffd03e07f178000000000000010fef80f477ffffffffffffff3e2e3a5e4 <|
  consChunk 288 0x7ffffffffffffff4c8b344377ffffffffffffffd443201437ffffffffffffff0fe5fbfe1 <|
  consChunk 288 0x80000005f367c24e1fbae24c8000000629960826bacc7cbb800000000000000348a71396 <|
  consChunk 288 0x800000016e272bc225e0eb09800000027f25878fe8854fe2800000047458c4570026076c <|
  consChunk 288 0x800000000ce873b363674b098000000075912fa6704b26bc80000000d8ced95a8693d07a <|
  consChunk 288 0x800000001c4676a0d943101080000000323679de20e1a3fd800000004f28057c96a6ce12 <|
  consChunk 288 0x80000000085227ddf1520047800000000fa6fc4078be8bf48000000008ce2784e0777e45 <|
  consChunk 288 0x800000000b1966d0908048198000000000db8747cf42d710800000000cdd072063d6f00e <|
  consChunk 288 0x8000000003ca5c9a77c3d653800000000463c80a71679c2f80000000014191aab9937c77 <|
  consChunk 288 0x8000000000135e23671c397d8000000003da8621785d9dd880000000001af527e4aadc44 <|
  consChunk 288 0x800000000000000033948ebd80000000000ce5fbd7f359cc80000000029318a72434168a <|
  0x80000000000a25c69522f14380000000000a254db2a60959800000000000000003319d5f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7661` pass. -/
theorem node7661_first : firstCheck 7661 node7661 = true := by
  cega

/-- The fields `13` to `24` of the node `7661` pass. -/
theorem node7661_second : fieldsCheck 13 12 7661 node7661 = true := by
  cega

/-- The stored value of the node `7662`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7662 : ℕ :=
  consChunk 288 0x80000000000000f8985949fc8000000000000122b6bd0ce17ffffffffffffecf8a5132e8 <|
  consChunk 288 0x80000000000000776f2759017fffffffffffff6c7336206b7fffffffffffff4489b48591 <|
  consChunk 288 0x7fffffffffffffb9371a5dd7800000000000001e8f6aa6387fffffffffffffa6b8bdb75b <|
  consChunk 288 0x80000000000000135318f2eb7fffffffffffffd9c82d3e37800000000000003405c543e4 <|
  consChunk 288 0x7fffffffffffffe4129e6d827fffffffffffffe7d68a576e800000000000001ea956dab5 <|
  consChunk 288 0x7ffffffffffffff4581e59178000000000000019599e4abf800000000000000117a070b2 <|
  consChunk 288 0x7ffffffffffffffd10de0d41800000000000001114ce546b7ffffffffffffff3c1e10425 <|
  consChunk 288 0x7ffffffffffffff4b177f5107ffffffffffffffd5fd9ca207ffffffffffffff0e0b782f6 <|
  consChunk 288 0x80000005f1cceeb3bc42c3ed8000000626c0f7600f625cf6800000000000000334f4ef70 <|
  consChunk 288 0x800000016f1fef10849284a380000002800df2f5609d96ef8000000474613c2e0ff73e82 <|
  consChunk 288 0x800000000ced1f36e49251658000000075cb3a4a1f97e8c080000000d972850624ed6a33 <|
  consChunk 288 0x800000001c49a11a3e45e16480000000322d18476cd2a638800000004f289ce3c12072fa <|
  consChunk 288 0x80000000084e5873f538fe82800000000fb4ca6b83c3660d8000000008d2e15f798a7410 <|
  consChunk 288 0x800000000b24ff5516204b488000000000db01c83671dac6800000000ce92b2284debff0 <|
  consChunk 288 0x8000000003cb36b7a54fa35e80000000046d5ec015b943718000000001416eefa850f14d <|
  consChunk 288 0x80000000001319e7b65cecaf8000000003d947a4032067f680000000001b52726adb357d <|
  consChunk 288 0x80000000000000003315267480000000000d1217e6a8535980000000028fa03c87dffaec <|
  0x80000000000a2328bccd24fd80000000000a22b0511f057780000000000000000330b037

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7662` pass. -/
theorem node7662_first : firstCheck 7662 node7662 = true := by
  cega

/-- The fields `13` to `24` of the node `7662` pass. -/
theorem node7662_second : fieldsCheck 13 12 7662 node7662 = true := by
  cega

/-- The stored value of the node `7663`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7663 : ℕ :=
  consChunk 288 0x80000000000000f9a57f164480000000000001232c7d2d967ffffffffffffecfdaa1b1e7 <|
  consChunk 288 0x800000000000007830d0dfb17fffffffffffff6b4c7a5f1f7fffffffffffff4335b019a7 <|
  consChunk 288 0x7fffffffffffffb8e65fd1a3800000000000001eb55a8e147fffffffffffffa6504c181f <|
  consChunk 288 0x800000000000001381d2af347fffffffffffffd974f3a05680000000000000346218de13 <|
  consChunk 288 0x7fffffffffffffe3f1ffcd9a7fffffffffffffe7aa4c6e30800000000000001edfd574a7 <|
  consChunk 288 0x7ffffffffffffff45ec3cbbe80000000000000197cf08bc080000000000000013429238c <|
  consChunk 288 0x7ffffffffffffffd1cca5d8c8000000000000011285173557ffffffffffffff3a1bc2d77 <|
  consChunk 288 0x7ffffffffffffff49ba651947ffffffffffffffd7af0c4427ffffffffffffff0c55a3ee4 <|
  consChunk 288 0x80000005f0229f63516c7f408000000623ddad7e56b9215c8000000000000003207e6457 <|
  consChunk 288 0x8000000170158b287665efd48000000280ef6c482d9cfcfc80000004745d384be27d6915 <|
  consChunk 288 0x800000000cf1ce3ae0f89c668000000076054afa9640459680000000da155789361752b1 <|
  consChunk 288 0x800000001c4c2a1e3af9b5a480000000322338334ec209f3800000004f292a5a0d7da56b <|
  consChunk 288 0x80000000084a6745d020e344800000000fc24f81963a39148000000008d760f64b07f789 <|
  consChunk 288 0x800000000b309255eb286daa8000000000da6f7d220aff76800000000cf5449d1c763808 <|
  consChunk 288 0x8000000003cc2e4a49a108c8800000000476fc54e8250f5d80000000014153f7d9b1436f <|
  consChunk 288 0x800000000012d27a34d943018000000003d829678d3c797380000000001bb9fe7614f5e3 <|
  consChunk 288 0x80000000000000003298e09c80000000000d3ca9969136ba80000000028c0f98c7f954c3 <|
  0x80000000000a2076bfd48d9380000000000a1ffec5f533e88000000000000000032fb7da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7663` pass. -/
theorem node7663_first : firstCheck 7663 node7663 = true := by
  cega

/-- The fields `13` to `24` of the node `7663` pass. -/
theorem node7663_second : fieldsCheck 13 12 7663 node7663 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
