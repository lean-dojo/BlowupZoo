/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0982
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7952` to `7959` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7952` to `7959`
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

* `node7952` to `node7959`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7952_first`, `_second` to `node7959_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7952`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7952 : ℕ :=
  consChunk 288 0x7fffffffffffffdf7d1a86567fffffffffffffe000c19cdd800000000000001e8ccdd8de <|
  consChunk 288 0x7fffffffffffffe75e2c81dc800000000000001ab56b3917800000000000001d08be4649 <|
  consChunk 288 0x80000000000000124f3aa97f7ffffffffffffff8774863878000000000000014b91e3521 <|
  consChunk 288 0x7ffffffffffffffa60f81a35800000000000000b5c44b07f7ffffffffffffff125d90658 <|
  consChunk 288 0x8000000000000007801c3e698000000000000008d189050f7ffffffffffffff6d9573319 <|
  consChunk 288 0x8000000000000002220201777ffffffffffffff88079361d7fffffffffffffff77d77146 <|
  consChunk 288 0x80000000000000014838b4197ffffffffffffffb32c5d43a800000000000000335630d43 <|
  consChunk 288 0x800000000000000285bdd9017fffffffffffffff995e60fa8000000000000004388ccedf <|
  consChunk 288 0x8000000013bc520ab7d06241800000001225666870feca018000000000000000bc0f037f <|
  consChunk 288 0x800000000ad6cb9fcb88dec5800000000d9aecc1bbfe4d2e8000000012324e336ae33bce <|
  consChunk 288 0x8000000000c956223ceb156b80000000065f04e6f24a0e048000000008e9b508e45917a2 <|
  consChunk 288 0x800000000235a7f51dc4858d8000000003a14a3f13a5fbee800000000519ef998dc26556 <|
  consChunk 288 0x8000000000396d715b04f5368000000001898c51541489258000000000cb89ec6108855a <|
  consChunk 288 0x80000000009305e8e0e3846d8000000000208703082af49080000000012374261b8ce706 <|
  consChunk 288 0x80000000008f0f54910091b38000000000143a45b406e3a380000000007855d378a8e3d8 <|
  consChunk 288 0x80000000001dbcdba0a558b18000000000501516aa8cf92c8000000000195c9e638fcf41 <|
  consChunk 288 0x80000000000000000780b67280000000001502e7c229c3d8800000000027fbf5e7582abc <|
  0x8000000000013fcac1d4ef31800000000000c755e81c566780000000000000000104abd8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7952` pass. -/
theorem node7952_first : firstCheck 7952 node7952 = true := by
  cega

/-- The fields `13` to `24` of the node `7952` pass. -/
theorem node7952_second : fieldsCheck 13 12 7952 node7952 = true := by
  cega

/-- The stored value of the node `7953`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7953 : ℕ :=
  consChunk 288 0x7fffffffffffffe0cacc90547fffffffffffffe14bba21b9800000000000001d5373b7bc <|
  consChunk 288 0x7fffffffffffffe855fb66648000000000000019a58cbde6800000000000001bdebf0013 <|
  consChunk 288 0x80000000000000119b3d32e57ffffffffffffff8c04c6b348000000000000013ea438977 <|
  consChunk 288 0x7ffffffffffffffa9d7ceabc800000000000000aef3e91447ffffffffffffff1b73a69a9 <|
  consChunk 288 0x80000000000000073a90d7cc8000000000000008b342f3cb7ffffffffffffff72fcc314c <|
  consChunk 288 0x8000000000000001f8c464687ffffffffffffff8b10a7b947fffffffffffffff640e0d30 <|
  consChunk 288 0x8000000000000001596866f07ffffffffffffffb636b28ab80000000000000032e95ae18 <|
  consChunk 288 0x80000000000000026bc774807fffffffffffffffb38d103f800000000000000415ccfc5f <|
  consChunk 288 0x80000000129fc52960baaa9b80000000111fdd0dcbb2aff68000000000000000a1b8c58f <|
  consChunk 288 0x800000000a3c2f888a498900800000000cd7bd76a48557dd80000000112c765db5ae2ab9 <|
  consChunk 288 0x8000000000be6b7f53ecbc87800000000605be2a2f5a55b480000000086b9bec3e9878bf <|
  consChunk 288 0x80000000021848be2a09fce180000000036ff2ad817d42e98000000004d379184708ca22 <|
  consChunk 288 0x8000000000385c16f823d92d800000000175dfcad1dadedf8000000000c10123709ecd30 <|
  consChunk 288 0x80000000008ca2fe7b2af28080000000001f25b65ceaa1888000000001156722cd000901 <|
  consChunk 288 0x8000000000891a5f8726bd83800000000013762e1e356626800000000073041048dc601f <|
  consChunk 288 0x80000000001d014a240f8fc780000000004ce816decaeb39800000000018bbf1b6c77f11 <|
  consChunk 288 0x80000000000000000757821c800000000014a00d0ecfa1ab800000000026804c7ca6a146 <|
  0x8000000000013ab1a1268dcc800000000000c10595a184ac800000000000000001099e9a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7953` pass. -/
theorem node7953_first : firstCheck 7953 node7953 = true := by
  cega

/-- The fields `13` to `24` of the node `7953` pass. -/
theorem node7953_second : fieldsCheck 13 12 7953 node7953 = true := by
  cega

/-- The stored value of the node `7954`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7954 : ℕ :=
  consChunk 288 0x7fffffffffffffe2135bd8347fffffffffffffe291817c34800000000000001c1f06b83c <|
  consChunk 288 0x7fffffffffffffe94ad791de8000000000000018995ec28b800000000000001ab923f41b <|
  consChunk 288 0x8000000000000010e87de6817ffffffffffffff908b0f77180000000000000131d6e4677 <|
  consChunk 288 0x7ffffffffffffffada128833800000000000000a82474b487ffffffffffffff248106c1a <|
  consChunk 288 0x8000000000000006f4916f8a800000000000000894ac65237ffffffffffffff786927305 <|
  consChunk 288 0x8000000000000001cf2ad08e7ffffffffffffff8e20dce917fffffffffffffff5028139b <|
  consChunk 288 0x80000000000000016ad2a39b7ffffffffffffffb94881daf800000000000000327c67090 <|
  consChunk 288 0x800000000000000251e20b877fffffffffffffffce1814ff8000000000000003f2db974f <|
  consChunk 288 0x80000000118e8ec7c0ebb8fe800000001024c65ab23a222480000000000000008703dd98 <|
  consChunk 288 0x8000000009a779be19d13683800000000c1c279a616beb8e800000001030f4b7287b98d1 <|
  consChunk 288 0x8000000000b3e310bc41596c8000000005afad774c321d9b8000000007f23255b526cd87 <|
  consChunk 288 0x8000000001fbcc5018a7523c80000000034035440fe0fb9380000000048f6dfc308bd9e4 <|
  consChunk 288 0x800000000037503d38c7d777800000000162b78e576fc1148000000000b6c7c2eda5f608 <|
  consChunk 288 0x80000000008660d96d5ac41780000000001dccc981b7fa1b800000000107adb8a596783a <|
  consChunk 288 0x8000000000833431deb18919800000000012baaeb5aef3c680000000006dc816bdad9383 <|
  consChunk 288 0x80000000001c3ef48fae67b7800000000049c4442be1e47b80000000001819fe00e44bfb <|
  consChunk 288 0x8000000000000000072e902380000000001435b70d023c108000000000250859f1ed43cc <|
  0x8000000000013595a9993458800000000000bacbd40e4fe38000000000000000010ec73e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7954` pass. -/
theorem node7954_first : firstCheck 7954 node7954 = true := by
  cega

/-- The fields `13` to `24` of the node `7954` pass. -/
theorem node7954_second : fieldsCheck 13 12 7954 node7954 = true := by
  cega

/-- The stored value of the node `7955`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7955 : ℕ :=
  consChunk 288 0x7fffffffffffffe356c508747fffffffffffffe3d2184534800000000000001aef8444c9 <|
  consChunk 288 0x7fffffffffffffea3cadfb3b800000000000001790eef127800000000000001997f57bc9 <|
  consChunk 288 0x80000000000000103716798d7ffffffffffffff9506d43b5800000000000001252b4a91b <|
  consChunk 288 0x7ffffffffffffffb16aa8b47800000000000000a15757f757ffffffffffffff2d841073c <|
  consChunk 288 0x8000000000000006ae2ed422800000000000000875c4269e7ffffffffffffff7dd9546a0 <|
  consChunk 288 0x8000000000000001a543c7fb7ffffffffffffff9137bf5ef7fffffffffffffff3c304b90 <|
  consChunk 288 0x80000000000000017c6ba4c17ffffffffffffffbc610fdbc800000000000000320eeff56 <|
  consChunk 288 0x8000000000000002380e62077fffffffffffffffe8f1fe938000000000000003cfbbab83 <|
  consChunk 288 0x800000001088addb45696992800000000f342125530905dd80000000000000006bfda8a3 <|
  consChunk 288 0x800000000918ad775045b1c2800000000b682c2863743121800000000f3fc89068dc0e3a <|
  consChunk 288 0x8000000000a9bdf3fa8fcb4380000000055cda324e511cf980000000077d7e2022dc940e <|
  consChunk 288 0x8000000001e03ae45a1835e88000000003121c05b07d92b980000000044dd7dce0462a73 <|
  consChunk 288 0x80000000003649dcbfcc644d8000000001501b949e0e7b8e8000000000ace14fbe395da0 <|
  consChunk 288 0x800000000080429a2bf6395980000000001c7d5c29c162f48000000000fa4ee4bfaf76a1 <|
  consChunk 288 0x80000000007d61c8cfa8cd7e80000000001207d8a97fe940800000000068a63fb56e3d62 <|
  consChunk 288 0x80000000001b77852f4dee7c800000000046abd9f5aefd608000000000177804abc76228 <|
  consChunk 288 0x80000000000000000705e241800000000013c511d67eb61f800000000023951cc8270574 <|
  0x8000000000013076eb24e3e6800000000000b4a8e1e34ff780000000000000000114290e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7955` pass. -/
theorem node7955_first : firstCheck 7955 node7955 = true := by
  cega

/-- The fields `13` to `24` of the node `7955` pass. -/
theorem node7955_second : fieldsCheck 13 12 7955 node7955 = true := by
  cega

/-- The stored value of the node `7956`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7956 : ℕ :=
  consChunk 288 0x7fffffffffffffe494ed10237fffffffffffffe50d662e3e8000000000000019c501c6f1 <|
  consChunk 288 0x7fffffffffffffeb2b5b160580000000000000168c5d1d2080000000000000187b505572 <|
  consChunk 288 0x800000000000000f872d887c7ffffffffffffff99773967980000000000000118a3b105e <|
  consChunk 288 0x7ffffffffffffffb5330eda28000000000000009a8e8c9c47ffffffffffffff367a70060 <|
  consChunk 288 0x80000000000000066780c79e80000000000000085689f9097ffffffffffffff834b8326d <|
  consChunk 288 0x80000000000000017b22953d7ffffffffffffff9454903827fffffffffffffff2833ad4b <|
  consChunk 288 0x80000000000000018e25b6a87ffffffffffffffbf7f4e8ad80000000000000031a0a1d3f <|
  consChunk 288 0x80000000000000021e4fc1218000000000000000040b22968000000000000003ac740a64 <|
  consChunk 288 0x800000000f8e03d440f7f207800000000e4dd0cba434ba77800000000000000050b567dd <|
  consChunk 288 0x80000000088fbf31ee72046c800000000abbb93e8b261ff2800000000e58d720d508139a <|
  consChunk 288 0x80000000009ffc2b84ac53af80000000050d42d23b87368a80000000070d7903624f96ae <|
  consChunk 288 0x8000000001c598ef5a9c44c38000000002e5ab2daef8829c80000000040eb8c60d70a825 <|
  consChunk 288 0x80000000003548cec4fdd25080000000013e10fb30871fca8000000000a34fd7a055addb <|
  consChunk 288 0x80000000007a4a51346daf1980000000001b38472a9d85fe8000000000ed4f6339d696b1 <|
  consChunk 288 0x800000000077a6fb8858b7f08000000000115d9237d4b74d800000000063a1db9866af3d <|
  consChunk 288 0x80000000001aac764994b6f5800000000043a06fae575929800000000016d715e3d6158d <|
  consChunk 288 0x800000000000000006dd7a2f8000000000134f3208c217218000000000222742c075be42 <|
  0x8000000000012b556671fb96800000000000ae9cea8a555b80000000000000000119c7b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7956` pass. -/
theorem node7956_first : firstCheck 7956 node7956 = true := by
  cega

/-- The fields `13` to `24` of the node `7956` pass. -/
theorem node7956_second : fieldsCheck 13 12 7956 node7956 = true := by
  cega

/-- The stored value of the node `7957`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7957 : ℕ :=
  consChunk 288 0x7fffffffffffffe5cda082e77fffffffffffffe6433942d380000000000000189fad7000 <|
  consChunk 288 0x7fffffffffffffec16aaac2980000000000000158bdb8a468000000000000017636611b5 <|
  consChunk 288 0x800000000000000ed8f688977ffffffffffffff9ddb141058000000000000010c434061a <|
  consChunk 288 0x7ffffffffffffffb8f8c253780000000000000093cc99ea07ffffffffffffff3f61206da <|
  consChunk 288 0x800000000000000620a5e38f800000000000000836febe8a7ffffffffffffff88bd71b25 <|
  consChunk 288 0x800000000000000150df1ba67ffffffffffffff9776447597fffffffffffffff14412db9 <|
  consChunk 288 0x80000000000000019ff16ee77ffffffffffffffc2a1de62b80000000000000031313da70 <|
  consChunk 288 0x800000000000000204ac1b6780000000000000001f51cfb78000000000000003890f62f6 <|
  consChunk 288 0x800000000e9e50c2ad8f0355800000000d71998ec680c2d18000000000000000353c163f <|
  consChunk 288 0x80000000080c92f4fe857200800000000a16a7cd636d9011800000000d7be834247370d2 <|
  consChunk 288 0x8000000000969c7ddfada9518000000004c0dbdc2d21059c8000000006a20f2e3735a729 <|
  consChunk 288 0x8000000001abe69d81d261ca8000000002bae077f2dd44e38000000003d20a54d71c2cef <|
  consChunk 288 0x8000000000344cc924ebac2f80000000012c99921c76afd780000000009a13bd325c9d85 <|
  consChunk 288 0x80000000007478c8b512a5c0800000000019fe117c5731b28000000000e0b14a13dc43a2 <|
  consChunk 288 0x8000000000720632b864c709800000000010bb8ffe08d5b980000000005ebcfbca7f5fe3 <|
  consChunk 288 0x800000000019defbf929fa89800000000040a2cec2b37e4380000000001638016daa1572 <|
  consChunk 288 0x800000000000000006b559a4800000000012d5033d889cee800000000020bf12a94ee244 <|
  0x8000000000012631048bd595800000000000a8a7fe53d8e78000000000000000011fa764

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7957` pass. -/
theorem node7957_first : firstCheck 7957 node7957 = true := by
  cega

/-- The fields `13` to `24` of the node `7957` pass. -/
theorem node7957_second : fieldsCheck 13 12 7957 node7957 = true := by
  cega

/-- The stored value of the node `7958`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7958 : ℕ :=
  consChunk 288 0x7fffffffffffffe700988c0f7fffffffffffffe7734b034b80000000000000177fc95d79 <|
  consChunk 288 0x7fffffffffffffecfe5b8d1080000000000000148faaf53e80000000000000165078b86c <|
  consChunk 288 0x800000000000000e2caed13f7ffffffffffffffa230fc0e1800000000000001000dd099f <|
  consChunk 288 0x7ffffffffffffffbcb9e6e798000000000000008d1473b757ffffffffffffff48349498e <|
  consChunk 288 0x8000000000000005d9c215df800000000000000817246bab7ffffffffffffff8e2c8055c <|
  consChunk 288 0x80000000000000012694c2a27ffffffffffffff9a9b938987fffffffffffffff00692708 <|
  consChunk 288 0x8000000000000001b1be2dad7ffffffffffffffc5c71f1c180000000000000030c097f9f <|
  consChunk 288 0x8000000000000001eb2baa8b80000000000000003ab2d4ea8000000000000003659b9a61 <|
  consChunk 288 0x800000000db9368ec7997316800000000c9f238ccb4af117800000000000000019a3f93b <|
  consChunk 288 0x80000000078efdf91a43baf7800000000978bdb3198da951800000000ca8a90a219e9910 <|
  consChunk 288 0x80000000008d9c9499ef979d80000000047790e221a3aeba80000000063b20a4509dcd82 <|
  consChunk 288 0x800000000193202c9a5d84de800000000291b3b73ea94a7e800000000397be87bea4b0ef <|
  consChunk 288 0x8000000000335562433053b780000000011bb414b0dcd9e38000000000912bd99e686bf5 <|
  consChunk 288 0x80000000006ecd93dda1b956800000000018cef4dca91c0d8000000000d4742f284000ff <|
  consChunk 288 0x80000000006c806ed928cc3980000000001021595481c225800000000059f87d488cd3cf <|
  consChunk 288 0x8000000000190ffead6acaf580000000003db2f6efb7d8118000000000159b55324fa423 <|
  consChunk 288 0x8000000000000000068d82588000000000125741badef47b80000000001f5c6e702ba140 <|
  0x8000000000012109b006e3d3800000000000a2ca313c527c80000000000000000125cc9b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7958` pass. -/
theorem node7958_first : firstCheck 7958 node7958 = true := by
  cega

/-- The fields `13` to `24` of the node `7958` pass. -/
theorem node7958_second : fieldsCheck 13 12 7958 node7958 = true := by
  cega

/-- The stored value of the node `7959`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7959 : ℕ :=
  consChunk 288 0x7fffffffffffffe82d84351f7fffffffffffffe89d4a0e8c800000000000001665a254b4 <|
  consChunk 288 0x7fffffffffffffede22627d9800000000000001398135af2800000000000001542d2bd2c <|
  consChunk 288 0x800000000000000d829876937ffffffffffffffa6776bbc3800000000000000f4078e68a <|
  consChunk 288 0x7ffffffffffffffc0747f6118000000000000008669429bd7ffffffffffffff50f0fe309 <|
  consChunk 288 0x800000000000000592fc13538000000000000007f6fdc0f27ffffffffffffff9395e0638 <|
  consChunk 288 0x8000000000000000fc60bcf57ffffffffffffff9dc311ad97ffffffffffffffeecbc809b <|
  consChunk 288 0x8000000000000001c37acc227ffffffffffffffc8ed4c0bd800000000000000304e9370e <|
  consChunk 288 0x8000000000000001d1d81fdc8000000000000000561a3f1b800000000000000342288e96 <|
  consChunk 288 0x800000000cde426414b8f0ef800000000bd603883c8b44c37ffffffffffffffffe0004b1 <|
  consChunk 288 0x800000000716cb4306480afb8000000008e1b3ae79b82d7a800000000bdeb49fd2ee4b78 <|
  consChunk 288 0x800000000084f9529094982b800000000431473f87987b4a8000000005d88500b9210d96 <|
  consChunk 288 0x80000000017b3f0847550a0d80000000026a188f5eace37980000000035fc207ae64a4cb <|
  consChunk 288 0x800000000032621bab25eec480000000010b5cfcce7e66ae80000000008895ea63d36fc0 <|
  consChunk 288 0x800000000069475f247fce04800000000017aaf0b41852358000000000c895ce043de994 <|
  consChunk 288 0x800000000067159acc52d1ee80000000000f8e566d64e4ae800000000055545110e79f0f <|
  consChunk 288 0x80000000001840276baf3f1580000000003ad04f8a280ccb8000000000150169a82b6082 <|
  consChunk 288 0x80000000000000000665f600800000000011d680c154a30b80000000001dfeeccbfb90a2 <|
  0x8000000000011bdf540ba5728000000000009d0399b775218000000000000000012c3c50

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7959` pass. -/
theorem node7959_first : firstCheck 7959 node7959 = true := by
  cega

/-- The fields `13` to `24` of the node `7959` pass. -/
theorem node7959_second : fieldsCheck 13 12 7959 node7959 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
