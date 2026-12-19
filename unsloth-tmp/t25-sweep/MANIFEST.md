# MANIFEST - t25-sweep (2026-12-19) - .oma-side upload sweep #2

Provenance: hash-sweep of ALL untracked files under the repo's gitignored .oma/ tree
(git status cannot see them; used git ls-files --others). 'Missing' = sha256 absent from
all 105,321 hashed tracked files. Result: 274 missing -> 273 mirrored here
(190 flat + 83 in 5 archives; of the flat, 88 are zero-byte watcher logs recovered by a
size==0 second pass because empty files hash-match ANY empty tracked file) + 1 skipped
(batch-index) + 14 pycache skipped. Every flat file byte-verified after copy; every
archive member extract-verified against source sha256.

Companion: clone-side (/c/fc/formal-conjectures) re-verified 93/93 covered - 92 identical
to tracked t24-era copies, GapCheckBase.lean identical across clone / .oma/scratch / this
mirror (sha c264b579...). t24's 36-file sweep needed no redo.

## Archives (generated chunks - regenerate-able via committed generators t384_gen.py,
t384_emit.py, t386_gen_facp.py; archived as insurance, 11.4x gz)

| archive | bytes | sha256 | members |
|---|---|---|---|
| archives/data_t383.tar.gz | 4246151 | ea84d04c0c8f848d3dc270629e3675c3352afd95a38709550879ffab7d735396 | 1 |
| archives/gen_misc.tar.gz | 351 | 2fdb3e23cfd342b4a3ff53bc44c7d02794754e85f2a86ef904dc15beb46523aa | 1 |
| archives/gen_t384.tar.gz | 33961875 | 030a0fcda5cb0d79c6e34b93676760004dc23d2020adef9688a184d72b9f3072 | 101 |
| archives/gen_t385.tar.gz | 1332450 | b28c9a01931019f3732122d365d82da18a779956de32632fe719a22b57d14a7e | 36 |
| archives/gen_t386_facp.tar.gz | 16145682 | aa52ff5b72d080bcc2e6849f2892938ba6d5a509937d8202c1dbe29c27ba50d9 | 32 |

## Flat mirror (190 files)

| path (under .oma/) | bytes | sha256 |
|---|---|---|
| scratch/GapCheckBase.lean | 9223 | c264b5793d60ff90656f7934855a593e3806519b348e9fc8b43cc15b715cabab |
| scratch/H_expr.py | 2690 | 522e76cae21000c748a751f9bd1e90401b9bb152c226af05e2bd3447e3124e1a |
| scratch/compile_bandC_core_r1.log | 37791 | 33facfba479dea16c7e35c89cdb73e625f96310e4a4b1106633236a119f772ad |
| scratch/compile_bandC_core_r2.log | 30216 | a64900ca288e2eb8518f2e7ca393e26e4bb561bac9284305d1f89d3e5ef75b8a |
| scratch/compile_bandC_core_r3.log | 30929 | ea648512f1dc43dd6187b4f12301d4a8bc292f491bf24209a90f1d5fb548a9ca |
| scratch/compile_bandC_k2_death_r1.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_gen_t384_mixed.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_gen_t384_probe.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_probe_t383.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_probe_t383_e2e.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_probe_t383_e2e_final.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_probe_t383_native.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_probe_t383_r1.log | 4514 | 854fcfe6adc30de58a6967871d6032dffbfddb7823d76d35a92fc18dd5830e09 |
| scratch/compile_probe_t383_r2.log | 2476 | e8558dc02dfa87ab388eb3407812cde4b0ba0429265612664ecc516952cd8ab2 |
| scratch/compile_probe_t383_r3.log | 4440 | ce58d09acd2107e6e189266ae2736423d62450bf7e3d4abda558be66aafad6bb |
| scratch/compile_probe_t383_r4.log | 2880 | d4af58613e0b31f1b6e092e08aed319c05072363598fbae597f49aabf5964d7c |
| scratch/compile_probe_t383_r5.log | 1037 | 7e71563261333b7b7a1c45a870639bd424bb1d8fca9f03d7bf2c19e18fa21b26 |
| scratch/compile_probe_t383_r6.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_probe_t384_kit2_r1.log | 1229 | e8a6b0e68afd9bc5d67a7314134052005b561c22c559e13edfb0c3b07ef8842f |
| scratch/compile_probe_t384_kit2_r2.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_probe_t384_kit_r1.log | 207 | 83fde86d3dc3540f6202d2cf22f0a9a8f0d085dc472cdec535b2eaac4c2e9187 |
| scratch/compile_probe_t384_kit_r2.log | 2955 | 858fc2f7ef47040c59df641fbc7fbad9e4bb93051bb8748137bf30b9053485dd |
| scratch/compile_probe_t384_kit_r3.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_probe_t384_np31.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_probe_t384_np42.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_probe_t384_np63.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_probe_t384_np65.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_t349_leaf_r1.log | 4171 | cb7c94a8ecc2a42356494c27ea0da13d962b5250ccd6c1190ae18ecf1749d114 |
| scratch/compile_t349_t1_check.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_t351_probe.log | 2372 | 29e56fa6d57e3e9c2d8e666f7c7f015e40d643ad4b341d596d841bb16c364c74 |
| scratch/compile_t351_probe_r2.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_t352_cskel_r1.log | 6433 | 606bb31b0131839f4615ab2a0a061f0380ba3d287a2ae89d5efe46a8b4997bfd |
| scratch/compile_t352_cskel_r2.log | 4368 | 8cee38604493d6f8b39921cb2a1122802fc60027f245e1c6eace9f3d32628142 |
| scratch/compile_t352_cskel_r3.log | 3379 | ddb96003e4b00f2b881cf8d0c4f33fb4d10b9da0a3993ff9754f9abd90eaf7df |
| scratch/compile_t352_cskel_r4.log | 1809 | 07364bc29eca87d7cbfdde12c9d99f7b3a70ac7c24c284534790464f4579e6d2 |
| scratch/compile_t352_cskel_r5.log | 394 | 2de1945f0ae9e79b5f779fb7d89dbbf08c24c31cf3381ae2bbdd6254fa982259 |
| scratch/compile_t352_leaf_r1.log | 4282 | c280b255d74b76aec001ced645021e588a878e48a6c712f9f1c78f20e9346d9a |
| scratch/compile_t352_probe_r2.log | 74 | fe4c00cc12b4267238d13ed8c9c52f881561b13a8ab499b4c1ec1870f7c32787 |
| scratch/compile_t353_skel_r1.log | 8234 | 73d99420fa12eab76f1c187e250819400c01dc1867f3364e764c275186f6f85c |
| scratch/compile_t354_skel_r2.log | 943 | 4d3aac064d1b4867c8db3018572a70e5395d8ce8156e973ce237842938c34847 |
| scratch/compile_t356_leaf_r1.log | 11323 | 80bce644527490df834f12f1b239a0ac6e35ae7bc9b6225c8f5df08d04770fb9 |
| scratch/compile_t356_leaf_r2.log | 4806 | 04c614f58b46148fd989353fb21e33a2b20b2acc9785eb77532273bbfb832a65 |
| scratch/compile_t356_probe_r1.log | 845 | d8285ddd2d43e28343387160a3520f3e0373b95310801d1c1382cb65a9a48cfa |
| scratch/compile_t360_census_r4.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_t360_kill_r8.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_t379_probe.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_t385_gapcheck_r1.log | 1165 | f9cc46380df9ac0de3fa03f5923da603eb80761279f4dabaa43d7af504417166 |
| scratch/compile_t385_gapcheck_r2.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/compile_t385_smoke_r1.log | 16233 | 49099d31c4e207cf46d8e21593c36c3bd57b73d47b6579bb08a76bf99c02c9c1 |
| scratch/compile_t385_smoke_r2.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/desk_note_t352.md | 2106 | 198e01ac1ae3f36dbb079b88afded9697c800abd85f38e9d4ee931fde0d75d6d |
| scratch/desk_note_t362.md | 2552 | 4904db4a9652775f9f4abe3fe959db1a21f156167e13b2c3ca94eb717f16b402 |
| scratch/gen/logs/RESULTS385.txt | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_000.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_001.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_002.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_003.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_004.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_005.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_006.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_007.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_008.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_009.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_010.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_011.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_012.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_013.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_014.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_015.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_016.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_017.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_018.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_019.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_020.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_021.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_022.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_023.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_024.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_025.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_026.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_027.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_028.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_029.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_030.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_031.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_032.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_033.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_034.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_035.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_036.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_037.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_038.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_039.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_040.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_041.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_042.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_043.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_044.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_045.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_046.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_047.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_048.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_049.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_050.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_051.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_052.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_053.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_054.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_055.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_056.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_057.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_058.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_059.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_060.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_061.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_062.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_063.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_064.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen/logs/gen_t384_065.log | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| scratch/gen_t384_mixed.lean | 4433311 | 537507faf2e375dd1246e52bb3c7d0ba4e6bb6dc77ebf523eb4f464799a3d6cf |
| scratch/gen_t384_probe.lean | 2106833 | 1b4002f2d1e93698c2d86b08adfd80a503ccefb7dc90aef3af0193f0e83da8ac |
| scratch/gen_t385_smoke.lean | 9686 | b922b6dd0f058d28815d705c2f90a31fb2e4a3789d5a6d14c854bb6aa8b7752a |
| scratch/probe_bandC_t13.lean | 3630 | 04df39a0ea5b4992877193d08aba99a9bdf4a891f63e33d170b6d60c828f92f6 |
| scratch/probe_bandC_t13b.lean | 1763 | dc32defdfb02f832ef9bfb3bf586c3dfe120fd4e8a67c649254f95442883feab |
| scratch/probe_bandC_t13c.lean | 510 | 96072d89af655b17cea7a635cf64b0c96ddb460d9fa0af9f807a58327d4df5a3 |
| scratch/probe_t384_kit.lean | 15302 | 3ecf95bb7b6e98db52f6b5dc70ef7e2971da1b45b24776fca5b8cfb0ef89b57b |
| scratch/probe_t384_kit2.lean | 42350 | 2f3f8a8f722ccdb48789a1a99bfd70e57639836afbd44205e22944c5c8f301ab |
| scratch/probe_t384_np31.lean | 139 | 246311121b289882e45ecb3463afa6433ba81f2712fb7763e94f7214746cdac6 |
| scratch/probe_t384_np42.lean | 142 | c0f1095c8dec6ceb9763341b1291561d22e6ffe8d779c0549c625c3d86ff04ef |
| scratch/probe_t384_np63.lean | 148 | a18f673d276cd271111e5dadb068ce4d745b19b0f35f68b2123385e57a621d90 |
| scratch/probe_t384_np65.lean | 152 | a944ed2d8351acb51b5f0501b0145b9019db23e7319162747e73741e8dbe2f49 |
| scratch/probe_t385_gapcheck.lean | 2232 | e06c13eba4b647d3be379d298060d57873da96f1f7553e7f2e8d823f647bb4cd |
| scratch/run_t385_watch.sh | 918 | 762690072b59f2bca228161b907cac1f7efba169d5571448c4e1fe2d5518585e |
| scratch/t349_v7_margin2_result.json | 250 | 1ac17f3a674eab2dc4d244e1cf84270480ec7d4297670a455b33a40bc01ea7dc |
| scratch/t351_c_repair.py | 11966 | caa15f0d1e810196a8bb00ca1a7d4f75ba64f6d0772c3b86aacaf8bced1df0c0 |
| scratch/t351_c_repair_result.json | 3104 | bd0f370c9a640b590bcbf512bebe8d68a29159dc545f47d952c6e1d34101bbd4 |
| scratch/t351_c_repair_run.log | 1092 | 191e3d16c49afbf406c018912c452ba9b2cd4a3317dee87610b4894b3d9e2651 |
| scratch/t351_kernel_probe.lean | 3548 | 1abdac7a509862550646bb75cf5dddb43fad54f998cf9c7f85257b424212fea4 |
| scratch/t352_c_skeleton.lean | 28395 | a83443e8cf7b586682a27b20f6f08dbff6d71209c77b527cffb320d8b549a808 |
| scratch/t352_probe_sum.lean | 214 | 16f59f13783a8c33363882aa0bd1e7ac95629b567ebfad56f9121688cf5fcd11 |
| scratch/t352_splice_probe.lean | 1560 | 97f2dbf5a7a25d52596110e3164f9665adb0e780c1df839350d011ed5680571e |
| scratch/t353_class_types.py | 5443 | b019fcca898cbfbce125eff3af363319cca87a2c1c9481907e5a45caebf8cb54 |
| scratch/t353_class_types_result.json | 5416 | 881823fe089000245ec1f0f10002c25a8abf80e78d4b247e4aa0114300093748 |
| scratch/t353_class_types_run.log | 968 | 56e5497756cd60fe51820aedad5387580bca369007d5320495c3827e248fb297 |
| scratch/t353_sum_probe.lean | 90 | cdbde3809ba140bb618afe5f05cff0479c9c4ffb93dd3f3900fb93031622e986 |
| scratch/t354_sum_probe2.lean | 206 | 43fea89caf0db0cbb846851f30140f1cab9589a2b1d0df71255214d9682968fe |
| scratch/t354_sum_probe3.lean | 95 | fb540228b7ae89dd5dcd0a918d7b13b2457d2ab06e42c5b4834f4cd27a661308 |
| scratch/t354_verify_k5.py | 6099 | 17f2e32c32870ad67250d18cc3e30567f73bcb2fe9ab9dc9c2ddccac1d26a636 |
| scratch/t354_verify_k5_result.json | 5166 | 23bfe3b0212d59f99e93b7846192398a7c632872f63bcdb1fca18e97be0bca01 |
| scratch/t354_verify_k5_run.log | 413 | 3efc511a4320097586555f551ac92ea060f018577a51eb8a4615bcc95b0cec4a |
| scratch/t354_verify_k5_run2.log | 413 | 3efc511a4320097586555f551ac92ea060f018577a51eb8a4615bcc95b0cec4a |
| scratch/t354_verify_k5_run3.log | 413 | 3efc511a4320097586555f551ac92ea060f018577a51eb8a4615bcc95b0cec4a |
| scratch/t354_verify_k5_run4.log | 413 | 3efc511a4320097586555f551ac92ea060f018577a51eb8a4615bcc95b0cec4a |
| scratch/t354_verify_k5_run5.log | 413 | 3efc511a4320097586555f551ac92ea060f018577a51eb8a4615bcc95b0cec4a |
| scratch/t356_leaf_backup_pre_splice.lean | 167755 | 3200692157ce6f91396a8f775e95f7361c1e2aaf862e72a222bdd1075d297d0a |
| scratch/t362_cache_rep0.log | 1632 | aa4db96406d18a00c6b0028b8b1fd9e350c09291924c1b5e3abc89d02d71fd5c |
| scratch/t362_groebner_cert.py | 12292 | e8c5da604d78c73c92a74fc658256b65a75e128d6650997cd0dbb4dd49ef3bb8 |
| scratch/t362_groebner_partial.json | 471 | 929169d6167567fb316b4f3bb22f7a6f6bd6d44a7221db87ef3b05170102185e |
| scratch/t362_groebner_result.json | 1527 | 9de6940a89b453c1aa005e147d88b8d78b9cbc4ee97e850b7734568aa8447209 |
| scratch/t362_sbsb_rep0_capfactor.json | 1665 | e6fcc83364c79e89aca6ad57880d1140f2e5032007c545131fa7c494cb6b093d |
| scratch/t362_sbsb_rep0_ratios.py | 20455 | 5bba27c438f6524cdab4176db4198f74eb5660f916b3d0a8825eb92a49b3172b |
| scratch/t362_sbsb_rep1_capfactor.json | 1665 | 35c9f8e80b732a3b78b263b13654f9bd7b71dd02bb64109120c9af821601457e |
| scratch/t362_sbsb_rep1_ratios.py | 24398 | 413ad7357506cd06996719e6615737d771548cace94351d0febb026dea9a1869 |
| scratch/t362_sbsb_rep2_capfactor.json | 1665 | 9e8284ae037960c519a3ca92a0444335c51da4f28186ce6ad2ffdf5b3e65d528 |
| scratch/t362_sbsb_rep2_ratios.py | 20403 | b31f04dff5d5ed9071407a53be8cd373845777dd1668ee75de7f50556ef60159 |
| scratch/t363_discover.log | 4243 | 8ea8461a5fb211c514ec43651fe815ec97c3ed73ff910d3939d3243ed03bf5b0 |
| scratch/t363_discover.py | 2209 | cb163adc364e48943a32dc30a61a04d8927480d944c31bed0c617eaf7fa33961 |
| scratch/t363_divcheck.log | 27 | fd85adbebfab3e160c5f14ef697a19e6b170db35600b1d13707ec558826e0783 |
| scratch/t363_divcheck.py | 1989 | 3b217f788a1129fe85baa691f9098143b656b8ed2d0567e7bbbde80743b3ca69 |
| scratch/t363_factorall.log | 686 | ef80611998a9b9f3a71c0d0a4d88941b84c47f89717db75f7e66d08eafd5c4a1 |
| scratch/t363_factorall.py | 3113 | 1fe2d81e6edcceb329fba30881281bed9f083e99782a9c3f2441f2170a423c5b |
| scratch/t363_factorall2.log | 831 | 6d9a9abdf36107ea4e04151cbbbcc34fdaedf575f1f8acb4b0c0116e9063eed0 |
| scratch/t363_factorall2.py | 2736 | 2816a2b7d262fc464e35a68971d3b934abf97e69a5266b5b04982f3913c65d77 |
| scratch/t363_factorall3.log | 2428 | 525227db9b42b1c5a93f4487e437e72eb9d8514acc004260da968685433d2e82 |
| scratch/t363_probe_params.json | 57 | 477e405d38bbd5b4dcaa122ab5f5d03706c0fdd3836657acdec1b60e6f7f9512 |
| scratch/t364_cache_rep1.log | 1639 | 8e7692e06b1f65df9aa8d0f03e51de36cd3f7cc655eb60ba9f322211c3fd1c85 |
| scratch/t364_cache_rep2.log | 1639 | ee759271d1add4db8ca6d90642e45ce95effa1251ed96df95b07274699082071 |
| scratch/t364_divcheck_rep0.log | 410 | c07b4949e1eeb170d3c5e069650e0900bc4374a7d2c9ab16a62c6d47e2434bfd |
| scratch/t377_run9.py | 6412 | 8adfa96314159d4c02ae31ae6d412ac69c488c380b6d9eb93146afbba5231b77 |
| scratch/t378_run9.py | 6539 | 224d807eac0bdd6639bd8ed2f3d7ceaff70825a8be782d20092180b8e8c56867 |
| scratch/t383_pratt_certs_smoke.json | 150231 | 1d25bea47b280792e4ea515c8de4840e93541f9dd8a1cbce7f8124eea7323243 |
| scratch/t384_test_snippet1.lean | 2750 | c5bf5bb42c007735da6abffc2402f53a287542e4962f89b6b9ece9384fad5cae |
| scratch/t384_test_snippet2.lean | 2696 | b11d04964ff36ab540ab387ab8fa4de0fa68a40206ec3f16276869b0ecddf218 |
| scratch/t385_gapcheck_precheck.py | 2959 | 7ea29f50ddba934d884ed2c566f880a1dfd7250f2d2092ddda32e094fa386ea5 |
| scratch/t385_gc_index.json | 4833649 | 4176902589893974d589f6d0c2659386862945e796e27b182ee31c78b5115aaa |
| scratch/t385_gen_gapcheck.py | 3021 | 9820cf2bb764670b54885730fbd1a0d0d072c2b494d448d23327bb6b2bd08cb7 |
| scratch/t385_gen_probe.py | 3255 | 1a5c5214a937eedd24ad6c0c2f5dc50fff88a5bd935ece815bb9dd713c8d9518 |
| scratch/tmp_t349_root_agent.txt | 22212 | 568ca0a94debda21ca46d87be579dd1e61d360b07ecd84512227bc1b9a3066f2 |
| scratch/tmp_t359_root_agent.txt | 6869 | bcc1f715a22d024eb5111c89273ebb9dfd21c72312036a696ae54d6af9af7279 |
| seen/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3 | 9 | ea33018551895746d3fb67cd133cd739a6470d5b66eae0bd3db94e61cdb0f5f4 |

## Skipped (with reason)
- .oma/batch-index.ipVXjd (16,928,024 B) - transient site index dump (RECOVERY-MIRROR
  >1MB reproducible-dump rule)
- 14 x __pycache__/*.pyc - regenerable bytecode

## Notables
- scratch/desk_note_t352.md, t362, t363 - never-uploaded desk notes (3)
- scratch/tmp_t349_root_agent.txt (22 KB), tmp_t351_agent.txt, tmp_t359_root_agent.txt
- scratch/GapCheckBase.lean - t385 gapCheck kernel base (also in clone, identical)
- scratch/H_expr.py, bandC_k2_{cert.json,death_cert.lean,dfs_cert.lean,soundcaps.json},
  bandC_k2_dfs_core.lean + certgen/splitgen scripts t14/t15
- batch/files/<3 hashes> - Lean reduction fragments (B2 split of arxiv-2309.16252.R3.H2,
  universal-group case + quotient transfer, credit @El-Mallakh)
- seen/Erdos827...H3 - 9-byte desk marker
- 88 zero-byte logs (gen_t384_000..065.log + 22 compile_probe/t34x-t38x logs) are the
  watcher-death evidence itself: truncated/never-written, kept for the record
- gen/logs/RESULTS385.txt = 0 bytes: t385 watcher died before writing any line
