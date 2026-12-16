# DELIVERY — `shard-precompile-436-w2`

车道：2026-11-30。工单：用户批「shard precompile 路复活：≈4–8 h 把 87 shard 迁 4.36」。
目标 = 把 pilot `lean436-precompile-w1` Phase 2B 停下时剩的 88 件 R 族 CertShards
（闸内 87：QuadR.K001–K079 + PentR3.K002–K009；工单未列的 QuadR.K000 顺手 +1 完成）
在 **Lean 4.36.0 + Mathlib `fc4f59e577fe`** 下用 1043 件 precompile bundle 编译落池。

**判定：全部闸 PASS。** G1 87/87（公理对表 88/88 全 MATCH，超抽样要求）；
G2 0.525 h（0.07–0.11×，偏差解释成立，机制三点互证无漂移）；G3 主仓零改动。

## 交付物（本快照）

| 路径 | 内容 |
|---|---|
| `DELIVERY.md` | 本文件 |
| `GATE.md` | 三闸判定 + 18 行 vs 4.32 逐字对表样本 + 附加验证 |
| `data/gate_report.txt` | 闸报告机器输出（`scripts/make_gate_report.py` 生成） |
| `data/times.tsv` | 逐件台账：module/family/rc/errors/wall/user/sys/maxRSS/dylib(=bundle sha16)/axioms_ok/ax_count/ax_set/stmt_hash_ok/stmt_hash/note；88 件全绿 |
| `data/PROD_MANIFEST.tsv` | 88 行模块 manifest（module/source sha/olean sha/dylib sha/toolchain/flags/build_cmd/timestamp/直接 import 依赖）+ `__BUNDLE_R88__` 行（扩展 bundle sha + 成员清单 sha） |
| `data/measurements88.csv` | dylib 构建逐件耗时 + `olean_match` 出处核查列（88/88 = 1） |
| `data/dylib88_list.tsv` | 88 件模块 → 直接 import（依赖列，喂给 manifest） |
| `data/bundle_members_r88.txt` | 扩展 bundle 1131 成员清单（1043 pilot 拓扑序 + 88 shard 尾接） |
| `data/env.txt` | 工具链/主仓 HEAD/岛出处/闭包 diff=0/计数取证 |
| `artifacts/oleans/` | 88 件 shard olean（= 车道池内 canonical olean 的逐字节副本） |
| `artifacts/dylibs/` | 88 件 shard dylib（50,608 B each） |
| `artifacts/prod436_bundle_r88.dylib` | 扩展聚合 bundle：124,051,424 B，sha256 `75a4c4170672d0dc642ae8590edb9e18ad4f0758f68e2da247b5fdf63e2ef595`，1131 成员 |
| `logs/` | 88×2（compile+axioms）+ 88×3（dylib lean/cc/link）+ bundle_r88_link + SANE 探针 |
| `scripts/` | driver88.py / monitor88.sh / build_dylib88.sh / build_bundle_r88.sh / make_gate_report.py |
| `SHA256SUMS` | 本快照全部文件哈希（0 symlink） |

## 编排者回灌路径（车道池原位）

- canonical shard olean：`/tmp/shard-precompile-436-w2/island/build/lib/Kepler/Graphs/CertShards/{QuadR,PentR3}/K*.olean`
  （QuadR 80 = K000–K079、PentR3 10 = K000–K009，其中本车道新增 88）
- shard dylib：`/tmp/shard-precompile-436-w2/island/build/lib/Kepler_Graphs_CertShards_{QuadR_K*,PentR3_K*}.dylib`
- 扩展 bundle：`/tmp/shard-precompile-436-w2/island/build/lib/prod436_bundle_r88.dylib`
- 回灌时以 `data/PROD_MANIFEST.tsv` 的三哈希逐行核对。
- 后续聚合车道（CertQuad/CertPent 等）加载 `prod436_bundle_r88.dylib` 即同时获得
  1043 闭包 + 88 个 R shard 的本机代码（已实测新 shard 经新 bundle 探针 PASS）。

## 方法（全部复用 pilot 资产，零从零造）

- 岛 = pilot 岛的 `cp -Rc` APFS 克隆（16 s；0 symlink；bundle sha 与 pilot manifest 逐字节核对）。
- 编译 recipe = pilot `driver580.py` 原样机制：`lean --load-dynlib=<bundle1043> -M 24576 -j 1`
  + `LEAN_PATH=岛/build/lib`，`nice -n 19`、`/usr/bin/time -l` 计时。
- 每件独立探针进程 `#print axioms <thm>` + `#print <ax>`，依赖集合必须 = 标准三 + 该 shard
  公理、陈述规范化 sha 必须 = `docs/trust-base.tsv`（4.32 锚）——机制与 pilot 逐字相同。
- dylib recipe = pilot `build436.sh` 原样 CFLAGS/LDFLAGS（Lake 同款），唯一差异是 lean -c
  也带 `--load-dynlib`（elaboration 加速；以旁树 olean == 池 olean 逐字节证明同 Env 出处）。
- bundle 链接 = pilot `build_bundle436.sh` 原样 LDFLAGS，成员 = pilot 1043 + 88（拓扑序尾接）。
- R shard 传递闭包（56 模块，42 Kepler）与当前主仓 HEAD 源 **0 文件 diff**——迁移的就是
  当前主仓的这 87+1 件。

## 纪律与边界

- 主仓 tracked/未跟踪零改动；`docs/trust-base.tsv` 只读；未跑 `lake build`（车道内未用 lake）、
  未跑 `auto_gate.sh`、未碰地图仪器；编译并发全程 ≤1 lean（GUARD_LEAN_MAX=1 + 3 槽信号量取 1 槽）。
- 不在范围（未动）：其余 493 个非 R shard（pilot 已编，池中原样）；`TopReplayPentShardS013`
  （25.77 GB > 24 GB 护栏，需用户单独批窗口）；CertHex/CertQuad/CertPent/TameClassification/
  Graphs 聚合（等 shard 全齐后另批——本车道仅备好其所需的扩展 bundle）。
- 零新增 `axiom`/`sorry`/`admit`/`native_decide`/`extern`/`implemented_by`；零手写 C
  （全部 C 由 `lean -c` 生成，1.8 KB/件）。
- 不落库不 push（工单明确）。
- 临时态：`/tmp/shard-precompile-436-w2/` 岛（~11 GB）保留供编排者回灌；回灌完成即可删。

## 与工单预估的偏差（收线必答项）

**87 件总时长 0.525 h，为 4–8 h 预估的 0.07–0.11×（7.6–15.2× 倍之下）。**
解释见 `GATE.md` G2：预估锚取的是各族最重件（PentR3.K000/K001、QuadR.K000）线性外推；
实际剩余 shard 多为高序号尾部小件（fuel×根数跨两个数量级），中位 1.4 s。
机制无漂移：QuadR.K000 三点实测 4,478.36（4.32 census）→ 325.33（pilot 2A）→ 355.07（本道）
= 12.6–13.8×，与 pilot 判 GO 的加速带一致；第二遍独立复测 0.657 h（+5%）。
