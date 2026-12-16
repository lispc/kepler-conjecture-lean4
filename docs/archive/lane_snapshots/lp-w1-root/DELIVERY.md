# DELIVERY — lp-w1-root W1 root bound 首批 5,000 条（活账，随链更新）

- 状态: **IN PROGRESS（续作 2026-10-27 发射）**
- 基线: `e2d89409f23c98ba05e5f5b5b9064320efcde53e`（sb00–02 发射基线；`lean/Kepler`/`pipeline/lp` 至 HEAD(6793ce36) 零变化，git diff 实证）
- 工作区: `/tmp/lp-w1-root/repo`；构建 v3 分段锁（~60 条/段）；每 60 分钟强制快照。
- 目标: 5,000 条 = 10 子批 × 500（账本序 `root_pass_ids.txt` 前 5,000，与 LPIds `lpRootIds00..76` 前段零分歧，上轮已验证）。

## 分批账

| 子批 | 记录区间 | emit | build | 探针(标准三) |
|---|---|---|---|---|
| pilot(5) | 试点 | 5/5（上轮） | v3 冒烟中 | 待 |
| sb00 | 0–499 | 500/500（上轮） | — | — |
| sb01 | 500–999 | 500/500（上轮） | — | — |
| sb02 | 1000–1499 | 500/500（上轮） | — | — |
| sb03..sb09 | 1500–4999 | 待 | — | — |

## 缺口清单

（每子批完成时由编排器追加；空 = 零缺口）

## 信任面（不变）

- 每记录 `sha256(Data.lean)` 与 lpaudit 账本 `sha256_Data` 逐字节对账（`w1_results.jsonl`），
  `D_bits` 对账；mismatch = 不安装、逐条列缺口，checker 不放宽。
- 抽样闸：每子批 5 枚 `#print axioms …bound_lt` 必须全 `[propext, Classical.choice, Quot.sound]`；
  先 build 后 probe。
- 新增 Lean 行禁词（sorry/admit/native_decide）扫描零命中（快照 6,020 文件全查）。
- 不接线：叶模块不被任何既有文件 import（W5/W7 装配波落地）。

## 磁盘与墙钟（续作实测口径）

- 启动空闲 274 GB（df 硬闸 <30GB 停批不变）；暖 `.lake` APFS 克隆 33GB（27s）。
- 单条构建 ≈2.3 min（锁内单目标顺序，nice 19）；构建墙钟逐子批记录于
  `hourly/` 快照与 PROGRESS 续作段。

## 交付物索引（快照目录）

`DELIVERY.md`（本文）、`APPLY.md`（落地清单+闸命令，上轮已立）、`MD5SUMS`
（`make_md5sums.sh` 再生）、`BASE_COMMIT.txt`、`PROGRESS.md`、`lean/`（OK 源码逐子批累积）、
`hourly/`（60 分钟快照：构建日志+OK 计数+emit 账）、发射管线（`w1_make_tasks.py`/
`w1_emit.py`/`w1_build_segmented.sh`/`w1_probe_batch.sh`/`w1_run_batches.sh`/
`w1_snapshot_{tick,loop}.sh`/`w1_env.sh`/`make_md5sums.sh`）。

## 发射器/管线差异说明（v1→v3，全部车道新文件，零 tracked 改动）

| 文件 | 状态 | 说明 |
|---|---|---|
| `w1_make_tasks.py` | 沿用 v1 | 5000 task 重放源（上轮逐字节校验过 lpaudit 5 样本） |
| `w1_emit.py` | 沿用 v1 | gen+sha 闸+安装；状态机 `w1_results.jsonl` 幂等续跑 |
| `w1_build_batch.sh` | 退役（留档） | v1 长持锁顺序构建——10-26 教训：单次持锁数小时堵死他道验收闸 |
| `w1_build_segmented.sh` | 新（v3） | 分段锁：~60 条/段，段间放锁睡 120s 轮转；锁超时/内存闸=RETRY 不记 FAIL；df<30GB 停批（exit 2 可续）；断点=OK 行跳过 |
| `w1_probe_batch.sh` | 新 | 每子批 5 枚标准三探针（/tmp 探针不入仓；探针走锁） |
| `w1_snapshot_tick/loop.sh` | 新 | 60 分钟强制快照（构建日志+OK 计数+emit 账+MD5SUMS），10-26 死机丢账教训 |
| `w1_run_batches.sh` | 新（v2） | sb00→sb09 全链编排：sb03+ 先 emit 后 build；探针/df/emit 崩溃三 ABEND 闸；状态幂等可续 |
| `w1_follow_smoke.sh` | 新 | 冒烟闸跟随器：试点 5 条 build+probe 全绿才放行全链 |
| `w1_env.sh` | 新 | 车道环境（LPRUN_REPO/PYTHONPATH/LPBIN/KEPLER_REF/SOPLEX 钉定） |

- 构建锁正本已收仓 `lean/scripts/kepler_build_lock.sh`（/tmp 兼容副本同步自仓本）；
  本车道只 `source`，不清锁不改锁。
- 与既有文件不相交性沿用上轮验证：族 `T<id去_>*` 与 W6-A（`LPW6*`/`W6Data*`）异目录
  异名；与 infeas 189 `T*.lean` 同目录但 id 零碰撞（LPIds 段零交集）。
