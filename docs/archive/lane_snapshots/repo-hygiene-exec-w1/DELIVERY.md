# DELIVERY.md — repo-hygiene-exec-w1（文档+登记册执行车道）

- **日期**：2026-12-01（收线当日）
- **工单**：按 `~/c17_backup/lane_snapshots/repo-hygiene-review-w1/REVIEW.md` 清单执行
  （P0-2/P0-3 + P1 全 6 条 + P2 指定 4 项；用户已批「其他按照你建议来」）。
- **基准 HEAD**：`799fb625`（review 收线 docs commit）。**改动全部落主仓工作区、
  不 commit**（编排者审后提交）；`lean/` 下 `.lean` 源码仅 2 个 comment-only 勘误件
  （工单明批允许），零声明/证明体改动，零 Lean 构建面变化。
- **边界遵守**：`.lake` / `.lake-432` / `.lake-436` 池布局未动；T11Pilot 布局与
  `import CoverTree` 摘除未动（留 fleet 车道）；certtm 未触碰；§7.1 本体未动。

## 0. 逐项对表（REVIEW 编号 → 状态）

| 项 | REVIEW | 状态 | 证据 |
|---|---|---|---|
| P0-2 atlas 重钉 466 | P0-2 | **完成** | 见 §1 |
| P0-3 pq §0 M1b/M3 + §0.1 刷 466 | P0-3 | **完成** | 见 §2 |
| docs/README.md:73 491→466 | P0-2 附带 | **完成** | 见 §2 |
| P1-1 pq §1 两组重复行去重 | P1-1 | **完成** | 见 §3 |
| P1-2 AGENTS.md §1 记账链追加 466 | P1-2 | **完成** | 见 §4 |
| P1-3 入口层三件刷 466 | P1-3 | **完成** | 见 §5 |
| P1-4 nli-campaign.md:90 ERRATA | P1-4 | **完成** | 见 §6 |
| P1-5 Cell3LbM0/Pocket docstring 勘误 + 复编 | P1-5 | **完成（rc=0）** | 见 §7 |
| P1-6 hf-proof-map.md 状态段 11-29→12-01 | P1-6 | **完成** | 见 §8 |
| P2-4 c549_leaves_v2.json 落库 + 生成器注 | P2-4 | **完成** | 见 §9 |
| P2-8 PR-72 池卫生入登记册 + 晋升建议 | P2-8 | **完成** | 见 §10 |
| P2-9 删 2 个 tracked .pyc | P2-9 | **完成** | 见 §11 |
| P2-7 lakefile.toml 注释旧口径 | P2-7 | **完成** | 见 §12 |

## 1. P0-2 — atlas 重钉 466 口径

- **起点确认**：`python3 -I scripts/nli_debt_atlas.py --check` 复现 REVIEW 的 FAIL：
  `源文件内有 76 个非 sorry 子债，登记清单 70；未登记已闭=[nliLp_5490182221,
  nliT11_1348932091, nliT11_4821120729, nliT11_4887115291, nliT11_5557288534,
  nliT11_7881254908]`。
- **`scripts/nli_debt_atlas.py` 更新（78 行 diff）**：
  - 新常量 `CLOSED_T11_SLICE_A`（5 件，`t11-fastwin-fleet-w1` `9d9fc63a`）与
    `CLOSED_LP_G5`（`nliLp_5490182221`，`c549-g5-assembly-w1` `7a948d74`），并入
    `CLOSED_T11` 与 `closed_expected`；
  - `engine_tag`：closed T11 切片 A → `ENGINE-LEAF`；closed LP（现仅 G5 一件）→
    `ENGINE-LEAF`（附注：后续 LP 闭合件若走别的 engine 须先扩分支）；
  - 刹车数字 70→76、426→420、`--include-closed` 总行 542 行 = 466 open + 76 closed；
  - docstring 全部 472/426/70 口径改 466/420/76，pq 正则刹车示例同步。
- **重写产物**：`docs/nli-debt-atlas.tsv` 466 open 行 + 表头（生成器原子写）；
  `--include-closed --check` PASS（542 = 466+76）。
- **终态自检**：`stubs: Nli.lean 436 + KcSplit 30 = 466 == pq 466  OK`；
  `split_map: 496 = 420 open + 76 closed  OK`；族×状态：Ox open 185（184 子债 + 1 Ids）、
  LP 127（126+1）、T11 81（80+1）、Kc 31（30+1）、rest 37、Tsk 4、Pack 1 —— 与
  pq 文件头 466 段构成逐项吻合。

## 2. P0-3 + docs/README 同步 — pq 账本层 466 口径

- pq 文件头「桩口径注」：机读台账 466 = 37 rest + 4 Tsk + 5 `*Ids` + 420 子债
  （标「2026-12-01 随 466 重钉」）；「含 pq 472 正则对账刹车」改「含 pq SORRIED
  正则对账刹车」；「本节 472 是验收锥」改「本节 SORRIED（写注时 472，现行 466）」。
- pq 文件头「记账链」：46→542→496→491→472→**471（`7a948d74` G5 `nliLp_5490182221`
  真证）→ 466（`9d9fc63a` T11 切片 A 5 条真证，现行）**——链历史完整保留。
- §0 M1b 行：hNL 465 + hLP 1（SORRIED 466 @切片 A；已真证 76 = Ox 46 + T11 29 + LP 1）。
- §0 M3 行：466 = 465 `nli*` + 1 hLP（链尾加 G5 LP 1、T11 切片 A 5，@`9d9fc63a`）。
- §0.1 hNL 行：不再自带计数，指向本文件头 466 分解；旧「48 条」标注为
  2026-11-27 基线 AR 快照。
- `docs/README.md`：「现役」条改为「2026-12-01 起 SORRIED 466 口径，数字只在 pq
  维护一份」+ 保留 11-27 仪器快照为历史；atlas 行 491→**466 open**（生成器
  `--check` 自检表述）；`obligations.tsv` 行加 stale 注（48 条为 11-27 快照口径）。

## 3. P1-1 — pq §1 去重 + 表头约定

- 删两条收线后遗留的过期「在飞」行（完成行原位保留）：
  `t11-bfarm-pilot-w1`（完成行 = 落库 `0ecb941e` 行）、
  `wkguesb-scope-pilot-w1`（完成行 = 落库 `a47e2247` 行）。
  其余同名行组（发车行+收线行时序留痕）按 REVIEW 建议未动。
- §1 引言新增**表头约定**：收线时把发车行原位改写为完成态，不另起第二行。
- 复核：`wkguesb-scope-pilot-w1` 全文 3 处（§1 完成行 + §8 两条日志），
  §1 内恰 1 行；表格 3 列结构完好（修复过程中一次误替换已当场收回，
  git diff 最终只含两条 `−` 删除，无残留）。

## 4. P1-2 — AGENTS.md §1 记账链

- 链尾追加：`786332a9` 472 → `7a948d74`（c549-g5-assembly-w1，G5
  `nliLp_5490182221` 真证）471 → `9d9fc63a`（t11-fastwin-fleet-w1，T11 切片 A
  5 条真证）**466**（465 `nli*` + 1 hLP，420 条未闭子债逐件闭合中，债务实体
  零新增）；「最新口径以 pq 文件头为准」句保持；「585 native = 信任基座不是债」
  原判定未触碰。

## 5. P1-3 — 入口层三件

- `README.md`：11-27 工具链 blockquote 后加「2026-12-01 update」段（SORRIED 466
  指向 pq 文件头、472→471→466 链、下方 48-sorry 数字按 11-26/27 历史快照读）；
  Phase 4/6 表格行加 466 指针（叙事不改）。
- `README.zh.md`：48 条段后加「2026-12-01 更新」段（同上中文版）；Phase 4/6 行加
  466 指针。
- `docs/README.md`：见 §2。

## 6. P1-4 — nli-campaign.md §1

- :90 行后追加 ERRATA（历史层只增不改，原行未覆写）：「45 条 `nli*`」是
  `dfa7d044` 时点快照；`088cc10c` 拆债改记账粒度 + Ox/T11/LP 已真证 76 件后
  直挂计数不可比；2026-12-01 起现役口径见 pq 文件头 466 段（两种分解不可互换）；
  排产勿用本行 45 条。

## 7. P1-5 — 两个 .lean 文件 comment-only 勘误 + 岛内复编

- `lean/Kepler/Nli/Gamma23/Cell3LbM0.lean`：头注 "unlanded" 改 "landed
  `cba1c50d`（gamma23 Phase 1）"；新增 comment-only ERRATA 段（数字以 pq §1
  为准）。
- `lean/Kepler/Nli/Gamma23/Pocket.lean`：新增 comment-only ERRATA 段——docstring
  草稿数字（−2.08/50×/0.04）与 DELIVERY（−4.18/310×/0.0135）不一致、再被
  `gamma23-quartic-w1` ERRATA×4 修订（叶余量 ≤0.0024 等）；`DELIVERY.md` 不在
  仓内，指针改 `~/c17_backup/lane_snapshots/gamma23-solidangle-w1/DELIVERY.md`。
- **comment-only 机械验证**：以 `scripts/nli_debt_atlas.py` 的 `strip_comments`
  去注释后与 HEAD 逐字符比较（空白归一）——两文件均 `comment-only = True`；
  `/-` 与 `-/` 计数配平（5/5、9/9）；§7.1-1（注释 lexer）无风险。
- **岛内复编（4.36.0，编排者护栏 `orch_guard.sh` guard_wait，≤1 lean，串行）**：
  - LEAN_PATH = `mathlib/.lake/packages/*/.lake/build/lib/lean` +
    `mathlib/.lake/build/lib/lean` + 主 `build/lib/lean`（复编时实测：顶层
    `packages/*` 壳目录无 batteries 产物，真件在 `mathlib/.lake/packages/` 嵌套层
    ——该坑与 PR-9 同族，已并入 PR-72 段语境，见 logs/leanpath.txt）；
  - `Pocket.lean`：**rc=0，0 error / 0 warning**，29.51 s wall / 5.89 GB peak；
  - `Cell3LbM0.olean`：**rc=0**，6.03 s wall / 5.91 GB peak；13 条命中全为
    pre-existing linter 警告（unused variable names / unused simp arg，
    行 65–81 属未改动代码），0 error；
  - 产物 olean 落 `/tmp/repo-hygiene-exec-w1/island/`（主仓 `.lake` 零写入）；
    日志在快照 `logs/pocket_rc.log`、`logs/cell3lbm0_rc.log`。

## 8. P1-6 — hf-proof-map.md 状态更新

- 「## 状态更新」顶新增合并条目 **2026-12-01（五十三，`repo-hygiene-exec-w1` 补记）**：
  ① 工具链迁移定格（4.36 默认 / 11-28 重构 / 11-30 NLI 4.32 裁决）；② 6D NLI6
  全链 G0→G5 首次端到端闭合（`226f65f0`→`d149eaab`→`755c61d7`→`7a948d74`）；
  ③ T11 切片 A 5 条（`9d9fc63a`）；④ LP R1 转向（`lp-r1-scale-w1` 精确总账
  42,889 feasible / 31,993,824 行 / 444.3 MB + 第 2 终端探针 PASS）；⑤ atlas
  重钉 466。记账链一句话 + 「实时数字以 pq 文件头为准」。旧条目未动。

## 9. P2-4 — 数据源落库

- 新增 `lean/scripts/qitnpeaemit/data/c549_leaves_v2.json`（630,730 B，sha256
  `c4388412…bb2d7`，与 `~/c17_backup/lane_snapshots/c549-invguard-resplit-w1/`
  原件 `cmp` 逐字节相同）——1,983-叶 C549 fleet 此后可从主仓独立重生成。
- `gen_c549_fleet.py` 头部 docstring 加 Data source 段（仓内路径 + sha256 +
  出处车道与日期）。py_compile 通过。

## 10. P2-8 — PR-72 池卫生（登记册全文 + 晋升建议）

- `docs/pitfall-register.md` §D 新增 **PR-72**：两类签名（stale olean 钉死
  import 边 / 新树零 olean + 顶层裸 import 件缺池，≈2,408 缺 + 38 stale +
  `CellSound` 缺）、当日 ≥4 次独立命中引用（jet6f DELIVERY:58、import-slim
  Evidence:98-100、review 车道复现 ×2）、根因（池=时点快照非 HEAD 函数）、
  **三查对策**（开池核对建池 HEAD、最深消费叶复编抽查、QUEUE DONE 标记核验）、
  编排者配套（mv/del commit 附池失效清单、收线链健康探针、共享 HEAD-faithful
  基池）；同族条目辨析（PR-9/PR-69/PR-36 不同根因）。含复编实测成本
  （整链 ≈40 CPU·s、叶级 ≈9.3 s/片）与 LEAN_PATH 嵌套包坑（本次复编实测）。
- **§7.1 晋升/降级建议（提议，写在登记册内；AGENTS §7.1 本体未动，编排者终审）**：
  本条 ≥4 车道两周内命中 + 池级基础设施事故，够格晋升；§7.1 满员须顶掉一条，
  建议顶掉候选 = §7.1-20（锁纪律/exec 起 lean：已被 PR-37 全文吸收、近两周零
  复发），备选 = §7.1-18（行首 `-` bullet，低频编辑面）。

## 11. P2-9 — tracked .pyc 清除

- `git rm --cached` + 磁盘删除：
  `pipeline/graphs/__pycache__/crosscheck.cpython-313.pyc`、
  `enumerate.cpython-313.pyc`（staged deletion，随编排者 commit 生效）。
- **`.gitignore` 无需改**：根 `.gitignore:31` 已有 `__pycache__/`（两条 .pyc 是
  规则生效前入库的 tracked 件）；目录内剩余 .cpython-314.pyc 本就未跟踪。

## 12. P2-7 — lakefile.toml 注释（只改注释）

- 868 → **885**（两处，注「2026-11-28 结构重构 NLI P1 后为 885，见
  MIGRATION-436.md」）；
- 589 验收句加「历史 legacy 口径；现行锥内债务计数以 pq 文件头为准，2026-12-01
  起声明级 SORRIED 466」。零行为变化。

## 13. 改动文件清单（主仓工作区，未 commit）

```
 M AGENTS.md                                  （§1 记账链 +2 行）
 M README.md                                  （466 指针段 + 表行）
 M README.zh.md                               （466 指针段 + 表行）
 M docs/README.md                             （现役/atlas/obligations 三行）
 M docs/hf-proof-map.md                       （+1 状态条目）
 M docs/nli-campaign.md                       （+5 ERRATA）
 M docs/nli-debt-atlas.tsv                    （生成器重写：472→466 open 行）
 M docs/pitfall-register.md                   （+50：PR-72 全文 + 晋升建议）
 M docs/priority-queue.md                     （头注/记账链/§0/§0.1/§1 表头约定/去重 2 行）
 M lean/Kepler/Nli/Gamma23/Cell3LbM0.lean     （comment-only 勘误）
 M lean/Kepler/Nli/Gamma23/Pocket.lean        （comment-only ERRATA 段）
 M lean/lakefile.toml                         （注释-only）
 M lean/scripts/qitnpeaemit/gen_c549_fleet.py （docstring 加数据源段）
 M scripts/nli_debt_atlas.py                  （466 口径：常量/刹车/docstring）
 D pipeline/graphs/__pycache__/{crosscheck,enumerate}.cpython-313.pyc（staged）
 ?? lean/scripts/qitnpeaemit/data/c549_leaves_v2.json（新增纯数据 630,730 B）
```

未跟踪侧产物：`/tmp/repo-hygiene-exec-w1/`（island oleans + logs，可删）。

## 14. 复验命令（编排者）

```bash
python3 -I scripts/nli_debt_atlas.py --check          # 期望 PASS（466 == pq 466）
python3 -I scripts/nli_debt_atlas.py --include-closed --check   # 期望 542 = 466+76
git diff --stat                                        # 对表 §13
git diff lean/Kepler/Nli/Gamma23/                      # 确认 comment-only
# 岛内复编（可选复跑）：LEAN_PATH 见 logs/leanpath.txt；4.36.0 binary；
#   lean -o /tmp/x.olean Kepler/Nli/Gamma23/{Pocket,Cell3LbM0}.lean → rc=0
```

## 15. 边界与如实声明

- 本车道全程零 `lake build`、零全库构建；仅 2 次单文件岛编（guard 通过，
  pressure=1，lean 并发峰值 3 ≤ 3）。
- 未做（按工单边界）：池布局调整、T11Pilot 布局、`import CoverTree` 摘除、
  T11 B-farm 发射器落库（REVIEW P2-1/P2-2/P2-4 后半留给 fleet 车道）、
  §7.1 本体改动、仪器复跑（P2-10 无动作）。
- pq §1 其余 11 组同名「发车+收线」行按 REVIEW 判定为时序留痕未动；
  若编排者采纳表头约定后想清理历史组，属另行小任务。
- REVIEW 引用行号（pq :248/:257 等）为本车道开工前 HEAD 行号，本车道编辑后
  行号已漂移；本 DELIVERY 一律用车道名/commit 锚定。
