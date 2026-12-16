# DELIVERY — tskasm-land-w1（TSKAJXY-XLLIPLS 全盒装配落地）

日期：2026-11-18。目标：`Kepler.Interval.Cases.TskXLLIPLS_pos` →
`Kepler.Text.packIneqTskXLLIPLS` 全链落地 + `Kepler.Assembly.nliTskXLLIPLS` 接线
（SORRIED 52→51）。**结论：全链绿，两处 TODO 均以 `rfl` 闭合，无 fallback。**
主仓 tracked 文件零改动（`git status --porcelain` = 空）。

## 0. 一句话结论

- 装配层 202 模块 + 6,612 叶（叶源一并交付）全量编译 **RC=0 / error=0**；
- `TskXLLIPLS_pos`、`packIneqTskXLLIPLS`、`tsk_eval`、`Assembly.nliTskXLLIPLS`
  的 `#print axioms` **全部 = `[propext, Classical.choice, Quot.sound]`**；
- 根面 `the_kepler_conjecture_e2e` 仍为 **589 = 585 native + 标准三 + sorryAx**，
  与基线**逐条同集**（586 条无差异；装配零新增 axiom；sorryAx 由余下 51 nli* + hLP 撑起）。

## 1. 分层结果（全部亲跑，原始日志在快照 logs/）

| 层 | 内容 | RC | error | wall | 峰值 RSS |
|---|---|---|---|---|---|
| P0 | ProbeClose 双 TODO（`rfl`×2） | 0 | 0 | 3.43 s | 5.56 GB |
| P1 | PosTree 直编（olex 191,472 B） | 0 | 0 | 3.39 s | 5.64 GB |
| P2 | import 100 / 500 / 6,612 | 0/0/0 | 0 | 3.3 / 3.5 / 7.96 s | ≤6.44 GB |
| P3 | T1 冒烟 + Covers 探针 | 0 | 0 | 3.5 s / 探针 | 5.66 GB |
| P4 | T2..T11（10/10）+ 3 探针 | 0 | 0 | 36 s | 5.68 GB |
| P5 | T12..T199（188/188） | 0 | 0 | 696 s | 5.70 GB |
| — | 199 shard 合计 | 199/199 | 0 | **724 s**（+T1 3.5 s） | — |
| 骨架 | TskXLLIPLS（201 import / 198 glue decide） | 0 | 0 | 6 s | 6.75 GB |
| Close | PackIneqTskXLLIPLSClose | 0 | 0 | 4.31 s | 6.69 GB |
| 验收 | ProbeCloseFinal（3 条 axioms） | 0 | 0 | 4.16 s | 6.52 GB |
| 岛协议 | Assembly（修改副本）ole | 0 | 0 | 43 s | 12.93 GB |
| 探针 | `Assembly.nliTskXLLIPLS` | 0 | 0 | 6.67 s | 11.78 GB |
| 岛协议 | Final 重编（对新 Assembly） | 0 | 0 | 6.87 s | 11.95 GB |
| 探针 | `the_kepler_conjecture_e2e` | 0 | 0 | 6.72 s | — |

净 lean 计算 ≈ **15 min 串行墙钟**（预算 5–8 h 的下下缘；shard 实测 ~3.7 s/个，
远低于预估 30–60 s）。全程严格 1 个 lean、`nice -n 19`、guard_wait 放行、pressure 1。

## 2. axioms 原文（验收口径）

```
'Kepler.Interval.Cases.TskXLLIPLS_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.packIneqTskXLLIPLS' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.tsk_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliTskXLLIPLS' depends on axioms: [propext, Classical.choice, Quot.sound]
```

根面（重编 Final 后）：
```
'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, sorryAx,
 Classical.choice, Quot.sound, Kepler.Graphs.hex_shard_100._native.native_decide.ax_1_1,
 ...（共 585 条 native_decide 公理）...]
```
- 解析结果：**589 entries = 585 native_decide + propext + Classical.choice + Quot.sound + sorryAx**，无其它。
- 与基线（主仓旧 olean 亲跑同一探针）**集合逐条相同：new∖base = ∅，base∖new = ∅**。
- 说明：任务期望"零 sorryAx"在 52→51 的中间态不成立——余下 51 条 nli* + hLP 仍是
  sorryAx 来源；本车道交付的是"不新增、不改动任何 axiom，且消掉一条 sorry"。
  SORRIED 对账应由编排者按 `docs/priority-queue.md` 口径做 53→52（本车道
  分到的是 52→51 的子目标，即 TSKAJXY-XLLIPLS 除名）。

## 3. 两处人拍板位点（最终选择）

| 位点 | 期望候选 | **实际选择** | 证据 |
|---|---|---|---|
| `tsk_atan1_eval` | `rfl` → `simp only [IExpr.evalReal, transReal]` | **`rfl`** | P0 probe_tsk_atan1_eval RC=0, std three |
| `tsk_box_eq` | `rfl` → `decide +kernel` | **`rfl`** | P0 probe_tsk_box_eq RC=0, [propext] |

陈述/定义/检查器一字未改。

## 4. Assembly 接线（交付 patch + 完整副本）

- 完整副本：`land/lean/Kepler/Assembly.lean`。
- patch：`patch_assembly_wiring.diff`（`diff --git a/lean/Kepler/Assembly.lean
  b/lean/Kepler/Assembly.lean`，双侧仓库相对路径；§7.1-26 已核）；
  `git apply --check` 在主仓 **PASS**，未实际应用。
- 变更：① import 表加 `import Kepler.Text.PackIneqTskXLLIPLSClose`（+2 行注释）；
  ② `theorem nliTskXLLIPLS : bank_TSKAJXYXLLIPLS := Kepler.Text.packIneqTskXLLIPLS`
  （原 `:= sorry`）；③ 该条 doc comment 资产状态 deferred-compute → closed。
  陈述 `bank_TSKAJXYXLLIPLS` 逐字未动。

## 5. land/ 交付树

- `land/lean/...`：**6,815 个 .lean 文件 / 69,297,678 字节 / 83 MB**。
- `MANIFEST.sha256`：6,815 行（相对 land/ 的路径）；快照内 `shasum -c` **6,815/6,815 OK**。
- 逐组来源/行数/生成器见 `LANDING.md`；oleans 证据 `logs/OLEANS.tsv`（204 枚装配/根 olean 的 sha256）。
- 叶源 provenance（双对表全绿）：
  - 5,212 old+A 源 sha = kernel wave SUMMARY.tsv `src_sha256`（5,212/5,212）；
  - 1,400 famB 源 sha = rulep-replay-w1 MANIFEST.sha256（1,400/1,400）；
  - 池内 leaf olean：5,212/5,212 与 SUMMARY `olean_sha256` 同；famB 1,402 行 olean 全同。

## 6. 环境事实/偏差记录（供编排者复核）

1. **池 farm 缺 45 个 symlink**：kernel 池建于 2026-11-15，之后主仓新增
   `NliBanks18.oleans`（11-17）与 44 枚 `Text/Ox3q1h*` 文件。首次 Assembly 岛编
   在 `import Kepler.NliBanks18` 报 "object file does not exist"。按任务授权
   "pool 树缺依赖 symlink 补 farm"，从主仓 `.lake/build/lib/lean/Kepler` 补齐
   **45 条 symlink**（只增不覆盖），重编通过。未触碰主仓文件。
2. Assembly 编译峰值 RSS **12.93 GB**（单 lean，pressure=1，未触发 guard）；
   shard/骨架峰值 5.6–6.8 GB。
3. 骨架 `#print axioms TskXLLIPLS_pos` 在源文件内即输出标准三（见 SKELETON.log 尾）；
   未用任何 `native_decide`；shard/skeleton 的 397 处 `decide +kernel` 均为 kernel 判定。
4. P5 曾误用 `nohup … &` 触发了车道脚本的 orphan 自检（AGENTS §4③）：
   在 T12 前即自杀、零编译发生（T12 olean 未生成），随后以受管后台任务重跑成功；
   该事故只损失 ~2 s，无产物污染。

## 7. 编排者下一步（runbook §4 checklist 对应）

1. 应用 patch（或按 `land/` 拷贝 Assembly.lean），确认 `git apply --check` 已 PASS；
2. 按 land/ 树 + MANIFEST 落 6,815 文件（`git add -N` 后过 `auto_gate.sh` 模块步 +
   岛协议 + 亲跑 `#print axioms`；roots 步禁用不作为拒绝理由，§4）；
3. **SORRIED 对账 52→51**：TSKAJXY-XLLIPLS 从 SORRIED 名单除名（账本层
   `docs/priority-queue.md` 唯一出处；Text/Assembly 分解口径）；
4. 根面断言：589 = 585 native + 标准三 + sorryAx、585 集与 `docs/trust-base.md` 同
   （本车道已用新旧 olean 同探针对拍，0 差异）；
5. 一笔 commit（建议 message：`TSKAJXY-XLLIPLS 全盒装配落地：6,612 叶 + 202 装配源
   （PosTree/199 shard/骨架/Close）+ Assembly 接线；两 TODO 均 rfl；towers 由
   tskasm-prep-w1 生成，叶源三战役 provenance sha 对表通过`），pq §1 清在飞 + §8 一条日志；
6. 入口层联动刷新（README/README.zh/docs/README.md/hf-proof-map/trust-base/handoff §0）。
