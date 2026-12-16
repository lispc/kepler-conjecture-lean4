# DELIVERY — `c549-fleet-1983-w1`（C549 G4：1,983 叶 4.32 发射 + 编译；不落库）

车道：`c549-fleet-1983-w1`。日期：2026-11-30 / 12-01。
工作区 `/tmp/c549-fleet-1983-w1/`；交付快照 `~/c17_backup/lane_snapshots/c549-fleet-1983-w1/`。
**主仓 tracked 零改动**（收工 `git status --porcelain` = 0 行；HEAD `7edf4810`）；**不 apply、不落库、不 push**。
判词对象：**Lean 4.32.2 + Mathlib `905b95818eb3` + 默认选项 + v2 1,983 叶表**。

## 0. 判词（一句话）

**GO**：v2 叶表 1,983/1,983 叶全部发射、编译 **rc=0 / error=0**；每叶
`c549Check` = `[propext]`，`hstepC` / `c549LeafAux` / `leaf_pos` = 标准三
（`[propext, Classical.choice, Quot.sound]`），**零 `sorry`/`axiom`/`admit`/`native_decide`/`set_option`**；
盒与 v2 表逐字精确一致（1,983/1,983），`upper < 0` 全成立。

| 项 | 结果 |
|---|---|
| 叶数 / 编译成功 | **1,983 / 1,983**（rc=0，error=0） |
| 公理面（全量逐叶） | `c549Check` = `[propext]` **1,983/1,983**；`hstepC`/`c549LeafAux`/`leaf_pos` = 标准三 **1,983/1,983** |
| 盒 vs v2 `lo/hi` | **1,983/1,983 精确有理相等**（QR `n/(d+1)`；0 差异） |
| `upper < 0` / slack > 0 | **1,983/1,983**；upper ∈ [−0.6891765446540008, −9.897009521588265e−05] |
| DAG 形状 | 每叶 **93 节点**，`atan=1, sqrt=1, inv=2`（1,983/1,983） |
| 4.32 NLI6 kit | **21/21 rc=0 / 0 error**（`kit_stats.tsv`，max `ChainCheck264` 42.84 s / 9.40 GB） |
| 抽样验收 | 53 叶（20 every-100 + 32 shard 边界 + 6 坏子树首末；去重）+ 下游 olean 探针：全部标准三 |
| 禁词 / option | 生成源中 `sorry|admit|native_decide|maxRecDepth|maxHeartbeats|^axiom` = **0**；`set_option` = 0 |
| patch | **1,984 文件**（1,983 叶 + 生成器），31,554,073 B；`git apply --check` **PASS** |
| oleans.tar.gz | **2,004 oleans**（1,983 叶 + 21 kit），816,957,399 B |
| 交付 symlink | **0** |

## 1. 输入与环境（只读）

| 件 | 值 |
|---|---|
| 叶表 | `c549-invguard-resplit-w1/c549_leaves_v2.json`，SHA256 `c4388412…8bb2d7`，1,983 叶 |
| 发射器（被复刻） | `c549-nlicert-emit-w1/work/emit_c549_nli.py`，SHA256 `0d033057…8e0a9e` |
| 叶模板 | `c549-nli6-432-port-fix-w1/leaf_sources/C549NLI1125.lean`，SHA256 `a89d9632…bcea21` |
| 生成器（本车道，入库件） | `lean/scripts/qitnpeaemit/gen_c549_fleet.py`，SHA256 `299edfc9…ea3981` |
| 工具链 | Lean 4.32.2（`~/.elan/toolchains/leanprover--lean4---v4.32.2`） |
| Mathlib | `905b95818eb3`（`.lake-432/packages/mathlib`） |
| 4.32 池 | `.lake-432/build/lib/lean` 的 APFS clone → `pool432`（删 `shadow/`，0 symlink） |
| 主仓 | HEAD `7edf4810`；tracked 零改动 |

## 2. 叶模块形状（每叶 298 行，整文件重发）

生成器 `gen_fleet.py` 复刻 `emit_c549_nli.py` 的 `jet6_v2.Builder`（KIT 语义）与
`J6.slack` 精确有理侧，逐叶生成：

- `c549Lo`/`c549Hi`：v2 `lo`/`hi` 的**精确 QR 端点**（`⟨n, d⟩` 表示 `n/(d+1)`；2^−256 网格）；
  `c549Cq`/`c549Wq` = 发射器中点/半宽；`piV`/`piLit`；`c549Cert`（93 节点，tag 10 = atan）。
- `preC`、`boxC`/`cC`/`wC`、`ctxC`（含 `hc/hcdef/hW/hconv/hw` 全部证明）。
- `piMem`、`piSJet`、`sStepC`、`hstepC`。
- `c549Check : checkNLI6 preC c549Cert = true := by decide +kernel`。
- `c549LeafAux`（`checkNLI6_sound` 的 `sStep`-泛型形式）。
- `leaf_pos : ∀ x ∈ ctxC.D, 0 < ((sRoot c549Cert ctxC sStepC : SJet …)).f x`
  用 **G0/H2** 的 `generalize h : sStepC = s` + `checkNLI6_sound … s (h ▸ hstepC) c549Check` + `exact hh`。
- `#print axioms c549Check / hstepC / c549LeafAux / leaf_pos`（编译日志即证据）。

未改任何 kit 定义/陈述/叶数据；未用 `set_option maxRecDepth`/`maxHeartbeats`；
整文件重发，无增量正则补丁。

## 3. 4.32 kit 与逐叶编译

- 池：`.lake-432/build/lib/lean` APFS clone（9.5 GB），删除 `shadow/` 后 `find -type l` = 0。
- kit 21 模块按依赖序从主仓源重编（`work/chain_kit.sh`）：`Wt0JetKit(shim) → Wt0MatanData →
  CellSound → Jet6 → TaylorN → Sem → AtanN → Steps → Sound → Cell6 → SegKit → SegChain →
  SegAudit → AccKit → MatanS → Cert6Defs → AccDataCommon → ChainData264 → ChainCheck264 →
  ChainLeaf264 → AuditSeg`；**21/21 rc=0 / 0 error**（`kit_stats.tsv`，总 wall 135.25 s）。
- 逐叶：`lean -j 1 --threads=1 -R src -o pool432/.../C549NLI<idx>.olean`，单车道**同时 ≤1 lean**；
  每件前 `guard_wait`（本线自守 **pre-launch lean ≤2 ∧ 总 RSS ≤16 GB**，使加本叶后总量 ≤3 lean /
  ≤24 GB；pressure < 2），`nice -n 19`；串行。
- 所有 1,983 叶 rc=0 / `error:` 0；`fleet_stats.tsv` 逐叶 rc/errors/wall/user/sys/RSS/axioms_ok。
- 外部事件（非叶缺陷，详见 `fleet_events.tsv`）：
  1. **21:37:22 idx 939 SIGTERM**（同秒邻线 `t11-bfarm-pilot-w1` Leaf69 亦 rc=143），`.log.out` 空、
     无 Lean 诊断；**重试 rc=0 / 10.36 s**，标准三，已用成功日志替换 939 canonical 日志，原日志存
     `logs/leaf/events/0939_C549NLI939_killed.*`。
  2. 后台任务被 harness 生命周期 SIGKILL 共 4 次（19:40:06 后 329、22:52 后 1153、00:16 后 1167、
     01:15:53 后 1231）；均已从最后完成 idx+1 续跑，**无叶级失败**。
  3. 22:52–02:20 期间 `tsk-l23-rung2048-w1` 单 lean 峰值 **24.3 GB**（单进程超 24 GB 红线），本线
     self-guard 等待；编排者仲裁串行排程后，l23 暂停、本线获独占窗口跑完 1,312→1,983。
- **成本**：叶 wall 总和 **22,305.53 s = 6.196 h**；CPU（user+sys）总和 **21,469.78 s = 5.964 h**；
  中位 wall **10.47 s**；最大 **77.31 s（idx 1036）**；>60 s = 1、>30 s = 12、>20 s = 72；
  峰值 RSS **6.787 GB**（中位 6.696 GB）。车道全程 18:40:16 → 03:59:18 = **9 h 19 m**（含槽位等待与
  外部任务重启；<12 h）。

## 4. 验收证据（详见 `GATE.md`）

- **全量**：1,983 叶逐叶 `#print axioms` 原文全部命中：
  `c549Check` = `[propext]`；`hstepC` / `c549LeafAux` / `leaf_pos` = 标准三（0 例外）。
- **抽样**：53 个唯一叶 = every-100（0,100,…,1900，20 叶）+ 16 个 depth-4 shard 的首/末叶（32，去重）
  + 3 个原坏叶子树 80/506/1677 的首/末叶（6，去重）。`sample_axioms.txt` 给出 53 叶 × 4 条原文。
- **下游 olean 探针**：`probe/SampleCheck.lean` 从 pool432 导入 53 叶 olean，重打
  `leaf_pos`/`c549Check` 共 106 条，rc=0；全部标准三 / `[propext]`（`probe/SampleCheck.log.out`）。
- **盒精确性**：逐叶解析 `c549Lo/c549Hi` 的 QR 并重建有理数，与 v2 `lo/hi` 精确比较：0 差异。
- **`c549Check` 类**：全量 1,983 叶 = `[propext]`（`fleet_stats.tsv` 的 `axioms_ok=1` 列 + 日志原文）。

## 5. 交付物

| 路径 | 内容 |
|---|---|
| `patch.diff` | 纯新增：1,983 叶模块（`lean/Kepler/Text/TaylorSecond/NLI6/C549/C549NLI<idx>.lean`）+ 生成器（`lean/scripts/qitnpeaemit/gen_c549_fleet.py`）；`a/lean/... b/lean/...`；31,554,073 B；`git apply --check` PASS |
| `oleans.tar.gz` | 2,004 oleans（1,983 叶 + 21 kit），路径相对 `.lake/build/lib/lean/`；816,957,399 B |
| `DELIVERY.md` | 本文件 |
| `GATE.md` | 判词、全量 rc/error、抽样 axioms 原文、kit 表、禁词/symlink、外部事件 |
| `fleet_stats.tsv` | 1,983 行逐叶 rc/errors/wall/user/sys/RSS/axioms_ok |
| `kit_stats.tsv` | 21 行 kit 编译统计 |
| `gen_report.tsv` | 1,983 行发射侧 idx/depth/upper/slack/nodes/kinds/lines/path |
| `sample_sets.tsv` | 53 个抽样叶 + 标签（去重后） |
| `fleet_events.tsv` | 外部 SIGTERM / 任务 SIGKILL 事件与续跑记录 |
| `sample_axioms.txt` | 53 叶 × 4 条 `#print axioms` 原文 |
| `logs/kit/` | 21 模块 `.log/.out/.time` |
| `logs/leaf/` | 1,983 叶 `.log/.out/.time`（939 原始被 SIGTERM 日志在 `events/`） |
| `probe/` | `SampleCheck.lean` + 编译日志（下游 olean 复探） |
| `work/` | `env432.sh`、`compile432.sh`、`chain_kit.sh`、`gen_fleet.py`、`run_fleet*.sh`、`postcheck.py`、`make_patch.py`、`make_tarball.sh`、`gen_sample_probe.py`、`wait_slot.sh`、`finalize_delivery.sh` |
| `SHA256SUMS` | 本目录全部文件（除自身）的 SHA-256 |

## 6. 复现（关键命令）

```bash
# 1) 池与 kit（0 symlink）
cp -cR lean/.lake-432/build/lib/lean /tmp/c549-fleet-1983-w1/pool432
rm -rf /tmp/c549-fleet-1983-w1/pool432/shadow
bash work/chain_kit.sh

# 2) 发射 1,983 叶（整文件）
python3 -I -B work/gen_fleet.py \
  --leaves ~/c17_backup/lane_snapshots/c549-invguard-resplit-w1/c549_leaves_v2.json \
  --outdir src --report gen_report.tsv

# 3) 逐叶编译（单 lean，guard_wait，串行）
bash work/run_fleet_range.sh 0 1982

# 4) 全量/抽样审计 + 下游探针
python3 -I -B work/postcheck.py
python3 -I -B work/gen_sample_probe.py
./work/compile432.sh probe probe/SampleCheck.lean probe/SampleCheck.olean probe/SampleCheck.log
```

## 7. 边界与未声称项

- 本车道只做**叶模块**；cover 树 / 16 shard 装配 / A4-align / `nliLp` 接线属 **G5**，不在本车道。
- 不声称 `(sRoot … sStepC).f` 与 legacy C549 `fn91` 的表达式相等（G1 A4 桥，本车道未涉及）。
- 不改陈述/定义/叶数据；不落库；`patch.diff` 只交付、未 apply。
- 判词限定 4.32.2 + 默认选项 + v2 表；外部槽位竞争导致的墙钟已单列，不影响逐叶 rc/公理面。
- 单叶 >60 s 仅 idx 1036（77.31 s，含外部争用），已记录并继续；无 >3 叶失败（实际叶级失败 0）。
