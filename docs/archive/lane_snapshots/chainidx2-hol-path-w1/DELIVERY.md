# DELIVERY — chainidx2-hol-path-w1

## Verdict

**B) NO-GO：原版没有可直接转移的 `c2_mfuna` y4 凹性证书结构。**

原 Flyspeck/HOL 确实证明了与 Lean `c2_mfuna` 精确对应的正性不等式，但方法是
“70 个外层 x-box + 每个盒内自适应联合 Taylor/search”，不是“证明 y4 二阶为负”。
21 项目前商式分解在代数账目上没有缺项，`cross` 也在；原版的联合 Taylor 结构、
cell 选择和当前逐项 Bernstein 上界不同，但这些差异不构成把原 cell 移植为 y4 凹性证书的依据。
因此不提出第三条大规模证明路线，也不预支顶层 sorry −1。

## 主要机器结论

- 对象：`OXLZLEZ 6346351218 2 0`，`case=2, record=0, coef2`，常数、坐标、lmfun 左支和
  `y=sqrt(x)` 链式关系均已核对；Lean Bernstein 盒是 HOL 精确盒的外包有理盒。
- 外层路径：70/70 split 路径、70/70 终端盒、70/70 native/digest hash 完全一致。
- 外层 glue 树：21 bisect + 48 facet + 22 leaf，产生 70 个终端；附两个来源的编号映射。
- 内层统计：15,471 Taylor pass / 15,401 glue；raw=0、mono=0、convex=0。
- Taylor：一阶展开加完整二阶误差；初始 pp=6，自适应 1..6，max_depth=200，最大宽度坐标中分。
- 21 项：`1 vol + 12 face + 6 edge + 1 cross + 1 identity`，无代数缺项。
- 唯一数值核对：仅 terminal 0 中心，直接 margin 与 prep 负式互反，
  y4 二阶为负；只标 `PASS_NAVIGATION_CONSISTENCY_ONLY`。

详见 `Evidence.md` 和 `data/bernstein_comparison.json`。

## 交付文件

| 文件 | 内容 |
|---|---|
| `START.md` | 范围、派单 HEAD、开工进程/文件核查、只读边界 |
| `Evidence.md` | 对象映射、原证明路径、21 项对照、单终端核对与最终 B 结论 |
| `DELIVERY.md` | 本交付说明 |
| `data/object_mapping.json` | 精确 Lean/HOL 对象映射与主动证伪记录 |
| `data/hol_outer_cells.json` | 70 个外层终端的 split、切点、顺序、终端盒、hash 和内层统计 |
| `data/hol_outer_cells.tsv` | 同一路径的紧凑 TSV 版本 |
| `data/hol_outer_tree_audit.json` | iargs 树、70/70 一致性、编号映射、glue 源码锚 |
| `data/hol_inner_stats.json` | 每个外层终端的 pass/raw/mono/glue、耗时、Taylor 参数及数据缺口 |
| `data/bernstein_comparison.json` | 21 项逐项对照、联合结构差异、cell 对照和 B 判定 |
| `data/terminal_check.json` | 唯一 terminal 0 的 70-dps navigation/consistency 数据 |
| `data/extract_summary.json` | 路径提取汇总：MATCH、70/70/70 |
| `data/mapping_summary.json` | 映射与 21 项汇总 |
| `data/final_verification.json` | 独立 replay 的逐文件比较结果 |
| `scripts/extract_hol_path.py` | iargs/Azure/stdout/hash 提取器，只用 Python 标准库 |
| `scripts/audit_object_mapping.py` | 对象映射与 21 项对照核对器 |
| `scripts/check_terminal.py` | 唯一 terminal 0 的 mpmath 核对器，不装依赖 |
| `scripts/verify_delivery.py` | 独立重生成并比较全部交付数据的验证器 |
| `scripts/make_checksums.py` | SHA256SUMS 生成器 |
| `logs/` | 三次提取/核对日志和最终验证日志 |
| `SHA256SUMS` | 交付文件 SHA-256 清单 |

## 已执行验证

最终执行：

```bash
cd /tmp/chainidx2-hol-path-w1
PYTHONDONTWRITEBYTECODE=1 python3 scripts/extract_hol_path.py \
  --repo ~/repos/kepler-conjecture-lean4 \
  --out /tmp/chainidx2-hol-path-w1
PYTHONDONTWRITEBYTECODE=1 python3 scripts/audit_object_mapping.py \
  --repo ~/repos/kepler-conjecture-lean4 \
  --readonly-y4 ~/c17_backup/lane_snapshots/chainidx2-y4-sign-cert-w1 \
  --out /tmp/chainidx2-hol-path-w1
PYTHONDONTWRITEBYTECODE=1 python3 scripts/check_terminal.py \
  --out /tmp/chainidx2-hol-path-w1
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_delivery.py \
  --repo ~/repos/kepler-conjecture-lean4 \
  --readonly-y4 ~/c17_backup/lane_snapshots/chainidx2-y4-sign-cert-w1 \
  --out /tmp/chainidx2-hol-path-w1
```

结果：

- 三个脚本在独立 `work/verification` 中重生成数据；
- 9 个交付数据文件全部逐字一致；`terminal_check.json` 仅剔除本次运行秒数/RSS 后比较；
- `tree_audit=MATCH`，`identical_path_count=70`，`identical_box_count=70`；
- `final_verification.json: status=PASS`；
- 零 `.lean`、零 `patch.diff`、零 symlink；主仓 `git diff --stat` 与 `git diff --cached --stat` 均为空。
- 既有 y4 工作区/快照只读，未恢复、未修改、未争算。

可用以下命令复核交付完整性：

```bash
PYTHONDONTWRITEBYTECODE=1 python3 scripts/make_checksums.py --root .
sha256sum -c SHA256SUMS
```

## 未决项与边界

- **UNRESOLVED（原始数据未保存）**：15,401 个内层 glue 的逐盒 split 坐标序列和实际自适应 pp。
  原日志只保存聚合统计，不能无重跑精确恢复；本车道未重跑。外层 70 条路径是完整的。
- 不提供 A 类下一证书小步：没有原版 y4 二阶符号证书可转移。
- 当前 split16/root 失败不是反例；本车道没有证明或否证整个 y4 二阶符号命题。
- 零 Lean 文件、零 Lean 编译、零 patch、零新增 axiom/sorry/admit/native_decide；
  未做 wt1/S2b/precompile/fat1/olean 恢复，未改 certtm/Mono*/D/585。
- 主仓 tracked 文件保持只读；开工既存未跟踪 `.DS_Store` 与 `IysL23*`/`IysSlots.lean`
  保持原样，不是本车道产物。

交付快照：`~/c17_backup/lane_snapshots/chainidx2-hol-path-w1/`。
