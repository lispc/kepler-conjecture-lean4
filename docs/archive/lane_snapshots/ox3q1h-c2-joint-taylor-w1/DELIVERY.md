# DELIVERY — ox3q1h-c2-joint-taylor-w1

## 状态：UNRESOLVED（无证书）

- 选择 **outer 58**（真实 84 叶），不是 terminal 0；选择依据为低 pass 候选中的导航 margin 与真实 pass。
- HOL rerun：**0 次，wall=0s，新 theorem hash=null**。两次结构性兼容修正后 parser 仍失败，按上限停止。
- 真实 inner path / 实际 pp：未恢复；因此未选择真实 leaf，未做外证或第二实现重放。
- Lean：`NOT_REACHED_NO_CANDIDATE`；无 RC/error/axioms，未称 `LEAN_PILOT_PASS`，未接 Assembly。
- outer cell：`84>64`，即使后续恢复路径也不允许在本 pilot 闭合。
- Lean 整盒：六个薄壳补盒未解决，不声称覆盖。
- 未使用其它车道的 verifier，未跑全部 70 盒、八根、全树、Bernstein 或证书农场。

详细证据见 `Evidence.md`、`data/selection.json`、`data/hol_rerun_report.json` 和 `data/certificate.json`。

## 交付文件

| 文件 | 内容 |
|---|---|
| `START.md` | HEAD、范围、进程和既有文件核查 |
| `Evidence.md` | 选择、薄壳、构建失败、外证/Lean 状态与成本判断 |
| `DELIVERY.md` | 本说明 |
| `data/selection.json` | 8 个候选、outer 58 的真实路径/盒/hash、导航 margin、薄壳分解 |
| `data/hol_rerun_report.json` | 构建调用、两轮修正、零 rerun、停止原因 |
| `data/certificate.json` | `NO_CERTIFICATE_UNRESOLVED` 的机器状态与未覆盖项 |
| `scripts/c2_model.py` | 直接 c2/prep 负式导航模型，非证明器 |
| `scripts/select_outer.py` | 低 pass 候选选择与薄壳生成器 |
| `scripts/verify_delivery.py` | 交付状态、JSON 和边界核对器 |
| `scripts/make_checksums.py` | SHA256SUMS 生成器 |
| `logs/select_outer.log` | 选择结果 |
| `logs/hol_build.log` | 最终 parser 失败日志原样副本 |
| `logs/hol_build_round2.log` | 同一失败日志的保留副本 |
| `SHA256SUMS` | 交付文件校验清单 |

## 验证

执行：

```bash
cd /tmp/ox3q1h-c2-joint-taylor-w1
PYTHONDONTWRITEBYTECODE=1 python3 scripts/select_outer.py \
  --old ~/c17_backup/lane_snapshots/chainidx2-hol-path-w1 \
  --out /tmp/ox3q1h-c2-joint-taylor-w1
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_delivery.py \
  --repo ~/repos/kepler-conjecture-lean4 --out .
PYTHONDONTWRITEBYTECODE=1 python3 scripts/make_checksums.py --root .
sha256sum -c SHA256SUMS
```

核对点：outer=58、pass=84、rerun=0、无 leaf、无外证、无 Lean、六薄壳未决、
零 `.lean`/零 patch/零新增公理，主仓没有本 lane tracked 改动。
开工既存 `M docs/priority-queue.md` 与未跟踪文件均非本 lane 产物，保持不动。

交付快照：`~/c17_backup/lane_snapshots/ox3q1h-c2-joint-taylor-w1/`。
