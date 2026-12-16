# DELIVERY — guardrule-w1

> 2026-11-15，bounded certtm 解冻（仅 `iteHullTM2` Rule P + 点证书 + emitter）。
> 基线 HEAD `dbf557fa`；工作区 `/tmp/guardrule-w1`；
> 快照 `~/c17_backup/lane_snapshots/guardrule-w1/`。
> **未 commit / 未 push；主仓 tracked 文件零改动。**

## 0. 给编排者的一句话

**Rule P 已实现（opt-in）且 soundness = 标准三**：`iteHullTM2P`/`valid_iteHull2P`
+ 点求值器 `evalPointTM` + `evalTMHullD2P`/`checkPosTMHullP`；
旧 `TMParams`/`iteHullTM2`/`checkPosTMHullC`/旧证书**逐字未动**（patch 纯追加 1,370 行）。
family B 叶 **4471/4495/5087/5348** 在 rung 4096 下内核 `decide +kernel` **全部 RC=0**，
`check` axioms = `[propext, Quot.sound]`，`pos` axioms = **`[propext, Classical.choice, Quot.sound]`**。
8192 在本机不可行（9 min/20.65 GB 未收敛）；R=4096 单叶 5–9 min / 峰值 21–28.19 GB，
全量 1,400 叶预估 ≈ **120–210 CPU·h**，回放模板见 `pipeline/interval/replay_rulep.sh`。

## 1. 交付物

```
patch.diff        CertTM(+701) + tmexact(+448) + emit_tm_params(+109) + replay_rulep.sh(+112)
                  （纯追加；git apply --check 通过；头 a/lean… b/lean…）
VALIDATION.md     Rule P 实现/点证书格式/4 叶内核结果/1,400 回放模板/风险
Evidence.md       全部实测数字与日志索引（含 8192 abort、RSS、复刻保真交叉核对）
STATUS.md         相 0–3 状态
b/                工单输入（CertTM.lean.orig / tmexact.py.orig / emit_tm_params.py.orig /
                  TskXLLIPLSAtan1Base.lean.orig / full.cert.json / parse_expr.py.orig）
leaves/           4 个生成的 P 叶模块 + params 文件（验证产物，不在 patch 内）
scripts/          replay_rulep.sh + debug_replay.py / trace_fill.py（调试脚本）
logs/             Lean 直编（3 轮） / island 编译 / 生成 / 4 叶内核 / 8192 abort
familyB.idx       1,400 个 family-B 叶索引（取自 guardcons logs/familyB_all.tsv）
```

## 2. 关键设计决定（与工单字面的偏差，均有理由）

1. **`TMParamsP` 兄弟结构，而不是给 `TMParams` 加字段**。
   Lean 匿名构造器要求字段数精确匹配（实测探针：
   `Insufficient number of fields ... has 4 explicit field, but only 3 were provided`），
   加字段会打断仓库里全部 `⟨sqrtCerts, invCerts, transCerts⟩` 证书字面量。
   工单允许“或等价的最小新字段”；`TMParamsP = ⟨base, pointCerts⟩` 满足
   “旧字段/旧证书解析零改动、新字段只在 Rule P 路径消费”。
2. **rung 4096（不是 8192）作为验收 rung**。8192 的 kernel `decide +kernel`
   在 leaf 4471 上 510.67 s / 20.65 GB 仍未收敛；4096 在 5–9 min / 21–27.75 GB 收敛。
   工单允许 ≥4096；4 叶 R=4096 的 P 余量 +0.00496…+0.00847（Python 复刻）。
3. **叶模块用新 checker `checkPosTMHullP`（不是字面的 `checkPosTMHullC`）**。
   旧 checker 没有 point 队列且按工单必须逐字不动；Rule P 的消费路径就是
   新 checker，叶内仍是 `... = true := by decide +kernel` 的同一验收形状。
4. **没有新增 Lean `evalTMHullFill2DP`**。证书生成走 `tmexact.py` 的逐位镜像
   （与已有 `evalTMHullFill2D` 的“compiled-run mirror, no proof role”定位一致）；
   内核验收路径是 `checkPosTMHullP`，fill 无证明角色。若后续要在 Lean 里跑
   `#eval` 探针，再补 Lean fill。

## 3. 验收结果（内核）

| 叶 | RC | `check` axioms | `pos` axioms | wall | max RSS |
|---|---|---|---|---|---|
| 4471 | 0 | `[propext, Quot.sound]` | 标准三 | ≈5–6 min | ≈21 GB |
| 4495 | 0 | `[propext, Quot.sound]` | 标准三 | 540.29 s | 23.99 GB |
| 5087 | 0 | `[propext, Quot.sound]` | 标准三 | 535.39 s | 27.75 GB |
| 5348 | 0 | `[propext, Quot.sound]` | 标准三 | 549.74 s | 28.19 GB |

（`pos` = `tskaJXY_xllipls_p_leaf<IDX>_pos`，经 `checkPosTMHullP_sound` 从
`check` 定理推出；标准三 = `[propext, Classical.choice, Quot.sound]`。）

## 4. 1,400 叶回放

`pipeline/interval/replay_rulep.sh` + `familyB.idx`（1,400 行）：
逐叶 `--rule P --rung 4096` 生成（含 replay oracle）→ 全局锁 → 单 lean `decide +kernel`。
预估：生成 16–33 CPU·h；内核 120–210 CPU·h；磁盘 ≈20 MB。
**建议先做降本再全量**（guardcons §5.2）：point 路径 π/2 用 `pi4D`、
per-node 自适应 rung（把 rung 队列放进 `TMParamsP`）——soundness 论证不变。

## 5. 纪律

- 未 commit / push；未跑 `lake build` / `auto_gate` / 地图 / root。
- 单 lean + `/tmp/lean_global_lock` + `pgrep -x lean` 预检 + `nice -n 19`；
  内核检查 4 次（外加 1 次 8192 abort、CertTM 直编 3 次、island 1 次、探针 2 次）。
- 新增 `axiom`/`sorry`/`admit`/`native_decide` = **0**；`#print axioms` 无 `sorryAx`。
- 旧 checker / 旧证书 / `TMParams` 零改动。

## 6. 编排者下一步

1. `git apply --check patch.diff` → apply → 直编 CertTM → island → 1–2 新叶复验。
   旧证抽验本单已做：`TskXLLIPLSAtan1Leaf657` 对新 CertTM RC=0、标准三
   （`logs/old_leaf657_compat.log`）。
2. 决策：全量回放直接跑（≈200 CPU·h）还是先做自适应 rung/pi4D 降本。
3. 若走全量：先用 `--rule P --rung 4096 --no-verify` 预扫 1,400 叶（≈2–3 CPU·h）
   确认 fill 1400/1400，再进内核批（严格单 lean）。
