# DELIVERY — lane vasyyau-disch-w25 (VASYYAU 闸族第 25 笔)

状态：**DONE**（恒 1 lane；主仓 tracked 零改动；未 commit / 未 push）

## 0. 起点与产物

| 项 | 值 |
|---|---|
| 开工 HEAD（worktree detached） | `ebb59016d8cbe6a73f8fd00b60db1222e4525536`（= 46beba4f 之上的 docs 发车提交） |
| 唯一改动文件 | `lean/Kepler/Text/LocalConcl.lean` |
| diff 规模 | +17 / −12（87 行 patch，4,843 B） |
| patch | `~/c17_backup/lane_snapshots/vasyyau-disch-w25/patch.diff`（已落盘） |
| 起点快照 | `b/LocalConcl.lean.start`（15,923 行）、`b/LocalConcl.lean.wip1` |
| 终稿快照 | `b/LocalConcl.lean.final` |

## 1. 改动内容（恰合工单 §2）

1. import 块按字母序插入一行（VasMasterKit < VasTuaKit）：
   `import Kepler.Text.VasMasterKit`（LocalAuto38 与 VasTuaKit 之间）。
2. 四条 `by sorry` 替换为对应 kit 直调（binder 名逐字保留）：
   - `TUAPYYU_discharged (hmn : main_nonlinear_terminal_v11)` → `:= TUAPYYU_kit hmn`
   - `WKZZEEH_discharged (h : ...)` → `:= WKZZEEH_kit h`
   - `PWEIWBZ_discharged (h : ...)` → `:= PWEIWBZ_kit h`
   - `VASYYAU_discharged (h : ...)` → `:= VASYYAU_kit h`
3. 四条 docstring 各补一行 `DISCHARGED 2026-11-14 (lane vasyyau-disch-w25): wired to VasMasterKit.<X>_kit`（doc-only）。
4. **删除面恰 4 个 `sorry`**（`git diff -U0 | rg -c "^-.*sorry"` = 4；文件 `\bsorry\b` 计数 90 → 86）。

## 2. 陈述对表（discharge vs kit）

脚本核（`logs/stmt_cmp.py`，名字/binder α-归一后逐字符比较）：

```
TUAPYYU: STMT_IDENTICAL
WKZZEEH: STMT_IDENTICAL
PWEIWBZ: STMT_IDENTICAL
VASYYAU: STMT_IDENTICAL
```

签名留档 `logs/sig_{TUAPYYU,WKZZEEH,PWEIWBZ,VASYYAU}_{discharged,kit}.txt`。
更强证据：直编 `rc=0 / error 0` —— 四件以直接赋值收口（`:= _kit h`），类型定义等即陈述同形。
注：`TUAPYYU_discharged` 的 binder 名是 `hmn`（kit 为 `h`），仅 α-改名，签名同形。

## 3. 直编（worktree 源 + 主仓 olean 池）

命令（`logs/run_compile.sh`，guard 前置）：

```
LEAN_PATH=$(cd <main>/lean && lake env printenv LEAN_PATH)
nice -n 19 lean -R /tmp/vasyyau-disch-w25-wt/lean \
  -o /tmp/vasyyau-disch-w25-out/LocalConcl.olean Kepler/Text/LocalConcl.lean
```

| 指标 | 值 |
|---|---|
| rc | **0** |
| `error` 行数 | **0** |
| `declaration uses 'sorry'` | **15**（起点 pristine 同法直编 = **19**；15 = 19 − 4 ✔） |
| real / maxRSS | 45.19 s / 6,819,528,704 B（≈6.82 GB）/ peak footprint 1,804,681,536 B |
| 起点对照编译 | rc=0，49.52 s，maxRSS 6,789,775,360 B |
| guard 行 | `[guard] go (lean=0 rss=0.0GB p=1)` |

起点值和值均实测：`logs/compile_base.log`（pristine 起点副本，独立 `-R` root）与
`logs/compile_localconcl.log`。

## 4. 装池 + 主仓探针（`#print axioms` 原文）

装池顺序照 handoff §2：备份旧 olean → 装新 → 主仓 `lake env lean` 探针 →
根面。旧 olean 备份 `orch/LocalConcl.olean.bak`（8,168,856 B，md5 `bb244ee5…`）；
新 olean md5 `0d8f732e3b2516fdd4fde7e18516be02`（池内已装，8,163,488 B）。

`logs/probe.log` 原文（`import Kepler.Text.LocalConcl` + 六条 `#print axioms`，rc=0）：

```
'Kepler.Text.TUAPYYU_discharged' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.WKZZEEH_discharged' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.PWEIWBZ_discharged' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.VASYYAU_discharged' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.YEBWJNG_discharged' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.WGDHPPI_discharged' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6/6 = `[propext, Classical.choice, Quot.sound]`**（YEBWJNG/WGDHPPI 复核不变）。

## 5. 根面

命令：`cd <main>/lean && lake env lean Kepler/Final.lean`（rc=0，16.83 s，maxRSS 10,838,720,512 B）。

```
md5 -q logs/rootface.raw.log = 246e952cde4498a802ca0aabe6842d79   ← 与基线逐字节同
589 行 = 585 native_decide + sorryAx + [propext, Classical.choice, Quot.sound]
```

（`logs/rootface.raw.log` 为 lean 原始输出单独落盘；首次包装版含 guard/time 行故 md5 无意义，
已弃用，仅留 `logs/rootface.log` 备查。）

## 6. patch 与禁项

- `git diff` → `patch.diff`；字面 clean-tree 检查（独立临时仓库、起点文件为 HEAD）：
  `git apply --check -p1` **RC=0**；apply 后与 worktree 内容 `diff -q` 相同。
  worktree 侧 `git apply --check --cached -p1`（index=HEAD 干净态）亦 **RC=0**。
  收工时主仓 HEAD 已推进到 `b90b1fe1`（编排者 docs 双车道提交，未触 LocalConcl），
  对**当前主仓 HEAD** 再跑 `git apply --check -p1` 仍 **RC=0**；主仓 tracked
  `LocalConcl.lean` 与 HEAD 逐字节同（零改动）。
- 新增行禁词 grep（`\baxiom\b|\badmit\b|\bnative_decide\b|\bsorry\b`）：**0 命中**。
- import 改动：`+import Kepler.Text.VasMasterKit` 恰 1 行；无其他 import 增删。
- 无环：VasMasterKit 的 import 闭包（LA1/9/14/16/18/22/23/23Vas/25/26/28/33/34 +
  VasTuaKit/YebwjngKit/VasArcKit/Mathlib）全部已在 LocalConcl 现有 import 面内且今天可编译 ⇒
  无回边；`git diff --name-only` = 恰 `lean/Kepler/Text/LocalConcl.lean`；无 untracked。

## 7. 勘误（工单 §3.4 与机器事实的一处出入）

工单写 `rg "^import .*LocalConcl" lean/Kepler` = 0。实测 = **1**：
`lean/Kepler/Assembly.lean:57: import Kepler.Text.LocalConcl` —— 这是 LocalConcl 的**既定上层
消费者**（Assembly 端装配，HEAD 已存在，本笔未动）。有意义的口径应表述为：
「LocalConcl 的 import 闭包之内 0 个模块 import LocalConcl」（已核 0）⇒ 加边无环。
本车道未改 Assembly，也未新增任何 import LocalConcl 的文件。

## 8. 环境备注

- 我的直编/基线编译期间 guard 均 lean=0。主仓探针与根面 rerun 时另一车道
  `hex51-w2` 的探针（`lean /tmp/hex51-w2/probe_local.lean`）在驻（guard 报 lean=1，
  rss 8.4–9.2 GB）；`GUARD_LEAN_MAX=2`、`GUARD_MEM_MAX_GB=20` 内放行，pressure 全程 =1，
  无 OOM、无 swap 异常。特此披露。
- 主仓 tracked 文件：开工时仅有编排者的 docs 脏改动（随后已被其 `ebb59016` 落定），
  收工时 `git status --porcelain` 为空；本笔零主仓改动（仅池内 olean，`.lake` 为 ignore 面）。

## 9. UNRESOLVED

无。四条 discharge 全部接线成功，陈述零改动，根面逐字节同。

## 10. 编排者后续

1. `git apply --check`（对 `patch.diff`）→ apply。
2. 闸：`bash scripts/auto_gate.sh Kepler/Text/LocalConcl.lean <THM>`（只认模块 build 步；
   roots 步按 AGENTS §4 禁用）+ 编排者亲跑 `#print axioms` 四件 + 根面 md5。
3. 落库一笔 commit；更新 `docs/priority-queue.md` §1/§8（V25 收线）。
4. 池内 LocalConcl.olean 已被本车道替换为 patched 版（备份在 `orch/`）；若编排者要重跑
   build，其时间戳会让 lake 重编该模块（内容与 patch 一致）。
