# DELIVERY — 车道 `vpwshto-w1`（`Kepler.Text.VPWSHTO_p15` 真证）

- 开工 HEAD：`001731a7`（文件 blob `dac6951e`）；打包时 HEAD：`b7411b8f`。
  期间编排者推了 `0a1ff76d` / `d73bc595` / `5cc1dd74` / `81247bcb` / `2201350f` / `6af779c2` / `b7411b8f`；
  **`lean/Kepler/Text/LocalAuto15.lean` 在 `001731a7..b7411b8f` 逐字节未变**
  （`git rev-parse 001731a7:…` = `0a1ff76d:…` = `2201350f:…` = `b7411b8f:…` = `dac6951ec8d4adabe5dc9b2019852bbeabcc4aa4`），
  故 `patch.diff` 对任一当前 HEAD 同一份 base；`git apply --check` 于 `b7411b8f` **PASS**。
- 施工目录 `/tmp/vpwshto-w1/`（`src/` 单文件源码 + `.lake` 符号链接；`shadowlib/` 为
  `.lake/build/lib/lean` 的完整 shadow）；主仓 **零写入、零 apply、零 commit**；
  未跑 `lake build` / `auto_gate.sh` / 地图仪器；编译并发 = 1（每次先 `ps aux` 探面）。
- 交付：`patch.diff`（相对 HEAD，**2 hunks / +280 / −1**；唯一删除行 = 目标体内 `  sorry`）、
  `LocalAuto15_patched.lean`（成品整文件，md5 `0067bb4a5c5737fc9dd3c7a76d548a1f` 见 Evidence）、
  `LocalAuto15.olean`（`-o` 产物，md5 `d419139caaae63ed9ba066378d2c6687`，两次独立编译同 md5）、
  `kit_block.lean`（插入块原文，供复核）、`logs/`（全部原始日志）。

---

## 0. 一句话结论

**DONE。`VPWSHTO_p15` 真证，零 `sorry` 体，零新 import，零新公理。**
`#print axioms Kepler.Text.VPWSHTO_p15` = **`[propext, Classical.choice, Quot.sound]`**
（新 olean，完整 shadow 探针实测；同一探针在基线 olean 上 = `[propext, sorryAx,
Classical.choice, Quot.sound]`，对照见 `Evidence.md §5`）。
整文件岛编 **RC=0 / 0 error / `declaration uses sorry` 11 → 10（恰 −1）**，警告谱类型集与
基线逐类相同（仅 sorry 10 vs 11）；零声明删除、签名/陈述/docstring 逐字未动。
**附带收益**：`VPWSHTO_PRIME_p15`（文件内已证件，body 直接调 `VPWSHTO_p15`）的
`#print axioms` 同批由 `[propext, sorryAx, …]` 转为标准三（零声明改动，见 Evidence §5）。

## 1. 为什么是"直接证明"而非 HOL 搬运

HOL 原证（`VPWSHTO.hl:1978`）的依赖闭包是 `VPWSHTO2`（:1864）→ `VPWSHTO1`（:1698）
→ `MAX_IF_COPLANAR`/`MAX_COPLANAR_4POINT`/`TWO_DIAGONAL_AT_MOST(1)`/`EQ_DIAGONAL_MIN`
→ `NORM_COS_ANGLE_LT`，**整章 11 条声明在本文件中仍全为 `sorry`**
（LA15:222/233/242/256/267/280/293/303/315/334/398）。按 AGENTS §2 逐字搬运即消费
`sorryAx`，判 BLOCKED；本车道改走**自足解析路线，零 sorried 声明消费**（探针实测闭包干净）。

## 2. 证明路线（数学核心，详见文件内 Lane kit 注释）

记 `τ = 1 + √5`（`τ² = 6 + 2√5`，`τ = 2φ`）。

1. **四点钟摆核** `p15w_chain4`：`P Q R : V3`，`‖P‖ = ‖Q‖ = ‖R‖ = 2`，`S = P + Q`，
   `τ ≤ ‖S‖`，`‖S - R‖ ≤ ‖S‖` ⇒ `‖R - Q‖ ≤ τ`。
   - `‖S - R‖ ≤ ‖S‖` ⇒ `2 ≤ ⟪S, R⟫ =: u`；`‖S - Q‖ = ‖Q‖ = 2` ⇒ `⟪S, Q⟫ = ‖S‖²/2 =: b2/2`。
   - 正交分解 `R = (u/b2)S + R⊥`、`Q = (1/2)S + Q⊥` 给
     `⟪R, Q⟫ = u/2 + ⟪R⊥, Q⊥⟫`、`‖R⊥‖² = 4 - u²/b2`、`‖Q⊥‖² = 4 - b2/4`；
     Cauchy–Schwarz ⇒ `‖R - Q‖² = 8 - 2⟪R, Q⟫ ≤ 6 + 4√((1 - 1/b2)(4 - b2/4))`。
   - 黄金比算术：`z = b2 ≥ τ²` ⇒ `z² - 12z + 16 = (z - τ²)(z - (6 - 2√5)) ≥ 0`
     ⇔ `(1 - 1/z)(4 - z/4) ≤ 5/4` ⇒ `‖R - Q‖² ≤ 6 + 2√5 = τ²` ⇒ `‖R - Q‖ ≤ τ`。
   - **锐性**：正五边形（五点共面、边 2）处三条距离同时 `= τ`（等号成立）。
2. **`p15w_yard`** = HOL `VPWSHTO1` 的四点结论（`t ≤ ‖x-u‖`、`t ≤ ‖v-w‖` 两支；
   `‖v-w‖ ≤ τ` 直接给，`> τ` 支用 `p15w_chain4`）。HOL 的 `t ≤ 4`、`v ≠ w` 与两条
   非共线前提**在解析证明中不需要**（私件已删，语义更强）。
3. **`p15w_vpwshto2`** = HOL `VPWSHTO2` 在**任意**最小对角下标 `k` 处的版本：把
   `(vv k, vv (k+2), vv (k+4), vv (k+3))` 喂给 `p15w_yard`，得
   `min(d_{k+3}, d_{k+2}) ≤ τ` 且 `d_k ≤ τ`；按两支给见证 `i = (k+2) % 5` 或 `i = k`。
   HOL 的 5 倍 `MOD_ADD_*` 旋转/置换全部坍缩为 `omega` 下标算术。
4. **本体**：`Finset.exists_min_image` 取五条对角的最小者 `k`，套 `p15w_vpwshto2`。
   十条非共线前提在解析路线中**不需要**（body 内 `clear`，见注释）。

数值旁证（非验收依据）：随机闭合 5-链 300 例无定理反例（最多 3 条对角 `< τ`）；
定向最大化"失败裕度" `min_i max(d_i, d_{i+3})` 收敛到正则五边形的 `τ`（无 > τ 解）
⇒ 定理锐、且与解析证明一致（脚本 `logs/scratch_search*.py`）。

## 3. 改动面（相对 HEAD，单文件）

`lean/Kepler/Text/LocalAuto15.lean`：2 hunks / **+280 / −1**。

- hunk 1（`@@ -393,6 +393,277 @@`）：在 Section C 头之后、`VPWSHTO_p15` 之前插入
  Lane kit（`p15w_sides` / `p15w_chain4` / `p15w_yard` / `p15w_vpwshto2`，**全 private**，
  泄漏探针 `#check Kepler.Text.p15w_*` 全部 unknown）。
- hunk 2（`@@ -411,7 +682,15 @@`）：`VPWSHTO_p15` 的 `sorry` 一行 → 9 行证明体。
- 陈述切片（`theorem VPWSHTO_p15` 至 `:= by`，809 B）与 docstring **逐字节相同**；
  零 import 变动；零 `axiom`/`admit`/`native_decide`（added 行 grep 为空）。
- 剩余 10 条 `declaration uses sorry` 与基线同名单：
  MAX_COPLANAR_4POINT / SUM_4ANGLE_4POINT_EQ_2PI / EQ_DIAGONAL_MIN /
  TWO_DIAGONAL_AT_MOST / MAX_IF_COPLANAR / MAX_IF_COPLANAR1 /
  TWO_DIAGONAL_AT_MOST1 / VPWSHTO1 / VPWSHTO200 / VPWSHTO2。

## 4. 验收自查（全部机器证据，原始日志在 `logs/`）

| 项 | 基线 | 成品 |
|---|---|---|
| 整文件岛编 | RC=0 / 0 error | **RC=0 / 0 error** |
| `declaration uses sorry` | 11 | **10（恰 −1，同名单）** |
| 警告类型集 | sorry / push_neg / unused-simp | **同三类（10/2/2）** |
| `#print axioms VPWSHTO_p15` | `[propext, sorryAx, choice, Quot.sound]` | **`[propext, choice, Quot.sound]`** |
| `#print axioms VPWSHTO_PRIME_p15` | `[propext, sorryAx, choice, Quot.sound]` | **`[propext, choice, Quot.sound]`（附带收益）** |
| 其余已绿件 | 5 件标准三 | **5 件逐条不变** |
| 删除面 | — | **恰 1 行 `  sorry`，零声明删除** |
| `git apply --check` | — | **PASS @`b7411b8f`** |

## 5. 给编排者的注意事项

1. **对表**：锥内 SORRIED 期望 **−1**（`VPWSHTO_p15`；`VPWSHTO_PRIME_p15` 非 sorry
   声明但同批掉 `sorryAx`）。注意同窗在飞的 `g482-482-w4`（`0a1ff76d` 落库）也报预期 −1，
   两个口子独立，以仪器复测为准。
2. **文件头注释**：LA15 顶部 `FILL LEDGER` / `DISCHARGES (remaining sorry)` 列表仍列
   `VPWSHTO_p15`（现为 stale 一行）。为保删除面恰 1 行，本车道**未动**该注释；
   落库 commit 可由编排者顺手删该条目（不影响任何声明/签名）。
3. **olean**：`-o` 产物 md5 `d419139caaae63ed9ba066378d2c6687`（2,593,688 B），
   两次独立编译**同 md5**（确定性已验），可装池。注意池内现行 LA15 olean
   `b435da07…` 与本机对**同一 HEAD 源码**的新建基线 olean `77b60ece…` 已不同字节
   ⇒ 池 olean 相对 HEAD 陈旧/非同一构建，本车道探针一律用 shadow 新件，不依赖池内 LA15。
4. **探针纪律踩坑**：raw `lean` 下把"只含目标 olean 的局部 root"放在 `LEAN_PATH` 首位
  会使**其它 import 解析失败**（实测 `Kepler.Text.LocalAuto4.olean does not exist`，
   日志 `logs/probe_baseline.log`）⇒ 必须用 `.lake/build/lib/lean` 的**完整 shadow 树**
   再把目标 olean 换入（本车道 `shadowlib/`，与 `rrw-w1` 结论一致）。
5. 未跑 `auto_gate.sh`；闸口径建议：LA15 岛编、11→10 sorry、警告类型集不变、
   探针 `VPWSHTO_p15` + `VPWSHTO_PRIME_p15` 标准三 + 5 件已绿不回归。
