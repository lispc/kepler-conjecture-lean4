# DELIVERY — ocbicby5t1-w1（OCBICBY 战役 5T1 支：pent 帽石 + LA22 双胶 + 收口模块章程草案）

车道：`ocbicby5t1-w1`。2026-11-14。工单：`ORDERS.md`（快照同目录）。
基线：worktree `--detach` @ `bce2dc09`；patch 生成时主仓 HEAD 已滚到 `06cd42ca`（docs-only），
`git apply --check` 对该 HEAD **PASS**。

## 0. 判词

**FULL-WIN（Phase A + Phase B 全部 target，Phase C 方案完备；零违约）**

| Phase | 目标 | 结果 |
|---|---|---|
| A | `terminal_pent_taum_p19`（LA19:2548）真证 | **DONE**：直编 RC=0/err0；探针恰标准三；删除面恰 1 条 `  sorry` |
| B | `LEMMA_7175074394_p22` + `angle_sum_5T1_p22`（LA22）真证 | **DONE**：LA22 直编 RC=0/err0；双探针恰标准三；删除面恰 2 条 `  sorry` |
| C | 收口模块方案（只文档，不执行） | **DONE**：`MOVE_PLAN.md` + `charter-draft.md` + `verify_move.py`（模拟搬运自测 22/22 PASS，负例三条全中） |
| A 附注 | `sol0Bounds_p19` 2 条 `· sorry`（非硬目标） | 未动（余量决策见 §5；不影响 A/B 验收） |

净账：LA19 `  sorry` 1→0（`sol0Bounds` 的 2 条 `· sorry` 存量未动）；LA22 `  sorry` 54→52。
零新增 `axiom`/`admit`/`native_decide`/`sorry`；零陈述改动；主仓 tracked 零改动；不 commit/push。

## 1. Phase A — `terminal_pent_taum_p19`（LA19:2548，HOL pent_hex.hl:2223）

证明结构（HOL 逐行对应）：

1. `taud_minimizer_terminal_pent_cases_p19 h 20 y126 y1 y2 y6 2 2`：
   `z1 ∈ Icc 2 (2h0) ∩ {20 ≤ deltaY z1 y1 y2 y6 2 2}`、`taud z1 ≤ taud y126`、四叉
   `z1=2 ∨ z1=2h0 ∨ 20 = deltaY z1 … ∨ 0.12 ≤ taud z1`；
2. 四支分别喂四顶帽件（`y126` 槽换 `z1`，帽件的 y126 box 由 `hz1.1` 重建）：
   `terminal_pent_tau126_2_p19`(hz12) / `_2h0_p19`(hz12h0, `20 ≤ deltaY z1` = `hz1.2`) /
   `_delta20_p19`(hd20.symm) / `terminal_pent_taum126_012_p19`(htau)；
3. `OWZLKVY4_p19` 在 `(y126,y1,y2,y6,2,2)` 与 `(y135,y1,y3,y5,2,2)` 各一次：`taud ≤ taum`；
4. `linarith` 收口（`hmin` 把 `taud z1` 升到 `taud y126`）。

机械雷区实烧：帽件的 8 个 box 参数里第 7 槽必须是 **z1 的 box**（`⟨hz1l, hz1u⟩`），不是原
`c7`；`OWZLKVY4_p19` 的 `cstab ≤ y4` 槽用 `hcstab ▸ c6.1`（`hcstab : cstab = 3.01 := rfl`）。
四帽件的析取序 = `(z1=2 ∣ z1=2h0 ∣ δ=0 ∣ 0.12≤taud)`，与 HOL 旧序不同（pent4-w1 雷区 7 已记，
本车道照 Lean 序）。

## 2. Phase B — LA22 双胶

### 2.1 `LEMMA_7175074394_p22`（`dihY y1..y6 < 0.3205`）

HOL `OCBICBY.hl:3238-3314` 的 Lean 化：

1. registry `2485876245a`（`hbox` 12 槽 + `y4 ≤ 2` 收窄）⇒ `0 < delta4Y y1..y6`；
2. registry `7175074394` ⇒ `deltaY > 20 ∨ 4·x1DeltaY_t11 < 0.110186·delta4SquaredY_t11`；
   首支被 `hd.1`（`deltaY ≤ 20`）杀；
3. `lindihpi_lt_y_small_p11 (b := 0.110186)`（LA11:769，**LOCAL AUTO22 的 import 闭包内可达**，
   虽 LA22 未直接 import LA11）：`4·x1Δy < b·Δ₄y² ↔ dihY < arctan (√b)`；p11/t11 拼写用
   `simpa only [x1DeltaY_p11, x1DeltaY_t11, delta4SquaredY_p11, delta4SquaredY_t11]` 桥（两对 def
   体逐字同，LINDIH_11_p23 先例）；
4. 数值尾 `ocb_atan_sqrt_0110186_lt : arctan (√0.110186) < 0.3205`——**HOL `c110186` 的 Lean 复证**
   （树内无孪生，没有可消费的 registry/引理）。

数值复证路线（新发现，写入雷区）：`arctan t ≤ S₉(t) = t - t³/3 + t⁵/5 - t⁷/7 + t⁹/9`（`t ≥ 0`，
误差 `S₉ - arctan` 导数 `+u¹⁰/(1+u²) ≥ 0`、`0` 处为 0，FTC）；`S₉(√q) = √q·A`
（`q = 0.110186`，`A = 1-q/3+q²/5-q³/7+q⁴/9` 精确有理）；`√q ≤ 0.331943`（`0.331943² > q`）；
`0.331943·A < 0.3205`（`norm_num` 有理核对，余量 ≈ 8.0e-7）。**注意**：LA23Vas 的
`vas12_atan_sqrt_386_lt` 用的补角 + `S₆((√b)⁻¹)` 套路只在 `b > 1`（`1/√b < 1`，级数收敛）
可用；本件 `b = 0.110186 < 1` ⇒ `1/√b ≈ 3.01 > 1`，级数发散，**不能照抄**，必须走
`arctan(√b)` 正幂级数侧。

### 2.2 `angle_sum_5T1_p22`

HOL `OCBICBY.hl:3317-3356`：

1. `by_contra` + `push_neg` ⇒ `d1 < 20 ∧ d2 < 20`；
2. registry `6789182745`（`dihY y1..y6 < 1.109`，y4∈[2,2]、y5/y6≥3.01 由 `cstab_eq_p22` 桥）；
3. registry `4887115291`（`1.75 < dihY y1 y126 y135 cstab 2 2`，`3.01 ≤ cstab ≤ 3.01` 用
   `le_of_eq cstab_eq_p22.symm / cstab_eq_p22`）；
4. `LEMMA_7175074394_p22` ×2：槽位 `(y1,y126,y2,2,y6,2)` 与 `(y1,y135,y3,2,y5,2)`；
   `deltaY` 的 `(2 3)(5 6)` 换槽用 LA22 既有 `emptykit_delta_swap23`；
   `dihY` 的换槽用本波新增 `ocb_dihY_swap23`（LA19 `dihY_swap23_p19` 同款证明的局部副本，
   因 LA19 不可 import、LA38 的孪生是 `private`）；
5. `linarith`：`1.75 = 1.109 + 0.3205 + 0.3205`（**精确相等**，差一维即失败；
   `linarith` 用 5 条证据一次通过）。

## 3. Phase C — 收口模块方案（不执行）

- `MOVE_PLAN.md`：新模块 `Kepler.Text.LocalAuto22Close`（import `LocalAuto22` + `LocalAuto19`），
  4 条声明逐字节下移（块 md5 表）、4 条 `private` → 公开（只删关键字，行 md5 表）、
  `LocalAuto16` +1 import；无环论证（闭包实测：`closure(LA19)` 含 LA22、不含 LA16 ⇒
  `LA16 → Close → LA19` 安全）；字节核对脚本用法；风险/回滚；Phase D 接口。
- `charter-draft.md`：DEF-FIX 章程草案（§0 一句话 / §1 DAG 死锁 / §2 方案对比 / §3 搬运清单 /
  §4 可见性 / §5 边与无环 / §6 不变量 / §7 验证计划 / §8 风险回滚 / §9 待批）。
- `verify_move.py`：22 项检查（块字节、签名区、删除面、可见性、import、闭包/SCC、禁词、
  sorry 预算）。模拟搬运自测 **22 PASS / 0 FAIL**；负例（Close 加 import LA16）三条 FAIL 全中。

## 4. 验证（原始输出见 `logs/` 与 `Evidence.md`）

| 项 | 命令/输出 | 结果 |
|---|---|---|
| LA19 直编 | `nice -n 19 lean -R … -o out/…/LocalAuto19.olean …/LocalAuto19.lean` | RC=0 / error 0（logs/phaseA_compile1.out；唯一 sorry 警告 = 存量 `sol0Bounds_p19`） |
| LA19 探针 | 影子池 LEAN_PATH 首 entry | `terminal_pent_taum_p19` = `[propext, Classical.choice, Quot.sound]` |
| LA22 直编 | 同款 `-o out/…/LocalAuto22.olean` | RC=0 / error 0（logs/phaseB_compile2.out，首轮 logs/phaseB_compile1_failed.out 记 `hfact` 一次失败） |
| LA22 探针 | 同上 | `LEMMA_7175074394_p22`、`angle_sum_5T1_p22` 均 `[propext, Classical.choice, Quot.sound]` |
| 数值子件 | `probe_numeric.lean`（两 Taylor/数值引理独立直编） | RC=0 |
| patch | `git apply --check` @ 主仓 HEAD `06cd42ca` | **PASS**；a/lean b/lean 头正确 |
| 禁项 | `grep '^+' patch.diff` | 0 native_decide/admit/axiom，0 新增 sorry |

patch 统计：LA19 **+39/−2**、LA22 **+206/−5**；`patch.diff` md5 `4140cfdb83fc7c62088dd4d7345fc535`。
删除面逐行 = LA19 1 条 `  sorry` + LA22 2 条 `  sorry` + 3 行被替换的 docstring（无其它删除）。

## 5. 未做/建议（明确）

1. **`sol0Bounds_p19`（LA19:333，2 条 `· sorry`）未动**：非本单硬目标。本车道做了**可行性侦察**
   （零编译消耗），结论 = **不可顺手清，需专项**：
   - **便宜路线（import 现成紧界）被 import 纪律封死**：树内有
     `Gamma4Val.g4v_sol0_bounds : 0.551285596 ≤ sol0 ∧ sol0 ≤ 0.551285600`（宽 2e-8，
    `Gamma4Val.lean:272`，探针未核）与 `g4v_arccos_third_bounds`；`closure(Gamma4Val)` 虽然
    **不含** LA19/LA22/LA1（无环），但**含 `PackingAuto20`**（经 Gamma4Sharp → PackingAuto21），
    而 LA19 文件头 ENCODING 明文规定「`LocalAuto2`/`PackingAuto20` 与 `LocalAuto9/11/16`
    **不得与 LocalAuto1 同文件 import**」⇒ `LocalAuto19 import Kepler.Text.Gamma4Val` 违规。
   - **就地证**：`sol0 = π/2 − 3 arcsin(1/3)`，验收窗口 1e-6 ⇒ `arcsin(1/3)` 需 ±3.3e-7、
     `π` 需 ≤1e-7（`Real.pi_gt_d20/lt_d20` 可用），即 arcsin 的 ~15 项 Taylor + 余项界
     （≈200–400 行，且是全新数值件）。超出「顺手」量级，按 §7.1 止损纪律留给专项车道
     （建议工单：Taylor/S₆ 包络 + `Real.pi_*_d20`；或走 SF 把 `sol0Bounds` 的紧界变成可消费
     registry 条目）。清掉后可顺带解 `mu_y_ft_combine2_p19` 的 `sorryAx` 传染面。
2. **Phase D（章程批准后）**：`terminal_pent_taum2_p22` 的 body 已在手（`angle_sum_5T1_p22` +
   LA19 `terminal_pent_taum_p19`×2 经 `taum_sym2`），但**必须写在 Close 模块**（LA22 内会成环，
   LA19 不可 import）。`empty_5T1_p22` 骨架见 t5body-w1 DELIVERY §5；
   `OCBICBY_5T1_p22` 模板见 `OCBICBY_4T2_p22`；`OCBICBY_5T1_p22`/`OCBICBY_6T1_p22` 两支产品
   也必须落在 Close（消费 Close 的 empty 件）。
3. **6T1 支**仍差 `ht4nn` 箱（LP 解冻项，`handoff §4.1`），与本次搬运正交。
4. 文档对表（编排者）：本波落库后 pq §1/§8 更新；`docs/priority-queue.md` 的 5T1 缺口
   应从 4 件减到 2 件（`terminal_pent_taum2_p22` + `empty_5T1_p22`，且都等 Phase D）。
   按纪律数字只引用不抄，本文件不写 pq 计数。

## 6. 机械雷区备忘（本车道实烧/新发现，供后续车道）

1. **`rw [← hsq]` 会连带改写 LHS 里 `Real.sqrt 0.110186` 内部的字面量**：本车道在
   `S₉(√q) = √q·A` 的 `q ↔ √q*√q` 桥接时首次写法把 LHS 的 `√q` 也变成 `√(√q*√q)` ⇒ `ring`
   归约成 `√(√q^2)` 形状后失败。正解：先 `ring` 到 `√q·(1-(√q*√q)/3+…)` 形状，再
   `simpa only [hsq]` 一次替换（或 `conv_rhs`）。
2. **`vas12_atan_sqrt_386_lt` 不可泛化到 `b < 1`**：补角+Tayl₆ 在 `z = 1/√b` 处只在 `z < 1`
   （即 `b > 1`）收敛。`b = 0.110186` 要改用 `arctan(√b)` 的 `S₉` 上包络（§2.1）。
3. **`lindihpi_lt_y_small_p11` 在 LA22 可用**：LA22 不 import LA11，但 LA11 经
   LA23/LA9/LA1 闭包可达（`#check` 实测）。判「树内无孪生」前先 `#check`，别只看 import 行。
4. **LA22 内 `private` 名字可用**：`emptykit_delta_swap23` 在 LA22 里是 private，但同一文件内
   直接可用（Phase C 的可见性放开只针对跨模块）。
5. **`ocb_dihY_swap23` 的证明模板**：`show dihXf … ; unfold dihXf ; rw [hD2, hD4]`，其中
   `hD2/hD4` 是 `deltaX`/`deltaX4` 的 `(2 3)(5 6)` 换槽 `ring` 恒等式。`deltaX4` 是独立 def
   （不是 deltaX 的复合），两条都得给。
6. **`linarith` 的精确等式边**：angle_sum 的收口是 `1.75 = 1.109 + 0.3205 + 0.3205`
   精确相等；把任一件的常数写错（如 0.3206）就会失败——数值只从 HOL/registry 抄，不手改。
7. **spectral 探针**：本车道用符号链接影子池（`pool/Kepler/...` 全 olean symlink + 覆盖新
   olean，LEAN_PATH 首 entry = pool）才让 `#print axioms` 看到新 olean；直接 `LAEN_PATH=主池`
   会得到旧 sorryAx（本车道首跑即踩，探针输出 `[propext, sorryAx, …]` 是「拿错 olean」的签名）。

## 7. 产物清单

- `patch.diff`（LA19 +39/−2、LA22 +206/−5；apply --check PASS @ `06cd42ca`；md5 `4140cfdb…`）
- `MOVE_PLAN.md` / `charter-draft.md` / `verify_move.py`（Phase C，未执行）
- `b/LocalAuto19.lean.start` / `b/LocalAuto22.lean.start`（基线副本，md5 与会话起点同）
- `logs/`：phaseA_compile1.out、phaseA_probe1.out/phaseA_probe.lean、
  phaseB_compile1_failed.out、phaseB_compile2.out、phaseB_probe1.out/phaseB_probe.lean、
  phaseB_numeric_probe.lean
- `STATUS.md`（里程碑流水）、`Evidence.md`（原始输出摘录）
- 工作区 `/tmp/ocbicby5t1-w1/`（worktree + out/ + pool/ + probe 文件）
