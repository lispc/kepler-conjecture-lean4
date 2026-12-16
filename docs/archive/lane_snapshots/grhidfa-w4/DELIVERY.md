# Lane GRHIDFA-W4 交付书 — PA3 OXLZLEZ2 RSIWAMP + UTEOITF（2 行）

日期：2026-10-23。基线 `fff95dbc`，工作区 `/tmp/grhidfa-w4/repo/lean`。
施工文件 `Kepler/Text/PackingAuto3.lean`：**+218 / −0 纯追加**（插在 W3 段块
`p3i_IPVICGW` 之后、`end Kepler.Text` 之前，新开小节
`/-! ## OXLZLEZ2 W4: RSIWAMP + UTEOITF (OXLZLEZ2.hl:3320 & 3457-3918; GRHIDFA
wave plan W4) -/`，:2837 起）。九大结论桩（:668-720 一带）与文件尾未动；
**bare sorry 9→9 不变**；新增行零 `sorry`/`admit`/`native_decide`；零 git 操作。

## 1. 终验实测

- `source /tmp/kepler_build_lock.sh && lock_build nice -n 19 lake build Kepler.Text.PackingAuto3`
  → **EXIT=0**，日志行 `⚠ [8687/8687] Built Kepler.Text.PackingAuto3 (36s)`
  （诚实重编，非 replay；构建期间恰逢 a2-rest9w2 车道的 CQITNPEAx shard
  重烤持锁，本车道 lock 排队后自然获锁完成）。
- `#print axioms` 实测（本波两枚公开件，探针 `/tmp/grhidfa-w4/axioms_probe.lean`）：
  ```
  'Kepler.Text.p3j_RSIWAMP' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.p3j_UTEOITF'  depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- bare sorry 计数：填前 9 → 填后 **9**（build 日志 10 条 sorry 警告 =
  PackingAuto3.lean ×9（:668 起九大结论桩）+ 上游 Kepler/Statement.lean:111 ×1，
  后者非本车道）。
- 禁词扫描：新增行（:2837-3055）`sorry`/`admit`/`native_decide` 零命中。
- 数值叶的 linarith 证书已独立手算复核：row17 支下界 +1.316e-4（π<3.1416）、
  row15 支下界 +2.956e-5（π>3.14159）、eta-both 支恰为 0（3cc_eps−3cc_eps）。

## 2. 填证清单（2 公开件 + 5 私有支撑件；全部机械真证，零 sorry 消费）

| # | 定理名 | HOL 锚 | 证法一句话 |
|---|---|---|---|
| 1 | `p3j_RSIWAMP` | OXLZLEZ2.hl:3320 | `p3i_CC_CARD_LESS_THAN_5` 给 ≤5；by_cases card=5 分支由 `p3i_PRE_IPVICGW` 的 0≤∑gg 对 ∑gg<0 爆，残余 omega 收 `card ≤ 4` |
| 2 | `p3j_UTEOITF` | :3457-3918 | by_contra 取 qy 见证 i；RSIWAMP(≤4)+THREE_LE(≥3) 分 nn=3/4 两臂，各臂证 0≤∑gg 对 hsum 爆 |

私有支撑件：

- `p3j_rm_qu_azim15` / `p3j_rm_qu_azim17` / `p3j_rm_qy_eta33`（real-model 行
  15/17/33 访问器，照 p3i_rm_* 惯用法，obtain 破连取位）；
- `p3j_uteoitf_arm3`（:3484-3531 的 nn=3 臂）：
  行 26/27/28（qy i）+ `p3g_LITTLE_CC_GG3BB`（行 13 包装，fact A：
  0≤gg3b i+gg(i+1)）+ `p3g_LITTLE_CC_GG3AA`（行 12 包装，nn=3，fact C：
  0≤gg(i+2)+gg3a i）+ `periodic_sum`+`p3g_SUM_NUMSEG3` 窗口平移
  （∑₀..₂ gg = gg i+gg(i+1)+gg(i+2)）→ linarith ≥ 0；
- `p3j_uteoitf_arm4`（:3532-3918 的 nn=4 臂，全波主件）：qy 见证残差唯一
  （`p3i_qy_unique_mod` + `p3g_MOD_INJ11` k=1,2,3）⇒ i+1,i+2,i+3 全 qu/qx；
  **qx(i+1) 叶**：行21 + hB0(行12/18+27) + LEAST(i+2) + 行26 → ≥0；
  **qu(i+1)∧qx(i+2) 叶**：行13 + 行18 + hB0 + 行26 → ≥0；
  **qu(i+1)∧qu(i+2)∧qx(i+3) 叶**：行13 + 行20(hBp) + LEAST(i+2) + 行26 → ≥0；
  **qu(i+1)∧qu(i+2)∧qu(i+3) 数值枝**：azim i ≥ 2.089 → 行17×3 + 行29 +
  azim 窗口(=2π, `periodic_sum`+`p3g_SUM_NUMSEG4`) + PI_BOUNDS.2 → >0；
  azim i ≤ 1.946 → 行15×3 + 行29 + 窗口 + PI_BOUNDS.1 → >0；
  1.946<azim i<2.089 → 三分：eta 双备 → 行33（3cc_eps≤gg i）+ LEAST×3 → ≥0；
  ¬eta i → 周期性传 ¬eta(i+4) → 行11@i+3 → 行26+行13+LEAST+行27 → ≥gg3a i ≥ 0；
  ¬eta(i+1) → 行10@i+1 → 行26+LEAST+行12@i+3+行28 → ≥gg3b i ≥ 0。

主件装配（`p3j_UTEOITF`）：`by_contra` + curried `(i : ℕ)`（镜像 PA4 UTEOITF
与 W3 `p3i_IPVICGW` 惯用法，W5 NOT_QY_LEM 模板 `fun hqy => hqy (p3j_UTEOITF cc
hb hp hr hsum i)` 直接可用）。

## 3. 三分类清单

- **机械已填 2 / 2**（上表全部真证闭合，零 sorry 消费、零显式前提槽）；
- **卡桥显式前提槽 0**；
- **疑似假陈述 0**。

## 4. 对 waves/TASK 描述的一处勘误（供编排者知悉）

TASK.md/waves 行说 UTEOITF 是「nn=3/4/5 三支分类件」。HOL 原文
（OXLZLEZ2.hl:3457-3918）实为 **nn=3 / nn≠3 两支 ASM_CASES_TAC**：首步
`NHANH RSIWAMP` 后 nn ≤ 4，配 THREE_LE_CC_CARD 的 3 ≤ nn，card=5 分支在
RSIWAMP 内部已灭，UTEOITF 体内不存在 nn=5 臂（:3559 的
`~(nn=3) ∧ 3≤nn ∧ nn≤4 ==> 4=nn` 即 nn=4 的强制）。Lean 侧按 HOL 原文实现为
nn=3/4 两臂（`p3j_uteoitf_arm3`/`arm4`），数学覆盖完整。

## 5. 给 W5（NOT_QY_LEM / LUIKGMH / GRHIDFA_ALT / GRHIDFA + 九桩回填）的接口注记

1. **NOT_QY_LEM（PA4:612 模板）一行式**：
   `fun hqy => hqy (p3j_UTEOITF cc hb hp hr hsum i)`——`p3j_UTEOITF` 已按
   curried `(i : ℕ)` 落地，零适配。
2. **LUIKGMH（card ≥ 4）**：HOL :4249 经 QUARTER1/THREE_LE 路线；W1
   `QUARTER1`（:572，PA3 原生已证）+ `p3h_THREE_LE_CC_CARD` 可直接装配。
3. **GRHIDFA_ALT（card ≠ 4）**：吃 `p3j_UTEOITF` + `p3i_IPVICGW`；HOL
   :3919-4240 的 MOD-4 计数（THREE_MOD_CONSECUTIVES/MOD_PERIOD_BOUNDED 系，
   W1 `p3g_*` 已备）。
4. **capstone GRHIDFA（False）**：照 waves §W5：`by_contra` 后对 card 分裂
   —— LUIKGMH 给 4≤card、`p3j_RSIWAMP` 给 ≤4、GRHIDFA_ALT 给 ≠4 → ARITH 爆。
   需要的四件（LUIKGMH/GRHIDFA_ALT/RSIWAMP/UTEOITF 的 p3j_/W5 版）全在本
   文件内。
5. **九大结论桩回填**：RSIWAMP_concl ← `p3j_RSIWAMP cc hb hp hr hsum`；
   UTEOITF_concl ← `p3j_UTEOITF cc hb hp hr hsum`（两桩与 `p3j_*` 陈述逐字
   同构，只换名字）；其余七桩见 W3 DELIVERY §6。
6. **本波可复用私有件**：`p3j_rm_qu_azim15/17`、`p3j_rm_qy_eta33`（同文件
   可见）；`p3i_gg_ge_neg_eps`（= LEAST_BOUND_CC_GG 无条件版）在 arm4 中
   大量使用，W5 的 nn=3 计数类论证同样可用。
7. **环境实测雷区（playbook §5.3 未录，W4 新沉淀）**：
   - `p3h_rm_qu_qy_next`/`p3h_rm_qu_next_qy` 的两前提是**分离参**（h1, h2）
     非 And——装 `LITTLE_CC_GG3AA/BB` 的 ∀j 包装须 `fun j hj => … hr hj.1 hj.2`
     手工投影（直接 `fun j h1 h2 => …` elaborator 不拆 And）；
   - `p3i_qy_unique_mod` 的 `cc` 是**隐式参**（{cc}），显式传会 type mismatch；
   - 对 `¬(A ∧ B)` 形目标（或从 ¬(A∧B) 假设造 ∨ 形 de Morgan）不要
     `rintro ⟨…⟩`（对 ∨ 目标报 introN 失败）——用
     `by_cases m1 : A; · exact Or.inr (fun m2 => h ⟨m1, m2⟩); · exact Or.inl m1`；
   - 共享 /tmp/kepler_build_lock.sh 期间，旁车道重烤（a2-rest9w2 的
     CQITNPEAx shard，8 进程 × ~6GB）会长时间持锁——lock_build 排队即可
     自愈（本次排队 ~25 分钟），勿手工清锁；
   - `obtain ⟨…⟩ := hr` 破 33 连取位时尾部 pattern 可缺省（rcases 允许
     不足 arity），但**前导破折号个数必须精确**（写完用
     `awk 'NR==n' f | tr -cd '-' | wc -c` 核对，本波实测 row15/33 需 14/32）。

## 6. 交付物

- `PackingAuto3.lean`（快照副本，MD5 `7dd714e0d92b5ce2f44bdae5f72a349d`）
- `DELIVERY.md`（本书）
- `APPLY.md`（LANE_FILES / GATE_ROOTS / THM）
- `MD5SUMS`、`PROGRESS.md`、`BASE_COMMIT.txt`（= `fff95dbc`）
