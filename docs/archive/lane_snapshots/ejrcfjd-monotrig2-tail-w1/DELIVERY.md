# DELIVERY — lane `ejrcfjd-monotrig2-tail-w1`（monotrig2 尾波 5 件修复）

日期：2026-10-31。工作文件：`/tmp/la35split/lane_tail/LA35Sfx.lean`（stack31n 后段 + `import LA35Pre`）。
结果：**尾波 5 件零错误、零 sorry；两件 public 槽件 axioms = 标准三**。≥4740 行区域零 error。

## 验收实测（最终 probe.log 逐字行）

```
'Kepler.Text.HNOWRAP_OF_KCHMAMG_p35' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.monoHalfPos_p35' depends on axioms: [propext, choice, Quot.sound]
```

其余 #print：`monoStepRender0_p35`、`w4pNowrapOfRendered_p35` = 标准三；`kchAzimQuad_p35`
= 含 sorryAx（Pre 区上游既有，非本波，仅诊断输出、非 error）。

剩余 error 仅 2 个，均为编排者预告的预期错误：`186:4`（KCHMAMG `show` 模式，另一车道）
与 `239:52`（KCHMAMG whnf 400k 保险丝烧穿，另一车道）。探针进程 EXIT=1 仅由这两处产生。

零 `sorry`/`admit`/`native_decide`（已 grep 验证 ≥4740 区域）。无 `open Classical`。

## 陈述冻结情况

- `HNOWRAP_OF_KCHMAMG_p35`、`monoHalfPos_p35`、`monoSinHalf_p35`、`monoSinHalfNeg_p35`、
  `monoNotCollE_p35` 五件陈述**逐字未动**；`hPex` 的 ∃-谓词（须与 `kchAzimCycleEps_p35`
  的 ε-规格逐字对齐）也**逐字未动**。全部改动都在 `have` 内部证明与死行删除。
- 例外说明（非本车道改动）：hunk `@@ -212 +212` 的
  `maxHeartbeats 30000000 → 400000` 是**车道 setup 预置的保险丝**（lane_tail 副本在本车道
  第一次编辑前即为 400k；未触碰的主副本 `/tmp/la35split/LA35Sfx.lean` 仍为 30000000 可证），
  正是它造成预期错误 239。按交付规范保留该 hunk 并如实记账。
- 删除两行死内容：(1) 原 5004 行 `rw [hrho] at hlt'`（`hlt'` 不存在的笔误死行，其功能与
  下一行 `rw [hrho] at hmin1` 重复）；(2) 原 5020 行
  `#print axioms Kepler.Text.KCHMAMG_thm_p35`（该常量在本 split 的 import 闭包中不存在，
  #print 必报 unknown constant，删除以满足 ≥4740 零 error；该件的编译由另一车道负责）。

## 逐错修法（原 ORCH-31n 清单 17 错 + 修复过程暴露的隐藏错）

| 位置 | 错 | 修法 |
|---|---|---|
| 4759 | `le_or_lt` 不存在 | → `le_or_gt`（本版名，方向同为 `a ≤ b ∨ b < a`） |
| 4771/4938 | `lt_or_le` 不存在 | → `lt_or_ge`（`a < b ∨ b ≤ a`） |
| 4873 | `lt_of_succ_lt` 不存在 | → `Nat.lt_of_succ_lt`（core，`succ n < m → n < m` 与 `i+1<k` 可统一） |
| 4796 | `sub_eq_zero.mp hc` 类型不符 | hc 为 `z - 0 = 0 • (e - 0)`，改 `rw [hc0, zero_smul, sub_zero] at hc; exact hz0 hc` |
| 4811/4827 | hcoe unsolved goals | 原 rw 链缺 coe-减-零三步，补 `kchCoeSub_p35, kchCoeZero_p35, sub_zero` ×2 |
| 4816/4832 | `← kchCoeSub_p35 z 0` 找不到模式 | 目标无减法项。新增 `hzc`（`↑z = s•↑v0 + t•↑b`，经 `←hcoe` + coe 链）与 `hdcs`（`(e×v0)⬝ᵥ↑v0 = 0`，Mathlib 版 `dot_cross_self e v0` 是 `w⬝ᵥv⨯₃w` 形，须先 `dotProduct_comm`）；hdot 改 `rw [hzc, dotProduct_add, dotProduct_smul×2, hdcs]; ring` |
| 4822 | nlinarith 失败（三重乘积 T·t·X 超 pairwise 乘积范围） | 正支确定性闭合 `exact mul_pos hT (mul_pos ht hs0)` |
| 4837 | nlinarith 失败（同型） | 两段式：先 `nlinarith` 供二次积 `t·X < 0`（证 h2），再 `nlinarith` 以 hT·h2 闭合 `T·(t·X) < 0` |
| 4902 | `rw [h] at heperp` 找不到模式 | heperp 不含 p.1；改为先取 `hd0 := heperp p.1 (hAVA hv0V)`（e⬝p.1=0）再 `rw [h] at hd0` 得 e⬝e=0 矛盾 |
| 4934 | hgate.1 套 hvecy 类型不符 | 槽位错配：`.1` 一直绑定的是 x 侧（hncx）。拆成 `hgateY`（z:=y，hez 槽给 hncy）与 `hgateX`（z:=x，给 hncx）两次调用，`.1` 用于 y、`.2` 用于 x |
| 4772 | `sin_nonneg … ha0 h` 类型不符 | `h : α < π`，槽要 `≤`：`h.le`；该支改 `linarith [sin_nonneg … ha0 h.le]`（原 `absurd … (ne_of_gt hs)` 本身类型不符，隐藏错） |
| 4774 | `rw [hEq]` 找不到 π | `eq_or_lt_of_le` 给 `hEq : π = α`（方向与假设相反），改 `rw [← hEq, Real.sin_pi] at hs; linarith`（用 sin π = 0 排除 α = π 支；隐藏错：原 `exact h` 想用 `π ≤ α` 证 `π < α`，本就证不了） |
| 4946 | `hperp` 未定义 | 笔误 → `heperp`；且 heperp 给的是 `e⬝y`，加 `dotProduct_comm`；同因补 `yne : y ≠ e`（affGt_pair_iff 的 hx1 槽要 y ≠ e，原处给的 hv0/hp1e 是 p.1 的，恰与 x-槽=p.1 相配，无错） |
| 4953 | hexp 链隐藏错（原 `dotProduct_comm` 把和移到右侧致系数错配）+ 本版 `smul_dotProduct` 是 `x • (v⬝ᵥw)` 形 | 重排为 `rw [hye, kchCoeAdd_p35, kchCoeSmul_p35, kchCoeSmul_p35, add_dotProduct, smul_dotProduct, smul_eq_mul, smul_dotProduct, smul_eq_mul, kchCoeSub_p35, kchCoeZero_p35, sub_zero, …×2]`（`add_dotProduct` 本版必需；`smul_eq_mul` 收 •→*） |
| 4958 | `rw [hexp, hdot]` 方向反 | 目标是 hexp 的 RHS，改 `rw [← hexp, kchCoeSub_p35, kchCoeZero_p35, sub_zero]; exact hdot` |
| 4960 | `zero_mul` 找不到（`cc * 0` 在右）| → `mul_zero`，并补 `zero_add`（隐藏错：原链残 `0 + hh·X` 过不了 mul_eq_zero） |
| 4969/4971 | `inv_mul_cancel₀ hty` 类型不符；`div_eq_inv_mul` 层次不符 | → `(ne_of_gt hty)`；末链改 `rw [hinv, smul_smul, mul_comm, div_eq_mul_inv]`（补 `smul_smul`，`div_eq_inv_mul` → `div_eq_mul_inv`） |
| 4967 | `module` tactic 失败（归约出 `t = 0` 残差） | 改纯重排：`rw [sub_smul, h1]; abel` |
| 4993 | `hamin ⟨q, hq', hqx'⟩` 三元组错置 | `hamin : ∀ j, j ∈ S → …`，改 `hamin q ⟨hq', hqx'⟩`（S 内命题为 And，二元组） |
| 4980/4983/5001 | `hvx1 (eq.symm)` 给等式、需 Collinear3 | 用 `collinear3_pair_right (v0:=0) (v1:=p.1) (x:=x) h.symm` |
| 5027 | hPex tie-break 支 `le_rfl` 假（投影范数不等式并非 azim-极小性所给） | 真二段极小化：先对 azim 在 S₁ 取极小 `a`（原 obtain 不动），再对 `{z ∈ S₁ | azim z = azim a}` 对 `‖projection (z-0) (e-0)‖` 用 `Set.exists_min_image` 取 `b`，以 b 充当 ε-见证（谓词逐字不变，`Classical.epsilon_spec` + `rw [hqx.1]` 链不受影响） |
| 5007-5017 | 尾段顺序依赖 + `exact absurd (by linarith) (by linarith)` 无从定型 | `hadd` 提前（`hynx` 需要 `azim 0 e y x` 与 α 的关系）；`azimAddTriple_p35` 结论为 `α_x = α_y + C`，hynx/hvnx 用纯 `linarith`；末行 `absurd …` → `linarith`（hmin1+hd2+hd1+hadd+haypos 纯线性矛盾） |

## 探针与调用记账（诚实口径）

- 探针：4 轮，全部串行（协议命令逐字），每轮 2–5 分钟。轮次错误计数：22 → 5 → 1 → 0（≥4740 区域）。
- 工具调用自报：实际约 45 次；按编排者 2× 口径 ≈ **90**（上限 110 内）。
- 主仓 tracked 零改动；未用任何 `lake` 子命令；未触碰 `LA35Pre.*`、`LA35Sfx.ORIG.lean`、
  主 `/tmp/la35split/LA35Sfx.lean`、其他 `lane_*` 目录（以上均有 mtime/内容验证）。

## 交付物

- `kit-monotrig2-tail.diff`（10 hunk：1 个 setup 预置保险丝 hunk @212 + 9 个全部位于 4756–5030）
- `probe.log`（最终轮全量输出）
- 本文件。
