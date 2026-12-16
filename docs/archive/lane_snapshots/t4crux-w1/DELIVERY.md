# DELIVERY — t4crux-w1（`ineq_5691615370_asym` 真证，LA38）

车道：`t4crux-w1`（lean 车道）。基线 HEAD：`d167e0c0`（2026-11-13 接手时）。
任务：LA38:3161 `ineq_5691615370_asym`（SORRY，OCBICBY_p22 的 empty_4T2 卡点）。
（交收时 HEAD 已行至 `71b141f3`，`git diff d167e0c0 71b141f3` 对 LA38/LA22 为空，
patch 对新 HEAD 同样 `git apply --check` PASS。）

## 0. 判词

**GO（已交付、已验证）**：`ineq_5691615370_asym` 真证落盘（**−1 sorry**），LA38 直编
**0 error**，`#print axioms Kepler.Text.ineq_5691615370_asym` =
**`[propext, Classical.choice, Quot.sound]`**（零 `sorryAx`、零新增 `native_decide`）。

## 1. 关键路线修正（对 emptykit-3 wave2 附录 A/C 的勘误——必读）

wave2 判断"hrot 是真难点、需 crux 非线性引理（nlinarith 2–4 编）"。**本车道深勘后判该评估有误**，实际路线干净得多：

1. **HOL 原版（terminal.hl:2797-2834）根本不碰非线性 crux**。它 = hrot（纯几何对称）
   + hmax（registry `5691615370` + WLOG 序）。
2. **crux 确实存在但可整个绕过**：直接分析表明目标析取式在箱体上是**恒真式**——
   12 槽级联后，若全界成立（y1=y4=3、y2,y3,y5,y6∈[2,2.52]），需要
   `deltaX(9,y2²,y3²,9,y5²,y6²) < 0 ∨ Σ>8.472`，这正是紧的 `4+2√5 > 8.472` 四边形
   周长事实（数值 max δ≈−0.036 在 σ=8.472；δ=0 恰在 (2,√5,2,√5)，σ=4+2√5≈8.47214）。
   但 **HOL 不走这条路**：它用 WLOG 把序理顺后消费 registry（registry 自带
   `y2<y3 ∨ y2<y5 ∨ y2<y6 ∨ y3<y6` 四个额外严格序析取，WLOG 序恰好全杀）。
3. **Lean 侧执行（本 patch）**：不用 `REAL_WLOG_SQUARE2_LEMMA`（它的 rot
   `(a,b,c,d,e,f)→(b,c,d,a,f,e)` 是**非几何**置换，会把 3-槽/2-槽变量打乱，导致
   wave2 的 grind 卡死）。改用**几何 D4 群**（四边形对称：四角轮换 + 对角 swap），
   其作用是 `delta_y` 的纯多项式恒等式（`ring` 可证）且保 slot 结构。手工 WLOG
   排序（四边取 max 置于 y2 槽、再调 y3≥y6），在排序态下 registry 的四个序析取全被
   前提否定，`linarith` 杀之即得。

**结论**：给下一车道的 message——empty_4T2 的难点件已通； quad 其余件（4T3/4T4/4T5）
的 ineq 侧再无阻塞（本条已证，可直接 taustar_taum + registry 9563139965 d/e/f 消费）。
若还有人想直证 crux（不推荐）：它是紧的 `4+2√5>8.472`，需 nlinarith 高次
hints 或 SOS，已不是必经路。

## 2. 本 patch 改动（`patch.diff`，仅 1 文件 LA38，+237/−2）

- **−1 sorry**：`ineq_5691615370_asym` 真证。删除面 = 1 条 sorry + 旧 1 行 docstring
  （改扩写为多行 docstring；定理陈述**逐字未动**，SF 通道无需）。
- **+7 条 private delta_y 恒等式**（`deltaY_quadRot_p38`（r）、`_quadRotSq_p38`（r²）、
  `_quadRotCu_p38`（r³）、`_diagSwap_p38`（s）、`_sideSwap23_p38`（swap23）、
  `_rotSqSwap_p38`（s∘r²）、`_rotSwap_p38`（s∘r））：全部
  `by simp only [deltaY, deltaX]; ring`（Cayley–Menger 多项式恒等式；已用 sympy 与
  2 万随机样本双验）。
- 证明体：registry 消费 `h "5691615370" (by simp [mainNonlinearTerminalV11Ids_t11])`
  → `unfold mainEstimate_5691615370`；12 槽 `rcases lt_or_ge` 级联；`hreg`（排序态
  registry，四个序析取 `exfalso; linarith` 杀）；`ineq_expand`（`grind` 把短结论嵌回
  12 槽大析取）；**显式嵌套 by_cases** 的 8 支 17 叶 WLOG 排序树（每叶
  `rw [← 恒等式, ← 求和形] at h` 把 hreg 输出换回 y1..y6 形再 `ineq_expand`）。

## 3. 验证（Evidence 见 logs/）

1. `nice -n 19 lake env lean /tmp/t4crux-w1/b/lean/Kepler/Text/LocalAuto38.lean`
   → **RC=0、0 error**（warning 均为文件既有 sorry/linter，与本件无关；
   `logs/build_la38_1.log`）。**error 计数 0 与 axioms 双检**（§7.1-14 纪律）。
2. `#print axioms`（probe38.lean = 工作文件尾追加 `#print`，logs/probe38.lean）：
   `[propext, Classical.choice, Quot.sound]`。
3. **装池**：`.lake/build/lib/lean/Kepler/Text/LocalAuto38.olean` 已更新为本车道产物
   （旧 olean 备份 `b/LocalAuto38.olean.orig`，新 olean `b/LocalAuto38.olean.new`）。
   直编单进程 `lean -o`（lake env 因 root 检查拒绝池外源文件，按岛协议从 /tmp 中性地
   直编）。装池后 `import Kepler.Text.LocalAuto38` 探针（logs/probe_import.lean）复跑
   `#print axioms` = 标准三，模块名/池一致性确认。
4. `git apply --check`：PASS；`patch -p1` round-trip 与 b/LocalAuto38.final 逐字节同。
5. 主仓 tracked 零改动（AGENTS.md / pq 的未 commit 改动系编排者既有，本车道未碰）。

## 4. 根面 md5（交接给编排者闸）

硬闸要求根面 md5 = `246e952cde4498a802ca0aabe6842d79`。本车道**未跑全树构建**
（AGENTS §3/§4：lane 禁裸 lake build / auto_gate；且 Final 依赖全链重编属编排者闸）。
**保形论证**：本改动只新增一条定理、其 axioms ⊆ 标准三；LA38 仍有大量既有
sorry（tau_x_tau_residual_x_general、OWZLKVY4、quad_4680581274_* 等），根面锥内
`sorryAx` 条目不因本件 −1 而消失 ⇒ 根面集合不变 ⇒ md5 不变。编排者跑
`#print axioms Kepler.the_kepler_conjecture_e2e` 应得同 md5；装池已就位，可直接验。

## 5. 机械雷区备忘（本车道实烧过的轮次）

1. **`by_cases` 只作用于第一个目标**（不会广播到全部目标）！三个顺序 by_cases 得到
   的是 4 目标链而非 8 目标树。多变量 WLOG 排序树**必须显式嵌套**（每个 by_cases 紧跟
   其两个 bullet）。本车道第一版顺序 by_cases + 8 bullet 全部错位（h62 在 G3 上下文
   里凭空消失、bullet 报 "No goals"）。
2. `le_or_lt` 在本树 Mathlib 版本**不存在**（unknown identifier）；用 `le_total`
   （两支均 ≤）+ `not_le.mp` 取严格版。
3. 交换情形的 hreg 结论与目标的 **slot 析取句错位**（hreg 按重排 tuple 的槽序给槽
   析取）。正解：hreg 给**短结论**（`delta_y<0 ∨ Σ>8.472`），`rw [← 恒等式,
   show 重排和 = 原和 from by ring] at h` 换回 y1..y6 形，再用 `grind` 的
   `ineq_expand` 嵌回 12 槽大析取（勿手写 12 层 Or.inr）。
4. `lake env lean` 拒绝编译仓库根目录之外的源文件（root 检查）；从 /tmp 中性地
   `LEAN_PATH=… lean -o …` 直编则放行（岛协议同款）。
5. registry 字面量三态照旧（本件 registry `5691615370` 全用 `3.0`/`2`/`2.52`，
   与目标陈述一致，可直接喂，无需 norm_num 洗——与 wave1 部分 2.0 形不同）。

## 6. 加分项（empty_4T2 本体，LA22）

未做。主件已耗本波全部预算；4T2 本体（LA22）需 quad skeleton
（quad_lemma → 正性 16 格扫描 → vv_periodic → quad_split → tau3_taum_40×4 →
registry 9563139965 d/e/f + delta_pos），估 150–350 行，建议另开车道。
（wave2 说"桥已全绿"，本件 ineq 侧已通，4T2 已无卡点。）

## 7. 产物清单

- `patch.diff`（+237/−2，LA38）
- `b/LocalAuto38.final`（= 工作文件，可编译态）
- `b/LocalAuto38.olean.new` / `b/LocalAuto38.olean.orig`（装池产物 + 备份）
- `b/LocalAuto38.lean.start`（起点）
- `logs/`（build_la38_1.log、pool_install4.log、probe38.lean、probe_import.lean、
  probe2.lean=全结构探针、LocalAuto38.ineq-attempt 不在此——本车道未用 wave2 残卷，
  路线已改）
