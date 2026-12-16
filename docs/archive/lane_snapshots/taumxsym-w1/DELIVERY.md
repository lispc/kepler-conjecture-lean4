# DELIVERY — lane taumxsym-w1：tau_x 套件顺手双件（DEF-FIX tauxkit-realify `7beae732` 解锁波）

日期：2026-11-14。状态：**COMPLETE**（两件全绿，零 PARTIAL）。

## 0. 交付物

- `patch.diff` — 单文件 `lean/Kepler/Text/LocalAuto38.lean`，+37/−6（净 +31 行，预算 ≤150）。
  相对 HEAD `c895e02`（LA38 面 `5b56bcc1`，与开工/交付前 `git log --oneline -3` 核对一致）。
  `git apply --check` **PASS**。
- `logs/build_main.log` — 主文件副本编译：RC=0、**error 计数 0**、12.2 s。
- `logs/build_probe.log` — 拼接探针副本（仅 /tmp，主文件尾零 `#print`）：RC=0、error 0。
- 主仓 tracked 零改动（交付前 `git status --porcelain` 0 行）。

## 1. 闭件（陈述逐字节未动；各删 1 条 sorry，净 sorry −2：LA38 41→39）

| 件 | 位置 | HOL 锚 | 路线（章程 §3.1） | axioms 探针 |
|---|---|---|---|---|
| `Kepler.Text.taum_taum_x` | LA38:397（原 396） | terminal.hl:169 | C3 行：`taum_123` 形 + `sqrtxx` | `[propext, Classical.choice, Quot.sound]` ✓ |
| `Kepler.Text.taum_x_sym` | LA38:3796（原 3787） | terminal.hl:3752 | C6 行：`dih_y_sym` | `[propext, Classical.choice, Quot.sound]` ✓ |

探针输出原文（build_probe.log 尾部）：

```
'Kepler.Text.taum_taum_x' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.taum_x_sym' depends on axioms: [propext, choice, Quot.sound]
```

## 2. 证明要点（与 HOL 原版同路线）

**`taum_taum_x`**：HOL 版 = REWRITE[y_of_x; taum_x; rhazim_x; rhazim2_x; rhazim3_x] + REWRITE[taum_123] + ASM_SIMP[sqrtxx]。
Lean 形：6 条 `Real.sqrt_mul_self hᵢ`（= HOL `sqrtxx`：`0 ≤ y ⇒ √(y·y) = y`）+
`unfold taum solY lnazim yOfX taumXP38 taumX_t11 rhazim2_t11 rotate3_t11 node2Y_t11 rhazim_t11 rhoICD_t11`
（unfold 序 **自底向上**：组合子 `rhazim2_t11`/`rotate3_t11`/`node2Y_t11` 先于其函数实参 `rhazim_t11`，
否则 `unfold` 单遍处理后生实参不被回溯展开——首轮实烧教训，见 §5）+ `rw [e1..e6]` + `ring`
（= HOL `taum_123` 的线形恒等式：`solY·(1+c) − c·Σ lyᵢ·dihᵢ = Σ(1+c−c·lyᵢ)·dihᵢ − (1+c)·π`，
纯 `ring` 级，无需 HOL 的 `sol_y_123`/`dih_x_sym` 子件）。

**`taum_x_sym`**：HOL 版 = REWRITE 展开 + MESON[dih_y_sym]。Lean 形：`unfold`（同序）+ 三处
`dihY_swap23_p38`（LA38:305 既有 private helper = HOL `Nonlinear_lemma.dih_y_sym`，
`dihY a b c d e g = dihY a c b d g e`）的 `.symm` 实例 + `ring`。
三处槽位对应（swap (2 3)(5 6) 下 LHS 三项分别回到 RHS 的 D1/D3/D2，项序由 ring 交换）。

## 3. 纪律自核

- 零新增 axiom/sorry/admit/native_decide；两闭件 axioms 恰标准三（拼接探针在 /tmp 副本，主文件尾零 `#print`）。
- 禁 lake build/auto_gate/地图仪器；编译全走护栏（`guard_wait` go 后单 lean，1-lean 纪律）。
- 无私 def 改动（§7.1-25 不适用——未动任何既有 def）；`dihY_swap23_p38` 为既有 private helper 只读消费。
- rg 纪律；注释正文无字面「减斜杠」提前闭合对（0 error 已含 lexer 面）。
- 陈述行 `git diff` 零触碰（patch 仅两 hunk，statement 全在 context 行）。

## 4. 验收建议（编排者闸）

- `git apply --check` ✓（已自测）。
- 模块级 `lake build Kepler.Text.LocalAuto38` + 岛协议 + 编排者亲跑
  `#print axioms Kepler.the_kepler_conjecture_e2e`（根面应较基线 sorry −2：锥内 62→60，
  Text 章级 7→5；585 信任基座不动）。
- DEF-FIX 后验：`probe_b` 两目标形（`probe_b_taum_taum_x`/`probe_b_taum_x_sym`）现可用真定理
  `exact` 实例化（形状同一性已由探针 b 预验、本件以真身编译通过再次确认）。

## 5. 实烧记录（供后续车道）

1. **`unfold` 是单遍按序处理**：被 unfold 的 def 作为**实参**出现在尚未展开的组
   合子里时（如 `rotate3_t11 rhazim_t11 …` 中的 `rhazim_t11`），先 unfold 实参会得到
   未 β-约简的 redex，后 unfold 组合子新生成的实参全应用则**不再回溯**——表现为
   「同名列有的展开、有的不展开」。正序 = 组合子在前、叶子 def 殿后
   （本件序：`… rhazim2_t11 rotate3_t11 node2Y_t11 rhazim_t11 rhoICD_t11`）。
2. `node2Y_t11 f y = f y2 y3 y1 y5 y6 y4` 的 5/6 槽是 `(y5 y6) → (sx5 sx6)`，swap 形
   下极易把 hs 方程的 5/6 槽写反（首轮实烧：hs2 槽位 (x4,x5) 写反成 (x5,x4) 的真身，
   `rw` 报 "did not find instance of the pattern"）；拿不准就先 `unfold` 后看 goal 打印
   的槽位再写方程。
3. 后台编译日志勿 `| tail` 吞 RC（pipe 退出码取尾命令）——首轮回合因此拿到假 RC=0；
   改重定向文件后 `echo RC=$?` 才可信。

## 6. 遗留

无。C4（`tau_x_tau_residual_x_general`）/C7（`taud_x_taum_x`）不在本工单范围
（C4 归 W1 线、C7 归 OWZLKVY4 下游线，章程 §3.1）。
