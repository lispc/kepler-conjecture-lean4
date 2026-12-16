# TSKAJXY_034 W5 交付书（解析半波：`TSKAJXY_DERIVED4` 四件套移植）

日期：2026-10-23。工作区 /tmp/p4pC（APFS clone）。车道文件唯一：
`lean/Kepler/Text/PackingAuto21.lean`。

## 0. 开波核对与门检

- 开波 md5 `e219e603ec15efd0cd5b6ba0932f7194`（11,777? 行——实为 10,777 行，
  W1-W4 态）——与编排者给定一致，未停波开工。
- 收波 md5 `0a3959ab84c18798cd7b85856c6eff94`（11,562 行，**纯追加 785 行，
  0 删改**；`diff 开波副本 新文件` 删行计数 = 0，两个纯添加 hunk =
  `10775a10776,10978` + `10776a10980,11561`）。
- 新增区块（10776-11562 行；`namespace TSKAJXY034W5` @10822，
  `end TSKAJXY034W5` @11559）内 `sorry`/`admit`/`native_decide` 子串计数 = 0
  （含注释；头注一处说明文字初版含禁词，已改写为 "No gap is closed by an
  axiom or an unproved stub"）。
- :4166-4168（`TSKAJXY_034` 的 NEEDS 注释 + sorry）**原样未动**。
- 未做任何 git 操作；编译一律
  `source /tmp/kepler_build_lock.sh && cd /tmp/p4pC/lean && lock_build nice -n 19
  lake …`（锁脚本与 cd 同命令行）。

## 1. 使命结论（先读）

**`cell4_from_ineq_thm : tsk_bank → cell4_from_ineq` 本波不可闭**——不是
机械缺口，而是**一个卡桥外部锚 + 一个疑似假陈述**（均为如实入档、不为缺口
立 sorry）。锚以上的全链（HOL 四件套的全部可移植内容）本波已 100% 落地并
编译，收官件为

```
TSKAJXY034W5.p21k_cell4_from_ineq_of_euler :
  p21k_euler_anchor → p21k_glsa_correct → tsk_bank → TSKAJXY034W3.cell4_from_ineq
```

axiom 面 = 标准三（两前提为显式假设，不产生公理面污染）。

### 1.1 卡桥外部锚：全泛型 Euler 立体角定理（`p21k_euler_anchor`）

`gamma4fgcy_div_sqrtdelta`（merge_ineq.hl:1160）把 `gamma4fgcy` 化到
`sqrt(delta_x) × GXSA 内核`，其四条 `sol_y` 项的桥梁 = merge_ineq.hl:841
`sol_x_sol_euler_x`（**Euler 四面体顶点立体角闭式**，背书 =
`Euler_main_theorem.EULER_TRIANGLE`，euler_main_theorem.hl:514；Flyspeck 侧
证明链经 euler_complement.hl + euler_multivariate.hl，合计 ~4,500 行
W-乘积/实区间机器）。树内现况：仅有 W2a EULER 车道的
`(u²,v²,2,2,2,w²)`-钉死特化（`mi_p21e_euler` + `mi_p21e_sol_bridge`，即
3 胞切片），六元泛型全无。故锚以显式假设

```
p21k_euler_anchor : ∀ x1..x6, 0 < x1 → 0 < upsX×3 → 0 < eulerAX → 0 < deltaX →
  solX x1..x6 = sqrt(deltaX x1..x6) * solEulerXDivSqrtdelta x1..x6
```

（= hol:841 + hol:1060 `sol_x_sol_x_sqrtdelta` 的合并形）贯穿全件。**当
Euler 泛型移植落地，收口为一行**（见 §5）。

### 1.2 疑似假陈述：`bank_TSKAJXYGXSA`（PA21:267）符号转录缺陷（SF 通道）

HOL 原文（ineq.hl:359）：

```
1/12 - ( (2*mm1/pi)*(4 条 sol_euler_x_div_sqrtdelta 之和)
       - (8*mm2/pi)*(4 条 ldih_x_div_sqrtdelta_posbranch 之和) ) >= 0
```

ldih 块在**内括号里**（分配后 = `1/12 - (2mm1/π)·Σsol + (8mm2/π)·Σldih`）。
树内 `bank_TSKAJXYGXSA`（PA21:272-282）转录成

```
1 / 12 - (2 * mm1 / Real.pi) * (Σsol) - (8 * mm2 / Real.pi) * (Σldih) ≥ 0
```

**ldih 块符号翻转**。佐证：(a) gamma4fgcy 展开的真值形（vol_y − vol4f）
分配后 ldih 为加；(b) 3 胞先例 `mi_gamma3fXDivSqrtdelta_unfold`（PA21）
同形括号、ldih 为加。statements 冻结 ⇒ 本波不改 `bank_TSKAJXYGXSA`，以
HOL 忠实叶 `p21k_glsa_correct`（显式前提，含缺陷记录 docstring）替代其
消费位。**带清除需 SF 立项**（改一行符号 + 全体消费者核对）。

## 2. 填证清单（本波新件，全在 `namespace TSKAJXY034W5`，10776-11559 行）

| 行 | 件名 | 可见性 | 内容 |
|---|---|---|---|
| 10828 | `p21k_lmfun_big`/`p21k_lmfun_small` | private | hol lmfun0/lmfun_lfun（Nonlinear_lemma.hl:753-771） |
| 10842 | `p21k_sq_mono`/`p21k_sq_mono2` | private | 平方单调（`*` 形与 `^2` 形） |
| 10856 | `p21k_upsX_swap/rot/rot'` | private | upsX 三元置换环核 |
| 10864 | `p21k_upsX_pos` | private | hol `ups_x_pos24`（merge_ineq.hl:651，Heron 因式分解） |
| 10873 | `p21k_sqrt8_lt_four` | private | √8 < 4（ups 槽位用） |
| 10882-10906 | `p21k_deltaX_S2/S3/S4/U2/U3/U6` | private | deltaX 在 6 个桥形状的置换环核（S2 兼 U6） |
| 10915 | `p21k_eulerAX_e13`/`p21k_eulerAX_rot2` | private | eulerA_x 的 (1 3)(4 6) 交换与 rotate2 环核（hol:1438 放电对应物） |
| 10908 | `p21k_solX_c` | private | sol_x 三循环（纯和项置换） |
| 10926 | `p21k_dihY_sqrt`/`p21k_solY_sqrt` | private | √ 重标桥（dihY/solY at √· → dihXf/solX） |
| 10950 | **`p21k_dih_bridge`** | private | **hol:920 `dih_x_dih_x_div_sqrtdelta_posbranch` 全泛型**（由 W2a `mi_p21e_dih_atn`+`mi_p21e_dihalg` 装配） |
| 10973 | **`p21k_euler_anchor`** | **public def** | §1.1 外部锚（唯一记录缺口） |
| 10991 | **`p21k_glsa_correct`** | **public def** | §1.2 HOL 忠实 GXSA 叶 |
| 11016 | **`p21k_gamma4fgcy_div_sqrtdelta`** | private | **hol:1160-1233 全恒等式**（模锚）：四 sol 项经锚（solX 三循环预重写落到 identity/rotate6/rotate5/rotate4 形）、六 dihY 项经泛型 dih 桥（槽 1/4 被 lmfun0 杀）、lmfun 分支分析 |
| 11116 | **`p21k_tsk_lemma1`** | private | **hol:1383-1457** 窄盒面：GXSA（经修正叶）+ delta_x4/eulerA 各四置换实例（含 hol:1425/1438 的环核改写）+ ups_x_pos24 + 盒算术 |
| 11242-11356 | `p21k_P` + `p21k_P_sym12/23/03/rev` | private | 包 P（= cell4_from_ineq 逐字逐槽）+ 四不变 Iff（rev 由群词 sym12 sym23 sym03 sym23 sym12 导出，即 hol REAL_WLOG_SIMPLEX_SYM） |
| 11359-11515 | **`p21k_wlog`** + **`p21k_ordered_core`** | private | **hol:1468-1553 六元 WLOG**（两级 max 论证，key2/key1）+ **hol:1606-1809 CRIT/BRANCH 区间 bash 全树**（W3 二分引擎 + TADIAMB/RIBCYXU 对/IYOUOBF 对/WKGUESB/XLLIPLS/tsk_lemma1 十叶全覆盖，序化尾全被序关系杀死） |
| 11539 | **`p21k_cell4_from_ineq_of_euler`** | **public 收官件** | `p21k_euler_anchor → p21k_glsa_correct → tsk_bank → TSKAJXY034W3.cell4_from_ineq` |
| 11553-11557 | 5 条 `#print axioms` | 审计探针 | 收官件 + 四关键件 axiom 面钉进构建日志 |

## 3. 三分类统计

| 类 | 件数 | 明细 |
|---|---|---|
| 真闭（axiom 面标准三） | 22 | 收官件 + gamma4fgcy_div_sqrtdelta + tsk_lemma1 + dih 桥 + WLOG + 四 Iff + ordered_core + 全部环核/桥/盒算术件（构建日志探针 5 枚全 [propext, choice, Quot.sound]） |
| 卡桥外部锚 | 1 | `p21k_euler_anchor`（§1.1；Flyspeck euler_main_theorem 链 ~4.5k 行，树内只有 (2,2,2) 钉死特化） |
| 疑似假陈述 | 1 | `bank_TSKAJXYGXSA` ldih 块符号翻转（§1.2；SF 通道，本波以 `p21k_glsa_correct` 显式前提绕行） |

本波新增 0 个 sorry/admit/native_decide；未为任何缺口立 sorry。
树内 sorry 总数不变（仍 :4168 一枚，收编波收口位）。

## 4. 施工雷区（本波新雷，供 §6 采纳）

1. **`obtain ⟨…⟩ := h` 会消耗 h**：ordered_core 内 `obtain ⟨…⟩ := hbank`
   之后 `hbank` 即不可引用（"Unknown identifier"）——用 `obtain ⟨…⟩ :=
   id hbank`（id 技巧）保住原假设，或把消费件 hoist 到 obtain 之前。
2. **未实例化的置换核不可作 rw 模式**：`rw [p21k_deltaX_S2]`（全变量
   LHS）会反向匹配恒等形 `deltaX x1..x6` 并把它改写成置换形——必须显式
   实例化 `rw [p21k_deltaX_S2 x1 x2 x3 x4 x5 x6]`；同一具体形状的两个核
   （S2 与 U6）只需 rw 一次（第二次必失败）。
3. **`(2.8 : ℝ) ^ 2` 与 `2.8 * 2.8` 在 Real 上非默认可退化相等**：bank 槽
   位是 `^2` 形——用 `p21k_sq_mono2`（sq_le_sq' 直接产 `^2`）+ `show x ^ 2
   = x * y * 1`-类 ring 桥，勿赌 `exact` 的 defeq。
4. **rcases `with rfl` 会消去变量**：Finset-max 分支里 `with rfl` 把
   被代入变量从上下文清除，后续脚本引用即 unknown——改用 `with hm' | hm`
   + `rw [hm'] at hle`（只 rw 假设，不 rw ⊢——目标无 m 时 rw-at-⊢ 报错）。
5. **`Finset.le_max'` 首个显式参数是 Finset**：写 `Finset.le_max' _ x hx`。
6. **W3 二分核 `p21i_not_critEdgeY_dichotomy` 首析取 = ≤ 2h-**：分支内容
   按析取序对号入座（本波 TADIAMB 角曾错放进小侧 bullet）。
7. **vol4f 第 5 个二面项** `(y5,y1,y6,y2,y4,y3)` 与 GXSA 的 rotate5 形
   `(x5,x3,x4,x2,x6,x1)` 差一个 `dihY_symB`（sf-形）面交换——W3
   `p21i_dihY_symB` 在 √ 参数级先重写再过 √ 桥。
8. 沿用 W1-W4：宽格式错误 grep（`(^|[ :])error`，覆盖
   `error(lean.unknownIdentifier):` 形）、锁与 cd 同命令行、`le_or_lt`
   本 Mathlib 无（用 `le_total`/`le_or_gt`）。

## 5. 给收编波的接线笔记（精确配方，已在本克隆临时验证后回滚）

本波实际可验证的消费配方（锚未清形态，**已编译通过并回滚**）：

```lean
theorem TSKAJXY_034_flip_test (hyp : tsk_hyp_new) (hE : TSKAJXY034W5.p21k_euler_anchor)
    (hg : TSKAJXY034W5.p21k_glsa_correct) : TSKAJXY_statement_special_case :=
  fun V X hs hp hm h12 hcrit =>
    TSKAJXY034W4.p21j_tskajxy034 hyp
      (TSKAJXY034W5.p21k_cell4_from_ineq_of_euler hE hg hyp.2.2) V X hs hp hm h12 hcrit
```

验证记录：exit 0；axiom 面 = [propext, sorryAx, choice, Quot.sound]，
sorryAx 为 W4 已记录的双 PA20 巨件既载带（`gammaX_gamm4fgcy` +
`gammaX_gamma3f`），非本波新增。测试块已删除，交付树只含 §1-§12。

**收编波两步走**：
1. Euler 泛型移植落地（产出 `hE : p21k_euler_anchor` 的真证明）+ GXSA 符号
   修复（产出 `hg : p21k_glsa_correct` 的真证明）后，将二者作为显式前提
   上提或以同陈述真定理替换；
2. `:4168` 翻除 = W4 §5 配方的一行变体：
   `exact TSKAJXY034W4.p21j_tskajxy034 hyp (p21k_cell4_from_ineq_of_euler hE hg hyp.2.2)`
   （`hyp.2.2 : tsk_hyp` 定义展开即 `tsk_bank`，PA21:967）。

## 6. 终验记录

- `lake env lean Kepler/Text/PackingAuto21.lean`：exit 0，
  `grep -E '(^|[ :])error'` = 0（/tmp/w5_r29.log）；W5 区块 warning = 0。
- 锁内 `lake build Kepler.Text.PackingAuto21`：**PASS** —— 自然退出
  BUILD_EXIT=0，`Build completed successfully (8710 jobs)`，0 error
  （/tmp/w5_lockbuild.log）。
- axiom 审计（构建日志 PA21:11553-11557 内联）：
  - `p21k_cell4_from_ineq_of_euler`：[propext, choice, Quot.sound]；
  - `p21k_gamma4fgcy_div_sqrtdelta` / `p21k_tsk_lemma1` /
    `p21k_dih_bridge` / `p21k_wlog`：同标准三；
  - 树内唯一 `declaration uses sorry` = :4166（TSKAJXY_034，收编位）。
- 翻除配方临时验证：exit 0（/tmp/w5_r28.log），已回滚（交付树无测试块）。

## 7. 陈述问题清单（只记录，不修——SF 通道）

1. `bank_TSKAJXYGXSA` ldih 块符号翻转（§1.2，PA21:267）——**TSKAJXY 收口的
   第二债务入口**；修复 = 一行符号 + 消费者核对。
2. `p21k_euler_anchor` = 全泛型 Euler 立体角定理（§1.1）——**第一债务入
   口**；建议独立立项（Euler 泛型车道），W2a 的 W-乘积方法与 atn2/matan 核
   已备，缺的是六元符号分析（Flyspeck 用实区间 bash）。
3. W3 交付书 §3.3 的预言（"GXSA 经 gamma4fgcy_div_sqrtdelta 消费，不直接进
   区间 bash"）本波证实，且补充：GXSA 的消费前提是其 **HOL 忠实符号形**
   （p21k_glsa_correct），树内 bank 形不可用。
