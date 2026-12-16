# Pool C edge-first lane — DELIVERY (2026-10-23)

Lane: `lean/Kepler/Text/PackingAuto18.lean`（PA18 填证:PA18c 波 —
`MCELL2_EDGE_FIRST` + `MCELL3_EDGE_FIRST` 闭合 + `TWO_REARRANGEMENT_LEMMA_ALT`
移植；池 C 根，解锁 PA25 `MCELL4_FULL_WEDGE` → `WEDGE_UNIQUE_CC_CELL` →
`K3_CC_WI_ALT`/`K3_CC_WIM_ALT` 链）。
Work copy: `/tmp/p4pN`（APFS 克隆,主仓 HEAD c59adb32 后继,含今日
PA10/PA12/PA14/PA18 全部更新）。
**工作区基线（开波核对一致）**:PA18 MD5 `e3a1c4238787258f5fe22a7efc768fa8`。
交付文件 MD5 `9e7440c838c5dc12c859fc59fec68c5f`（对照基线 +433/−4;全文
10372 行）。lane 文件唯一:PackingAuto18.lean;无 git 操作。

## 0. 结论摘要

- **两具目标原位闭合,全部 `#print axioms` = 标准三**
  （`[propext, Classical.choice, Quot.sound]`,probe
  `/tmp/probe_axioms_p4pN.lean` 输出留存于本目录 `axioms_probe.log`）:
  1. `MCELL2_EDGE_FIRST`（原位 :5405 区,HOL leaf_cell.hl:3338-3374）;
  2. `MCELL3_EDGE_FIRST`（原位 :5445 区,HOL leaf_cell.hl:3375-?）。
- **锚 ① `TWO_REARRANGEMENT_LEMMA_ALT` 移植落地**（public,陈述照 HOL
  逐前提;池 C 侦察链三具名锚全部清偿:锚 ② RVFXZBU 今日 PA10 真证 ✓、
  锚 ③ QZKSYKG1 今日 PA14 真证 ✓,本波实测二者 axioms 亦标准三）。
- 终验:闸门 `source /tmp/kepler_build_lock.sh && lock_build nice -n 19
  lake build Kepler.Text.PackingAuto18`（/tmp/p4pN/lean 下）**自然退出
  EXIT=0、0 error、Build completed successfully (8707 jobs)**
  （日志 `/tmp/p4pN_gate.log`）。
- 文件裸 sorry 行 **24 → 22（−2,恰为闭合数）**;新增 433 行禁词机检
  （`diff | grep '^>' | grep -inE "sorry|admit|native_decide"`）**0 命中**;
  删除行恰 4 行 = 2 行 bare `  sorry` + 2 行紧邻 NEEDS 纯注释;
  两目标陈述行与基线**字节级一致**（statements 冻结 ✓）。

## 1. 填证清单

### 原位闭合(陈述冻结;删除行 = 恰 2 bare sorry + 2 紧邻 NEEDS)

| 定理 | HOL | 证法摘要 |
|---|---|---|
| `MCELL2_EDGE_FIRST`(:5764 起) | leaf_cell.hl:3338-3374 | `BumpP4.RIJRIED` 反证取 `mcell 2 V ul ≠ ∅`（空 ⇒ 零测 ⇒ edgeX=∅ 撞 he）→ `BumpP4.MCELL2_EDGE`（顶点集收茎）给 `{u,v} = {elV ul 0, elV ul 1}` → `pa18c_pair_eq_cases`（PAIR_EQ_EXPAND 对应物）二择:正序支 witness ul 即结;反序支 witness `leftActionList (Equiv.swap 0 1) ul`——**TWO_REARRANGEMENT 的显式实现子**（尾固定随显式 swap 白拿,这正是抽象存在量词版给不出的）:barV 由 `QZKSYKG1`(k=2) 给、cell 等式由 `RVFXZBU`(i=2) 给、getD 0/1 由 `list4_eq` + `pa18c_leftActionList_swap01` 计算 |
| `MCELL3_EDGE_FIRST`(:5820 起) | leaf_cell.hl:3375-? | `BumpP4.RIJRIED` 取 `¬nullSet (mcell3 V ul)` 与 `mcell 3 V ul ≠ ∅` → `BumpP4.MCELL3_EDGE`（iff 版）给 `u ≠ v` 与 `{u,v} ⊆ setOfList (truncateSimplex 2 ul)` → `BumpP4.SET_OF_LIST_TRUNCATE_2` 收茎三元 → **前置副本** `pa18c_set2_insert1`（canonical 在两目标之间,声明序墙,照既有前缀副本前置做法）取余点 c → `BARV_IMP_LENGTH_EQ_CARD`(PA7)+`list4_eq`+`BumpP4.set_of_list4_explicit` 凑 card4 → **本波主件** `pa18c_leftActionList2ExistsFix` 给尾固定 p（弱 permutes 的 PA15 `LEFT_ACTION_LIST_2_EXISTS` 不带尾固定,而 RVFXZBU/QZKSYKG1 接口必需 `hfix`,故自造）→ witness `leftActionList p ul`:barV 由 `QZKSYKG1`(k=3)、cell 等式由 `RVFXZBU`(i=3)、getD 0/1 由 hlist 改写 |

### 追加件（pa18c_* 区块,前置 :5763 之前;1 public + 19 private）

| 件 | 行 | 备注 |
|---|---|---|
| `pa18c_two_rearrangement_lemma_alt` | :5754 **public** | HOL `TWO_REARRANGEMENT_LEMMA_ALT`(leaf_cell.hl:3104-3112) 忠实移植:packing/saturated/barV/[4] 四前提 + `∃p, permutes p (Icc 0 1) ∧ [u1,u0,u2,u3] = leftActionList p ul`;实现子取显式 `Equiv.swap 0 1`（HL 原证是对 Qzksykg.TWO_REARRANGEMENT_LEMMA 的 MESON 一行,本波直接给构造） |
| `pa18c_pair_eq_cases` | :5414 | HOL `PAIR_EQ_EXPAND` 对应物(两元集合等式二择,含退化元合并支) |
| `pa18c_leftActionList_four` | :5440 | 长度 4 表的 leftActionList 索引展开(p.symm i 读取) |
| `pa18c_leftActionList_swap01/12/02` | :5450/:5464/:5478 | 三枚对换的显式计算件 |
| `pa18c_leftActionList_cycle1/cycle2` | :5493/:5524 | 两枚 3-循环（本版 Mathlib `Equiv.Perm.mul_apply : (f*g) x = f (g x)`,循环方向以此为准） |
| `pa18c_fix_swap01/12/02`、`pa18c_fix_cycle1/cycle2` | :5554-:5579 | 尾固定件(swap01 管 j≥2,余管 j≥3) |
| `pa18c_permutes_of_bounds` | :5581 | 弱 permutes 的核心引理:前两像 ≤ m + 尾固定 ⇒ permutes (Icc 0 m)（单射性杀野像支:hfix(p x) 给 p x = x 撞下界） |
| `pa18c_permutes_swap01` | :5605 | swap01 的 permutes (Icc 0 1) 实例 |
| `pa18c_ncard_pair_le`、`pa18c_card3_of_distinct`、`pa18c_card4_distinct3` | :5608/:5613/:5624 | 基数-相异性小件（card4 ⇒ 前三点两两异,card3 构造,ncard≤2） |
| `pa18c_leftActionList2ExistsFix` | :5661 | **主件**:六案分派(refl/swap01/swap12/swap02/两循环),每案给 permutes (Icc 0 2) + 尾固定 + 表等式;对照 PA15 `LEFT_ACTION_LIST_2_EXISTS`(其存在 p 无尾固定,RVFXZBU/QZKSYKG1 消费不了) |
| `pa18c_set2_insert1` | :5766 | canonical `SET2_INSERT1` 的前缀副本（声明序墙:canonical 位于两目标之间,MCELL3 消费在前;照既有做法,canonical 不动） |

## 2. 剩余 sorry / 消费债面

- PA18 文件裸 sorry 行 24 → 22;两闭合件区间(:5764-:5855)不再出现
  `declaration uses sorry` 告警。
- 新增 433 行禁词 0 命中;零新增外部债（消费件 BumpP4.MCELL2_EDGE/
  MCELL3_EDGE/RIJRIED/MCELL2/MCELL3/SET_OF_LIST_TRUNCATE_2/set_of_list4_explicit
  皆 PA4 真件,`QZKSYKG1` PA14、`RVFXZBU` PA10、`BARV_IMP_LENGTH_EQ_CARD` PA7
  ——全在 PA18 import 闭包(经 PA15/PA17)且全标准三;PA18 私有件 `list4_eq`
  同文件可见,直接复用）。
- `PERMUTE_BARV3`(:2256 区)等既有 sorry 未动（非本波范围）。

## 3. 三分类统计

- 机械未填:0（两具目标全闭合）。
- 卡具名桥/外部锚:0（本波三具名锚——TWO_REARRANGEMENT_LEMMA_ALT 移植、
  RVFXZBU 真证、QZKSYKG1 真证——全部清偿）。
- 疑似假陈述:0（两目标陈述与基线/HOL 逐前提一致,程序化比对字节级同形;
  无 SF 通道事项）。

## 4. 给池 C 下一波的接线笔记（MCELL4_FULL_WEDGE → WEDGE_UNIQUE_CC_CELL → K3）

1. **`MCELL4_FULL_WEDGE`（PA25 map:94 / PA25:4377 区）四债现状**:
   (i) MCELL4_FI ✅; (ii) **MCELL2/3_EDGE_FIRST ✅ 本波闭合（PA18 交付,
   消费 PA25 侧直接 import 可见——PA25 已 import PA18）**; (iii)
   LEAF_RANK_REUHADY → REUHADY 仍停（PA24 污染闭包 + FCHKUGT,见
   poola-harvest DELIVERY §3.1,非本波范围）; (iv) MCELL2/3_DIHX_POS。
   (iii) 是 MCELL4_FULL_WEDGE 仅剩的具名外部锚——下一波主攻点。
2. **`WEDGE_UNIQUE_CC_CELL`（PA25:4377 区）**:其 NEEDS = MCELL4_FULL_WEDGE
   + FUEIMOV_4(PA18:5213 区 GIANT,MXI_NOT_IN_V 链)+ 已真件。MCELL2/3 闭合
   喂的是 MCELL4_FULL_WEDGE 支;FUEIMOV_4/MXI_NOT_IN_V(:5372 区,仍 sorry)
   是独立前件,注意勿提前动 PA25 :4377 的两支互斥件。
3. **`K3_CC_WI_ALT`/`K3_CC_WIM_ALT`（PA25,池 A 收割波铺好的装配）**:
   WEDGE_UNIQUE_CC_CELL 落地后按 poola-k3k4 DELIVERY §3.1 的 NEEDS 即机械
   （K3_CC_WI_ALT 只欠它;K3_CC_WIM_ALT 欠 K4_CC_WI_ALT ✅ + 它）。
4. **本波可复用件（PA18 内,private,同文件可见;跨文件需要时去 private 借）**:
   `pa18c_permutes_of_bounds`（弱 permutes 通用桥:两像界 + 尾固定 ⇒
   permutes (Icc 0 m),m 通用）——凡"从换位/循环构造 p 再喂 RVFXZBU/
   QZKSYKG1 接口"的波都要它;`pa18c_leftActionList2ExistsFix`（三元重排的
   尾固定实现,MCELL4_EDGE_FIRST 的 LEFT_ACTION_LIST_3_EXISTS 消费波同理
   需要 3-版时可照六案分派放大）;`pa18c_leftActionList_four` +
   swap/cycle 计算件（表级计算一站式）。PA14 的 `twoRearrangementLemma`
   为 private,PA18 无法消费——本波 `pa18c_two_rearrangement_lemma_alt`
   即其 public 等价件（陈述按 HOL 多保留三前提）。
5. **elaboration 备忘（本波实锤,后续消费波会再遇到）**:
   - 本 Mathlib `Equiv.Perm.mul_apply : (f * g) x = f (g x)`——乘积次序与
     HL 的 APPEND 组合直觉相反,两循环的值表按此计算;
   - `Equiv.symm_apply_eq` 形如 `e.symm x = y ↔ x = e y`（反序!）,rw 用法:
     `rw [Equiv.symm_apply_eq, h]`;
   - `Equiv.swap_apply_right` 等作裸项 `exact` 时 α 类型类解析会卡
     （"typeclass instance problem is stuck"）,一律写 `by rw [...]` 形式;
   - 乘积项 `(f * g) x` 在 have 注记里需显式标注
     `((f * g : Equiv.Perm ℕ)) x`,否则 * 歧义卡在 metavariable;
   - PA4 件挂 `BumpP4.` 命名空间（BumpP4.MCELL2/MCELL3/RIJRIED/
     MCELL2_EDGE/MCELL3_EDGE/SET_OF_LIST_TRUNCATE_2/set_of_list4_explicit）;
     PA7 的 BARV_IMP_LENGTH_EQ_CARD 无前缀（namespace Kepler.Text）;
   - PA18 目标陈述的 `vl.getD 0 0` 与 `elV` 的桥:simp 需显式给 `elV`
     （`simp [elV]`/`simp only [elV, List.getD_cons_zero, List.getD_cons_succ]`）。
6. **e2e 地图**:map:94（MCELL4_FULL_WEDGE）债面 4→2（MCELL4_FI ✅、
   MCELL2/3_EDGE_FIRST ✅;余 REUHADY 链 + MCELL2/3_DIHX_POS）。
