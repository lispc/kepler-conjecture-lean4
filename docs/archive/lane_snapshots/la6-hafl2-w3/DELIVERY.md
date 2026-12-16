# la6-hafl2-w3 — DELIVERY

车道：`la6-hafl2-w3`（LA6 `HAFL_CIRCLE_FORM_LOCAL_FAN2`，第二合取支 = `fw` 侧）
仓库：`~/repos/kepler-conjecture-lean4`
Base HEAD（开工）：`8ed27b57676af6b750b07c1adba5550402a6df33`
收工 HEAD：`e954eb1c486ea208537587c9fb3e6a1d44adfa56`（他道推进；LA6 内容未变：
`git diff --stat 8ed27b57..e954eb1c -- lean/Kepler/Text/LocalAuto6.lean` 为空，
LA6 blob = `a3f88f0208d957ffe33b6765c6957729175f3227`）
收工复核：`git apply --check` 通过（`logs/apply_check.txt`）。

---

## 0. 一句话结论

**`HAFL_CIRCLE_FORM_LOCAL_FAN2` 已闭**（LA6 own-sorry 14 → 13），
`#print axioms` = `[propext, Classical.choice, Quot.sound]`；
证明是 **R1 的对称实例化，未新增任何私助件**——交班估计的 300–450 行
`fw` 镜像不需要做（原因见 §1）。

---

## 1. 关键发现：R1 已经是 `v`/`w` 对称的，无需镜像

交班认为 `fw` 侧需要把 R1（`DETERMINE_FV` 的 w 版 + 枚举 + 走步）整体镜像，
因为「全仓无 `DETERMINE_FW`」。实际侦察发现：

- `w2_slice_hyp_simple`（LA6:2976，上一车道落库）的**全部**假设都以
  `v, w, fv, HS, HS'` 为自由变量书写，没有任何 `v` 专属的偏置：
  `hfv : fv = HS.face (v, rhoNode1_p2 FF v)`、切片边集 `E ∪ {{v, w}}`、
  结论 `HS'.Simple`。
- 把它实例化为 `(v := w) (w := v) (fv := fw)` 后，逐字得到 `fw` 侧所需的
  `IsHyp_p2 0 (vPrime_p2 V fw) (ePrime_p2 (E ∪ {{w, v}}) fw) HS' → HS'.Simple`。
- 其证明内部对 `DETERMINE_FV` 的调用也随实例化变成 w 版
  （`DETERMINE_FV (v := w) (w := v) (fv := fw)`），因此**不需要**
  `DETERMINE_FW`；`LOOP_SET_DETER_FIRTS_ELMS`、`LOCAL_FAN_ITER_RHO_NODE_IN_V`、
  `LOFA_IMP_DIS_ELMS23`、`LOCAL_RHO_NODE_PAIR_E` 等全部同步换基。
- 其余两个 `_p2` 机械件 `PROVE_SLICING_FAN`、`LOFA_HYP_UNION_CARD_GT2`
  同样以 `v,w` 为自由变量，直接换参即可。

`HAFL_CIRCLE_FORM_LOCAL_FAN_of_dih` 与 `DIH_K_HYP_E_PRIME` 也完全泛型
（`{v w fv}` / `{v V E FF H1 H2 x}`），因此 `fw` 侧只是同一组装定理的换参。

## 2. 证明块结构（Work.lean:3387–3428，共 30 行新增）

```
theorem HAFL_CIRCLE_FORM_LOCAL_FAN2 … := by
  constructor
  · exact HAFL_CIRCLE_FORM_LOCAL_FAN h hv hw hvw hcol hsub HS hHS hfv
  · -- the `fw` side is the same theorem with `v` and `w` exchanged
    have hHSw  : IsHyp_p2 0 V (E ∪ {{w, v}}) HS          -- Set.pair_comm 换边
    have hcolw : … z ∈ {w, v} …                          -- hcol 换边
    have hsubw : … affGt {0} {w, v} ⊆ …                  -- hsub 换边
    have hdFF  : (w, rhoNode1_p2 FF w) ∈ FF              -- LOCAL_FAN_RHO_NODE_PROS2
    have hdOrd : … ∈ ordPairs_p2 E                       -- LOCAL_FAN_IN_FF_IN_ORD_PAIRS
    have hd    : … ∈ dartsOfHyp_p2 (E ∪ {{w, v}}) V      -- Or.inl ∘ Or.inl
    exact HAFL_CIRCLE_FORM_LOCAL_FAN_of_dih (v := w) (w := v) (fv := fw)
      h hw hv (Ne.symm hvw) hcolw hsubw HS hHSw hfw
      (fun HS' hHS' =>
        DIH_K_HYP_E_PRIME (v := 0) (FF := fw)
          (PROVE_SLICING_FAN h hw hv (Ne.symm hvw) hcolw hsubw) hHSw hHS' hd hfw
          (w2_slice_hyp_simple (v := w) (w := v) (fv := fw)
            h hw hv (Ne.symm hvw) hcolw hsubw HS hHSw hfw HS' hHS')
          (LOFA_HYP_UNION_CARD_GT2 h hw hv (Ne.symm hvw) hcolw hsubw HS hHSw hfw))
```

`hcolw`/`hsubw` 的换边 idiom 与 `DETERMINE_FV` 内部 `hclose2` 的
`Set.pair_comm w v` 用法完全一致（已验证编译）。

**新增私助件：0 条。新增公开件：0 条。**

## 3. 闭件表（axioms）

| 闭件 | 位置 | `#print axioms` |
|---|---|---|
| `HAFL_CIRCLE_FORM_LOCAL_FAN2` | LA6:3387（Work.lean:3387） | `[propext, Classical.choice, Quot.sound]` |
| `HAFL_CIRCLE_FORM_LOCAL_FAN`（复核，未改） | LA6:3366 | `[propext, Classical.choice, Quot.sound]` |

日志：`logs/axioms.log`。做法：`Work.lean` 以
`lake env lean -R /tmp/la6-hafl2-w3 -o Work.olean` 编译，再由
`Check.lean`（`import Work` + 两条 `#print axioms`）核验**真实名字**；
`Probe.lean` 另外以逐字复制的冻结语句（`HAFL2_probe`）独立复核。
两路均无 `sorryAx` ⇒ 传递闭包不消费任何仍 sorry 的件。

## 4. 与 covex 车道的 hunk 序

- 本 kit：**单 hunk**，`@@ -3393,8 +3393,36 @@`（只碰
  `HAFL_CIRCLE_FORM_LOCAL_FAN2` 的 `:= sorry` 处）。
- la6-covex-w3 的目标在 LA6:3532（`COVEX_OF_LOFA_HALF_CIRCLE`）与
  LA6:3543（`COVEX_OF_LOFA_HALF_CIRCLE2`），与本 hunk 相距 ~100 行，
  3 行上下文不重叠。
- **建议顺序：先 apply 本 kit，再 apply covex kit**（按行号从小到大；
  若 covex kit 以 base `a3f88f0` 生成，本 kit 先落会把它的 hunk 下移 +28 行，
  `git apply` 允许 offset，仍可应用）。
- 两 kit 落库后必须重跑整文件 standalone 编译 + 对两闭件各跑一次
  `#print axioms`（COVEX 若仍 sorry 则只核 HAFL2）。
- 反向顺序（先 covex）也可行：其 hunk 在 3532 之后，不会改变本 hunk 的
  3393–3400 上下文；但若 covex 的 kit 恰好也重写 3387–3428（不应发生），
  则需手工重基。

## 5. kit 删除面核对

`git apply --stat`：**1 file changed, 30 insertions(+), 2 deletions(-)**。

两条删除行**全部**属于被闭件 `HAFL_CIRCLE_FORM_LOCAL_FAN2`：

```
-      localFan_p2 (vPrime_p2 V fw) (ePrime_p2 (E ∪ {{w, v}}) fw) fw :=
-  sorry
```

第一条是结论行去掉 `:=`（同一行以 `:= by` 重新加入，属证明体起点，不是
statement 改动）；第二条是 `sorry`。冻结 statement（3387–3395 的假设与
3387–3395 的结论文本）逐字未动——`diff` 在 `:=` 之前没有任何 `-` 行。

复现性：`patch -p1` 打到 `HEAD:lean/Kepler/Text/LocalAuto6.lean` 得到的文件
与 `Work.lean` **逐字节相同**（`cmp` 通过，见 `logs/apply_check.txt` 的
`PATCH_REPRODUCES_WORK`）。

## 6. 预算自报

- 工具调用：约 25 次（含并行批）。
- 墙钟：约 8 分钟（05:09–05:17）。
- 并发：同一时刻 1 个 lean 进程（上限 3）；全部
  `nice -n 19 lake env lean`；未用 `lake build`、未用 `auto_gate.sh`、
  未用地图仪器。
- 未触发 2-strike（probe 一次通过，整文件一次通过）。
- 主仓：**零写入**（`git status` 干净；施工全部在 `/tmp/la6-hafl2-w3/`）。

## 7. 风险

1. **kit base 漂移**：base blob `a3f88f0`；若他道在 LA6:3393 附近改动，
   需重跑 `git apply --check` 并按 §4 重基。
2. **对 `w2_slice_hyp_simple` 泛型性的依赖**：本证明把该公开件当作
   `v`/`w` 对称引理使用。若后续车道改名或把 `v`/`w` 特化进语句，
   本处实例化会失效；建议保持其现有签名。
3. **`Set.pair_comm` 方向**：`hHSw` 依赖
   `(E ∪ {{w,v}}) = (E ∪ {{v,w}})` 的命题相等；若未来 simp 集把集合字面量
   规范化方式改变，只需把该 3 行改成显式 `congrArg`/`convert`，不涉及数学。
4. **`fw` 侧未新增可复用件**：若 covex 车道也想复用 w 侧 R1，可直接调用
   `w2_slice_hyp_simple (v := w) (w := v) (fv := fw)`，无需新 lemma。

## 8. COVEX 侦察（仅侦察，不施工）

- `convexLocalFan_p2 V E FF := localFan_p2 V E FF ∧
  ∀ x ∈ FF, azimInFan_p2 x E ≤ π ∧ V ⊆ wedgeInFanGe_p2 x E`（LA2:254）。
- `COVEX_OF_LOFA_HALF_CIRCLE2`（LA6:3543）的结论是两侧
  `convexLocalFan_p2`；**HAFL2 只提供其中的 `localFan_p2` 合取支**，
  不能单独闭 COVEX2——还缺 p2 编码的 azim/wedge sandwich
  （LA35 p35 世界的对应件 `covexSandwich_p35` / `MONO_AZIM_AS_BTA_I`，
  见 `COVEX_OF_LOFA_HALF_CIRCLE2_p35`, LA35:28209，已闭且 LA35 olean 0 sorry）。
- `COVEX_OF_LOFA_HALF_CIRCLE`（LA6:3532）同理：`HAFL_CIRCLE_FORM_LOCAL_FAN`
  可直接喂它的 `localFan_p2` 合取支。
- LA6 的 `COVEX_OF_LOFA_HALF_CIRCLE{,2}` 在 p2 世界**无下游消费者**
  （`LocalConcl` 走 LA35 的 `_p35` 双胞胎），因此 covex 车道闭合它们属于
  纯 sorry 计数收益。
- 分工建议：covex 车道负责 sandwich + 两侧 `convexLocalFan_p2` 组装；
  本车道已把两侧 `localFan_p2` 备齐，可直接
  `(HAFL_CIRCLE_FORM_LOCAL_FAN …)` 与
  `(HAFL_CIRCLE_FORM_LOCAL_FAN2 …).2` 消费。

## 9. 产物清单

```
~/c17_backup/lane_snapshots/la6-hafl2-w3/
  DELIVERY.md          本文件
  Evidence.md          复现命令 / 逐项核验
  kit.diff             LA6 唯一改动（apply-check OK，30+/2-）
  Work.lean            patch 后的完整 LA6（4649 行，EXIT 0，13 sorry）
  Probe.lean           冻结语句逐字副本 HAFL2_probe（import LA6 olean）
  Check.lean           import Work + 真实名字 #print axioms
  logs/work_compile.log        整文件编译（-o olean 版，0 error，13 sorry）
  logs/work_compile_plain.log  整文件编译（plain 版，0 error，13 sorry）
  logs/axioms.log             两条 #print axioms
  logs/apply_check.txt        HEAD / blob / diffstat / apply-check / patch 复现
  logs/probe1.log             probe 首次通过记录
```
