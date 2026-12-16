# la37-mhaeyjn-w3 — 重型施工车道交付（**DONE：LA37 own-sorry 2→0**）

基线：主仓 `main` @ `59a85e2f`（收工观测 HEAD `0e081bc6`（此前 `4e5d5049`）；已核验
`git diff --stat 59a85e2f..HEAD -- lean/Kepler/Text/LocalAuto37.lean` **为空**，
故 kit 在新 HEAD 上 `git apply --check` 仍 PASS）。施工副本
`/tmp/la37-mhaeyjn-w3/Work.lean`；快照本目录。
纪律：主仓 **0 tracked/untracked 改动**；未跑 `lake build` / `auto_gate.sh` /
地图仪器；只用 `nice -n 19 lake env lean`（串行、单进程）。

---

## 0. 一段话结论

LA37 own-sorry **2→0**。先闭 w2 唯一剩余装配引理 `w_b14_dart_convex`
（四支分派：固定 dart / `q = u` / `r = u` / `p = u`，574 行，全部净证），
再用它 + `XRECQNS_UPDATE_p37` 关闭 `MHAEYJN_CONVEX_LOCAL_FAN_p37`
（`LocalFan` 转移 + 逐 dart 窗对有限 `V` 取 min 给两条凸性合取），
最后与 `SUB_LUNAR_DEFORM_LEMMA_p37` 取窗 min 关闭 `MHAEYJN_p37`。
全文件 `lake env lean`：**RC=0 / 0 error / 0 sorry**；两目标
`#print axioms` 恰标准三 `[propext, Classical.choice, Quot.sound]`。
w2 的 B-2/B-3 勘误沿用（`p = u` 用 `AZIM_PI_ITER_LOCAL_FAN_p37` 直接给 π，
其余支由 target/reference 交换处理；无需 azim 连续性/共面 0-π 分析）。

---

## 1. 两件状态

| 目标 | 位置（Work.lean） | 状态 |
|---|---|---|
| `MHAEYJN_CONVEX_LOCAL_FAN_p37` | stmt 5009 / proof 5020–5084 | **CLOSED** |
| `MHAEYJN_p37` | stmt 5111 / proof 5112–5129 | **CLOSED** |

全文件 5243 行（基线 4540 行；净 +703）。

## 2. 本波净证

| # | 件 | Work.lean 行 | 内容 |
|---|---|---|---|
| 1 | `w_b15_azim_eq_zero_of_collinear3` | 4383 | `Collinear3 v w w2 → azim v w w1 w2 = 0`（定义展开桥） |
| 2 | `w_b15_mem_affGt_of_coeff` | 4389 | `ut = c • u + h • p`（`c > 0`）⇒ `ut ∈ affGt {0,p} {u}` |
| 3 | `w_b14_dart_convex` | 4397–5003 | **w2 缺口闭**：单 dart 的两合取一致窗（四支分派） |
| 4 | `MHAEYJN_CONVEX_LOCAL_FAN_p37` | 5009 | `XRECQNS_UPDATE_p37` + 逐 dart min 窗总装 |
| 5 | `MHAEYJN_p37` | 5111 | `MHAEYJN_CONVEX_LOCAL_FAN_p37` 与 `SUB_LUNAR_DEFORM_LEMMA_p37` 取 min |

## 3. w2 的 20 处 plumbing 清单：实际落地修正

1. **`Submodule.mem_span_pair` 方向**：不再做系数运算；三处 `span ⊆ span`
   全部改用 `Submodule.span_le`（生成元归属），彻底消除方向/顺序歧义。
2. **`rhoNode1_p2` vs `rhoNode1`**：`DETER_RHO_NODE` / `IVS_RHO_NODE1_DETE`
   的 `_p2` 结论直接 `exact`（defeq 通过），未再显式桥。
3. **`hpin` 第三参顺序**：全部 `u ≠ u'` 形，调用点统一 `Ne.symm`。
4. **`subst` 方向**（w2 警告的真正机制）：实测 `subst hzu`（`z = u`）会
   反向把 `u` 改名为 `z`；`subst hpv/hpw` 会消掉 `v`/`w`。除 Case D 的
   `subst p`（实测安全）外，全部改 `rw [h] at ... ⊢` 或 `rw [hzu]`。
5. **`obtain ⟨hlf, hcvx⟩ := hcf` 清 `hcf`**：用 `hcf.1` / `hcf.2` 投影。
6. **`wedgeGe` vs `wedgeGe_p2`**：显式
   `rw [show wedgeGe … = wedgeGe_p2 … from rfl]`。
7. **标量收尾**：改走 `span_le` 后不再出现 `module`/`abel` 标量组合。
8. 其余实测修正：`AZIM_PI_WEDGE_GE_CROSS_DOT` 展开 `cross3_p37` 需
   `LinearMap.add_apply` / `LinearMap.smul_apply`；`affineSpan` 的
   `SetLike` vs `Set` 强制差异用 `show … : Set V3` 归一；
   `WEDGE_GE_AZIM_LE` 只给 `≤` 而 `wedgeGe` 成员是 `0 ≤ · ∧ · ≤ ·`，
   wedge 目标用 `⟨azim_nonneg …, h⟩` 构造。

## 4. 公理面（`logs/axioms.log`，`AxiomCheck.lean` = Work.lean + 2 行 `#print axioms`，RC=0）

```
'Kepler.Text.MHAEYJN_CONVEX_LOCAL_FAN_p37' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.MHAEYJN_p37' depends on axioms: [propext, choice, Quot.sound]
```

## 5. kit 与删除面

- `kit.diff`：**+709 / −8**，纯 LA37 单文件。
- 删除面逐行（恰 8 行 = 2 条 `sorry` + 两段过时 docstring）：
```
-GIANT (sorry): combines `SUB_LUNAR_DEFORM_LEMMA_p37` with the
-`XRECQNS_UPDATE` fan-transfer kit (`Wrgcvdr_cizmrrh.LOCAL_FAN_IMP_FAN`,
-`UNIONS_SUBSET`, epsilon min). -/
-  sorry
-conclusion.  GIANT (sorry): needs `MHAEYJN_CONVEX_LOCAL_FAN_p37` +
-`SUB_LUNAR_DEFORM_LEMMA_p37` (the `if e < e' then e else e'` min of the two
-windows; the Lunar conjunct comes from `SUB_LUNAR_DEFORM_LEMMA_p37`). -/
-  sorry
```
- 陈述逐字冻结：三块（`MHAEYJN_CONVEX_LOCAL_FAN_p37` 签名、
  `MHAEYJN_p37` 签名、`MHAEYJN_prop_p37` 定义）与基线 **逐字节相同**
  （`sig1/sig2/sig3` diff 均为空）。无新增 import。
- `git apply --check`：**PASS @ HEAD `0e081bc6`**（LocalAuto37 自
  `59a85e2f` 起未变）。

## 6. 主仓状态

- 本车 **0 tracked/untracked 改动**（`git status --porcelain` 空）。
- `.lake` 只读消费；仅 `nice -n 19 lake env lean`（≤1 并发）。
- 未运行 `lake build` / `auto_gate.sh` / 官方地图仪器。

## 7. 产物

- `Work.lean` — 最终施工副本（5243 行，RC=0 / 0 error / 0 sorry）
- `kit.diff` — 补丁（+709/−8，`git apply --check` PASS）
- `logs/compile_final.log` — 全文件编译日志（RC=0）
- `logs/axioms.log` — 两目标 `#print axioms`（标准三）
