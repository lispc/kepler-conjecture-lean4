# DELIVERY — sf91b-carrier（SF-91 案② 执行件：`continuousOn_tauFun_p23` 全载体修复）

日期：2026-10-28。基线 HEAD = **738dce89**（主仓 tracked 零改动）。上游裁决：fanchain-w7 DELIVERY §6 第 5 项——S10 `CONTINUOUS_ON_TAU_FUN_p9` 的消费需 `StableSyP9` 记录，案①三条款不足以构造 → **执行件转案②**。

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `91b-taufun-full-carrier.patch` | git a/b 仓相对双头（a = HEAD blob `d44ec903…`/`09021144…`），2 文件 6 hunk，+54/−4：LA23 签名改全载体（结论面逐字不动）+ docstring REPAIRED 段；LA24 喂桥 `fullStable_of_isScsV39` + CASE_4/5/6 三喂点。`git apply --check` **PASS**（scratch 生成后 + lane 落盘后两验） |
| `PROPOSAL-91-AMEND.md` | §91 增补稿：(c′) 案② 执行签名逐字、(d′) 消费者喂法、(e′) 案①不可消费 S10 论证（引 W7 §6）→ 转案②；案①留档极小形。编排者追加到 `docs/statement-fix-proposals.md` §91 条目末 |
| `CONSUMERS.md` | 三消费点喂法表 + 喂桥逐项推演（隐参流 / `hk` pin + `rwa` / 量词序 / rfl 腿 / SF-89 四要点核对 / 退路） |
| `Evidence.md` | 机检 28 组全 PASS + 载体 ↔ `StableSyP9` 覆盖表（20 行；唯一缺口 `d_sy` 不承重）+ patch 指纹 |
| `taucheck_sf91b.py` / `taucheck_sf91b.log` | 机检脚本与日志（纯 python，无 lake/lean） |
| `patcher.py` | patch 生成脚本（8 次逐字替换 assert count==1） |

## 2. 案② 签名（定稿；完整逐字与设计说明见 AMEND (c′)）

```lean
theorem continuousOn_tauFun_p23 {m : ℕ} (aR bR : Fin m → Fin m → ℝ)
    (hm : 2 < m)
    (hstab : ∃ a b : ℕ → ℕ → ℝ, ∃ J : Set (Set ℕ),
      stableSystem_p23 m 0 (Set.Iic (m - 1)) a b J (fun i => (1 + i) % m) ∧
      (∀ i j : Fin m, a (((i : ℕ) + 1) % m) (((j : ℕ) + 1) % m) = aR i j) ∧
      (∀ i j : Fin m, b (((i : ℕ) + 1) % m) (((j : ℕ) + 1) % m) = bR i j)) :
    ContinuousOn … (B_SY1_p4 aR bR) := by sorry   -- 结论三行逐字不动
```

喂料（三消费点同型）：`continuousOn_tauFun_p23 _ _ (by norm_num : 2 < k) (fullStable_of_isScsV39 s hs hk hk3 _ _ (fun _ _ => rfl) (fun _ _ => rfl))`。

## 3. 应用序列（编排者）

1. **用户批案②**（AMEND (e′) 为裁决依据；案① patch `91-taufun-stable-hyp.patch` 维持在册不落）。
2. **STATEMENT-FIX 闸 LA23**：`GATE_MODE=STATEMENT-FIX SF_PATCH=91b-taufun-full-carrier.patch SF_ITEM=91 THM=continuousOn_tauFun_p23 lock_build nice -n 19 bash scripts/auto_gate.sh Kepler/Text/LocalAuto23.lean continuousOn_tauFun_p23`（本体仍 sorry，闸验签名/喂点类型面）。
3. **LA24 三 CASE 逐文件闸**：`…/auto_gate.sh Kepler/Text/LocalAuto24.lean XWITCCN_CASE_4_IS_SCS_p24`（CASE_5/6 同式；`fullStable_of_isScsV39` 的 `rwa [hk]` 与 rfl 腿在此实证）。
4. **落库**：patch 归档 `docs/statement-fix-proposals-patches/91b-taufun-full-carrier.patch` + AMEND 追加进 proposals §91；§91 状态行改「执行件 = 案②（91b），案①极小形留档」。
5. **W8 发车**：按 W7 §6 依赖序 G3a → G2 → G3 → G1′ + 条款平移/记录构造（Evidence.md 覆盖表逐行供料）；`continuousOn_tauFun_p23` 本体由 `CONTINUOUS_ON_TAU_FUN_p9`（S10 已真证）经 G 桥闭出，三 CASE 升标准三（全锥 SORRIED −1；bodyClosed 另属 SF-89 车道）。

## 4. 诚实边界

- **编译未跑**（本车道禁 lake/lean）：喂桥为 term-mode（唯一 tactic `rwa [hk] at h`），风险面小但闸上才实证；退路 = `subst hk` 变体或桥体暂置 `sorry`（前提面/喂点不变，债 +1 标注 SF-91 继承）——与 SF-89/案①同规。
- **`d_sy` 缺口**（如实）：载体 pin 不了 `d_sy`（p23 `d` 为哑槽），W8 构造的记录是「tauFun 链等价的」记录而非 scs 记录的 d-精确像；S10 链 d-blind 故无损，但若后续波想从该记录走 tauStar/dFun，需另桥（LA36 `scsToStableSyD_p36` 形，`d := s.d`）。
- **容器/常数桥未并入前提**：`I_SY`/`J_SY` 的 Set→Finset 与 `cstab = cstab_p4` 留给 W8（各 1-3 行机械桥），避免把容器细节焊死进冻结陈述面；已机检语义等价（C3/C8/C9）。
- **`hm` 冗余**（载体 C1 蕴含）：有意保留，§89 喂料面齐 + 证明兜底；闸上可删（见 AMEND (c′) 要点 4）。
- **与案① patch 互斥**：91b 针对「91 未落」的树生成；若案①先行落库，91b 的 LA23 hunk 需 regenerate（或 `git apply --3way`）。应用序列按「批案② → 只落 91b」执行即无冲突。
- 本 kit 未触 `continuousOn_tauFun_p23` 的 sorry 本体（W8 闭）与 `bodyClosed_p23`（SF-89 车道）；LA9/LA11 零改动。

## 5. 预算实账

车道调用 ≈ 20 发 / 墙钟 ≈ 35 min（预算 ≤60 / ≤1h）；scratch `/tmp/sf91b/`（自建）；主仓 tracked 零改动（收尾核过）；交付全在本 lane。
