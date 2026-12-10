# 义务图第二轮：对称等价类 + 定义域包含（2026-12-01）

> 新增文件，不改既有义务图。机读表：[`nli-obligation-symmetry-2026-12-01.tsv`](nli-obligation-symmetry-2026-12-01.tsv)。
> 生成器：[`scripts/nli_obligation_symmetry.py`](../scripts/nli_obligation_symmetry.py)。
> 输入范围 = 已提交 retriage 的 454 行（450 open + 4 closed_in_scope）；实时债务数字仍以 [`priority-queue.md`](priority-queue.md) 文件头为准。

## 1. 保守判定口径

- **HIGH 对称**：原版生成器显式给出 reverse/置换。当前只有 `181212899 d`：
  `dart_template` vs `dart_template_reverse` + `mk_iqd rev`（`ineq.hl:3275-3339`），
  结论系数随 `yy = [y2;y3;y5;y6]` / `[y3;y2;y6;y5]` 同步换（`ineq.hl:3312-3339`）。
- **MEDIUM 模板参数类**：生成器实例化后只依赖 `(w,m)` 与区间多重集。当前只有
  `ZTGIJCF4`（`ineq.hl:459-499`）。这类是**共证/同证书形状候选**，不是已证等价；
  要升级为等价，还需证明 `gamma4fgcy` / `dih_y` / `rad2_x` 对相应边置换不变。
- **strict subsumption**：同一 body（OX 用 `prep.hl` 结论串 exact hash；生成族用模板参数）
  且**同坐标序**定义域严格包含。不同系数、不同 body、只靠定义域相似的一律不判。

明确排除：同 numeric registry id 的 LP/T11/Kc 跨族对是首轮义务图已有边
（`existing_proof_candidate` / `shared_certificate_candidate` / `shared_machine_inequality`），
本轮不再冒充对称类；`original_id='-'` 的 `*Ids` 注册表影子也不并类。

## 2. 结果总览

生成器自检输出：

```text
scope_rows=454 classes_total=445 non_singleton_classes=5 strict_subsumption_candidates=6
  strict_subsumption                     6
  symmetry_explicit_reverse              3
  symmetry_template_parameter_candidate  2
```

非单点对称类 5 个：

| class | confidence | members | 需要桥 |
|---|---|---|---|
| `181212899` revpair 0 | HIGH | `nliLp_181212899_0`, `nliLp_181212899_1` | 一证 + 显式 rev 桥（swap `y2/y3`, `y5/y6`） |
| `181212899` revpair 1 | HIGH | `nliLp_181212899_2`, `nliLp_181212899_3` | 同上 |
| `181212899` revpair 2 | HIGH | `nliLp_181212899_4`, `nliLp_181212899_5` | 同上 |
| `ZTGIJCF4 w=2 m=0 single_not_i4` | MEDIUM | `nliRestZTGIJCF4_0_0_0_1`, `_0_0_1_0`, `_1_0_0_0` | 先按 `(w,m)` 共排程；等价需边置换不变性 |
| `ZTGIJCF4 w=3 m=0 weight=2` | MEDIUM | `nliRestZTGIJCF4_0_0_1_1`, `_0_1_0_1`, `_0_1_1_0`, `_1_0_0_1`, `_1_1_0_0` | 同上 |

`ZTGIJCF4_0_0_0_0`（w=1）与 `ZTGIJCF4_0_1_0_0`（w=2 但 m=1，因 `i4=1` 触发
`beta_bump_lb` 项）保持单点；`QITNPEA1` / `7550003505` / `GLFVCVK4` 本轮无新增非单点类。

## 3. strict subsumption：6 条，全在 Ox n=3

机检条件：同一 `prep-OXLZLEZ 6346351218 3 i` 结论串 + 同坐标序区间严格包含。
6 条全是 **open ⇒ open** 共证边：证出 large 盒后，small 盒由同一陈述实例化即得；
**没有 closed ⇒ open 的立即闭债边**。

| small（被包含） | large（包含） | 严格差 |
|---|---|---|
| `nliOx3q1h_n3_i18` (`prep.hl:13575`) | `nliOx3q1h_n3_i16` (`prep.hl:14120`) | `x4` 上界 `4.264225 < 4.5369` |
| `nliOx3q1h_n3_i18` (`prep.hl:13575`) | `nliOx3q1h_n3_i40` (`prep.hl:7690`) | 同上 |
| `nliOx3q1h_n3_i38` (`prep.hl:8198`) | `nliOx3q1h_n3_i36` (`prep.hl:8705`) | `x4` 上界 `4.5369 < 5.1076` |
| `nliOx3q1h_n3_i13` (`prep.hl:14891`) | `nliOx3q1h_n3_i11` (`prep.hl:15402`) | 同上 |
| `nliOx3q1h_n3_i10` (`prep.hl:15651`) | `nliOx3q1h_n3_i8` (`prep.hl:16113`) | `x4` 上界 `5.1076 < 6.3504` |
| `nliOx3q1h_n3_i2` (`prep.hl:17486`) | `nliOx3q1h_n3_i0` (`prep.hl:17948`) | `x1` 固定 `6.3504` ⊂ `[6.3504,7.0267]` 且 `x4` 上界 `5.1076 < 6.3504` |

解释：这些对的 prep 结论逐字相同；包含关系 mainly 是 `x4` 上界放大（最后一对还放大
`x1` 上界）。若 Lean 侧 OX 陈述的盒与 `prep.hl` 同序同界，则可写一个通用桥
`box_small ⊆ box_large → holds large → holds small`，把 12 条 open 压成 6 张证书。
该桥尚未在 Lean 中构造；本表只给机器可复核候选。

## 4. 负结果（同样重要）

- ZT/QITNPEA1/181 之外无新增 strict subsumption；181 的 revpair 是**等价对称**，不是严格包含。
- ZT 的 MEDIUM 类不能当已证等价：生成器 `mk_ineq_F4` 确实只把 `(w,m)` 与 `y3..y6`
  区间实例化进模板（`ineq.hl:470-476`），但 `w=2` 时 `m` 依赖 `i4`，所以
  `0_1_0_0` 被正确留成单点；其余类要升级为等价仍缺边置换不变性证明。
- Ox 的 subsumption 只在 `n=3` 抓到 6 条；没有把不同系数的 Ox/LP 行误判为包含
  （body exact hash 不相同即排除）。

## 5. 建议的下一步（仍为候选，不改陈述）

1. OX n=3：先做 `box_subset` 桥引理探针，复用同一 `prep` 结论；目标是把上表 6 个 small 挂到 6 个 large 的证
   书计划上（large 仍要证，small 不再单独发证）。
2. `181212899` 三对：按 HIGH 对称做“一证 + rev 桥”，优先检查既有 LP 证书能否直接复用。
3. ZT 两类：先按 `(w,m)` 共排程；只有在需要把多张证书压成一张时，才补边置换不变性引理。
4. 若要把本轮并入正式义务图，再单开一笔修改 `scripts/nli_obligation_graph.py` 增加
   `symmetry_explicit_reverse` / `strict_subsumption` / `template_parameter_candidate` 边型；
   本轮按新增文件交付，未动既有图。

## 6. 自检

```bash
python3 -m py_compile scripts/nli_obligation_symmetry.py
python3 scripts/nli_obligation_symmetry.py
python3 scripts/nli_obligation_symmetry.py --check
```

结果：TSV 11 行 + 表头，`--check` PASS。另用生成器函数逐条打印 6 条 OX 包含边的
区间，确认方向为 small ⊆ large 且结论串一致。未运行 Lean/Lake；未修改既有文件。
