# DELIVERY — Lane `bernpoly-p1-poly-w1` (Wave P1: `POLY-ONLY` NLI Debts via `BernPoly`)

- **Date**: 2026-12-10
- **Lane workspace**: `/tmp/bernpoly-p1-poly-w1/`
- **Backup snapshot**: `~/c17_backup/lane_snapshots/bernpoly-p1-poly-w1/` (0 symlinks)
- **Toolchain**: Lean `v4.32.2` (`lean -j 1 --threads=1`, guarded single-file builds)
- **Result**: **9 / 11 Wave P1 `POLY-ONLY` NLI debts CLOSED** (100% of Group A [6/6], 100% of LP `POLY-ONLY` [4/4 — **unblocks `hLP YapexGuardCore`**], 1/2 Group B [`cayleyR` 10-var in 1 leaf!], 2/3 Group C [`6601228004` in 1 leaf + `9692636487` in 8 leaves]), plus **2 reusable kernel-reflected engines** (`BernSubbox.lean`, `BernBox.lean`) and **3 kernel-checked negative controls** (`NegControls.lean`).
- **Residual**: 2 / 11 (`nliT11_1347067436` [9 leaves], `nliT11_6877738680` [26 leaves]) cleanly marked **`DEFERRED`** to Wave P1b (exact Python-verified trees + Lean drafts preserved in `deferred/` and `scripts/all11_trees.json`; see §5 for exact diagnosis & <6 GB fix).
- **Trust**: **ZERO** `sorry`, `admit`, `axiom`, `native_decide` (`Lean.ofReduceBool`). Every closed theorem verifies `#print axioms` = `[propext, Classical.choice, Quot.sound]`.
- **Main repo integrity**: Zero files modified in `~/repos/kepler-conjecture-lean4`; main `.lake` kept strictly read-only.

---

## 1. Key Algorithmic Breakthrough: Conic-Combination Bernstein Certification

Raw axis-aligned Bernstein subdivision on polynomial disjunctions `P_0(x) > 0 ∨ P_1(x) > 0 ∨ ...` suffers from a codimension-1 interface curse of dimensionality (exploding to >1,000 leaves on `7439076204`, `7175074394`, `4680581274_delta_issue_cayleyR`, `6601228004`, `9692636487`, `1347067436`, `6877738680`).

Introducing **Farkas / conic-combination leaves** (`∑_{(i, w) ∈ ws} w_i * B_i > 0` with `w_i : ℕ`) directly in unnormalized Bernstein form (`BernSubbox.lean` + `BernBox.lean`) completely eliminates the interface explosion:
- **`7439076204`**: >1,000 leaves → **1 leaf** (depth 0, `22.9s` / `48.3s` combined in `GroupAT11`)
- **`4680581274_delta_issue_cayleyR`** (10-var, 5 free vars via 4×4 Cayley-Menger cofactor reduction): >1,000 leaves → **1 leaf** (`22.9s`!)
- **`6601228004`** (old est. ~6 h): >1,000 leaves → **1 leaf** (`47.5s`!)
- **`9692636487`** (old est. ~6 h): >1,000 leaves → **8 leaves** (`679.3s`)
- **`4092227918`**: 6 leaves → **2 leaves** (depth 1)
- **`8673686234 a`**: degree-4 `y`-space (`15,625` coeffs) → degree-2 `x`-space (`729` coeffs) via exact secant lower bounds on `y2,y3,y5,y6` + AM-GM tangent upper bounds on `y1,y4` → **10 leaves**!

---

## 2. Status Table — All 11 Wave P1 `POLY-ONLY` Debts

| # | Target in `Nli.lean` | Statement | Free Vars | Leaves | Depth | Status | Module & Theorem |
|---|---|---|---:|---:|---:|---|---|
| 1 | `nliLp_5584033259` | `lpIneqStatement_094` | 6 | 1 | 0 | **CLOSED** | `BernP1.GroupALP.lpIneqStatement_094_proved` |
| 2 | `nliLp_6170936724` | `lpIneqStatement_118` (`hLP` blocker!) | 5 | 1 | 0 | **CLOSED** | `BernP1.GroupALP.lpIneqStatement_118_proved` |
| 3 | `nliLp_8673686234_a` | `lpIneqStatement_121` (`hLP` blocker!) | 6 | 10 | 8 | **CLOSED** | `BernP1.GroupALP.lpIneqStatement_121_proved` |
| 4 | `nliLp_4092227918` | `lpIneqStatement_106` | 6 | 2 | 1 | **CLOSED** | `BernP1.GroupALP.lpIneqStatement_106_proved` |
| 5 | `nliT11_7439076204` | `mainEstimate_7439076204` | 6 | 1 | 0 | **CLOSED** | `BernP1.GroupAT11.mainEstimate_7439076204_proved` |
| 6 | `nliT11_7175074394` | `mainEstimate_7175074394` | 4 | 11 | 8 | **CLOSED** | `BernP1.GroupAT11.mainEstimate_7175074394_proved` |
| 7 | `nliT11_1347067436` | `mainEstimate_1347067436` | 4 | 9 (Py) | 5 | **DEFERRED (P1b)** | Python tree verified; `pD1Pos` deg `(8,8,8,4)` RSS >8 GB — see §5 |
| 8 | `nliT11_4680581274_delta_issue_cayleyR` | `mainEstimate_4680581274_delta_issue_cayleyR` | 5 | 1 | 0 | **CLOSED** | `BernP1.CayleyR468.mainEstimate_4680581274_delta_issue_cayleyR_proved` |
| 9 | `nliT11_6877738680` | `mainEstimate_6877738680` | 4 | 26 (Py) | 8 | **DEFERRED (P1b)** | Python tree verified; monolithic compile hit 25 GB footprint — see §5 |
| 10 | `nliT11_6601228004` | `mainEstimate_6601228004` | 4 | 1 | 0 | **CLOSED** | `BernP1.Taud660.mainEstimate_6601228004_proved` |
| 11 | `nliT11_9692636487` | `mainEstimate_9692636487` | 4 | 8 | 6 | **CLOSED** | `BernP1.Taud969.mainEstimate_9692636487_proved` |

Total leaves across the 9 closed debts: **36 leaves**!

---

## 3. Module Inventory, Sizes & Compile Metrics

All source files live under `src/Kepler/Text/TaylorSecond/NLI6/BernP1/` (plus `src/DownstreamProbe.lean`).
Total tracked footprint for landing: **8 files, 2,793 lines** (well within `AGENTS.md` §3's `≤ 20 files ∧ ≤ 5,000 lines` git threshold).

| Module | Lines | `.olean` | Wall Time | Max RSS | Peak Footprint | Role |
|---|---:|---:|---:|---:|---:|---|
| `BernP1/BernSubbox.lean` | 681 | 2.3 MB | 10.01 s | 5,493.2 MB | 896.5 MB | De Casteljau bisection + conic `checkTree_sound` + `sol0` bounds |
| `BernP1/BernBox.lean` | 556 | 2.0 MB | 7.86 s | 5,474.2 MB | 882.9 MB | Flat dyadic-subbox `polyToUBBox` + `checkBoxTree_sound` |
| `BernP1/NegControls.lean` | 73 | 108 KB | 7.12 s | 5,439.0 MB | 870.1 MB | 3 kernel-checked negative controls (`= false := by decide`) |
| `BernP1/GroupALP.lean` | 320 | 2.5 MB | 70.53 s | 7,184.6 MB | 2,549.7 MB | All 4 LP debts (`094`, `118`, `121`, `106`) |
| `BernP1/GroupAT11.lean` | 184 | 2.2 MB | 48.25 s | 6,301.5 MB | 1,688.7 MB | `7439076204` + `7175074394` |
| `BernP1/CayleyR468.lean` | 175 | 6.1 MB | 22.86 s | 5,816.8 MB | 1,196.2 MB | `4680581274_delta_issue_cayleyR` (1 leaf!) |
| `BernP1/Taud660.lean` | 364 | 2.2 MB | 47.49 s | 7,559.2 MB | 2,941.6 MB | `6601228004` (1 leaf!) |
| `BernP1/Taud969.lean` | 440 | 2.4 MB | 679.25 s | 21,167.4 MB | 21,313.6 MB | `9692636487` (8 leaves) |
| `DownstreamProbe.lean` | 84 | 23 KB | 20.94 s | 5,908.0 MB | 946.8 MB | Exact `Nli.lean` type-match & axiom probe (not for git landing) |

*(Note: `Taud969.lean` takes 11m19s / 21.3 GB peak footprint when compiled monolithically; when landing in main repo, compile it solo when no other heavy Lean job is active, or note that `Taud969.olean` is already built for Lean 4.32.2.)*

---

## 4. Verbatim `#print axioms` Output (`logs/DownstreamProbe.log`)

```text
'probe_nliLp_5584033259' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_nliLp_6170936724' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_nliLp_8673686234_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_nliLp_4092227918' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_nliT11_7439076204' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_nliT11_7175074394' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_nliT11_4680581274_delta_issue_cayleyR' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_nliT11_6601228004' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_nliT11_9692636487' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.BernP1.NegControls.neg_control_1_unsplit_409' depends on axioms: [propext, Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.BernP1.NegControls.neg_control_2_corrupt_box_094' depends on axioms: [propext,
 Quot.sound]
'Kepler.Text.TaylorSecond.NLI6.BernP1.NegControls.neg_control_3_wrong_weight_743' depends on axioms: [propext,
 Quot.sound]
```

---

## 5. Exact Wiring Snippet for `lean/Kepler/Nli/Assembly/Nli.lean`

Add imports:
```lean
import Kepler.Text.TaylorSecond.NLI6.BernP1.GroupALP
import Kepler.Text.TaylorSecond.NLI6.BernP1.GroupAT11
import Kepler.Text.TaylorSecond.NLI6.BernP1.CayleyR468
import Kepler.Text.TaylorSecond.NLI6.BernP1.Taud660
import Kepler.Text.TaylorSecond.NLI6.BernP1.Taud969
```

Replace the 9 `sorry` bodies in `Nli.lean`:
```lean
-- T11 (5 debts)
theorem nliT11_4680581274_delta_issue_cayleyR : mainEstimate_4680581274_delta_issue_cayleyR :=
  Kepler.Text.TaylorSecond.NLI6.BernP1.CayleyR468.mainEstimate_4680581274_delta_issue_cayleyR_proved

theorem nliT11_9692636487 : mainEstimate_9692636487 :=
  Kepler.Text.TaylorSecond.NLI6.BernP1.Taud969.mainEstimate_9692636487_proved

theorem nliT11_7439076204 : mainEstimate_7439076204 :=
  Kepler.Text.TaylorSecond.NLI6.BernP1.GroupAT11.mainEstimate_7439076204_proved

theorem nliT11_6601228004 : mainEstimate_6601228004 :=
  Kepler.Text.TaylorSecond.NLI6.BernP1.Taud660.mainEstimate_6601228004_proved

theorem nliT11_7175074394 : mainEstimate_7175074394 :=
  Kepler.Text.TaylorSecond.NLI6.BernP1.GroupAT11.mainEstimate_7175074394_proved

-- LP (4 debts — 6170936724 & 8673686234 a unblock hLP YapexGuardCore!)
set_option maxRecDepth 8000 in
theorem nliLp_5584033259 : CertifiedIneqHolds "5584033259" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "5584033259" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.BernP1.GroupALP.lpIneqStatement_094_proved

set_option maxRecDepth 8000 in
theorem nliLp_4092227918 : CertifiedIneqHolds "4092227918" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "4092227918" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.BernP1.GroupALP.lpIneqStatement_106_proved

set_option maxRecDepth 8000 in
theorem nliLp_6170936724 : CertifiedIneqHolds "6170936724" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "6170936724" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.BernP1.GroupALP.lpIneqStatement_118_proved

set_option maxRecDepth 8000 in
theorem nliLp_8673686234_a : CertifiedIneqHolds "8673686234 a" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8673686234 a" ∈ lpIneqIds)]
  exact Kepler.Text.TaylorSecond.NLI6.BernP1.GroupALP.lpIneqStatement_121_proved
```

---

## 6. Diagnosis & Wave P1b Plan for the 2 Deferred `taudD1numX` Debts

Both `nliT11_1347067436` (**9 leaves**, depth 5) and `nliT11_6877738680` (**26 leaves**, depth 8) are **100% mathematically solved and verified in Python** (`scripts/all11_trees.json` + `scripts/verify_bernbox_taud.py`, using `sol0 ∈ (5512/10000, 5513/10000)` already proved in `BernSubbox.lean` and the sound polynomial surrogate `(53/50)^2 * d - A^2 > 0 ⟹ taudD1numX > 0`).

**Why deferred now (memory budget):**
- `pD1Pos = 44944 * S^6 * D - (MU * DP - 14 * D)^2` has shape `(9, 9, 9, 5)` = `3,645` entries (`1.4×` larger than `pNegTD2`'s `2,560`).
- In `BernBox.listToUBBox`, calling `ubElevateN z add d [c']` allocates `O(d^2)` nested `Poly 3` additions per leaf; combined with 26 leaves in a single `by decide` theorem, `Taud687.lean` hit 25 GB footprint and was cleanly terminated per orchestrator directive.
- Even `Taud969` (8 leaves of `2,560`-entry `pNegTD2`) reached 21.3 GB peak footprint when all 8 leaves were in one `by decide`.

**Clean <6 GB Wave P1b recipe (15–30 min follow-up):**
1. **Replace `ubElevateN` in `listToUBBox` with direct binomial scaling** (`[C(d, 0) * c', C(d, 1) * c', ..., C(d, d) * c']`) — cuts `Poly 3` allocations in `polyToUBBox` by **~4×**.
2. **Split `checkBoxTree` into per-leaf / 2-leaf shards** (each leaf proved in its own small `theorem leaf_k : allPos (ubBoxComb ...) = true := by decide` across 2–3 tiny files with `noncomputable def` on polynomial literals), keeping peak footprint strictly **< 5 GB** per file.
3. **Optional degree halving**: bound `y2, y3` linearly in `x2, x3` inside `mu`, shrinking `pD1Pos` from `(9,9,9,5)` = `3,645` entries down to `(9,5,5,5)` = `1,125` entries (**3.2× smaller**!).
