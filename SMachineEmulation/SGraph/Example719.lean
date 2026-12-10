/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.SStarTransport

/-!
# Example 7.19: the counter `Counter₁[a]` (CW23, Section 7, Lemmas 7.20, 7.21 and 7.23)

Chornomaz–Wagner (arXiv:2304.07603), Example 7.19 and Figure 7. The universal index set is the type
`Tape` of the tapes `a, b, c, d`; the letters are a type `α` with a letter `δ`, and every alphabet
is `{δ}`.

Figure 7 was rebuilt from the drawing commands of the PDF page; the edges below agree with the
proofs of Lemmas 7.20, 7.21 and 7.23. Edges of degree `0` come with their inverses.

* `div2(b)` (`div2Op`, degree `0`): external tape `b`, internal tape `d`, states `s, q₁, q₂, f`;
  `s → q₁` with `[d = 1]`; a loop at `q₁` with `[b → δ⁻² b]`, `[d → δ d]`; `q₁ → q₂` with
  `[b = 1]`; `q₁ → q₂` with `[b = δ⁻¹]`, `[b → δ b]`; a loop at `q₂` with `[b → δ b]`,
  `[d → δ⁻¹ d]`; `q₂ → f` with `[d = 1]`.
* `check_{>0}(a)` (`checkOp`, degree `1`): external tape `a`, internal tape `b`, states
  `s, q₁, q₂, f`; `s → q₁` with `[b = 1]`; `q₁ → q₂` with `copy_{δ}(a, b)`; a loop at `q₂` with
  `div2(b)`; `q₂ → f` with `[b = δ]`, `[b → δ⁻¹ b]`.
* `Counter₁[a]` (`counter1`, degree `2`): value tape `a`; `inc()` (operation `0`) with
  `s → q` labelled `[a → δ a]` and `q → f` labelled `check_{>0}(a)`; `check()` (operation `1`)
  with `s → f` labelled `check_{>0}(a)`.

## Results

* Lemma 7.20 (`lemma_7_20_ss`, `lemma_7_20_sf`, `lemma_7_20_ff`, and `lemma_7_20_fs`).
* Lemma 7.21 (`lemma_7_21_ss`, `lemma_7_21_ff`, `lemma_7_21_sf`, `lemma_7_21_fs`, and
  `lemma_7_21_imm`).
* Lemma 7.23 (`lemma_7_23`, `VAL_counter1`): `Counter₁[a]` is a counter with `v_i = δ^i`.

The levels: `check_{>0}` is an object over `L0 α` (`SAvail_zero`), `Counter₁[a]` an object over
`L1 α = (L0 α).succ` (`SAvail_one`).

The proofs follow the paper: sets of configurations closed under all generic steps, and explicit
computations. In Lemma 7.21 only the third family of sets of the paper is used: the tape `a` does
not change along computations (Lemma 7.22, with the immutability of `a` in `copy`), so the other
two families are not needed. In Lemma 7.23, `VAL` is computed with Proposition 7.17 (one invariant
set for each operation) and the value edges of `inc()`; the `IO`-relations then follow from a
potential (the exponent of `a`, lowered by one at `q` and `f` of `inc()`) that every generic step
preserves, and from one more invariant set for `check()`.
-/

namespace SMachineEmulation

namespace SStar

namespace Ex719

open FreeGroup CW

/-- the tapes of Example 7.19 -/
inductive Tape
  | a | b | c | d
  deriving DecidableEq, Fintype

variable {α : Type} (δ : α)

/-! ### Words over `{δ}` -/

theorem mem_wordsOver_singleton {x : FreeGroup α} :
    x ∈ wordsOver ({δ} : Set α) ↔ ∃ n : ℤ, x = of δ ^ n := by
  rw [wordsOver, Set.image_singleton, Subgroup.mem_closure_singleton]
  exact ⟨fun ⟨n, h⟩ => ⟨n, h.symm⟩, fun ⟨n, h⟩ => ⟨n, h.symm⟩⟩

theorem zpow_inj {m n : ℤ} : of δ ^ m = of δ ^ n ↔ m = n := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg
    (fun x => Multiplicative.toAdd (FreeGroup.lift (fun _ : α => Multiplicative.ofAdd (1 : ℤ)) x)) h
  simpa using this

theorem zpow_eq_one {n : ℤ} : of δ ^ n = 1 ↔ n = 0 := by
  rw [← zpow_zero (of δ), zpow_inj]

/-- the hardware with the tapes `I`, all with the alphabet `{δ}` -/
def hwδ (I : Finset Tape) : HW Tape α where
  I := I
  A i := if i ∈ I then {δ} else ∅
  A_eq _ hi := by simp [hi]

theorem hwδ_A {I : Finset Tape} {i : Tape} (hi : i ∈ (hwδ δ I).I) :
    (((hwδ δ I).A i : Finset α) : Set α) = {δ} := by
  have : i ∈ I := hi
  simp [hwδ, this]

theorem zpow_mem_hwδ {I : Finset Tape} {i : Tape} (hi : i ∈ (hwδ δ I).I) (k : ℤ) :
    of δ ^ k ∈ wordsOver (((hwδ δ I).A i : Finset α) : Set α) := by
  rw [hwδ_A δ hi]
  exact zpow_mem (of_mem_wordsOver (Set.mem_singleton δ)) k

omit δ in
theorem mem_toSG_L {H : HW Tape α} {x : {i // i ∈ H.I} → FreeGroup α} :
    x ∈ H.toSG.L ↔ ∀ i, x i ∈ wordsOver ((H.A i.1 : Finset α) : Set α) :=
  Iff.rfl

theorem mem_L_hwδ {I : Finset Tape} {x : {i // i ∈ (hwδ δ I).I} → FreeGroup α} :
    x ∈ (hwδ δ I).toSG.L ↔ ∀ i, ∃ n : ℤ, x i = of δ ^ n := by
  rw [mem_toSG_L]
  refine forall_congr' fun i => ?_
  rw [hwδ_A δ i.2]
  exact mem_wordsOver_singleton δ

/-- the action over `hwδ δ I` with the transformations `[i → δ^{t i} i]` and the guards
`[i = δ^k]` for `g i = some k` -/
def actδ (I : Finset Tape) (t : Tape → ℤ) (g : Tape → Option ℤ) : SGAction (hwδ δ I).toSG :=
  mkAct _ (fun i => of δ ^ t i) 1 (fun i => (g i).map fun k => of δ ^ k)
    (fun _ hi => zpow_mem_hwδ δ hi _) (fun _ _ => one_mem _)
    (fun _ hi u h => by
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 h
      exact zpow_mem_hwδ δ hi _)

section actδ

variable {δ} {I : Finset Tape} {t : Tape → ℤ} {g : Tape → Option ℤ}

theorem actδ_trans (x : {i // i ∈ (hwδ δ I).I} → FreeGroup α) (i : {i // i ∈ (hwδ δ I).I}) :
    (actδ δ I t g).trans x i = of δ ^ t i.1 * x i := by
  simp [actδ, mkAct, SGAction.trans]

theorem actδ_trans_zpow {x : {i // i ∈ (hwδ δ I).I} → FreeGroup α} {i : {i // i ∈ (hwδ δ I).I}}
    {n : ℤ} (h : x i = of δ ^ n) : (actδ δ I t g).trans x i = of δ ^ (t i.1 + n) := by
  rw [actδ_trans, h, ← zpow_add]

theorem actδ_accepts {x : {i // i ∈ (hwδ δ I).I} → FreeGroup α} :
    (actδ δ I t g).Accepts x ↔ ∀ i k, g i.1 = some k → x i = of δ ^ k := by
  constructor
  · intro h i k hk
    exact h i _ (by simp [actδ, mkAct, hk])
  · intro h i u hu
    simp only [actδ, mkAct, Option.map_eq_some_iff] at hu
    obtain ⟨k, hk, rfl⟩ := hu
    exact h i k hk

theorem actδ_accepts_of {x : {i // i ∈ (hwδ δ I).I} → FreeGroup α}
    (h : ∀ i k, g i.1 = some k → x i = of δ ^ k) : (actδ δ I t g).Accepts x :=
  actδ_accepts.2 h

theorem guardOne_actδ {i : Tape} (hi : i ∈ I) (hg : g i = some 0) :
    Act0.GuardOne (actδ δ I t g) i :=
  guardOne_mkAct.2 ⟨hi, by simp [hg]⟩

theorem guardOne_inv_actδ {i : Tape} (hi : i ∈ I) {k : ℤ} (hg : g i = some k) (ht : t i + k = 0) :
    Act0.GuardOne (actδ δ I t g).inv i :=
  guardOne_inv_mkAct.2 ⟨hi, by simp [hg, ← zpow_add, ht]⟩

theorem not_mentions_actδ {i : Tape} (ht : t i = 0) (hg : g i = none) :
    ¬ Act0.Mentions (actδ δ I t g) i := by
  intro h
  obtain ⟨-, h⟩ := mentions_mkAct.1 h
  simp [ht, hg] at h

theorem immVar_actδ {i : Tape} (ht : t i = 0) : Act0.ImmVar (actδ δ I t g) i :=
  immVar_mkAct.2 fun _ => ⟨by simp [ht], rfl⟩

end actδ

/-! ### `div2(b)` -/

/-- the states of `div2` and `check_{>0}` -/
inductive St
  | s | q₁ | q₂ | f
  deriving DecidableEq, Fintype

/-- the edges of `div2` -/
inductive DE
  | e₁ | e₂ | e₃ | e₄ | e₅ | e₆
  deriving DecidableEq, Fintype

/-- the tail of an edge of `div2` -/
def DE.tail : DE → St
  | .e₁ => .s
  | .e₂ => .q₁
  | .e₃ => .q₁
  | .e₄ => .q₁
  | .e₅ => .q₂
  | .e₆ => .q₂

/-- the head of an edge of `div2` -/
def DE.head : DE → St
  | .e₁ => .q₁
  | .e₂ => .q₁
  | .e₃ => .q₂
  | .e₄ => .q₂
  | .e₅ => .q₂
  | .e₆ => .f

/-- the exponent of the transformation of `b` on an edge of `div2`: `[b → δ^{tb} b]` -/
def DE.tb : DE → ℤ
  | .e₁ => 0
  | .e₂ => -2
  | .e₃ => 0
  | .e₄ => 1
  | .e₅ => 1
  | .e₆ => 0

/-- the exponent of the transformation of `d` on an edge of `div2`: `[d → δ^{td} d]` -/
def DE.td : DE → ℤ
  | .e₁ => 0
  | .e₂ => 1
  | .e₃ => 0
  | .e₄ => 0
  | .e₅ => -1
  | .e₆ => 0

/-- the guard on `b` of an edge of `div2`: `[b = δ^k]` -/
def DE.gb : DE → Option ℤ
  | .e₁ => none
  | .e₂ => none
  | .e₃ => some 0
  | .e₄ => some (-1)
  | .e₅ => none
  | .e₆ => none

/-- the guard on `d` of an edge of `div2`: `[d = δ^k]` -/
def DE.gd : DE → Option ℤ
  | .e₁ => some 0
  | .e₂ => none
  | .e₃ => none
  | .e₄ => none
  | .e₅ => none
  | .e₆ => some 0

/-- the transformations of an edge of `div2` -/
def tD (e : DE) : Tape → ℤ
  | .a => 0
  | .b => e.tb
  | .c => 0
  | .d => e.td

/-- the guards of an edge of `div2` -/
def gD (e : DE) : Tape → Option ℤ
  | .a => none
  | .b => e.gb
  | .c => none
  | .d => e.gd

/-- the hardware of `div2(b)` -/
abbrev hwD : HW Tape α := hwδ δ {.b, .d}

/-- the action of an edge of `div2(b)` -/
abbrev actD (e : DE) : SGAction (hwD δ).toSG := actδ δ {Tape.b, Tape.d} (tD e) (gD e)

/-- the edges of `div2(b)` (CW23, Figure 7) -/
def edgeD (e : DE) : St × St × SGAction (hwD δ).toSG := (e.tail, e.head, actD δ e)

theorem hbD : Tape.b ∈ (hwD δ).I := Finset.mem_insert_self _ _

theorem hdD : Tape.d ∈ (hwD δ).I := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- `div2(b)` (CW23, Example 7.19) -/
def div2Op : Op0 Tape α where
  S := St
  G := Graph.build (hwD δ) ∅ Set.finite_empty (Set.range (edgeD δ)) ∅ (Set.finite_range _)
    Set.finite_empty (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
    (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
  ext := {.b}
  val := ∅
  ext_sub := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    exact hbD δ
  val_sub := Finset.empty_subset _
  disjoint := Finset.disjoint_empty_right _
  s := .s
  f := .f
  connected := Graph.connected_of _ .s fun t => by
    cases t
    · exact .refl
    · exact .single (Graph.fAdj_build₀ (p := edgeD δ .e₁) ⟨.e₁, rfl⟩)
    · exact .tail (.single (Graph.fAdj_build₀ (p := edgeD δ .e₁) ⟨.e₁, rfl⟩))
        (Graph.fAdj_build₀ (p := edgeD δ .e₃) ⟨.e₃, rfl⟩)
    · exact .tail (.tail (.single (Graph.fAdj_build₀ (p := edgeD δ .e₁) ⟨.e₁, rfl⟩))
        (Graph.fAdj_build₀ (p := edgeD δ .e₃) ⟨.e₃, rfl⟩))
        (Graph.fAdj_build₀ (p := edgeD δ .e₆) ⟨.e₆, rfl⟩)
  condO := by
    refine Graph.condO_build (fun _ => {St.s, St.f}) (fun _ _ => Or.inl rfl)
      (fun _ _ => Or.inr (Set.mem_singleton _)) ?_ ?_ (fun _ _ p hp => hp.elim)
    · rintro i ⟨hi, hie, -⟩ p ⟨e, rfl⟩ ht
      have hid : i = .d := by
        have : i ∈ ({.b, .d} : Finset Tape) := hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at this hie
        tauto
      subst hid
      cases e <;> simp [edgeD, DE.tail] at ht
      exact Or.inl (guardOne_actδ (by simp) rfl)
    · rintro i ⟨hi, hie, -⟩ p ⟨e, rfl⟩ ht
      have hid : i = .d := by
        have : i ∈ ({.b, .d} : Finset Tape) := hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at this hie
        tauto
      subst hid
      cases e <;> simp [edgeD, DE.head] at ht
      exact Or.inl (guardOne_inv_actδ (by simp) rfl (by simp [tD, DE.td]))
  inst_val _ h := h.elim
  imm := ∅
  imm_sub := Finset.empty_subset _

instance : Finite (div2Op δ).S := inferInstanceAs (Finite St)

theorem div2_E : (div2Op δ).G.E = Graph.buildE (hwD δ) (Set.range (edgeD δ)) ∅ := rfl

/-- `div2(b)` as an object of degree `0` -/
def div2Obj : Obj0 Tape α := Obj.single (div2Op δ)

/-! ### Lemma 7.20 -/

/-- the word of `div2` with `b = δ^{nb}` and `d = δ^{nd}` -/
def wD (nb nd : ℤ) : (div2Op δ).G.W := fun i => if i.1 = .b then of δ ^ nb else of δ ^ nd

theorem wD_b (nb nd : ℤ) : wD δ nb nd ⟨.b, hbD δ⟩ = of δ ^ nb := by simp [wD]

theorem wD_d (nb nd : ℤ) : wD δ nb nd ⟨.d, hdD δ⟩ = of δ ^ nd := by simp [wD]

theorem eq_wD {x : (div2Op δ).G.W} {nb nd : ℤ} (hb : x ⟨.b, hbD δ⟩ = of δ ^ nb)
    (hd : x ⟨.d, hdD δ⟩ = of δ ^ nd) : x = wD δ nb nd := by
  funext ⟨i, hi⟩
  have : i ∈ ({.b, .d} : Finset Tape) := hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl
  · rw [hb, wD_b]
  · rw [hd, wD_d]

theorem wD_mem_L (nb nd : ℤ) : wD δ nb nd ∈ (div2Op δ).G.H.toSG.L := by
  refine (mem_L_hwδ δ).2 fun i => ?_
  by_cases h : i.1 = .b
  · exact ⟨nb, by simp [wD, h]⟩
  · exact ⟨nd, by simp [wD, h]⟩

theorem exists_wD {x : (div2Op δ).G.W} (hx : x ∈ (div2Op δ).G.H.toSG.L) :
    ∃ nb nd, x = wD δ nb nd := by
  obtain ⟨nb, hb⟩ := (mem_L_hwδ δ).1 hx ⟨.b, hbD δ⟩
  obtain ⟨nd, hd⟩ := (mem_L_hwδ δ).1 hx ⟨.d, hdD δ⟩
  exact ⟨nb, nd, eq_wD δ hb hd⟩

/-- the invariant of the sets `C_j` of the proof of Lemma 7.20, on the exponents of `b` and `d` -/
def invD (j : ℤ) : St → ℤ → ℤ → Prop
  | .s, nb, nd => nd = 0 ∧ (nb = 2 * j ∨ nb = 2 * j - 1)
  | .q₁, nb, nd => nb + 2 * nd = 2 * j ∨ nb + 2 * nd = 2 * j - 1
  | .q₂, nb, nd => nb + nd = j
  | .f, nb, nd => nd = 0 ∧ nb = j

/-- the sets `C_j` of the proof of Lemma 7.20 -/
def CD (j : ℤ) : Set ((div2Op δ).G.W × St) :=
  {c | ∃ nb nd : ℤ, c.1 = wD δ nb nd ∧ invD j c.2 nb nd}

theorem wD_inj {nb nd nb' nd' : ℤ} (h : wD δ nb nd = wD δ nb' nd') : nb = nb' ∧ nd = nd' := by
  have hb := congrFun h ⟨.b, hbD δ⟩
  have hd := congrFun h ⟨.d, hdD δ⟩
  rw [wD_b, wD_b, zpow_inj] at hb
  rw [wD_d, wD_d, zpow_inj] at hd
  exact ⟨hb, hd⟩

theorem mem_CD {j nb nd : ℤ} {t : St} : (wD δ nb nd, t) ∈ CD δ j ↔ invD j t nb nd := by
  constructor
  · rintro ⟨nb', nd', h, ht⟩
    obtain ⟨rfl, rfl⟩ := wD_inj δ h
    exact ht
  · intro h
    exact ⟨nb, nd, rfl, h⟩

theorem mem_CD_of_eq {j nb nd : ℤ} {t : St} {x : (div2Op δ).G.W} (hx : x = wD δ nb nd) :
    (x, t) ∈ CD δ j ↔ invD j t nb nd := by
  subst hx
  exact mem_CD δ

theorem actD_trans (e : DE) (nb nd : ℤ) :
    (actD δ e).trans (wD δ nb nd) = wD δ (e.tb + nb) (e.td + nd) :=
  eq_wD δ (actδ_trans_zpow (wD_b δ nb nd)) (actδ_trans_zpow (wD_d δ nb nd))

theorem actD_accepts {e : DE} {nb nd : ℤ} :
    (actD δ e).Accepts (wD δ nb nd) ↔
      (∀ k, e.gb = some k → nb = k) ∧ (∀ k, e.gd = some k → nd = k) := by
  refine actδ_accepts.trans ⟨fun h => ⟨fun k hk => ?_, fun k hk => ?_⟩, ?_⟩
  · exact (zpow_inj δ).1 ((wD_b δ nb nd).symm.trans (h ⟨.b, hbD δ⟩ k hk))
  · exact (zpow_inj δ).1 ((wD_d δ nb nd).symm.trans (h ⟨.d, hdD δ⟩ k hk))
  · rintro ⟨hb, hd⟩ ⟨i, hi⟩ k hk
    have : i ∈ ({.b, .d} : Finset Tape) := hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact (wD_b δ nb nd).trans (by rw [hb k hk])
    · exact (wD_d δ nb nd).trans (by rw [hd k hk])

/-- The sets `C_j` are closed under generic steps. -/
theorem CD_gstep (j : ℤ) {c c' : (div2Op δ).G.W × St}
    (h : (div2Op δ).G.GStep (σ0 Tape α) c c') : c ∈ CD δ j ↔ c' ∈ CD δ j := by
  refine Graph.iff_of_gstep_build (σ0 Tape α) (div2_E δ) (CD δ j) ?_ (fun p hp => hp.elim) h
  rintro p ⟨e, rfl⟩ x hx hacc
  rw [Graph.GL_zero] at hx
  obtain ⟨nb, nd, rfl⟩ := exists_wD δ hx
  show (wD δ nb nd, e.tail) ∈ CD δ j ↔
    ((actD δ e).trans (wD δ nb nd), e.head) ∈ CD δ j
  obtain ⟨gb, gd⟩ := (actD_accepts δ).1 hacc
  refine (mem_CD δ).trans (Iff.trans ?_ (mem_CD_of_eq δ (actD_trans δ e nb nd)).symm)
  cases e <;> simp only [DE.tail, DE.head, DE.tb, DE.td, invD] <;>
    first
    | (constructor <;> intro hh <;> omega)
    | (have := gd 0 rfl; constructor <;> intro hh <;> omega)
    | (have := gb 0 rfl; constructor <;> intro hh <;> omega)
    | (have := gb (-1) rfl; constructor <;> intro hh <;> omega)

theorem CD_REACH (j : ℤ) {c c' : (div2Op δ).G.W × St}
    (h : (c, c') ∈ (div2Op δ).G.REACH (σ0 Tape α)) (hc : c ∈ CD δ j) : c' ∈ CD δ j :=
  Graph.mem_of_REACH (σ0 Tape α) _ (fun _ _ hs hc => (CD_gstep δ j hs).1 hc) h hc

/-- one application of an edge of `div2` -/
theorem reach_edgeD (e : DE) {nb nd nb' nd' : ℤ} (hb : ∀ k, e.gb = some k → nb = k)
    (hd : ∀ k, e.gd = some k → nd = k) (hb' : nb' = e.tb + nb) (hd' : nd' = e.td + nd) :
    ((wD δ nb nd, e.tail), (wD δ nb' nd', e.head)) ∈ (div2Op δ).G.REACH (σ0 Tape α) := by
  have hs : (div2Op δ).G.GStep (σ0 Tape α) (wD δ nb nd, (edgeD δ e).1)
      ((edgeD δ e).2.2.trans (wD δ nb nd), (edgeD δ e).2.1) :=
    Graph.gstep_build₀ (σ0 Tape α) (div2_E δ) (p := edgeD δ e) (Set.mem_range_self e)
      (by rw [Graph.GL_zero]; exact wD_mem_L δ nb nd)
      (by rw [Graph.GL_zero]; exact SGAction.trans_mem _ (wD_mem_L δ nb nd))
      ((actD_accepts δ).2 ⟨hb, hd⟩)
  have e' : (edgeD δ e).2.2.trans (wD δ nb nd) = wD δ nb' nd' := by
    rw [hb', hd']
    exact actD_trans δ e nb nd
  rw [e'] at hs
  exact Graph.REACH_of_gstep _ _ hs

theorem reach_loop₂ (nb nd : ℤ) (k : ℕ) :
    ((wD δ nb nd, St.q₁), (wD δ (nb - 2 * k) (nd + k), St.q₁)) ∈
      (div2Op δ).G.REACH (σ0 Tape α) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero]
    exact Graph.REACH_refl _ _ (by rw [Graph.GL_zero]; exact wD_mem_L δ nb nd)
  | succ k ih =>
    refine Graph.REACH_trans _ _ ih ?_
    exact reach_edgeD δ .e₂ (fun _ h => by simp [DE.gb] at h) (fun _ h => by simp [DE.gd] at h)
      (by simp only [DE.tb]; omega) (by simp only [DE.td]; omega)

theorem reach_loop₂' (nb nd k : ℤ) :
    ((wD δ nb nd, St.q₁), (wD δ (nb - 2 * k) (nd + k), St.q₁)) ∈
      (div2Op δ).G.REACH (σ0 Tape α) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact reach_loop₂ δ nb nd n
  · have := reach_loop₂ δ (nb + 2 * n) (nd - n) n
    rw [show nb + 2 * (n : ℤ) - 2 * n = nb by ring, show nd - (n : ℤ) + n = nd by ring] at this
    rw [show nb - 2 * -(n : ℤ) = nb + 2 * n by ring, show nd + -(n : ℤ) = nd - n by ring]
    exact Graph.REACH_symm _ _ this

theorem reach_loop₅ (nb nd : ℤ) (k : ℕ) :
    ((wD δ nb nd, St.q₂), (wD δ (nb + k) (nd - k), St.q₂)) ∈
      (div2Op δ).G.REACH (σ0 Tape α) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, add_zero]
    exact Graph.REACH_refl _ _ (by rw [Graph.GL_zero]; exact wD_mem_L δ nb nd)
  | succ k ih =>
    refine Graph.REACH_trans _ _ ih ?_
    exact reach_edgeD δ .e₅ (fun _ h => by simp [DE.gb] at h) (fun _ h => by simp [DE.gd] at h)
      (by simp only [DE.tb]; omega) (by simp only [DE.td]; omega)

theorem reach_loop₅' (nb nd k : ℤ) :
    ((wD δ nb nd, St.q₂), (wD δ (nb + k) (nd - k), St.q₂)) ∈
      (div2Op δ).G.REACH (σ0 Tape α) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact reach_loop₅ δ nb nd n
  · have := reach_loop₅ δ (nb - n) (nd + n) n
    rw [show nb - (n : ℤ) + n = nb by ring, show nd + (n : ℤ) - n = nd by ring] at this
    rw [show nb + -(n : ℤ) = nb - n by ring, show nd - -(n : ℤ) = nd + n by ring]
    exact Graph.REACH_symm _ _ this

/-- The computation of the proof of Lemma 7.20: `(δ^{2j-ε}, 1)` at `s` reaches `(δ^j, 1)` at
`f`. -/
theorem reach_div2 (j ε : ℤ) (hε : ε = 0 ∨ ε = 1) :
    ((wD δ (2 * j - ε) 0, St.s), (wD δ j 0, St.f)) ∈ (div2Op δ).G.REACH (σ0 Tape α) := by
  have h₁ : ((wD δ (2 * j - ε) 0, St.s), (wD δ (2 * j - ε) 0, St.q₁)) ∈
      (div2Op δ).G.REACH (σ0 Tape α) :=
    reach_edgeD δ .e₁ (fun _ h => by simp [DE.gb] at h)
      (fun _ h => by simp only [DE.gd, Option.some.injEq] at h; omega)
      (by simp only [DE.tb]; omega) (by simp only [DE.td]; omega)
  have h₂ := reach_loop₂' δ (2 * j - ε) 0 j
  rw [show 2 * j - ε - 2 * j = -ε by ring, zero_add] at h₂
  have h₃ : ((wD δ (-ε) j, St.q₁), (wD δ 0 j, St.q₂)) ∈ (div2Op δ).G.REACH (σ0 Tape α) := by
    rcases hε with rfl | rfl
    · exact reach_edgeD δ .e₃ (fun _ h => by simp only [DE.gb, Option.some.injEq] at h; omega)
        (fun _ h => by simp [DE.gd] at h) (by simp only [DE.tb]; omega)
        (by simp only [DE.td]; omega)
    · exact reach_edgeD δ .e₄ (fun _ h => by simp only [DE.gb, Option.some.injEq] at h; omega)
        (fun _ h => by simp [DE.gd] at h) (by simp only [DE.tb]; omega)
        (by simp only [DE.td]; omega)
  have h₄ := reach_loop₅' δ 0 j j
  rw [zero_add, sub_self] at h₄
  have h₅ : ((wD δ j 0, St.q₂), (wD δ j 0, St.f)) ∈ (div2Op δ).G.REACH (σ0 Tape α) :=
    reach_edgeD δ .e₆ (fun _ h => by simp [DE.gb] at h)
      (fun _ h => by simp only [DE.gd, Option.some.injEq] at h; omega)
      (by simp only [DE.tb]; omega) (by simp only [DE.td]; omega)
  exact Graph.REACH_trans _ _ (Graph.REACH_trans _ _ (Graph.REACH_trans _ _
    (Graph.REACH_trans _ _ h₁ h₂) h₃) h₄) h₅

theorem memD_ext : Tape.b ∈ (div2Op δ).ext := Finset.mem_singleton_self _

theorem div2_val : (div2Obj δ).val = ∅ := rfl

/-- the word `u ⊔ 1^int` of `div2` -/
theorem div2_mkWord (m : Fin (div2Obj δ).k) (c : OW α (div2Op δ).ext (div2Op δ).val) {n : ℤ}
    (hx : c.1 ⟨.b, memD_ext δ⟩ = of δ ^ n) : (div2Obj δ).mkWord m c = wD δ n 0 := by
  refine eq_wD δ ?_ ?_
  · show (div2Obj δ).mkWord m c ⟨.b, hbD δ⟩ = _
    dsimp only [Obj.mkWord]
    split
    · exact hx
    · next h => exact absurd (memD_ext δ) h
  · show (div2Obj δ).mkWord m c ⟨.d, hdD δ⟩ = _
    dsimp only [Obj.mkWord]
    split
    · next h => exact absurd (show Tape.d ∈ ({Tape.b} : Finset Tape) from h) (by simp)
    · split
      · next h => exact absurd (show Tape.d ∈ (∅ : Finset Tape) from h) (Finset.notMem_empty _)
      · exact (zpow_zero _).symm

theorem div2_ND {m : Fin (div2Obj δ).k} {x : Wd α (div2Op δ).ext} {v : Wd α (div2Op δ).val} :
    (x, v) ∈ (div2Obj δ).ND (σ0 Tape α) m ↔ ∃ n : ℤ, x ⟨.b, memD_ext δ⟩ = of δ ^ n := by
  constructor
  · intro h
    have := h.1 ⟨.b, memD_ext δ⟩
    change x ⟨.b, memD_ext δ⟩ ∈ wordsOver (((hwD δ).A Tape.b : Finset α) : Set α) at this
    rw [hwδ_A δ (hbD δ)] at this
    exact (mem_wordsOver_singleton δ).1 this
  · rintro ⟨n, hn⟩
    refine ⟨fun y => ?_, Obj.mem_VAL_of_val_eq_empty _ _ (div2_val δ) _⟩
    obtain ⟨y, hy⟩ := y
    have hy' : y = Tape.b := Finset.mem_singleton.1 hy
    subst hy'
    show x ⟨Tape.b, memD_ext δ⟩ ∈ wordsOver (((hwD δ).A Tape.b : Finset α) : Set α)
    rw [hn]
    exact zpow_mem_hwδ δ (hbD δ) n

theorem div2_IO_iff (m : Fin (div2Obj δ).k) {x₁ x₂ : Wd α (div2Op δ).ext}
    {v₁ v₂ : Wd α (div2Op δ).val} {p q : Bool} :
    (div2Obj δ).IO (σ0 Tape α) m ((x₁, v₁), p) ((x₂, v₂), q) ↔
      ∃ n₁ n₂ : ℤ, x₁ ⟨.b, memD_ext δ⟩ = of δ ^ n₁ ∧ x₂ ⟨.b, memD_ext δ⟩ = of δ ^ n₂ ∧
        ((wD δ n₁ 0, (div2Obj δ).st m p), (wD δ n₂ 0, (div2Obj δ).st m q)) ∈
          (div2Op δ).G.REACH (σ0 Tape α) := by
  rw [Obj.IO_iff]
  have key : ∀ {w₁ w₂ w₁' w₂' : (div2Op δ).G.W}, w₁ = w₁' → w₂ = w₂' →
      (((w₁, (div2Obj δ).st m p), (w₂, (div2Obj δ).st m q)) ∈ (div2Op δ).G.REACH (σ0 Tape α) ↔
        ((w₁', (div2Obj δ).st m p), (w₂', (div2Obj δ).st m q)) ∈
          (div2Op δ).G.REACH (σ0 Tape α)) := by
    rintro _ _ _ _ rfl rfl
    exact Iff.rfl
  constructor
  · rintro ⟨h₁, h₂, h⟩
    obtain ⟨n₁, hn₁⟩ := (div2_ND δ).1 h₁
    obtain ⟨n₂, hn₂⟩ := (div2_ND δ).1 h₂
    exact ⟨n₁, n₂, hn₁, hn₂,
      (key (div2_mkWord δ m (x₁, v₁) hn₁) (div2_mkWord δ m (x₂, v₂) hn₂)).1 h⟩
  · rintro ⟨n₁, n₂, hn₁, hn₂, h⟩
    exact ⟨(div2_ND δ).2 ⟨n₁, hn₁⟩, (div2_ND δ).2 ⟨n₂, hn₂⟩,
      (key (div2_mkWord δ m (x₁, v₁) hn₁) (div2_mkWord δ m (x₂, v₂) hn₂)).2 h⟩

/-- **Lemma 7.20 (s, f)** (CW23): `IO^{s,f}_{div2} = {(δ^{2j-ε}, δ^j) | j ∈ ℤ, ε ∈ {0, 1}}`. -/
theorem lemma_7_20_sf (m : Fin (div2Obj δ).k) {x₁ x₂ : Wd α (div2Op δ).ext}
    {v₁ v₂ : Wd α (div2Op δ).val} :
    (div2Obj δ).IO (σ0 Tape α) m ((x₁, v₁), false) ((x₂, v₂), true) ↔
      ∃ j ε : ℤ, (ε = 0 ∨ ε = 1) ∧ x₁ ⟨.b, memD_ext δ⟩ = of δ ^ (2 * j - ε) ∧
        x₂ ⟨.b, memD_ext δ⟩ = of δ ^ j := by
  refine (div2_IO_iff δ m).trans ⟨?_, ?_⟩
  · rintro ⟨n₁, n₂, hn₁, hn₂, h⟩
    have hc : (wD δ n₁ 0, St.s) ∈ CD δ ((n₁ + 1) / 2) := (mem_CD δ).2 ⟨rfl, by omega⟩
    have h' : invD ((n₁ + 1) / 2) St.f n₂ 0 := (mem_CD δ).1 (CD_REACH δ _ h hc)
    obtain ⟨-, h'⟩ := h'
    exact ⟨(n₁ + 1) / 2, 2 * ((n₁ + 1) / 2) - n₁, by omega, by rw [hn₁, zpow_inj]; omega,
      by rw [hn₂, h']⟩
  · rintro ⟨j, ε, hε, h₁, h₂⟩
    exact ⟨_, _, h₁, h₂, reach_div2 δ j ε hε⟩

/-- **Lemma 7.20 (s, s)** (CW23):
`IO^{s,s}_{div2} = {(δ^{2j-ε}, δ^{2j-ε'}) | j ∈ ℤ, ε, ε' ∈ {0, 1}}`. -/
theorem lemma_7_20_ss (m : Fin (div2Obj δ).k) {x₁ x₂ : Wd α (div2Op δ).ext}
    {v₁ v₂ : Wd α (div2Op δ).val} :
    (div2Obj δ).IO (σ0 Tape α) m ((x₁, v₁), false) ((x₂, v₂), false) ↔
      ∃ j ε ε' : ℤ, (ε = 0 ∨ ε = 1) ∧ (ε' = 0 ∨ ε' = 1) ∧
        x₁ ⟨.b, memD_ext δ⟩ = of δ ^ (2 * j - ε) ∧ x₂ ⟨.b, memD_ext δ⟩ = of δ ^ (2 * j - ε') := by
  refine (div2_IO_iff δ m).trans ⟨?_, ?_⟩
  · rintro ⟨n₁, n₂, hn₁, hn₂, h⟩
    have hc : (wD δ n₁ 0, St.s) ∈ CD δ ((n₁ + 1) / 2) := (mem_CD δ).2 ⟨rfl, by omega⟩
    have h' : invD ((n₁ + 1) / 2) St.s n₂ 0 := (mem_CD δ).1 (CD_REACH δ _ h hc)
    obtain ⟨-, h'⟩ := h'
    exact ⟨(n₁ + 1) / 2, 2 * ((n₁ + 1) / 2) - n₁, 2 * ((n₁ + 1) / 2) - n₂, by omega, by omega,
      by rw [hn₁, zpow_inj]; omega, by rw [hn₂, zpow_inj]; omega⟩
  · rintro ⟨j, ε, ε', hε, hε', h₁, h₂⟩
    exact ⟨_, _, h₁, h₂, Graph.REACH_trans _ _ (reach_div2 δ j ε hε)
      (Graph.REACH_symm _ _ (reach_div2 δ j ε' hε'))⟩

/-- **Lemma 7.20 (f, f)** (CW23): `IO^{f,f}_{div2} = {(δ^j, δ^j) | j ∈ ℤ}`. -/
theorem lemma_7_20_ff (m : Fin (div2Obj δ).k) {x₁ x₂ : Wd α (div2Op δ).ext}
    {v₁ v₂ : Wd α (div2Op δ).val} :
    (div2Obj δ).IO (σ0 Tape α) m ((x₁, v₁), true) ((x₂, v₂), true) ↔
      ∃ j : ℤ, x₁ ⟨.b, memD_ext δ⟩ = of δ ^ j ∧ x₂ ⟨.b, memD_ext δ⟩ = of δ ^ j := by
  refine (div2_IO_iff δ m).trans ⟨?_, ?_⟩
  · rintro ⟨n₁, n₂, hn₁, hn₂, h⟩
    have hc : (wD δ n₁ 0, St.f) ∈ CD δ n₁ := (mem_CD δ).2 ⟨rfl, rfl⟩
    have h' : invD n₁ St.f n₂ 0 := (mem_CD δ).1 (CD_REACH δ _ h hc)
    obtain ⟨-, h'⟩ := h'
    exact ⟨n₁, hn₁, by rw [hn₂, h']⟩
  · rintro ⟨j, h₁, h₂⟩
    exact ⟨j, j, h₁, h₂, Graph.REACH_refl _ _ (by rw [Graph.GL_zero]; exact wD_mem_L δ j 0)⟩

/-- Lemma 7.20 (f, s), by symmetry. -/
theorem lemma_7_20_fs (m : Fin (div2Obj δ).k) {x₁ x₂ : Wd α (div2Op δ).ext}
    {v₁ v₂ : Wd α (div2Op δ).val} :
    (div2Obj δ).IO (σ0 Tape α) m ((x₁, v₁), true) ((x₂, v₂), false) ↔
      ∃ j ε : ℤ, (ε = 0 ∨ ε = 1) ∧ x₁ ⟨.b, memD_ext δ⟩ = of δ ^ j ∧
        x₂ ⟨.b, memD_ext δ⟩ = of δ ^ (2 * j - ε) := by
  constructor
  · intro h
    obtain ⟨j, ε, hε, h₁, h₂⟩ := (lemma_7_20_sf δ m).1 (Obj.IO_symm _ _ h)
    exact ⟨j, ε, hε, h₂, h₁⟩
  · rintro ⟨j, ε, hε, h₁, h₂⟩
    exact Obj.IO_symm _ _ ((lemma_7_20_sf δ m).2 ⟨j, ε, hε, h₂, h₁⟩)

/-! ### `check_{>0}(a)` -/

/-- the tapes `a`, `b`, `c` of `copy` (Example 5.4) as elements of `Tape` -/
def φ7 : Copy.Idx ↪ Tape where
  toFun
    | .a => .a
    | .b => .b
    | .c => .c
  inj' := by
    intro x y h
    cases x <;> cases y <;> first | rfl | cases h

/-- `copy_{δ}(a, b)` as an object of degree `0` -/
noncomputable def copy7 : Obj0 Tape α :=
  Obj.single (ofOperation (Copy.op ({δ} : Set α)) φ7 ∅ (Finset.empty_subset _))

theorem copy7_val : (copy7 δ).val = ∅ := copy_val ({δ} : Set α) φ7 ∅ (Finset.empty_subset _)

theorem hca : φ7 .a ∈ (ofOperation (Copy.op ({δ} : Set α)) φ7 ∅ (Finset.empty_subset _)).ext :=
  copy_mem_ext_a ({δ} : Set α) φ7 ∅ (Finset.empty_subset _)

theorem hcb : φ7 .b ∈ (ofOperation (Copy.op ({δ} : Set α)) φ7 ∅ (Finset.empty_subset _)).ext :=
  copy_mem_ext_b ({δ} : Set α) φ7 ∅ (Finset.empty_subset _)

theorem copy7_A (j : Copy.Idx) :
    (((hwOf (Copy.op ({δ} : Set α)) φ7).A (φ7 j) : Finset α) : Set α) = {δ} :=
  hwOf_A (Copy.op ({δ} : Set α)) φ7 j

omit δ in
/-- level `0` of the hierarchy: the objects of degree `0` with the semantics of Section 7 -/
noncomputable abbrev L0 (α : Type) : Level Tape α :=
  ⟨Obj0 Tape α, Obj.semIface (σ0 Tape α), Obj.semSem (σ0 Tape α)⟩

omit δ in
theorem SAvail_zero : SAvail Tape α 0 = L0 α := rfl

/-- the instance `copy_{δ}` -/
noncomputable def instC : Inst (L0 α).O (L0 α).d where
  obj := copy7 δ
  μ := id
  injOn := Set.injOn_id _
  eq_self _ _ := rfl

/-- the instance `div2` -/
noncomputable def instD : Inst (L0 α).O (L0 α).d where
  obj := div2Obj δ
  μ := id
  injOn := Set.injOn_id _
  eq_self _ _ := rfl

theorem instC_val : (instC δ).val = ∅ := by
  change id '' (((copy7 δ).val : Finset Tape) : Set Tape) = ∅
  rw [copy7_val]
  simp

theorem instD_val : (instD δ).val = ∅ := by
  change id '' (((div2Obj δ).val : Finset Tape) : Set Tape) = ∅
  rw [div2_val]
  simp

/-- the action `copy_{δ}(a, b)` -/
noncomputable def actC : PAct (L0 α).O (L0 α).d where
  inst := instC δ
  op := ⟨0, Nat.one_pos⟩
  ν := id
  injOn := Set.injOn_id _
  eq_self _ _ := rfl
  disjoint := by
    rw [instC_val]
    exact Set.disjoint_empty _

/-- the action `div2(b)` -/
noncomputable def actDv : PAct (L0 α).O (L0 α).d where
  inst := instD δ
  op := ⟨0, Nat.one_pos⟩
  ν := id
  injOn := Set.injOn_id _
  eq_self _ _ := rfl
  disjoint := by
    rw [instD_val]
    exact Set.disjoint_empty _

/-- the hardware of `check_{>0}(a)` -/
abbrev hwC : HW Tape α := hwδ δ {Tape.a, Tape.b}

theorem haC : Tape.a ∈ (hwC δ).I := Finset.mem_insert_self _ _

theorem hbC : Tape.b ∈ (hwC δ).I := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- the edges of degree `0` of `check_{>0}` -/
inductive CE0
  | e₁ | e₄
  deriving DecidableEq, Fintype

/-- the tail of an edge of degree `0` of `check_{>0}` -/
def CE0.tail : CE0 → St
  | .e₁ => .s
  | .e₄ => .q₂

/-- the head of an edge of degree `0` of `check_{>0}` -/
def CE0.head : CE0 → St
  | .e₁ => .q₁
  | .e₄ => .f

/-- the transformation `[b → δ^{tb} b]` of an edge of degree `0` of `check_{>0}` -/
def CE0.tb : CE0 → ℤ
  | .e₁ => 0
  | .e₄ => -1

/-- the guard `[b = δ^{gb}]` of an edge of degree `0` of `check_{>0}` -/
def CE0.gb : CE0 → ℤ
  | .e₁ => 0
  | .e₄ => 1

/-- the transformations of an edge of degree `0` of `check_{>0}` -/
def tC (e : CE0) : Tape → ℤ
  | .a => 0
  | .b => e.tb
  | .c => 0
  | .d => 0

/-- the guards of an edge of degree `0` of `check_{>0}` -/
def gC (e : CE0) : Tape → Option ℤ
  | .a => none
  | .b => some e.gb
  | .c => none
  | .d => none

/-- the action of an edge of degree `0` of `check_{>0}` -/
abbrev actC0 (e : CE0) : SGAction (hwC δ).toSG := actδ δ {Tape.a, Tape.b} (tC e) (gC e)

/-- the edges of degree `0` of `check_{>0}(a)` (CW23, Figure 7) -/
def edgeC0 (e : CE0) : St × St × SGAction (hwC δ).toSG := (e.tail, e.head, actC0 δ e)

/-- the edges of positive degree of `check_{>0}` -/
inductive CE1
  | e₂ | e₃
  deriving DecidableEq, Fintype

/-- the edges of positive degree of `check_{>0}(a)` (CW23, Figure 7): `copy_{δ}(a, b)` from `q₁`
to `q₂` and the loop `div2(b)` at `q₂` -/
noncomputable def edgeC1 : CE1 → St × St × PAct (L0 α).O (L0 α).d
  | .e₂ => (.q₁, .q₂, actC δ)
  | .e₃ => (.q₂, .q₂, actDv δ)

theorem hwC_A {i : Tape} (hi : i ∈ (hwC δ).I) : (((hwC δ).A i : Finset α) : Set α) = {δ} :=
  hwδ_A δ hi

/-- `check_{>0}(a)` (CW23, Example 7.19) -/
noncomputable def checkOp : Op (L0 α).O (L0 α).d where
  S := St
  G := Graph.build (hwC δ) {instC δ, instD δ} (Set.toFinite _) (Set.range (edgeC0 δ))
    (Set.range (edgeC1 δ)) (Set.finite_range _) (Set.finite_range _)
    (by
      rintro _ ⟨e, rfl⟩
      cases e
      · exact Or.inl rfl
      · exact Or.inr rfl)
    (by
      rintro x (rfl | rfl)
      · rw [instC_val]; exact Set.empty_subset _
      · rw [instD_val]; exact Set.empty_subset _)
    (by
      rintro _ ⟨e, rfl⟩
      cases e
      · refine ⟨fun x hx => ?_, fun y hy => ?_⟩
        · change x ∈ (copy7 δ).val at hx
          rw [copy7_val] at hx
          exact absurd hx (Finset.notMem_empty x)
        · change y ∈ (ofOperation (Copy.op ({δ} : Set α)) φ7 ∅ (Finset.empty_subset _)).ext at hy
          obtain ⟨j, hj, rfl⟩ := (mem_tapesOf (Copy.op ({δ} : Set α)) φ7).1 hy
          have hj' : φ7 j ∈ (hwC δ).I := by
            cases j
            · exact haC δ
            · exact hbC δ
            · cases hj
          refine ⟨hj', ?_⟩
          change (hwOf (Copy.op ({δ} : Set α)) φ7).A (φ7 j) ⊆ (hwC δ).A (φ7 j)
          refine Finset.coe_subset.1 ?_
          exact (copy7_A δ j).subset.trans (hwC_A δ hj').superset
      · refine ⟨fun x hx => ?_, fun y hy => ?_⟩
        · change x ∈ (div2Obj δ).val at hx
          rw [div2_val] at hx
          exact absurd hx (Finset.notMem_empty x)
        · change y ∈ ({Tape.b} : Finset Tape) at hy
          rw [Finset.mem_singleton] at hy
          subst hy
          refine ⟨hbC δ, ?_⟩
          change (hwD δ).A Tape.b ⊆ (hwC δ).A Tape.b
          rw [← Finset.coe_subset, hwδ_A δ (hbD δ), hwC_A δ (hbC δ)])
    (by
      rintro x (rfl | rfl) y - -
      · rw [instC_val]; exact Set.empty_disjoint _
      · rw [instD_val]; exact Set.empty_disjoint _)
    (by
      rintro x (rfl | rfl) _ _ i hi
      · rw [instC_val] at hi; exact hi.elim
      · rw [instD_val] at hi; exact hi.elim)
    (by
      rintro x (rfl | rfl) _ _ i hi
      · rw [instC_val] at hi; exact hi.elim
      · rw [instD_val] at hi; exact hi.elim)
  ext := {Tape.a}
  val := ∅
  ext_sub := Finset.singleton_subset_iff.2 (haC δ)
  val_sub := Finset.empty_subset _
  disjoint := Finset.disjoint_empty_right _
  s := .s
  f := .f
  connected := Graph.connected_of _ .s fun t => by
    cases t
    · exact .refl
    · exact .single (Graph.fAdj_build₀ (p := edgeC0 δ .e₁) ⟨.e₁, rfl⟩)
    · exact .tail (.single (Graph.fAdj_build₀ (p := edgeC0 δ .e₁) ⟨.e₁, rfl⟩))
        (Graph.fAdj_build₁ (p := edgeC1 δ .e₂) ⟨.e₂, rfl⟩)
    · exact .tail (.tail (.single (Graph.fAdj_build₀ (p := edgeC0 δ .e₁) ⟨.e₁, rfl⟩))
        (Graph.fAdj_build₁ (p := edgeC1 δ .e₂) ⟨.e₂, rfl⟩))
        (Graph.fAdj_build₀ (p := edgeC0 δ .e₄) ⟨.e₄, rfl⟩)
  condO := by
    have hib : ∀ i, (i ∈ (hwC δ).I ∧ i ∉ ({Tape.a} : Finset Tape) ∧ i ∉ (∅ : Finset Tape)) →
        i = .b := by
      rintro i ⟨hi, hie, -⟩
      have : i ∈ ({Tape.a, Tape.b} : Finset Tape) := hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at this hie
      tauto
    refine Graph.condO_build (fun _ => {St.s, St.f}) (fun _ _ => Or.inl rfl)
      (fun _ _ => Or.inr (Set.mem_singleton _)) ?_ ?_ ?_
    · rintro i hi p ⟨e, rfl⟩ ht
      obtain rfl := hib i hi
      cases e
      · exact Or.inl (guardOne_actδ (by simp) rfl)
      · simp [edgeC0, CE0.tail] at ht
    · rintro i hi p ⟨e, rfl⟩ ht
      obtain rfl := hib i hi
      cases e
      · simp [edgeC0, CE0.head] at ht
      · exact Or.inl (guardOne_inv_actδ (by simp) rfl (by simp [tC, CE0.tb, CE0.gb]))
    · rintro i - p ⟨e, rfl⟩ ht
      cases e <;> simp [edgeC1] at ht
  inst_val := by
    rintro x (rfl | rfl) i hi
    · rw [instC_val] at hi; exact hi.elim
    · rw [instD_val] at hi; exact hi.elim
  imm := ∅
  imm_sub := Finset.empty_subset _

instance : Finite (checkOp δ).S := inferInstanceAs (Finite St)

/-- `check_{>0}(a)` as an object of degree `1` -/
noncomputable def checkObj : Obj (L0 α).O (L0 α).d := Obj.single (checkOp δ)

theorem checkE : (checkOp δ).G.E =
    Graph.buildE (hwC δ) (Set.range (edgeC0 δ)) (Set.range (edgeC1 δ)) := rfl

theorem check_val : (checkObj δ).val = ∅ := rfl

theorem memC_ext : Tape.a ∈ (checkOp δ).ext := Finset.mem_singleton_self _

/-- The instances of `check_{>0}` have no value tapes, so `GL = L_H`. -/
theorem check_GL : (checkOp δ).G.GL (L0 α).σ = (checkOp δ).G.H.toSG.L := by
  refine Graph.GL_eq_L (L0 α).σ (checkOp δ).G fun x hx => ?_
  rcases hx with rfl | rfl
  · exact copy7_val δ
  · exact div2_val δ

/-- the word of `check_{>0}` with `a = δ^{na}` and `b = δ^{nb}` -/
def wC (na nb : ℤ) : (checkOp δ).G.W := fun i => if i.1 = .a then of δ ^ na else of δ ^ nb

theorem wC_a (na nb : ℤ) : wC δ na nb ⟨.a, haC δ⟩ = of δ ^ na := by simp [wC]

theorem wC_b (na nb : ℤ) : wC δ na nb ⟨.b, hbC δ⟩ = of δ ^ nb := by simp [wC]

theorem eq_wC {x : (checkOp δ).G.W} {na nb : ℤ} (ha : x ⟨.a, haC δ⟩ = of δ ^ na)
    (hb : x ⟨.b, hbC δ⟩ = of δ ^ nb) : x = wC δ na nb := by
  funext ⟨i, hi⟩
  have : i ∈ ({Tape.a, Tape.b} : Finset Tape) := hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl
  · exact ha.trans (wC_a δ na nb).symm
  · exact hb.trans (wC_b δ na nb).symm

theorem wC_mem_L (na nb : ℤ) : wC δ na nb ∈ (checkOp δ).G.H.toSG.L := by
  refine (mem_L_hwδ δ).2 fun i => ?_
  by_cases h : i.1 = .a
  · exact ⟨na, by simp [wC, h]⟩
  · exact ⟨nb, by simp [wC, h]⟩

theorem wC_mem_GL (na nb : ℤ) : wC δ na nb ∈ (checkOp δ).G.GL (L0 α).σ := by
  rw [check_GL]
  exact wC_mem_L δ na nb

theorem exists_wC {x : (checkOp δ).G.W} (hx : x ∈ (checkOp δ).G.GL (L0 α).σ) :
    ∃ na nb, x = wC δ na nb := by
  rw [check_GL] at hx
  obtain ⟨na, ha⟩ := (mem_L_hwδ δ).1 hx ⟨.a, haC δ⟩
  obtain ⟨nb, hb⟩ := (mem_L_hwδ δ).1 hx ⟨.b, hbC δ⟩
  exact ⟨na, nb, eq_wC δ ha hb⟩

theorem wC_inj {na nb na' nb' : ℤ} (h : wC δ na nb = wC δ na' nb') : na = na' ∧ nb = nb' :=
  ⟨(zpow_inj δ).1 ((wC_a δ na nb).symm.trans ((congrFun h _).trans (wC_a δ na' nb'))),
    (zpow_inj δ).1 ((wC_b δ na nb).symm.trans ((congrFun h _).trans (wC_b δ na' nb')))⟩

theorem actC0_trans (e : CE0) (na nb : ℤ) :
    (actC0 δ e).trans (wC δ na nb) = wC δ na (e.tb + nb) :=
  eq_wC δ ((actδ_trans_zpow (wC_a δ na nb)).trans (by simp [tC]))
    (actδ_trans_zpow (wC_b δ na nb))

theorem actC0_accepts {e : CE0} {na nb : ℤ} : (actC0 δ e).Accepts (wC δ na nb) ↔ nb = e.gb := by
  refine actδ_accepts.trans ⟨fun h => ?_, fun h => ?_⟩
  · exact (zpow_inj δ).1 ((wC_b δ na nb).symm.trans (h ⟨.b, hbC δ⟩ e.gb rfl))
  · rintro ⟨i, hi⟩ k hk
    have : i ∈ ({Tape.a, Tape.b} : Finset Tape) := hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · cases hk
    · cases hk
      exact (wC_b δ na nb).trans (by rw [h])

/-! #### The actions of positive degree, on the words of `check_{>0}` -/

theorem pullC_a (w : (checkOp δ).G.W) :
    ((checkOp δ).G.pull (actC δ) w).1 ⟨φ7 .a, hca δ⟩ = w ⟨.a, haC δ⟩ :=
  Graph.ext'_apply _ w ⟨.a, haC δ⟩

theorem pullC_b (w : (checkOp δ).G.W) :
    ((checkOp δ).G.pull (actC δ) w).1 ⟨φ7 .b, hcb δ⟩ = w ⟨.b, hbC δ⟩ :=
  Graph.ext'_apply _ w ⟨.b, hbC δ⟩

theorem pullD_b (w : (checkOp δ).G.W) :
    ((checkOp δ).G.pull (actDv δ) w).1 ⟨Tape.b, memD_ext δ⟩ = w ⟨.b, hbC δ⟩ :=
  Graph.ext'_apply _ w ⟨.b, hbC δ⟩

/-- `LIO` of `copy_{δ}(a, b)`: condition (i) is empty, since the action mentions both tapes of
`check_{>0}`. -/
theorem LIOp_C_iff {p q : Bool} {w₁ w₂ : (checkOp δ).G.W} :
    (checkOp δ).G.LIOp (L0 α).σ (actC δ) p q w₁ w₂ ↔
      (copy7 δ).IO (σ0 Tape α) ⟨0, Nat.one_pos⟩
        ((((checkOp δ).G.pull (actC δ) w₁).1, ((checkOp δ).G.pull (actC δ) w₁).2), p)
        ((((checkOp δ).G.pull (actC δ) w₂).1, ((checkOp δ).G.pull (actC δ) w₂).2), q) := by
  refine ⟨fun h => h.2, fun h => ⟨fun i h₁ _ => absurd ?_ h₁, h⟩⟩
  obtain ⟨i, hi⟩ := i
  have : i ∈ ({Tape.a, Tape.b} : Finset Tape) := hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl
  · exact ⟨φ7 .a, hca δ, rfl⟩
  · exact ⟨φ7 .b, hcb δ, rfl⟩

theorem LIOp_C_eq {p : Bool} {na nb na' nb' : ℤ}
    (h : (checkOp δ).G.LIOp (L0 α).σ (actC δ) p p (wC δ na nb) (wC δ na' nb')) :
    na' = na ∧ nb' = nb := by
  have hx : ((checkOp δ).G.pull (actC δ) (wC δ na nb)).1 =
      ((checkOp δ).G.pull (actC δ) (wC δ na' nb')).1 := by
    cases p
    · exact ((copy_IO_ss ({δ} : Set α) φ7 ∅ (Finset.empty_subset _) ⟨0, Nat.one_pos⟩).1
        ((LIOp_C_iff δ).1 h)).1
    · exact ((copy_IO_ff ({δ} : Set α) φ7 ∅ (Finset.empty_subset _) ⟨0, Nat.one_pos⟩).1
        ((LIOp_C_iff δ).1 h)).1
  exact ⟨((zpow_inj δ).1 ((wC_a δ na nb).symm.trans ((pullC_a δ _).symm.trans
      ((congrFun hx _).trans ((pullC_a δ _).trans (wC_a δ na' nb')))))).symm,
    ((zpow_inj δ).1 ((wC_b δ na nb).symm.trans ((pullC_b δ _).symm.trans
      ((congrFun hx _).trans ((pullC_b δ _).trans (wC_b δ na' nb')))))).symm⟩

theorem LIOp_C_sf {na nb na' nb' : ℤ}
    (h : (checkOp δ).G.LIOp (L0 α).σ (actC δ) false true (wC δ na nb) (wC δ na' nb')) :
    na' = na ∧ nb = 0 ∧ nb' = na := by
  obtain ⟨u, -, h₁, h₂, h₃, h₄⟩ :=
    (copy_IO_sf ({δ} : Set α) φ7 ∅ (Finset.empty_subset _) ⟨0, Nat.one_pos⟩).1 ((LIOp_C_iff δ).1 h)
  have e₁ := (wC_a δ na nb).symm.trans ((pullC_a δ _).symm.trans h₁)
  have e₂ := (wC_b δ na nb).symm.trans ((pullC_b δ _).symm.trans h₂)
  have e₃ := (wC_a δ na' nb').symm.trans ((pullC_a δ _).symm.trans h₃)
  have e₄ := (wC_b δ na' nb').symm.trans ((pullC_b δ _).symm.trans h₄)
  exact ⟨(zpow_inj δ).1 (e₃.trans e₁.symm), (zpow_eq_one δ).1 e₂, (zpow_inj δ).1 (e₄.trans e₁.symm)⟩

theorem LIOp_C_fs {na nb na' nb' : ℤ}
    (h : (checkOp δ).G.LIOp (L0 α).σ (actC δ) true false (wC δ na nb) (wC δ na' nb')) :
    na' = na ∧ nb = na ∧ nb' = 0 := by
  obtain ⟨u, -, h₁, h₂, h₃, h₄⟩ :=
    (copy_IO_fs ({δ} : Set α) φ7 ∅ (Finset.empty_subset _) ⟨0, Nat.one_pos⟩).1 ((LIOp_C_iff δ).1 h)
  have e₁ := (wC_a δ na nb).symm.trans ((pullC_a δ _).symm.trans h₁)
  have e₂ := (wC_b δ na nb).symm.trans ((pullC_b δ _).symm.trans h₂)
  have e₃ := (wC_a δ na' nb').symm.trans ((pullC_a δ _).symm.trans h₃)
  have e₄ := (wC_b δ na' nb').symm.trans ((pullC_b δ _).symm.trans h₄)
  exact ⟨(zpow_inj δ).1 (e₃.trans e₁.symm), (zpow_inj δ).1 (e₂.trans e₁.symm),
    (zpow_eq_one δ).1 e₄⟩

theorem LIOp_C_mk (na : ℤ) :
    (checkOp δ).G.LIOp (L0 α).σ (actC δ) false true (wC δ na 0) (wC δ na na) :=
  (LIOp_C_iff δ).2 ((copy_IO_sf ({δ} : Set α) φ7 ∅ (Finset.empty_subset _) ⟨0, Nat.one_pos⟩).2
    ⟨of δ ^ na, zpow_mem (of_mem_wordsOver (Set.mem_singleton δ)) na,
      (pullC_a δ _).trans (wC_a δ na 0), (pullC_b δ _).trans ((wC_b δ na 0).trans (zpow_zero _)),
      (pullC_a δ _).trans (wC_a δ na na), (pullC_b δ _).trans (wC_b δ na na)⟩)

theorem a_not_mem_actDv_ext : Tape.a ∉ (actDv δ).ext := by
  rintro ⟨y, hy, hya⟩
  have : y = Tape.b := Finset.mem_singleton.1 hy
  subst this
  cases hya

theorem a_not_mem_instD_val : Tape.a ∉ (actDv δ).inst.val := by
  change Tape.a ∉ (instD δ).val
  rw [instD_val]
  exact id

/-- `LIO` of `div2(b)`: condition (i) says that `a` does not change. -/
theorem LIOp_D_iff {p q : Bool} {na nb na' nb' : ℤ} :
    (checkOp δ).G.LIOp (L0 α).σ (actDv δ) p q (wC δ na nb) (wC δ na' nb') ↔
      na = na' ∧ (div2Obj δ).IO (σ0 Tape α) ⟨0, Nat.one_pos⟩
        ((((checkOp δ).G.pull (actDv δ) (wC δ na nb)).1,
          ((checkOp δ).G.pull (actDv δ) (wC δ na nb)).2), p)
        ((((checkOp δ).G.pull (actDv δ) (wC δ na' nb')).1,
          ((checkOp δ).G.pull (actDv δ) (wC δ na' nb')).2), q) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨(zpow_inj δ).1 ((wC_a δ na nb).symm.trans ((h₁ ⟨.a, haC δ⟩ (a_not_mem_actDv_ext δ)
      (a_not_mem_instD_val δ)).trans (wC_a δ na' nb'))), h₂⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun i hi _ => ?_, h₂⟩
    obtain ⟨i, hi'⟩ := i
    have : i ∈ ({Tape.a, Tape.b} : Finset Tape) := hi'
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact (wC_a δ na nb).trans ((congrArg _ h₁).trans (wC_a δ na' nb').symm)
    · exact absurd ⟨Tape.b, memD_ext δ, rfl⟩ hi

/-- `div2` preserves the sign of the exponent of `b` (Lemma 7.20). -/
theorem LIOp_D_sign {p q : Bool} {na nb na' nb' : ℤ}
    (h : (checkOp δ).G.LIOp (L0 α).σ (actDv δ) p q (wC δ na nb) (wC δ na' nb')) :
    na = na' ∧ (nb ≤ 0 ↔ nb' ≤ 0) := by
  obtain ⟨h₁, h₂⟩ := (LIOp_D_iff δ).1 h
  refine ⟨h₁, ?_⟩
  have e₁ : ∀ n, ((checkOp δ).G.pull (actDv δ) (wC δ na nb)).1 ⟨Tape.b, memD_ext δ⟩ = of δ ^ n →
      nb = n := fun n hn =>
    (zpow_inj δ).1 ((wC_b δ na nb).symm.trans ((pullD_b δ _).symm.trans hn))
  have e₂ : ∀ n, ((checkOp δ).G.pull (actDv δ) (wC δ na' nb')).1 ⟨Tape.b, memD_ext δ⟩ =
      of δ ^ n → nb' = n := fun n hn =>
    (zpow_inj δ).1 ((wC_b δ na' nb').symm.trans ((pullD_b δ _).symm.trans hn))
  cases p <;> cases q
  · obtain ⟨j, ε, ε', hε, hε', h₃, h₄⟩ := (lemma_7_20_ss δ _).1 h₂
    have := e₁ _ h₃
    have := e₂ _ h₄
    constructor <;> intro <;> omega
  · obtain ⟨j, ε, hε, h₃, h₄⟩ := (lemma_7_20_sf δ _).1 h₂
    have := e₁ _ h₃
    have := e₂ _ h₄
    constructor <;> intro <;> omega
  · obtain ⟨j, ε, hε, h₃, h₄⟩ := (lemma_7_20_fs δ _).1 h₂
    have := e₁ _ h₃
    have := e₂ _ h₄
    constructor <;> intro <;> omega
  · obtain ⟨j, h₃, h₄⟩ := (lemma_7_20_ff δ _).1 h₂
    have := e₁ _ h₃
    have := e₂ _ h₄
    constructor <;> intro <;> omega

theorem LIOp_D_mk (na : ℤ) {k j ε : ℤ} (hε : ε = 0 ∨ ε = 1) (hk : k = 2 * j - ε) :
    (checkOp δ).G.LIOp (L0 α).σ (actDv δ) false true (wC δ na k) (wC δ na j) :=
  (LIOp_D_iff δ).2 ⟨rfl, (lemma_7_20_sf δ _).2 ⟨j, ε, hε,
    (pullD_b δ _).trans ((wC_b δ na k).trans (by rw [hk])), (pullD_b δ _).trans (wC_b δ na j)⟩⟩

/-! #### Lemma 7.21 -/

/-- the invariant of the proof of Lemma 7.21: from `a = δ^n` with `n ≤ 0` the state `f` is not
reached -/
def inv3 : St → ℤ → ℤ → Prop
  | .s, na, nb => na ≤ 0 ∧ nb = 0
  | .q₁, na, nb => na ≤ 0 ∧ nb = 0
  | .q₂, na, nb => na ≤ 0 ∧ nb ≤ 0
  | .f, _, _ => False

/-- the set of configurations of the proof of Lemma 7.21 -/
def C3 : Set ((checkOp δ).G.W × St) := {c | ∃ na nb : ℤ, c.1 = wC δ na nb ∧ inv3 c.2 na nb}

theorem mem_C3_of_eq {na nb : ℤ} {t : St} {x : (checkOp δ).G.W} (hx : x = wC δ na nb) :
    (x, t) ∈ C3 δ ↔ inv3 t na nb := by
  subst hx
  constructor
  · rintro ⟨na', nb', h, ht⟩
    obtain ⟨rfl, rfl⟩ := wC_inj δ h
    exact ht
  · intro h
    exact ⟨na, nb, rfl, h⟩

theorem C3_gstep {c c' : (checkOp δ).G.W × St} (h : (checkOp δ).G.GStep (L0 α).σ c c') :
    c ∈ C3 δ ↔ c' ∈ C3 δ := by
  refine Graph.iff_of_gstep_build (L0 α).σ (checkE δ) (C3 δ) ?_ ?_ h
  · rintro p ⟨e, rfl⟩ x hx hacc
    obtain ⟨na, nb, rfl⟩ := exists_wC δ hx
    have hg := (actC0_accepts δ).1 hacc
    refine (mem_C3_of_eq δ rfl).trans (Iff.trans ?_ (mem_C3_of_eq δ (actC0_trans δ e na nb)).symm)
    cases e
    · show inv3 .s na nb ↔ inv3 .q₁ na (CE0.e₁.tb + nb)
      simp only [inv3, CE0.tb]
      simp only [CE0.gb] at hg
      constructor <;> intro hh <;> omega
    · show inv3 .q₂ na nb ↔ inv3 .f na (CE0.e₄.tb + nb)
      simp only [CE0.gb] at hg
      exact ⟨fun hh => by simp only [inv3] at hh; omega, fun hh => hh.elim⟩
  · rintro p ⟨e, rfl⟩ pp qq w w' hw hw' hio
    obtain ⟨na, nb, rfl⟩ := exists_wC δ hw
    obtain ⟨na', nb', rfl⟩ := exists_wC δ hw'
    refine (mem_C3_of_eq δ rfl).trans (Iff.trans ?_ (mem_C3_of_eq δ rfl).symm)
    cases e
    · cases pp <;> cases qq
      · obtain ⟨rfl, rfl⟩ := LIOp_C_eq δ hio
        exact Iff.rfl
      · obtain ⟨h₁, h₂, h₃⟩ := LIOp_C_sf δ hio
        show inv3 .q₁ na nb ↔ inv3 .q₂ na' nb'
        simp only [inv3]
        constructor <;> intro hh <;> omega
      · obtain ⟨h₁, h₂, h₃⟩ := LIOp_C_fs δ hio
        show inv3 .q₂ na nb ↔ inv3 .q₁ na' nb'
        simp only [inv3]
        constructor <;> intro hh <;> omega
      · obtain ⟨rfl, rfl⟩ := LIOp_C_eq δ hio
        exact Iff.rfl
    · obtain ⟨h₁, h₂⟩ := LIOp_D_sign δ hio
      have hp : ∀ b : Bool, cond b St.q₂ St.q₂ = St.q₂ := fun b => by cases b <;> rfl
      show inv3 (cond pp St.q₂ St.q₂) na nb ↔ inv3 (cond qq St.q₂ St.q₂) na' nb'
      rw [hp, hp]
      simp only [inv3]
      exact ⟨fun hh => ⟨by omega, h₂.1 hh.2⟩, fun hh => ⟨by omega, h₂.2 hh.2⟩⟩

theorem C3_REACH {c c' : (checkOp δ).G.W × St} (h : (c, c') ∈ (checkOp δ).G.REACH (L0 α).σ)
    (hc : c ∈ C3 δ) : c' ∈ C3 δ :=
  Graph.mem_of_REACH (L0 α).σ _ (fun _ _ hs hc => (C3_gstep δ hs).1 hc) h hc

/-- one application of an edge of degree `0` of `check_{>0}` -/
theorem reach_edgeC0 (e : CE0) {na nb nb' : ℤ} (hb : nb = e.gb) (hb' : nb' = e.tb + nb) :
    ((wC δ na nb, e.tail), (wC δ na nb', e.head)) ∈ (checkOp δ).G.REACH (L0 α).σ := by
  have hs : (checkOp δ).G.GStep (L0 α).σ (wC δ na nb, (edgeC0 δ e).1)
      ((edgeC0 δ e).2.2.trans (wC δ na nb), (edgeC0 δ e).2.1) :=
    Graph.gstep_build₀ (L0 α).σ (checkE δ) (p := edgeC0 δ e) (Set.mem_range_self e)
      (wC_mem_GL δ na nb) (by rw [check_GL]; exact SGAction.trans_mem _ (wC_mem_L δ na nb))
      ((actC0_accepts δ).2 hb)
  have e' : (edgeC0 δ e).2.2.trans (wC δ na nb) = wC δ na nb' := by
    rw [hb']
    exact actC0_trans δ e na nb
  rw [e'] at hs
  exact Graph.REACH_of_gstep _ _ hs

/-- the halving loop: from `b = δ^k`, `k ≥ 1`, the loop `div2(b)` at `q₂` reaches `b = δ` -/
theorem reach_halve (na : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    ((wC δ na k, St.q₂), (wC δ na 1, St.q₂)) ∈ (checkOp δ).G.REACH (L0 α).σ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge 1 k with hk1 | hk1
    · have hj : (k + 1) / 2 < k := by omega
      have hs : (checkOp δ).G.GStep (L0 α).σ (wC δ na k, cond false St.q₂ St.q₂)
          (wC δ na ((k + 1) / 2 : ℕ), cond true St.q₂ St.q₂) :=
        Graph.gstep_build₁ (L0 α).σ (checkE δ) (p := edgeC1 δ .e₃) (Set.mem_range_self _)
          false true (wC_mem_GL δ _ _) (wC_mem_GL δ _ _)
          (LIOp_D_mk δ na (ε := 2 * ((k + 1) / 2 : ℕ) - k) (by omega) (by omega))
      exact Graph.REACH_trans _ _ (Graph.REACH_of_gstep _ _ hs) (ih _ hj (by omega))
    · obtain rfl : k = 1 := by omega
      exact Graph.REACH_refl _ _ (wC_mem_GL δ _ _)

/-- The computation of the proof of Lemma 7.21: `a = δ^i`, `i ≥ 1`, at `s` reaches `a = δ^i` at
`f`. -/
theorem reach_check (i : ℕ) (hi : 1 ≤ i) :
    ((wC δ i 0, St.s), (wC δ i 0, St.f)) ∈ (checkOp δ).G.REACH (L0 α).σ := by
  have h₁ : ((wC δ i 0, St.s), (wC δ i 0, St.q₁)) ∈ (checkOp δ).G.REACH (L0 α).σ :=
    reach_edgeC0 δ .e₁ rfl (by simp [CE0.tb])
  have hs : (checkOp δ).G.GStep (L0 α).σ (wC δ i 0, cond false St.q₂ St.q₁)
      (wC δ i i, cond true St.q₂ St.q₁) :=
    Graph.gstep_build₁ (L0 α).σ (checkE δ) (p := edgeC1 δ .e₂) (Set.mem_range_self _)
      false true (wC_mem_GL δ _ _) (wC_mem_GL δ _ _) (LIOp_C_mk δ i)
  have h₃ := reach_halve δ i i hi
  have h₄ : ((wC δ i 1, St.q₂), (wC δ i 0, St.f)) ∈ (checkOp δ).G.REACH (L0 α).σ :=
    reach_edgeC0 δ .e₄ rfl (by simp [CE0.tb])
  exact Graph.REACH_trans _ _ (Graph.REACH_trans _ _ (Graph.REACH_trans _ _ h₁
    (Graph.REACH_of_gstep _ _ hs)) h₃) h₄

/-- the word `u ⊔ 1^int` of `check_{>0}` -/
theorem check_mkWord (m : Fin (checkObj δ).k) (c : OW α (checkOp δ).ext (checkOp δ).val) {n : ℤ}
    (hx : c.1 ⟨.a, memC_ext δ⟩ = of δ ^ n) : (checkObj δ).mkWord m c = wC δ n 0 := by
  refine eq_wC δ ?_ ?_
  · show (checkObj δ).mkWord m c ⟨.a, haC δ⟩ = _
    dsimp only [Obj.mkWord]
    split
    · exact hx
    · next h => exact absurd (memC_ext δ) h
  · show (checkObj δ).mkWord m c ⟨.b, hbC δ⟩ = _
    dsimp only [Obj.mkWord]
    split
    · next h => exact absurd (show Tape.b ∈ ({Tape.a} : Finset Tape) from h) (by simp)
    · split
      · next h => exact absurd (show Tape.b ∈ (∅ : Finset Tape) from h) (Finset.notMem_empty _)
      · exact (zpow_zero _).symm

theorem check_ND {m : Fin (checkObj δ).k} {x : Wd α (checkOp δ).ext} {v : Wd α (checkOp δ).val} :
    (x, v) ∈ (checkObj δ).ND (L0 α).σ m ↔ ∃ n : ℤ, x ⟨.a, memC_ext δ⟩ = of δ ^ n := by
  constructor
  · intro h
    have := h.1 ⟨.a, memC_ext δ⟩
    change x ⟨.a, memC_ext δ⟩ ∈ wordsOver (((hwC δ).A Tape.a : Finset α) : Set α) at this
    rw [hwC_A δ (haC δ)] at this
    exact (mem_wordsOver_singleton δ).1 this
  · rintro ⟨n, hn⟩
    refine ⟨fun y => ?_, Obj.mem_VAL_of_val_eq_empty _ _ (check_val δ) _⟩
    obtain ⟨y, hy⟩ := y
    have hy' : y = Tape.a := Finset.mem_singleton.1 hy
    subst hy'
    show x ⟨Tape.a, memC_ext δ⟩ ∈ wordsOver (((hwC δ).A Tape.a : Finset α) : Set α)
    rw [hn]
    exact zpow_mem_hwδ δ (haC δ) n

theorem check_IO_iff (m : Fin (checkObj δ).k) {x₁ x₂ : Wd α (checkOp δ).ext}
    {v₁ v₂ : Wd α (checkOp δ).val} {p q : Bool} :
    (checkObj δ).IO (L0 α).σ m ((x₁, v₁), p) ((x₂, v₂), q) ↔
      ∃ n₁ n₂ : ℤ, x₁ ⟨.a, memC_ext δ⟩ = of δ ^ n₁ ∧ x₂ ⟨.a, memC_ext δ⟩ = of δ ^ n₂ ∧
        ((wC δ n₁ 0, (checkObj δ).st m p), (wC δ n₂ 0, (checkObj δ).st m q)) ∈
          (checkOp δ).G.REACH (L0 α).σ := by
  rw [Obj.IO_iff]
  have key : ∀ {w₁ w₂ w₁' w₂' : (checkOp δ).G.W}, w₁ = w₁' → w₂ = w₂' →
      (((w₁, (checkObj δ).st m p), (w₂, (checkObj δ).st m q)) ∈ (checkOp δ).G.REACH (L0 α).σ ↔
        ((w₁', (checkObj δ).st m p), (w₂', (checkObj δ).st m q)) ∈
          (checkOp δ).G.REACH (L0 α).σ) := by
    rintro _ _ _ _ rfl rfl
    exact Iff.rfl
  constructor
  · rintro ⟨h₁, h₂, h⟩
    obtain ⟨n₁, hn₁⟩ := (check_ND δ).1 h₁
    obtain ⟨n₂, hn₂⟩ := (check_ND δ).1 h₂
    exact ⟨n₁, n₂, hn₁, hn₂,
      (key (check_mkWord δ m (x₁, v₁) hn₁) (check_mkWord δ m (x₂, v₂) hn₂)).1 h⟩
  · rintro ⟨n₁, n₂, hn₁, hn₂, h⟩
    exact ⟨(check_ND δ).2 ⟨n₁, hn₁⟩, (check_ND δ).2 ⟨n₂, hn₂⟩,
      (key (check_mkWord δ m (x₁, v₁) hn₁) (check_mkWord δ m (x₂, v₂) hn₂)).2 h⟩

/-- **Lemma 7.21 (immutability)** (CW23): the tape `a` is immutable in `check_{>0}(a)`, by
Lemma 7.22: the edges of degree `0` do not change `a`, `copy_{δ}(a, b)` mentions `a` as an
immutable variable, and `div2(b)` does not mention `a`. -/
theorem lemma_7_21_imm (m : Fin (checkObj δ).k) : Tape.a ∈ (checkObj δ).semImm (L0 α).σ m := by
  refine Obj.lemma_7_22 (L0 α).σ (checkObj δ) (memC_ext δ) fun e he hm => ?_
  change e ∈ Graph.buildE (hwC δ) (Set.range (edgeC0 δ)) (Set.range (edgeC1 δ)) at he
  rcases he with ((⟨p, ⟨e', rfl⟩, rfl⟩ | ⟨p, ⟨e', rfl⟩, rfl⟩) | ⟨p, ⟨e', rfl⟩, rfl⟩)
  · exact immVar_actδ rfl
  · exact Graph.act0_immVar_inv.2 (immVar_actδ rfl)
  · cases e'
    · exact ⟨φ7 .a, copy_a_mem_semImm ({δ} : Set α) φ7 ∅ (Finset.empty_subset _)
        ⟨0, Nat.one_pos⟩, rfl⟩
    · exfalso
      rcases hm with h | h
      · exact a_not_mem_instD_val δ h
      · exact a_not_mem_actDv_ext δ h

theorem check_a_eq {m : Fin (checkObj δ).k} {x₁ x₂ : Wd α (checkOp δ).ext}
    {v₁ v₂ : Wd α (checkOp δ).val} {p q : Bool}
    (h : (checkObj δ).IO (L0 α).σ m ((x₁, v₁), p) ((x₂, v₂), q)) :
    x₁ ⟨.a, memC_ext δ⟩ = x₂ ⟨.a, memC_ext δ⟩ :=
  ((Obj.mem_semImm _ _).1 (lemma_7_21_imm δ m)).2 (memC_ext δ) _ _ h

theorem check_ext_eq {x₁ x₂ : Wd α (checkOp δ).ext}
    (h : x₁ ⟨.a, memC_ext δ⟩ = x₂ ⟨.a, memC_ext δ⟩) : x₁ = x₂ := by
  funext ⟨y, hy⟩
  have : y = Tape.a := Finset.mem_singleton.1 hy
  subst this
  exact h

/-- **Lemma 7.21 (s, s)** (CW23): `IO^{s,s}_{check_{>0}}` is the identity on `L^ext`. -/
theorem lemma_7_21_ss (m : Fin (checkObj δ).k) {x₁ x₂ : Wd α (checkOp δ).ext}
    {v₁ v₂ : Wd α (checkOp δ).val} :
    (checkObj δ).IO (L0 α).σ m ((x₁, v₁), false) ((x₂, v₂), false) ↔
      x₁ = x₂ ∧ ∃ n : ℤ, x₁ ⟨.a, memC_ext δ⟩ = of δ ^ n := by
  constructor
  · intro h
    obtain ⟨n₁, -, hn₁, -⟩ := (check_IO_iff δ m).1 h
    exact ⟨check_ext_eq δ (check_a_eq δ h), n₁, hn₁⟩
  · rintro ⟨rfl, n, hn⟩
    exact (check_IO_iff δ m).2 ⟨n, n, hn, hn, Graph.REACH_refl _ _ (wC_mem_GL δ n 0)⟩

/-- **Lemma 7.21 (f, f)** (CW23): `IO^{f,f}_{check_{>0}}` is the identity on `L^ext`. -/
theorem lemma_7_21_ff (m : Fin (checkObj δ).k) {x₁ x₂ : Wd α (checkOp δ).ext}
    {v₁ v₂ : Wd α (checkOp δ).val} :
    (checkObj δ).IO (L0 α).σ m ((x₁, v₁), true) ((x₂, v₂), true) ↔
      x₁ = x₂ ∧ ∃ n : ℤ, x₁ ⟨.a, memC_ext δ⟩ = of δ ^ n := by
  constructor
  · intro h
    obtain ⟨n₁, -, hn₁, -⟩ := (check_IO_iff δ m).1 h
    exact ⟨check_ext_eq δ (check_a_eq δ h), n₁, hn₁⟩
  · rintro ⟨rfl, n, hn⟩
    exact (check_IO_iff δ m).2 ⟨n, n, hn, hn, Graph.REACH_refl _ _ (wC_mem_GL δ n 0)⟩

/-- **Lemma 7.21 (s, f)** (CW23): `IO^{s,f}_{check_{>0}} = {(δ^i, δ^i) | i ≥ 1}`. -/
theorem lemma_7_21_sf (m : Fin (checkObj δ).k) {x₁ x₂ : Wd α (checkOp δ).ext}
    {v₁ v₂ : Wd α (checkOp δ).val} :
    (checkObj δ).IO (L0 α).σ m ((x₁, v₁), false) ((x₂, v₂), true) ↔
      ∃ i : ℕ, 1 ≤ i ∧ x₁ ⟨.a, memC_ext δ⟩ = of δ ^ (i : ℤ) ∧
        x₂ ⟨.a, memC_ext δ⟩ = of δ ^ (i : ℤ) := by
  constructor
  · intro h
    have ha := check_a_eq δ h
    obtain ⟨n₁, n₂, hn₁, hn₂, hr⟩ := (check_IO_iff δ m).1 h
    have h12 : n₁ = n₂ := (zpow_inj δ).1 (hn₁.symm.trans (ha.trans hn₂))
    subst h12
    have hpos : 1 ≤ n₁ := by
      by_contra hneg
      have hc : (wC δ n₁ 0, St.s) ∈ C3 δ := (mem_C3_of_eq δ rfl).2 ⟨by omega, rfl⟩
      exact (mem_C3_of_eq δ (t := St.f) rfl).1 (C3_REACH δ hr hc)
    refine ⟨n₁.toNat, by omega, ?_, ?_⟩
    · rw [hn₁, Int.toNat_of_nonneg (by omega)]
    · rw [hn₂, Int.toNat_of_nonneg (by omega)]
  · rintro ⟨i, hi, h₁, h₂⟩
    exact (check_IO_iff δ m).2 ⟨i, i, h₁, h₂, reach_check δ i hi⟩

/-- Lemma 7.21 (f, s), by symmetry. -/
theorem lemma_7_21_fs (m : Fin (checkObj δ).k) {x₁ x₂ : Wd α (checkOp δ).ext}
    {v₁ v₂ : Wd α (checkOp δ).val} :
    (checkObj δ).IO (L0 α).σ m ((x₁, v₁), true) ((x₂, v₂), false) ↔
      ∃ i : ℕ, 1 ≤ i ∧ x₁ ⟨.a, memC_ext δ⟩ = of δ ^ (i : ℤ) ∧
        x₂ ⟨.a, memC_ext δ⟩ = of δ ^ (i : ℤ) := by
  constructor
  · intro h
    obtain ⟨i, hi, h₁, h₂⟩ := (lemma_7_21_sf δ m).1 (Obj.IO_symm _ _ h)
    exact ⟨i, hi, h₂, h₁⟩
  · rintro ⟨i, hi, h₁, h₂⟩
    exact Obj.IO_symm _ _ ((lemma_7_21_sf δ m).2 ⟨i, hi, h₂, h₁⟩)

/-! ### `Counter₁[a]` -/

omit δ in
/-- level `1` of the hierarchy: the objects of degree at most `1` -/
noncomputable abbrev L1 (α : Type) : Level Tape α := (L0 α).succ

omit δ in
theorem SAvail_one : SAvail Tape α 1 = L1 α := rfl

/-- the instance `check_{>0}` of `Counter₁[a]` -/
noncomputable def instK : Inst (L1 α).O (L1 α).d where
  obj := Sum.inr (checkObj δ)
  μ := id
  injOn := Set.injOn_id _
  eq_self _ _ := rfl

theorem instK_val : (instK δ).val = ∅ := by
  change id '' (((checkObj δ).val : Finset Tape) : Set Tape) = ∅
  rw [check_val]
  simp

/-- the action `check_{>0}(a)` of `Counter₁[a]` -/
noncomputable def actK : PAct (L1 α).O (L1 α).d where
  inst := instK δ
  op := ⟨0, Nat.one_pos⟩
  ν := id
  injOn := Set.injOn_id _
  eq_self _ _ := rfl
  disjoint := by
    rw [instK_val]
    exact Set.disjoint_empty _

/-- the hardware of `Counter₁[a]` -/
abbrev hwK : HW Tape α := hwδ δ {Tape.a}

theorem haK : Tape.a ∈ (hwK δ).I := Finset.mem_singleton_self _

theorem hIK : ∀ i ∈ (hwK δ).I, i = Tape.a := fun _ hi => Finset.mem_singleton.1 hi

theorem actK_HWLE : (actK δ).HWLE (hwK δ) := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · change x ∈ (checkObj δ).val at hx
    rw [check_val] at hx
    exact absurd hx (Finset.notMem_empty x)
  · change y ∈ ({Tape.a} : Finset Tape) at hy
    rw [Finset.mem_singleton] at hy
    subst hy
    refine ⟨haK δ, ?_⟩
    change (hwC δ).A Tape.a ⊆ (hwK δ).A Tape.a
    refine Finset.coe_subset.1 ?_
    exact (hwC_A δ (haC δ)).subset.trans (hwδ_A δ (haK δ)).superset

theorem noInt_K {i : Tape}
    (h : i ∈ (hwK δ).I ∧ i ∉ (∅ : Finset Tape) ∧ i ∉ ({Tape.a} : Finset Tape)) : False :=
  h.2.2 h.1

/-- the states of `inc()` -/
inductive ISt
  | s | q | f
  deriving DecidableEq, Fintype

/-- the states of `check()` -/
inductive KSt
  | s | f
  deriving DecidableEq, Fintype

/-- the transformation `[a → δ a]` -/
def tInc : Tape → ℤ
  | .a => 1
  | .b => 0
  | .c => 0
  | .d => 0

/-- no guards -/
def gNone : Tape → Option ℤ
  | .a => none
  | .b => none
  | .c => none
  | .d => none

/-- the action `[a → δ a]` -/
abbrev actInc : SGAction (hwK δ).toSG := actδ δ {Tape.a} tInc gNone

/-- the edge `s → q` of `inc()`, labelled `[a → δ a]` -/
def edgeInc : ISt × ISt × SGAction (hwK δ).toSG := (.s, .q, actInc δ)

/-- the edge `q → f` of `inc()`, labelled `check_{>0}(a)` -/
noncomputable def edgeIncK : ISt × ISt × PAct (L1 α).O (L1 α).d := (.q, .f, actK δ)

/-- the edge `s → f` of `check()`, labelled `check_{>0}(a)` -/
noncomputable def edgeChk : KSt × KSt × PAct (L1 α).O (L1 α).d := (.s, .f, actK δ)

/-- `inc()` of `Counter₁[a]` (CW23, Example 7.19) -/
noncomputable def incOp : Op (L1 α).O (L1 α).d where
  S := ISt
  G := Graph.build (hwK δ) {instK δ} (Set.finite_singleton _) {edgeInc δ} {edgeIncK δ}
    (Set.finite_singleton _) (Set.finite_singleton _)
    (by rintro _ rfl; exact rfl)
    (by rintro x rfl; rw [instK_val]; exact Set.empty_subset _)
    (by rintro _ rfl; exact actK_HWLE δ)
    (by rintro x rfl y rfl h; exact absurd rfl h)
    (by rintro x rfl _ _ i hi; rw [instK_val] at hi; exact hi.elim)
    (by rintro x rfl _ _ i hi; rw [instK_val] at hi; exact hi.elim)
  ext := ∅
  val := {Tape.a}
  ext_sub := Finset.empty_subset _
  val_sub := Finset.singleton_subset_iff.2 (haK δ)
  disjoint := Finset.disjoint_empty_left _
  s := .s
  f := .f
  connected := Graph.connected_of _ .s fun t => by
    cases t
    · exact .refl
    · exact .single (Graph.fAdj_build₀ (p := edgeInc δ) (Set.mem_singleton _))
    · exact .tail (.single (Graph.fAdj_build₀ (p := edgeInc δ) (Set.mem_singleton _)))
        (Graph.fAdj_build₁ (p := edgeIncK δ) (Set.mem_singleton _))
  condO := Graph.condO_build (fun _ => Set.univ) (fun _ hi => (noInt_K δ hi).elim)
    (fun _ hi => (noInt_K δ hi).elim) (fun _ hi => (noInt_K δ hi).elim)
    (fun _ hi => (noInt_K δ hi).elim) (fun _ hi => (noInt_K δ hi).elim)
  inst_val := by
    rintro x rfl i hi
    rw [instK_val] at hi
    exact hi.elim
  imm := ∅
  imm_sub := Finset.empty_subset _

instance : Finite (incOp δ).S := inferInstanceAs (Finite ISt)

/-- `check()` of `Counter₁[a]` (CW23, Example 7.19) -/
noncomputable def chkOp : Op (L1 α).O (L1 α).d where
  S := KSt
  G := Graph.build (hwK δ) {instK δ} (Set.finite_singleton _)
    (∅ : Set (KSt × KSt × SGAction (hwK δ).toSG)) {edgeChk δ}
    Set.finite_empty (Set.finite_singleton _)
    (by rintro _ rfl; exact rfl)
    (by rintro x rfl; rw [instK_val]; exact Set.empty_subset _)
    (by rintro _ rfl; exact actK_HWLE δ)
    (by rintro x rfl y rfl h; exact absurd rfl h)
    (by rintro x rfl _ _ i hi; rw [instK_val] at hi; exact hi.elim)
    (by rintro x rfl _ _ i hi; rw [instK_val] at hi; exact hi.elim)
  ext := ∅
  val := {Tape.a}
  ext_sub := Finset.empty_subset _
  val_sub := Finset.singleton_subset_iff.2 (haK δ)
  disjoint := Finset.disjoint_empty_left _
  s := .s
  f := .f
  connected := Graph.connected_of _ .s fun t => by
    cases t
    · exact .refl
    · exact .single (Graph.fAdj_build₁ (p := edgeChk δ) (Set.mem_singleton _))
  condO := Graph.condO_build (fun _ => Set.univ) (fun _ hi => (noInt_K δ hi).elim)
    (fun _ hi => (noInt_K δ hi).elim) (fun _ hi => (noInt_K δ hi).elim)
    (fun _ hi => (noInt_K δ hi).elim) (fun _ hi => (noInt_K δ hi).elim)
  inst_val := by
    rintro x rfl i hi
    rw [instK_val] at hi
    exact hi.elim
  imm := ∅
  imm_sub := Finset.empty_subset _

instance : Finite (chkOp δ).S := inferInstanceAs (Finite KSt)

theorem ops_K (j : Fin 2) : (![incOp δ, chkOp δ] j).G.INST = {instK δ} ∧
    (![incOp δ, chkOp δ] j).val = {Tape.a} ∧ (![incOp δ, chkOp δ] j).G.H = hwK δ := by
  obtain ⟨_ | _ | n, h⟩ := j
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact absurd h (by omega)

/-- `Counter₁[a]` (CW23, Example 7.19): value tape `a`, operations `inc()` (`0`) and
`check()` (`1`), one instance of `check_{>0}` -/
noncomputable def counter1 : Obj (L1 α).O (L1 α).d where
  val := {Tape.a}
  INST := {instK δ}
  k := 2
  k_pos := Nat.zero_lt_two
  op := ![incOp δ, chkOp δ]
  INST_eq j := (ops_K δ j).1
  val_eq j := (ops_K δ j).2.1
  A_eq j j' i _ :=
    congrArg (fun H : HW Tape α => H.A i) ((ops_K δ j).2.2.trans (ops_K δ j').2.2.symm)

theorem fin_K (m : Fin (counter1 δ).k) : m = ⟨0, Nat.zero_lt_two⟩ ∨ m = ⟨1, Nat.one_lt_two⟩ := by
  obtain ⟨_ | _ | n, hm⟩ := m
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    change n + 1 + 1 < 2 at hm
    omega

theorem haV : Tape.a ∈ (counter1 δ).val := Finset.mem_singleton_self _

/-- the value word `a = δ^n` of `Counter₁[a]` -/
def vZ (n : ℤ) : Wd α (counter1 δ).val := fun _ => of δ ^ n

/-- the enumeration `v_i = δ^i` of the values of `Counter₁[a]` -/
def vK (i : ℕ) : Wd α (counter1 δ).val := vZ δ i

theorem vK_zero : vK δ 0 = fun _ => 1 := funext fun _ => by simp [vK, vZ]

theorem vZ_mem_range {n : ℤ} : vZ δ n ∈ Set.range (vK δ) ↔ 0 ≤ n := by
  constructor
  · rintro ⟨i, hi⟩
    have := (zpow_inj δ).1 (congrFun hi ⟨Tape.a, haV δ⟩)
    omega
  · intro h
    refine ⟨n.toNat, funext fun _ => ?_⟩
    show of δ ^ ((n.toNat : ℕ) : ℤ) = of δ ^ n
    rw [Int.toNat_of_nonneg h]

/-! #### Words of `inc()` and `check()` -/

/-- the word `a = δ^n` of the operations of `Counter₁[a]` -/
def wK (n : ℤ) : {i // i ∈ (hwK δ).I} → FreeGroup α := fun _ => of δ ^ n

theorem eq_wK {x : {i // i ∈ (hwK δ).I} → FreeGroup α} {n : ℤ}
    (h : x ⟨.a, haK δ⟩ = of δ ^ n) : x = wK δ n := by
  funext ⟨i, hi⟩
  obtain rfl := hIK δ i hi
  exact h

theorem wK_mem_L (n : ℤ) : wK δ n ∈ (hwK δ).toSG.L := (mem_L_hwδ δ).2 fun _ => ⟨n, rfl⟩

theorem exists_wK {x : {i // i ∈ (hwK δ).I} → FreeGroup α} (hx : x ∈ (hwK δ).toSG.L) :
    ∃ n, x = wK δ n := by
  obtain ⟨n, hn⟩ := (mem_L_hwδ δ).1 hx ⟨.a, haK δ⟩
  exact ⟨n, eq_wK δ hn⟩

theorem wK_inj {m n : ℤ} (h : wK δ m = wK δ n) : m = n :=
  (zpow_inj δ).1 (congrFun h ⟨.a, haK δ⟩)

theorem inc_GL : (incOp δ).G.GL (L1 α).σ = (incOp δ).G.H.toSG.L := by
  refine Graph.GL_eq_L (L1 α).σ (incOp δ).G fun x hx => ?_
  obtain rfl : x = instK δ := hx
  exact check_val δ

theorem chk_GL : (chkOp δ).G.GL (L1 α).σ = (chkOp δ).G.H.toSG.L := by
  refine Graph.GL_eq_L (L1 α).σ (chkOp δ).G fun x hx => ?_
  obtain rfl : x = instK δ := hx
  exact check_val δ

theorem wI_mem_GL (n : ℤ) : wK δ n ∈ (incOp δ).G.GL (L1 α).σ := by
  rw [inc_GL]
  exact wK_mem_L δ n

theorem wC_mem_GLK (n : ℤ) : wK δ n ∈ (chkOp δ).G.GL (L1 α).σ := by
  rw [chk_GL]
  exact wK_mem_L δ n

theorem exists_wI {x : (incOp δ).G.W} (hx : x ∈ (incOp δ).G.GL (L1 α).σ) : ∃ n, x = wK δ n := by
  rw [inc_GL] at hx
  exact exists_wK δ hx

theorem exists_wCK {x : (chkOp δ).G.W} (hx : x ∈ (chkOp δ).G.GL (L1 α).σ) : ∃ n, x = wK δ n := by
  rw [chk_GL] at hx
  exact exists_wK δ hx

theorem actInc_trans (n : ℤ) : (actInc δ).trans (wK δ n) = wK δ (1 + n) :=
  eq_wK δ ((actδ_trans_zpow (x := wK δ n) (i := ⟨.a, haK δ⟩) rfl).trans (by simp [tInc]))

theorem actInc_accepts (n : ℤ) : (actInc δ).Accepts (wK δ n) := by
  refine actδ_accepts_of fun i k hk => ?_
  obtain ⟨i, hi⟩ := i
  cases i <;> cases hk

/-! #### The action `check_{>0}(a)` (Lemma 7.21) -/

/-- `LIO` of `check_{>0}(a)` in an S-graph whose only tape is `a`, by Lemma 7.21 -/
theorem LIOp_K {S : Type} (G : Graph (L1 α).O (L1 α).d S) (ha : Tape.a ∈ G.H.I)
    (hI : ∀ i ∈ G.H.I, i = Tape.a) {p q : Bool} {w₁ w₂ : G.W} :
    G.LIOp (L1 α).σ (actK δ) p q w₁ w₂ ↔ ∃ n₁ n₂ : ℤ, w₁ ⟨.a, ha⟩ = of δ ^ n₁ ∧
      w₂ ⟨.a, ha⟩ = of δ ^ n₂ ∧ n₁ = n₂ ∧ (p ≠ q → 1 ≤ n₁) := by
  have hpa : ∀ w : G.W, (G.pull (actK δ) w).1 ⟨Tape.a, memC_ext δ⟩ = w ⟨.a, ha⟩ :=
    fun w => Graph.ext'_apply G w ⟨.a, ha⟩
  have hIO : G.LIOp (L1 α).σ (actK δ) p q w₁ w₂ ↔
      (checkObj δ).IO (L0 α).σ ⟨0, Nat.one_pos⟩
        (((G.pull (actK δ) w₁).1, (G.pull (actK δ) w₁).2), p)
        (((G.pull (actK δ) w₂).1, (G.pull (actK δ) w₂).2), q) :=
    ⟨fun h => h.2, fun h =>
      ⟨fun i h₁ _ => absurd ⟨Tape.a, memC_ext δ, (hI i.1 i.2).symm⟩ h₁, h⟩⟩
  refine hIO.trans ?_
  cases p <;> cases q
  · refine (lemma_7_21_ss δ _).trans ⟨?_, ?_⟩
    · rintro ⟨h₁, n, h₂⟩
      exact ⟨n, n, (hpa w₁).symm.trans h₂,
        (hpa w₂).symm.trans ((congrFun h₁ ⟨Tape.a, memC_ext δ⟩).symm.trans h₂), rfl,
        fun h => absurd rfl h⟩
    · rintro ⟨n₁, n₂, h₁, h₂, h₃, -⟩
      have h₂' : w₂ ⟨.a, ha⟩ = of δ ^ n₁ := h₂.trans (by rw [h₃])
      exact ⟨check_ext_eq δ ((hpa w₁).trans (h₁.trans (h₂'.symm.trans (hpa w₂).symm))), n₁,
        (hpa w₁).trans h₁⟩
  · refine (lemma_7_21_sf δ _).trans ⟨?_, ?_⟩
    · rintro ⟨i, hi, h₁, h₂⟩
      exact ⟨i, i, (hpa w₁).symm.trans h₁, (hpa w₂).symm.trans h₂, rfl, fun _ => by omega⟩
    · rintro ⟨n₁, n₂, h₁, h₂, h₃, h₄⟩
      have h₂' : w₂ ⟨.a, ha⟩ = of δ ^ n₁ := h₂.trans (by rw [h₃])
      have h₅ := h₄ (by decide)
      refine ⟨n₁.toNat, by omega, ?_, ?_⟩
      · rw [Int.toNat_of_nonneg (by omega)]
        exact (hpa w₁).trans h₁
      · rw [Int.toNat_of_nonneg (by omega)]
        exact (hpa w₂).trans h₂'
  · refine (lemma_7_21_fs δ _).trans ⟨?_, ?_⟩
    · rintro ⟨i, hi, h₁, h₂⟩
      exact ⟨i, i, (hpa w₁).symm.trans h₁, (hpa w₂).symm.trans h₂, rfl, fun _ => by omega⟩
    · rintro ⟨n₁, n₂, h₁, h₂, h₃, h₄⟩
      have h₂' : w₂ ⟨.a, ha⟩ = of δ ^ n₁ := h₂.trans (by rw [h₃])
      have h₅ := h₄ (by decide)
      refine ⟨n₁.toNat, by omega, ?_, ?_⟩
      · rw [Int.toNat_of_nonneg (by omega)]
        exact (hpa w₁).trans h₁
      · rw [Int.toNat_of_nonneg (by omega)]
        exact (hpa w₂).trans h₂'
  · refine (lemma_7_21_ff δ _).trans ⟨?_, ?_⟩
    · rintro ⟨h₁, n, h₂⟩
      exact ⟨n, n, (hpa w₁).symm.trans h₂,
        (hpa w₂).symm.trans ((congrFun h₁ ⟨Tape.a, memC_ext δ⟩).symm.trans h₂), rfl,
        fun h => absurd rfl h⟩
    · rintro ⟨n₁, n₂, h₁, h₂, h₃, -⟩
      have h₂' : w₂ ⟨.a, ha⟩ = of δ ^ n₁ := h₂.trans (by rw [h₃])
      exact ⟨check_ext_eq δ ((hpa w₁).trans (h₁.trans (h₂'.symm.trans (hpa w₂).symm))), n₁,
        (hpa w₁).trans h₁⟩

/-! #### Invariant sets of `inc()` and `check()` -/

theorem incE : (incOp δ).G.E = Graph.buildE (hwK δ) {edgeInc δ} {edgeIncK δ} := rfl

theorem chkE : (chkOp δ).G.E =
    Graph.buildE (hwK δ) (∅ : Set (KSt × KSt × SGAction (hwK δ).toSG)) {edgeChk δ} := rfl

/-- the configurations of `inc()` with `a = δ^n` and `R t n` -/
def CI (R : ISt → ℤ → Prop) : Set ((incOp δ).G.W × ISt) := {c | ∃ n, c.1 = wK δ n ∧ R c.2 n}

/-- the configurations of `check()` with `a = δ^n` and `R t n` -/
def CK (R : KSt → ℤ → Prop) : Set ((chkOp δ).G.W × KSt) := {c | ∃ n, c.1 = wK δ n ∧ R c.2 n}

theorem mem_CI_of_eq (R : ISt → ℤ → Prop) {n : ℤ} {t : ISt} {x : (incOp δ).G.W}
    (hx : x = wK δ n) : (x, t) ∈ CI δ R ↔ R t n := by
  subst hx
  constructor
  · rintro ⟨n', h, ht⟩
    obtain rfl := wK_inj δ h
    exact ht
  · intro h
    exact ⟨n, rfl, h⟩

theorem mem_CK_of_eq (R : KSt → ℤ → Prop) {n : ℤ} {t : KSt} {x : (chkOp δ).G.W}
    (hx : x = wK δ n) : (x, t) ∈ CK δ R ↔ R t n := by
  subst hx
  constructor
  · rintro ⟨n', h, ht⟩
    obtain rfl := wK_inj δ h
    exact ht
  · intro h
    exact ⟨n, rfl, h⟩

/-- A set `CI R` is closed under the generic steps of `inc()` if `[a → δ a]` and
`check_{>0}(a)` preserve it. -/
theorem CI_gstep (R : ISt → ℤ → Prop) (h0 : ∀ n, R .s n ↔ R .q (1 + n))
    (h1 : ∀ n, 1 ≤ n → (R .q n ↔ R .f n)) {c c' : (incOp δ).G.W × ISt}
    (h : (incOp δ).G.GStep (L1 α).σ c c') : c ∈ CI δ R ↔ c' ∈ CI δ R := by
  refine Graph.iff_of_gstep_build (L1 α).σ (incE δ) (CI δ R) ?_ ?_ h
  · rintro p hp w hw -
    obtain rfl : p = edgeInc δ := hp
    obtain ⟨n, rfl⟩ := exists_wI δ hw
    exact (mem_CI_of_eq δ R rfl).trans
      (Iff.trans (h0 n) (mem_CI_of_eq δ R (actInc_trans δ n)).symm)
  · rintro p hp pp qq w w' hw hw' hio
    obtain rfl : p = edgeIncK δ := hp
    obtain ⟨n, rfl⟩ := exists_wI δ hw
    obtain ⟨n', rfl⟩ := exists_wI δ hw'
    obtain ⟨n₁, n₂, h₁, h₂, h₃, h₄⟩ := (LIOp_K δ (incOp δ).G (haK δ) (hIK δ)).1 hio
    have e₁ : n = n₁ := (zpow_inj δ).1 h₁
    have e₂ : n' = n₂ := (zpow_inj δ).1 h₂
    have hn : n' = n := by omega
    have h₄' : pp ≠ qq → 1 ≤ n := fun h => by have := h₄ h; omega
    refine (mem_CI_of_eq δ R rfl).trans
      (Iff.trans ?_ (mem_CI_of_eq δ R (congrArg (wK δ) hn)).symm)
    cases pp <;> cases qq
    · exact Iff.rfl
    · exact h1 n (h₄' (by decide))
    · exact (h1 n (h₄' (by decide))).symm
    · exact Iff.rfl

/-- A set `CK R` is closed under the generic steps of `check()` if `check_{>0}(a)` preserves
it. -/
theorem CK_gstep (R : KSt → ℤ → Prop) (h1 : ∀ n, 1 ≤ n → (R .s n ↔ R .f n))
    {c c' : (chkOp δ).G.W × KSt} (h : (chkOp δ).G.GStep (L1 α).σ c c') :
    c ∈ CK δ R ↔ c' ∈ CK δ R := by
  refine Graph.iff_of_gstep_build (L1 α).σ (chkE δ) (CK δ R) ?_ ?_ h
  · rintro p hp
    exact absurd hp (Set.notMem_empty p)
  · rintro p hp pp qq w w' hw hw' hio
    obtain rfl : p = edgeChk δ := hp
    obtain ⟨n, rfl⟩ := exists_wCK δ hw
    obtain ⟨n', rfl⟩ := exists_wCK δ hw'
    obtain ⟨n₁, n₂, h₁, h₂, h₃, h₄⟩ := (LIOp_K δ (chkOp δ).G (haK δ) (hIK δ)).1 hio
    have e₁ : n = n₁ := (zpow_inj δ).1 h₁
    have e₂ : n' = n₂ := (zpow_inj δ).1 h₂
    have hn : n' = n := by omega
    have h₄' : pp ≠ qq → 1 ≤ n := fun h => by have := h₄ h; omega
    refine (mem_CK_of_eq δ R rfl).trans
      (Iff.trans ?_ (mem_CK_of_eq δ R (congrArg (wK δ) hn)).symm)
    cases pp <;> cases qq
    · exact Iff.rfl
    · exact h1 n (h₄' (by decide))
    · exact (h1 n (h₄' (by decide))).symm
    · exact Iff.rfl

theorem CI_REACH (R : ISt → ℤ → Prop) (h0 : ∀ n, R .s n ↔ R .q (1 + n))
    (h1 : ∀ n, 1 ≤ n → (R .q n ↔ R .f n)) {c c' : (incOp δ).G.W × ISt}
    (h : (c, c') ∈ (incOp δ).G.REACH (L1 α).σ) (hc : c ∈ CI δ R) : c' ∈ CI δ R :=
  Graph.mem_of_REACH (L1 α).σ _ (fun _ _ hs hc => (CI_gstep δ R h0 h1 hs).1 hc) h hc

theorem CK_REACH (R : KSt → ℤ → Prop) (h1 : ∀ n, 1 ≤ n → (R .s n ↔ R .f n))
    {c c' : (chkOp δ).G.W × KSt} (h : (c, c') ∈ (chkOp δ).G.REACH (L1 α).σ)
    (hc : c ∈ CK δ R) : c' ∈ CK δ R :=
  Graph.mem_of_REACH (L1 α).σ _ (fun _ _ hs hc => (CK_gstep δ R h1 hs).1 hc) h hc

/-- the potential of a configuration of `inc()`: `n` at `s`, `n - 1` at `q` and `f` -/
def potI : ISt → ℤ → ℤ
  | .s, n => n
  | .q, n => n - 1
  | .f, n => n - 1

theorem reach_inc_pot {n₁ n₂ : ℤ} {t₁ t₂ : ISt}
    (h : ((wK δ n₁, t₁), (wK δ n₂, t₂)) ∈ (incOp δ).G.REACH (L1 α).σ) :
    potI t₁ n₁ = potI t₂ n₂ := by
  have := CI_REACH δ (fun t n => potI t n = potI t₁ n₁)
    (fun n => show n = potI t₁ n₁ ↔ 1 + n - 1 = potI t₁ n₁ from
      ⟨fun h => by omega, fun h => by omega⟩)
    (fun _ _ => Iff.rfl) h ((mem_CI_of_eq δ _ rfl).2 rfl)
  exact ((mem_CI_of_eq δ _ rfl).1 this).symm

theorem reach_chk_eq {n₁ n₂ : ℤ} {t₁ t₂ : KSt}
    (h : ((wK δ n₁, t₁), (wK δ n₂, t₂)) ∈ (chkOp δ).G.REACH (L1 α).σ) : n₁ = n₂ := by
  have := CK_REACH δ (fun _ n => n = n₁) (fun _ _ => Iff.rfl) h ((mem_CK_of_eq δ _ rfl).2 rfl)
  exact ((mem_CK_of_eq δ _ rfl).1 this).symm

/-- from `a = δ^n` with `n ≤ 0` the state `f` of `check()` is not reached -/
def negK : KSt → ℤ → Prop
  | .s, n => n ≤ 0
  | .f, _ => False

theorem reach_chk_pos {n₁ n₂ : ℤ}
    (h : ((wK δ n₁, KSt.s), (wK δ n₂, KSt.f)) ∈ (chkOp δ).G.REACH (L1 α).σ) : 1 ≤ n₁ := by
  by_contra hn
  have := CK_REACH δ negK
    (fun n hn => ⟨fun h => absurd (show n ≤ 0 from h) (by omega), False.elim⟩) h
    ((mem_CK_of_eq δ _ rfl).2 (show n₁ ≤ 0 by omega))
  exact (mem_CK_of_eq δ _ rfl).1 this

theorem reach_inc (n : ℤ) (hn : 0 ≤ n) :
    ((wK δ n, ISt.s), (wK δ (n + 1), ISt.f)) ∈ (incOp δ).G.REACH (L1 α).σ := by
  have hs₁ : (incOp δ).G.GStep (L1 α).σ (wK δ n, (edgeInc δ).1)
      ((edgeInc δ).2.2.trans (wK δ n), (edgeInc δ).2.1) :=
    Graph.gstep_build₀ (L1 α).σ (incE δ) (p := edgeInc δ) (Set.mem_singleton _) (wI_mem_GL δ n)
      (by rw [inc_GL]; exact SGAction.trans_mem _ (wK_mem_L δ n)) (actInc_accepts δ n)
  have e' : (edgeInc δ).2.2.trans (wK δ n) = wK δ (n + 1) := by
    rw [add_comm n 1]
    exact actInc_trans δ n
  rw [e'] at hs₁
  have hs₂ : (incOp δ).G.GStep (L1 α).σ
      (wK δ (n + 1), cond false (edgeIncK δ).2.1 (edgeIncK δ).1)
      (wK δ (n + 1), cond true (edgeIncK δ).2.1 (edgeIncK δ).1) :=
    Graph.gstep_build₁ (L1 α).σ (incE δ) (p := edgeIncK δ) (Set.mem_singleton _) false true
      (wI_mem_GL δ _) (wI_mem_GL δ _)
      ((LIOp_K δ (incOp δ).G (haK δ) (hIK δ)).2 ⟨n + 1, n + 1, rfl, rfl, rfl, fun _ => by omega⟩)
  exact Graph.REACH_trans _ _ (Graph.REACH_of_gstep _ _ hs₁) (Graph.REACH_of_gstep _ _ hs₂)

theorem reach_chk (n : ℤ) (hn : 1 ≤ n) :
    ((wK δ n, KSt.s), (wK δ n, KSt.f)) ∈ (chkOp δ).G.REACH (L1 α).σ := by
  have hs : (chkOp δ).G.GStep (L1 α).σ
      (wK δ n, cond false (edgeChk δ).2.1 (edgeChk δ).1)
      (wK δ n, cond true (edgeChk δ).2.1 (edgeChk δ).1) :=
    Graph.gstep_build₁ (L1 α).σ (chkE δ) (p := edgeChk δ) (Set.mem_singleton _) false true
      (wC_mem_GLK δ _) (wC_mem_GLK δ _)
      ((LIOp_K δ (chkOp δ).G (haK δ) (hIK δ)).2 ⟨n, n, rfl, rfl, rfl, fun _ => hn⟩)
  exact Graph.REACH_of_gstep _ _ hs

/-! #### The values of `Counter₁[a]` -/

theorem intTriv_K (m : Fin (counter1 δ).k) (w : ((counter1 δ).op m).G.W) :
    (counter1 δ).IntTriv m w := by
  obtain rfl | rfl := fin_K δ m
  · exact fun i _ h => absurd i.2 h
  · exact fun i _ h => absurd i.2 h

theorem valOf_inc (n : ℤ) : (counter1 δ).valOf ⟨0, Nat.zero_lt_two⟩ (wK δ n) = vZ δ n :=
  funext fun y => Graph.ext'_apply ((counter1 δ).op ⟨0, Nat.zero_lt_two⟩).G (wK δ n) ⟨y.1, y.2⟩

theorem valOf_chk (n : ℤ) : (counter1 δ).valOf ⟨1, Nat.one_lt_two⟩ (wK δ n) = vZ δ n :=
  funext fun y => Graph.ext'_apply ((counter1 δ).op ⟨1, Nat.one_lt_two⟩).G (wK δ n) ⟨y.1, y.2⟩

/-- the lower bounds of the invariant set of `inc()` in the proof of Lemma 7.23 -/
def lbI : ISt → ℤ
  | .s => 0
  | .q => 1
  | .f => 0

/-- the invariant sets of the proof of Lemma 7.23 (Proposition 7.17 with `V = {δ^i | i ≥ 0}`) -/
def CV : ∀ m : Fin (counter1 δ).k, Unit → Set (((counter1 δ).op m).G.W × ((counter1 δ).op m).S)
  | ⟨0, _⟩, _ => CI δ fun t n => lbI t ≤ n
  | ⟨1, _⟩, _ => CK δ fun _ n => 0 ≤ n
  | ⟨n + 2, h⟩, _ => absurd h (by change ¬ n + 2 < 2; omega)

theorem valEdge_inc (i : ℕ) : (counter1 δ).ValEdge (L1 α).σ (vK δ i) (vK δ (i + 1)) := by
  have h := reach_inc δ (i : ℤ) (by omega)
  rw [← Nat.cast_succ] at h
  exact ⟨⟨0, Nat.zero_lt_two⟩, (wK δ i, ISt.s), (wK δ ((i + 1 : ℕ) : ℤ), ISt.f),
    ⟨h, ⟨false, rfl⟩, ⟨true, rfl⟩, intTriv_K δ _ _, intTriv_K δ _ _⟩,
    valOf_inc δ _, valOf_inc δ _⟩

/-- **The values of `Counter₁[a]`** (CW23, proof of Lemma 7.23): `VAL = {δ^i | i ≥ 0}`. -/
theorem VAL_counter1 : (counter1 δ).VAL (L1 α).σ = Set.range (vK δ) := by
  have h₁ : ∀ m j, ∀ e ∈ ((counter1 δ).op m).G.E, ∀ c c',
      ((counter1 δ).op m).G.IOe (L1 α).σ e c c' → (c ∈ CV δ m j ↔ c' ∈ CV δ m j) := by
    intro m j e he c c' hio
    obtain rfl | rfl := fin_K δ m
    · exact CI_gstep δ (fun t n => lbI t ≤ n)
        (fun n => show 0 ≤ n ↔ 1 ≤ 1 + n from ⟨fun h => by omega, fun h => by omega⟩)
        (fun n hn => show 1 ≤ n ↔ 0 ≤ n from ⟨fun h => by omega, fun h => by omega⟩)
        ((Graph.gstep_iff (L1 α).σ _).2 ⟨e, he, hio⟩)
    · exact CK_gstep δ (fun _ n => 0 ≤ n) (fun _ _ => Iff.rfl)
        ((Graph.gstep_iff (L1 α).σ _).2 ⟨e, he, hio⟩)
  have h₂ : ∀ m (w : ((counter1 δ).op m).G.W) p, w ∈ ((counter1 δ).op m).G.H.toSG.L →
      ((∃ j, (w, (counter1 δ).st m p) ∈ CV δ m j) ↔
        (counter1 δ).valOf m w ∈ Set.range (vK δ) ∧ (counter1 δ).IntTriv m w) := by
    intro m w p hw
    obtain rfl | rfl := fin_K δ m
    · obtain ⟨n, rfl⟩ := exists_wK δ hw
      have e : (∃ j, (wK δ n, (counter1 δ).st ⟨0, Nat.zero_lt_two⟩ p) ∈
          CV δ ⟨0, Nat.zero_lt_two⟩ j) ↔ 0 ≤ n := by
        refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨(), ?_⟩⟩
        · have := (mem_CI_of_eq δ (fun t n => lbI t ≤ n) rfl).1 h
          cases p
          · exact this
          · exact this
        · refine (mem_CI_of_eq δ (fun t n => lbI t ≤ n) rfl).2 ?_
          cases p
          · exact h
          · exact h
      refine e.trans ?_
      rw [valOf_inc, vZ_mem_range]
      exact ⟨fun h => ⟨h, intTriv_K δ _ _⟩, fun h => h.1⟩
    · obtain ⟨n, rfl⟩ := exists_wK δ hw
      have e : (∃ j, (wK δ n, (counter1 δ).st ⟨1, Nat.one_lt_two⟩ p) ∈
          CV δ ⟨1, Nat.one_lt_two⟩ j) ↔ 0 ≤ n :=
        ⟨fun ⟨_, h⟩ => (mem_CK_of_eq δ (fun _ n => 0 ≤ n) rfl).1 h,
          fun h => ⟨(), (mem_CK_of_eq δ (fun _ n => 0 ≤ n) rfl).2 h⟩⟩
      refine e.trans ?_
      rw [valOf_chk, vZ_mem_range]
      exact ⟨fun h => ⟨h, intTriv_K δ _ _⟩, fun h => h.1⟩
  refine Set.Subset.antisymm ?_ ?_
  · rcases Obj.prop_7_17 (L1 α).σ (counter1 δ) (Set.range (vK δ)) (fun _ => Unit) (CV δ) h₁ h₂
      with h | h
    · exfalso
      have h1 : (fun _ => (1 : FreeGroup α)) ∈ (counter1 δ).VAL (L1 α).σ ∩ Set.range (vK δ) :=
        ⟨Relation.EqvGen.refl _, ⟨0, vK_zero δ⟩⟩
      rw [h] at h1
      exact h1
    · exact h
  · rintro _ ⟨i, rfl⟩
    induction i with
    | zero =>
      rw [vK_zero]
      exact Relation.EqvGen.refl _
    | succ i ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (valEdge_inc δ i))

theorem mem_VAL_K {v : Wd α (counter1 δ).val} :
    v ∈ (counter1 δ).VAL (L1 α).σ ↔ ∃ i, v = vK δ i := by
  rw [VAL_counter1]
  exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩

/-! #### `IO` of the operations of `Counter₁[a]` -/

theorem ND_K {m : Fin (counter1 δ).k} {x : Wd α ((counter1 δ).op m).ext}
    {v : Wd α (counter1 δ).val} :
    (x, v) ∈ (counter1 δ).ND (L1 α).σ m ↔ v ∈ (counter1 δ).VAL (L1 α).σ := by
  refine ⟨fun h => h.2, fun h => ⟨fun y => ?_, h⟩⟩
  exfalso
  obtain rfl | rfl := fin_K δ m
  · exact Finset.notMem_empty _ y.2
  · exact Finset.notMem_empty _ y.2

/-- the states `s` and `f` of `inc()` -/
def stI : Bool → ISt
  | false => .s
  | true => .f

/-- the states `s` and `f` of `check()` -/
def stK : Bool → KSt
  | false => .s
  | true => .f

theorem cfg_inc (x : Wd α ((counter1 δ).op ⟨0, Nat.zero_lt_two⟩).ext) (i : ℕ) (p : Bool) :
    (counter1 δ).cfg ⟨0, Nat.zero_lt_two⟩ ((x, vK δ i), p) = (wK δ i, stI p) := by
  refine Prod.ext (eq_wK δ ?_) (by cases p <;> rfl)
  show (counter1 δ).mkWord ⟨0, Nat.zero_lt_two⟩ (x, vK δ i) ⟨Tape.a, haK δ⟩ = _
  dsimp only [Obj.mkWord]
  split
  · next h => exact absurd h (Finset.notMem_empty _)
  · split
    · rfl
    · next h => exact absurd (haV δ) h

theorem cfg_chk (x : Wd α ((counter1 δ).op ⟨1, Nat.one_lt_two⟩).ext) (i : ℕ) (p : Bool) :
    (counter1 δ).cfg ⟨1, Nat.one_lt_two⟩ ((x, vK δ i), p) = (wK δ i, stK p) := by
  refine Prod.ext (eq_wK δ ?_) (by cases p <;> rfl)
  show (counter1 δ).mkWord ⟨1, Nat.one_lt_two⟩ (x, vK δ i) ⟨Tape.a, haK δ⟩ = _
  dsimp only [Obj.mkWord]
  split
  · next h => exact absurd h (Finset.notMem_empty _)
  · split
    · rfl
    · next h => exact absurd (haV δ) h

theorem IOv_inc {p q : Bool} {v₁ v₂ : Wd α (counter1 δ).val} :
    (counter1 δ).IOv (L1 α).σ ⟨0, Nat.zero_lt_two⟩ p q v₁ v₂ ↔
      ∃ i₁ i₂ : ℕ, v₁ = vK δ i₁ ∧ v₂ = vK δ i₂ ∧
        ((wK δ i₁, stI p), (wK δ i₂, stI q)) ∈ (incOp δ).G.REACH (L1 α).σ := by
  have key : ∀ {c₁ c₂ c₁' c₂' : ((counter1 δ).op ⟨0, Nat.zero_lt_two⟩).G.W ×
      ((counter1 δ).op ⟨0, Nat.zero_lt_two⟩).S}, c₁ = c₁' → c₂ = c₂' →
      ((c₁, c₂) ∈ ((counter1 δ).op ⟨0, Nat.zero_lt_two⟩).G.REACH (L1 α).σ ↔
        (c₁', c₂') ∈ (incOp δ).G.REACH (L1 α).σ) := by
    rintro _ _ _ _ rfl rfl
    exact Iff.rfl
  constructor
  · rintro ⟨x₁, x₂, h⟩
    obtain ⟨h₁, h₂, h⟩ := (Obj.IO_iff _ _).1 h
    obtain ⟨i₁, rfl⟩ := (mem_VAL_K δ).1 ((ND_K δ).1 h₁)
    obtain ⟨i₂, rfl⟩ := (mem_VAL_K δ).1 ((ND_K δ).1 h₂)
    exact ⟨i₁, i₂, rfl, rfl, (key (cfg_inc δ x₁ i₁ p) (cfg_inc δ x₂ i₂ q)).1 h⟩
  · rintro ⟨i₁, i₂, rfl, rfl, h⟩
    refine ⟨fun _ => 1, fun _ => 1, (Obj.IO_iff _ _).2 ⟨(ND_K δ).2 ((mem_VAL_K δ).2 ⟨i₁, rfl⟩),
      (ND_K δ).2 ((mem_VAL_K δ).2 ⟨i₂, rfl⟩), ?_⟩⟩
    exact (key (cfg_inc δ _ i₁ p) (cfg_inc δ _ i₂ q)).2 h

theorem IOv_chk {p q : Bool} {v₁ v₂ : Wd α (counter1 δ).val} :
    (counter1 δ).IOv (L1 α).σ ⟨1, Nat.one_lt_two⟩ p q v₁ v₂ ↔
      ∃ i₁ i₂ : ℕ, v₁ = vK δ i₁ ∧ v₂ = vK δ i₂ ∧
        ((wK δ i₁, stK p), (wK δ i₂, stK q)) ∈ (chkOp δ).G.REACH (L1 α).σ := by
  have key : ∀ {c₁ c₂ c₁' c₂' : ((counter1 δ).op ⟨1, Nat.one_lt_two⟩).G.W ×
      ((counter1 δ).op ⟨1, Nat.one_lt_two⟩).S}, c₁ = c₁' → c₂ = c₂' →
      ((c₁, c₂) ∈ ((counter1 δ).op ⟨1, Nat.one_lt_two⟩).G.REACH (L1 α).σ ↔
        (c₁', c₂') ∈ (chkOp δ).G.REACH (L1 α).σ) := by
    rintro _ _ _ _ rfl rfl
    exact Iff.rfl
  constructor
  · rintro ⟨x₁, x₂, h⟩
    obtain ⟨h₁, h₂, h⟩ := (Obj.IO_iff _ _).1 h
    obtain ⟨i₁, rfl⟩ := (mem_VAL_K δ).1 ((ND_K δ).1 h₁)
    obtain ⟨i₂, rfl⟩ := (mem_VAL_K δ).1 ((ND_K δ).1 h₂)
    exact ⟨i₁, i₂, rfl, rfl, (key (cfg_chk δ x₁ i₁ p) (cfg_chk δ x₂ i₂ q)).1 h⟩
  · rintro ⟨i₁, i₂, rfl, rfl, h⟩
    refine ⟨fun _ => 1, fun _ => 1, (Obj.IO_iff _ _).2 ⟨(ND_K δ).2 ((mem_VAL_K δ).2 ⟨i₁, rfl⟩),
      (ND_K δ).2 ((mem_VAL_K δ).2 ⟨i₂, rfl⟩), ?_⟩⟩
    exact (key (cfg_chk δ _ i₁ p) (cfg_chk δ _ i₂ q)).2 h

theorem IOv_inc_eq {p : Bool} {v₁ v₂ : Wd α (counter1 δ).val} :
    (counter1 δ).IOv (L1 α).σ ⟨0, Nat.zero_lt_two⟩ p p v₁ v₂ ↔
      v₁ = v₂ ∧ v₁ ∈ (counter1 δ).VAL (L1 α).σ := by
  refine (IOv_inc δ).trans ⟨?_, ?_⟩
  · rintro ⟨i₁, i₂, rfl, rfl, h⟩
    have := reach_inc_pot δ h
    have e : i₁ = i₂ := by
      cases p
      · change (i₁ : ℤ) = i₂ at this; omega
      · change (i₁ : ℤ) - 1 = i₂ - 1 at this; omega
    exact ⟨congrArg (vK δ) e, (mem_VAL_K δ).2 ⟨i₁, rfl⟩⟩
  · rintro ⟨rfl, hv⟩
    obtain ⟨i, rfl⟩ := (mem_VAL_K δ).1 hv
    exact ⟨i, i, rfl, rfl, Graph.REACH_refl _ _ (wI_mem_GL δ _)⟩

theorem IOv_chk_eq {p : Bool} {v₁ v₂ : Wd α (counter1 δ).val} :
    (counter1 δ).IOv (L1 α).σ ⟨1, Nat.one_lt_two⟩ p p v₁ v₂ ↔
      v₁ = v₂ ∧ v₁ ∈ (counter1 δ).VAL (L1 α).σ := by
  refine (IOv_chk δ).trans ⟨?_, ?_⟩
  · rintro ⟨i₁, i₂, rfl, rfl, h⟩
    have e : i₁ = i₂ := by have := reach_chk_eq δ h; omega
    exact ⟨congrArg (vK δ) e, (mem_VAL_K δ).2 ⟨i₁, rfl⟩⟩
  · rintro ⟨rfl, hv⟩
    obtain ⟨i, rfl⟩ := (mem_VAL_K δ).1 hv
    exact ⟨i, i, rfl, rfl, Graph.REACH_refl _ _ (wC_mem_GLK δ _)⟩

/-- `IO^{s,f}_inc = {(v_i, v_{i+1}) | i ≥ 0}` -/
theorem IOv_inc_sf {v₁ v₂ : Wd α (counter1 δ).val} :
    (counter1 δ).IOv (L1 α).σ ⟨0, Nat.zero_lt_two⟩ false true v₁ v₂ ↔
      ∃ i, v₁ = vK δ i ∧ v₂ = vK δ (i + 1) := by
  refine (IOv_inc δ).trans ⟨?_, ?_⟩
  · rintro ⟨i₁, i₂, rfl, rfl, h⟩
    have := reach_inc_pot δ h
    change (i₁ : ℤ) = i₂ - 1 at this
    exact ⟨i₁, rfl, congrArg (vK δ) (by omega)⟩
  · rintro ⟨i, rfl, rfl⟩
    have h := reach_inc δ (i : ℤ) (by omega)
    rw [← Nat.cast_succ] at h
    exact ⟨i, i + 1, rfl, rfl, h⟩

/-- `IO^{s,f}_check = {(v_i, v_i) | i ≥ 1}` -/
theorem IOv_chk_sf {v₁ v₂ : Wd α (counter1 δ).val} :
    (counter1 δ).IOv (L1 α).σ ⟨1, Nat.one_lt_two⟩ false true v₁ v₂ ↔
      ∃ i, 1 ≤ i ∧ v₁ = vK δ i ∧ v₂ = vK δ i := by
  refine (IOv_chk δ).trans ⟨?_, ?_⟩
  · rintro ⟨i₁, i₂, rfl, rfl, h⟩
    have e := reach_chk_eq δ h
    have hp := reach_chk_pos δ h
    exact ⟨i₁, by omega, rfl, congrArg (vK δ) (by omega)⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨i, i, rfl, rfl, reach_chk δ i (by omega)⟩

/-- **Lemma 7.23** (CW23): `Counter₁[a]` is a counter, with `v_i = δ^i`. -/
theorem lemma_7_23 : (counter1 δ).IsCounter (L1 α).σ (vK δ) where
  k_eq := rfl
  noExt m := by
    obtain rfl | rfl := fin_K δ m
    · rfl
    · rfl
  injective i j h := by
    have := (zpow_inj δ).1 (congrFun h ⟨Tape.a, haV δ⟩)
    exact_mod_cast this
  range_eq := (VAL_counter1 δ).symm
  zero := vK_zero δ
  ss m v₁ v₂ := by
    obtain rfl | rfl := fin_K δ m
    · exact IOv_inc_eq δ
    · exact IOv_chk_eq δ
  ff m v₁ v₂ := by
    obtain rfl | rfl := fin_K δ m
    · exact IOv_inc_eq δ
    · exact IOv_chk_eq δ
  inc _ _ := IOv_inc_sf δ
  check _ _ := IOv_chk_sf δ

end Ex719

end SStar

end SMachineEmulation
