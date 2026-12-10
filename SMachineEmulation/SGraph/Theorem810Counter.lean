/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.Theorem810

/-!
# Theorem 8.10 (b), (e), (g) of CW23 fail without exact external alphabets

Chornomaz–Wagner (arXiv:2304.07603), Theorem 8.10. Definition 6.3 (3) only asks the alphabet of an
S-graph on a renamed external tape of an action of positive degree to contain the alphabet of the
operation. A pasted copy of `op^exp` in `G^exp` then has no guard on the letters of that tape, while
`IO_op` lives on `L^ext_op × VAL`.

One tape `x` (the type `Unit`), letters `a = false` and `b = true`.

* `opA` (degree `0`): external tape `x` with alphabet `{a}`, states `s = false`, `f = true`, one edge
  `s → f` labelled `[x → a x]` (and its inverse); `objA` is the object with this operation.
* `opY` (degree `1`): value tape `x` with alphabet `{a, b}`, a loop `[x → b x]` at `s`, and an edge
  `s → f` labelled `opA` (identity renaming); `Y` is the object with this operation.

All hypotheses of `theorem_8_10_b_REACH`, `theorem_8_10_e` and `theorem_8_10_g` hold (renaming maps,
`hsf`, faithfulness of `EXP⁰`), except `ExtExact` (`not_extExact`). Every configuration of `G` reached
from `x = b` has `x = b^n a^k` (`reach_good`), and so does every value of `Y` (`VAL_Y_good`), while
`G^exp` goes from `x = b` to `x = a b` in one step. Hence:

* `theorem_8_10_b_fails`: `G^exp` reaches `(a b ⊔ 1^inv, f)` from `(b ⊔ 1^inv, s)` with
  `b ∈ GL_G`, but `G` does not reach `(a b, f)` from `(b, s)`;
* `theorem_8_10_e_fails`: `VAL_{EXP(Y)} ≠ VAL_Y`;
* `theorem_8_10_g_fails`: `IO_{EXP(op)} ≠ IO_op`.
-/

namespace SMachineEmulation

namespace SStar

namespace Thm810Counter

open FreeGroup Expand

noncomputable section

/-- the letter `a` -/
abbrev la : FreeGroup Bool := of false

/-- the letter `b` -/
abbrev lb : FreeGroup Bool := of true

/-! ### Words `b^n a^k` -/

/-- `x = b^n a^k` for some `n, k` -/
def Good (x : FreeGroup Bool) : Prop := ∃ n k : ℤ, x = lb ^ n * la ^ k

theorem invol_zpow {σ : Equiv.Perm (Fin 3)} (h : σ * σ = 1) (n : ℤ) : σ ^ n = 1 ∨ σ ^ n = σ := by
  have hi : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right h
  induction n using Int.induction_on with
  | zero => exact .inl (zpow_zero σ)
  | succ n ih =>
    rw [zpow_add_one]
    rcases ih with h' | h'
    · rw [h', one_mul]; exact .inr rfl
    · rw [h', h]; exact .inl rfl
  | pred n ih =>
    rw [zpow_sub_one, hi]
    rcases ih with h' | h'
    · rw [h', one_mul]; exact .inr rfl
    · rw [h', h]; exact .inl rfl

/-- `a b` is not of the form `b^n a^k` (map to the permutations of three points) -/
theorem not_good_ab : ¬ Good (la * lb) := by
  rintro ⟨n, k, h⟩
  let g : Bool → Equiv.Perm (Fin 3) := fun c => if c then Equiv.swap 1 2 else Equiv.swap 0 1
  have ea : FreeGroup.lift g la = Equiv.swap 0 1 := FreeGroup.lift_apply_of
  have eb : FreeGroup.lift g lb = Equiv.swap 1 2 := FreeGroup.lift_apply_of
  have h' := congrArg (FreeGroup.lift g) h
  rw [_root_.map_mul, _root_.map_mul, _root_.map_zpow, _root_.map_zpow, ea, eb] at h'
  rcases invol_zpow (Equiv.swap_mul_self (1 : Fin 3) 2) n with h1 | h1 <;>
    rcases invol_zpow (Equiv.swap_mul_self (0 : Fin 3) 1) k with h2 | h2 <;>
    rw [h1, h2] at h' <;> revert h' <;> decide

theorem good_b : Good lb := ⟨1, 0, by simp⟩

theorem good_of_mem {x : FreeGroup Bool} (h : x ∈ wordsOver ({false} : Set Bool)) : Good x := by
  rw [wordsOver, Set.image_singleton, Subgroup.mem_closure_singleton] at h
  obtain ⟨k, rfl⟩ := h
  exact ⟨0, k, by simp⟩

theorem good_lmul (m : ℤ) {x : FreeGroup Bool} : Good (lb ^ m * x) ↔ Good x := by
  constructor
  · rintro ⟨n, k, h⟩
    refine ⟨n - m, k, ?_⟩
    calc x = lb ^ (-m) * (lb ^ m * x) := by group
      _ = lb ^ (-m) * (lb ^ n * la ^ k) := by rw [h]
      _ = lb ^ (n - m) * la ^ k := by group
  · rintro ⟨n, k, rfl⟩
    exact ⟨m + n, k, by group⟩

/-! ### The operation `opA` and the object `objA` (degree `0`) -/

/-- the hardware with the one tape `()` and the alphabet `A` -/
def hw1 (A : Finset Bool) : HW Unit Bool where
  I := Finset.univ
  A _ := A
  A_eq _ h := (h (Finset.mem_univ _)).elim

theorem mem_hw1 (A : Finset Bool) (i : Unit) : i ∈ (hw1 A).I := Finset.mem_univ _

/-- the action `[x → c x]` -/
def mulAct (A : Finset Bool) (c : Bool) (hc : c ∈ A) : SGAction (hw1 A).toSG :=
  mkAct _ (fun _ => of c) 1 (fun _ => none) (fun _ _ => of_mem_wordsOver (Finset.mem_coe.2 hc))
    (fun _ _ => one_mem _) (fun _ _ _ h => by cases h)

theorem mulAct_trans {A : Finset Bool} {c : Bool} {hc : c ∈ A}
    (w : {i // i ∈ (hw1 A).I} → FreeGroup Bool) (i : {i // i ∈ (hw1 A).I}) :
    (mulAct A c hc).trans w i = of c * w i := by
  simp [mulAct, mkAct, SGAction.trans]

theorem mulAct_inv_trans {A : Finset Bool} {c : Bool} {hc : c ∈ A}
    (w : {i // i ∈ (hw1 A).I} → FreeGroup Bool) (i : {i // i ∈ (hw1 A).I}) :
    (mulAct A c hc).inv.trans w i = (of c)⁻¹ * w i := by
  simp [mulAct, mkAct, SGAction.trans, SGAction.inv]

theorem mulAct_accepts {A : Finset Bool} {c : Bool} {hc : c ∈ A}
    (w : {i // i ∈ (hw1 A).I} → FreeGroup Bool) : (mulAct A c hc).Accepts w := by
  intro i u h
  simp [mulAct, mkAct] at h

theorem mulAct_inv_accepts {A : Finset Bool} {c : Bool} {hc : c ∈ A}
    (w : {i // i ∈ (hw1 A).I} → FreeGroup Bool) : (mulAct A c hc).inv.Accepts w := by
  intro i u h
  simp [mulAct, mkAct, SGAction.inv] at h

/-- the hardware of `opA`: alphabet `{a}` -/
abbrev HA : HW Unit Bool := hw1 {false}

/-- the hardware of `opY`: alphabet `{a, b}` -/
abbrev HB : HW Unit Bool := hw1 {false, true}

/-- `[x → a x]` over `HA` -/
def actA : SGAction HA.toSG := mulAct {false} false (Finset.mem_singleton_self _)

/-- `[x → b x]` over `HB` -/
def actB : SGAction HB.toSG := mulAct {false, true} true (by simp)

/-- the operation `opA` of degree `0` -/
def opA : Op0 Unit Bool where
  S := Bool
  G := Graph.build HA ∅ Set.finite_empty {(false, true, actA)} ∅ (Set.finite_singleton _)
    Set.finite_empty (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
    (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
  ext := Finset.univ
  val := ∅
  ext_sub _ _ := Finset.mem_univ _
  val_sub := Finset.empty_subset _
  disjoint := Finset.disjoint_empty_right _
  s := false
  f := true
  connected := Graph.connected_of _ false fun t => by
    cases t
    · exact .refl
    · exact .single (Graph.fAdj_build₀ (p := (false, true, actA)) (Set.mem_singleton _))
  condO := Graph.condO_build (fun _ => Set.univ) (fun _ hi => (hi.2.1 (Finset.mem_univ _)).elim)
    (fun _ hi => (hi.2.1 (Finset.mem_univ _)).elim) (fun _ hi => (hi.2.1 (Finset.mem_univ _)).elim)
    (fun _ hi => (hi.2.1 (Finset.mem_univ _)).elim) (fun _ hi => (hi.2.1 (Finset.mem_univ _)).elim)
  inst_val _ h := h.elim
  imm := ∅
  imm_sub := Finset.empty_subset _

/-- the object of degree `0` with the operation `opA` -/
def objA : Obj0 Unit Bool := Obj.single opA

/-! ### The operation `opY` and the object `Y` (degree `1`) -/

/-- level `0` -/
abbrev L : Level Unit Bool := Level.zero Unit Bool

/-- the instance of `objA` -/
def instA : Inst L.O L.d where
  obj := objA
  μ := id
  injOn := Set.injOn_id _
  eq_self _ _ := rfl

theorem instA_val : instA.val = ∅ := by
  change id '' ((∅ : Finset Unit) : Set Unit) = ∅
  simp

/-- the action `opA(x)` -/
def actP : PAct L.O L.d where
  inst := instA
  op := ⟨0, Nat.one_pos⟩
  ν := id
  injOn := Set.injOn_id _
  eq_self _ _ := rfl
  disjoint := by
    rw [instA_val]
    exact Set.disjoint_empty _

theorem actP_HWLE : actP.HWLE HB := by
  refine ⟨fun x hx => ?_, fun y _ => ⟨Finset.mem_univ _, ?_⟩⟩
  · change x ∈ (∅ : Finset Unit) at hx
    exact absurd hx (Finset.notMem_empty x)
  · change ({false} : Finset Bool) ⊆ {false, true}
    simp

/-- the operation `opY` of degree `1` -/
def opY : Op L.O L.d where
  S := Bool
  G := Graph.build HB {instA} (Set.finite_singleton _) {(false, false, actB)} {(false, true, actP)}
    (Set.finite_singleton _) (Set.finite_singleton _)
    (by rintro _ rfl; exact rfl)
    (by rintro x rfl; rw [instA_val]; exact Set.empty_subset _)
    (by rintro _ rfl; exact actP_HWLE)
    (by rintro x rfl y rfl h; exact absurd rfl h)
    (by rintro x rfl _ _ i hi; rw [instA_val] at hi; exact hi.elim)
    (by rintro x rfl _ _ i hi; rw [instA_val] at hi; exact hi.elim)
  ext := ∅
  val := Finset.univ
  ext_sub := Finset.empty_subset _
  val_sub _ _ := Finset.mem_univ _
  disjoint := Finset.disjoint_empty_left _
  s := false
  f := true
  connected := Graph.connected_of _ false fun t => by
    cases t
    · exact .refl
    · exact .single (Graph.fAdj_build₁ (p := (false, true, actP)) (Set.mem_singleton _))
  condO := Graph.condO_build (fun _ => Set.univ) (fun _ hi => (hi.2.2 (Finset.mem_univ _)).elim)
    (fun _ hi => (hi.2.2 (Finset.mem_univ _)).elim) (fun _ hi => (hi.2.2 (Finset.mem_univ _)).elim)
    (fun _ hi => (hi.2.2 (Finset.mem_univ _)).elim) (fun _ hi => (hi.2.2 (Finset.mem_univ _)).elim)
  inst_val := by
    rintro x rfl i hi
    rw [instA_val] at hi
    exact hi.elim
  imm := ∅
  imm_sub := Finset.empty_subset _

/-- the object of degree `1` with the operation `opY` -/
def Y : Obj L.O L.d := Obj.single opY

/-- the tape `()` of `opY` -/
def xY : {i // i ∈ opY.G.H.I} := ⟨(), Finset.mem_univ _⟩

/-- the word `x = c` of `opY` -/
def wY (c : FreeGroup Bool) : opY.G.W := fun _ => c

theorem ext'_opY (w : opY.G.W) : opY.G.ext' w () = w xY := Graph.ext'_apply _ w xY

/-- `ExtExact` fails: the alphabet `{a, b}` of `opY` on `x` is larger than the alphabet `{a}` of
`opA` on `x`. -/
theorem not_extExact : ¬ opY.G.ExtExact := by
  intro h
  have := h ⟨false, true, .inr actP⟩ (Or.inr ⟨(false, true, actP), rfl, rfl⟩) actP rfl ()
    (Finset.mem_univ _)
  change ({false, true} : Finset Bool) ⊆ {false} at this
  exact absurd (this (by simp : true ∈ ({false, true} : Finset Bool))) (by simp)

theorem gl_opY {w : opY.G.W} (hw : w ∈ opY.G.H.toSG.L) : w ∈ opY.G.GL L.σ := by
  refine ⟨hw, ?_⟩
  rintro x rfl
  have : opY.G.instWord instA w = fun _ => 1 := funext fun y => absurd y.2 (Finset.notMem_empty _)
  rw [this]
  exact (L.σ instA.obj).one_mem_VAL

theorem wY_mem_L {c : FreeGroup Bool} (hc : c ∈ wordsOver ({false, true} : Set Bool)) :
    wY c ∈ opY.G.H.toSG.L := fun _ => by
  change c ∈ wordsOver (((({false, true} : Finset Bool)) : Set Bool))
  simpa using hc

theorem lb_mem : lb ∈ wordsOver ({false, true} : Set Bool) := of_mem_wordsOver (by simp)

theorem la_mem : la ∈ wordsOver ({false, true} : Set Bool) := of_mem_wordsOver (by simp)

/-! ### Computations of `opY` keep `x = b^n a^k` -/

theorem trans_actB (w : opY.G.W) : actB.trans w xY = lb ^ (1 : ℤ) * w xY := by
  rw [zpow_one]; exact mulAct_trans w xY

theorem inv_trans_actB (w : opY.G.W) : actB.inv.trans w xY = lb ^ (-1 : ℤ) * w xY := by
  rw [zpow_neg_one]; exact mulAct_inv_trans w xY

theorem good_actB {p q : Bool} {w w' : opY.G.W} (h : opY.G.LIO0 actB p q w w') :
    Good (w xY) → Good (w' xY) := by
  cases p <;> cases q <;> simp only [Graph.LIO0] at h
  · rw [← h]; exact id
  · have e : w' xY = lb ^ (1 : ℤ) * w xY := by rw [h.2]; exact trans_actB w
    rw [e]; exact (good_lmul 1).2
  · have e : w' xY = lb ^ (-1 : ℤ) * w xY := by rw [h.2]; exact inv_trans_actB w
    rw [e]; exact (good_lmul (-1)).2
  · rw [← h]; exact id

theorem good_actB_inv {p q : Bool} {w w' : opY.G.W} (h : opY.G.LIO0 actB.inv p q w w') :
    Good (w xY) → Good (w' xY) := by
  cases p <;> cases q <;> simp only [Graph.LIO0] at h
  · rw [← h]; exact id
  · have e : w' xY = lb ^ (-1 : ℤ) * w xY := by rw [h.2]; exact inv_trans_actB w
    rw [e]; exact (good_lmul (-1)).2
  · have e : w' xY = lb ^ (1 : ℤ) * w xY := by
      rw [h.2]
      exact (congrArg (fun a : SGAction HB.toSG => a.trans w xY) actB.inv_inv).trans (trans_actB w)
    rw [e]; exact (good_lmul 1).2
  · rw [← h]; exact id

theorem step_good {c c' : opY.G.W × Bool} (h : opY.G.GStep L.σ c c') (hc : Good (c.1 xY)) :
    Good (c'.1 xY) := by
  obtain ⟨e, he, p, q, -, -, -, -, hl⟩ := h
  rcases he with ((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩)
  · rw [Set.mem_singleton_iff] at hr
    subst hr
    exact good_actB hl hc
  · rw [Set.mem_singleton_iff] at hr
    subst hr
    exact good_actB_inv hl hc
  · rw [Set.mem_singleton_iff] at hr
    subst hr
    obtain ⟨-, u₁, u₂, ⟨-, -, -, -, hu₂⟩, -, e₂⟩ := hl
    have h1 : u₂ ⟨(), Finset.mem_univ _⟩ = c'.1 xY := by
      have := congrArg (fun c => c.1 ⟨(), Finset.mem_univ _⟩) e₂
      exact (Obj.extOf_apply objA ⟨0, Nat.one_pos⟩ u₂ ⟨(), Finset.mem_univ _⟩).symm.trans
        (this.trans (ext'_opY c'.1))
    have h2 : u₂ ⟨(), Finset.mem_univ _⟩ ∈ wordsOver ((({false} : Finset Bool)) : Set Bool) :=
      hu₂.1 ⟨(), Finset.mem_univ _⟩
    rw [h1] at h2
    exact good_of_mem (by simpa using h2)

theorem reach_good {c c' : opY.G.W × Bool} (h : (c, c') ∈ opY.G.REACH L.σ)
    (hc : Good (c.1 xY)) : Good (c'.1 xY) := by
  obtain ⟨-, hr⟩ := (Graph.mem_REACH_iff _ _).1 h
  clear h
  induction hr with
  | refl => exact hc
  | tail _ hs ih => exact step_good hs ih

/-- the value `x = c` of `Y` -/
def vY (c : FreeGroup Bool) : Wd Bool Y.val := fun _ => c

/-- the value tape of `Y` -/
def yY : {y // y ∈ Y.val} := ⟨(), Finset.mem_univ _⟩

theorem valOf_wY (m : Fin Y.k) (c : FreeGroup Bool) : Y.valOf m (wY c) = vY c :=
  funext fun _ => ext'_opY (wY c)

theorem intTriv_Y (m : Fin Y.k) (w : opY.G.W) : Y.IntTriv m w :=
  fun _ _ hv => (hv (Finset.mem_univ _)).elim

/-- every value of `Y` is `b^n a^k` -/
theorem VAL_Y_good {v : Wd Bool Y.val} (hv : v ∈ Y.VAL L.σ) : Good (v yY) := by
  suffices key : ∀ v₁ v₂, Relation.EqvGen (Y.ValEdge L.σ) v₁ v₂ →
      (Good (v₁ yY) ↔ Good (v₂ yY)) from (key _ _ hv).1 ⟨0, 0, by simp⟩
  intro v₁ v₂ h
  induction h with
  | rel a b hab =>
    obtain ⟨m, c₁, c₂, ⟨hr, -, -, -, -⟩, rfl, rfl⟩ := hab
    have e₁ : Y.valOf m c₁.1 yY = c₁.1 xY := ext'_opY _
    have e₂ : Y.valOf m c₂.1 yY = c₂.1 xY := ext'_opY _
    rw [e₁, e₂]
    exact ⟨fun h => reach_good hr h, fun h => reach_good (Graph.REACH_symm _ _ hr) h⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem ab_not_mem_VAL_Y : vY (la * lb) ∉ Y.VAL L.σ := fun h => not_good_ab (VAL_Y_good h)

/-- `b ∈ VAL_Y`, by the loop `[x → b x]` -/
theorem b_mem_VAL_Y : vY lb ∈ Y.VAL L.σ := by
  have hst : opY.G.GStep L.σ (wY 1, false) (wY lb, false) :=
    ⟨⟨false, false, .inl actB⟩, Or.inl (Or.inl ⟨_, rfl, rfl⟩), false, true, rfl, rfl,
      gl_opY (wY_mem_L (one_mem _)), gl_opY (wY_mem_L lb_mem), mulAct_accepts _,
      funext fun i => (by simp : lb = of true * 1).trans (mulAct_trans (wY 1) i).symm⟩
  have hr : ((wY 1, false), (wY lb, false)) ∈ opY.G.REACH L.σ :=
    (Graph.mem_REACH_iff _ _).2 ⟨gl_opY (wY_mem_L (one_mem _)), .single hst⟩
  have he : Y.ValEdge L.σ (vY 1) (vY lb) :=
    ⟨⟨0, Nat.one_pos⟩, _, _, ⟨hr, ⟨false, rfl⟩, ⟨false, rfl⟩, intTriv_Y _ _, intTriv_Y _ _⟩,
      valOf_wY _ _, valOf_wY _ _⟩
  exact Relation.EqvGen.rel _ _ he

/-! ### The expansion of `Y` -/

/-- `EXP⁰` -/
abbrev E : SemExp L := SemExp.zero Unit Bool

theorem pe_eq (k : Fin opY.G.nPE) :
    opY.G.peT k = false ∧ opY.G.peH k = true ∧ opY.G.peA k = actP := by
  have h := opY.G.pe_mem k
  rcases h with ((⟨r, hr, he⟩ | ⟨r, hr, he⟩) | ⟨r, hr, he⟩)
  · exact absurd (congrArg Edge.lab he) Sum.inl_ne_inr
  · exact absurd (congrArg Edge.lab he) Sum.inl_ne_inr
  · rw [Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨(congrArg Edge.tail he).symm, (congrArg Edge.head he).symm,
      (Sum.inr.inj (congrArg Edge.lab he)).symm⟩

theorem mem_ext_xop (k : Fin opY.G.nPE) (j : Unit) : j ∈ (xop E.toExpOps opY.G k).ext := by
  show j ∈ (Obj.op (opY.G.peA k).inst.obj (opY.G.peA k).op).ext
  rw [(pe_eq k).2.2]
  exact Finset.mem_univ _

/-- the internal tape renaming maps (`opA` has no internal tapes) -/
def R0 : IntRen E.toExpOps opY.G where
  μ _ := id
  injOn k j hj := (hj.2.1 (mem_ext_xop k j)).elim
  not_mem k j hj := (hj.2.1 (mem_ext_xop k j)).elim
  disj k _ j hj := (hj.2.1 (mem_ext_xop k j)).elim

theorem hsf0 (k : Fin opY.G.nPE) :
    (xop E.toExpOps opY.G k).s ≠ (xop E.toExpOps opY.G k).f ∨ opY.G.peT k = opY.G.peH k := by
  refine .inl ?_
  show (Obj.op (opY.G.peA k).inst.obj (opY.G.peA k).op).s ≠
    (Obj.op (opY.G.peA k).inst.obj (opY.G.peA k).op).f
  rw [(pe_eq k).2.2]
  exact Bool.false_ne_true

/-- the renaming maps of the operations of `Y` -/
def RY : ∀ m, IntRen E.toExpOps (Y.op m).G := fun _ => R0

theorem hsfY : ∀ m k, (xop E.toExpOps (Y.op m).G k).s ≠ (xop E.toExpOps (Y.op m).G k).f ∨
    (Y.op m).G.peT k = (Y.op m).G.peH k := fun _ => hsf0

theorem hfaY : ∀ m k, E.FaithfulAt ((Y.op m).G.peA k).inst.obj :=
  fun _ _ => SemExp.zero_faithful _

theorem exists_edge : ∀ (o : Obj0 Unit Bool) (m : Fin o.k), o = objA →
    ∃ x ∈ (o.op m).G.E, x.tail = (o.op m).s ∧ x.head = (o.op m).f ∧
      ∃ b : SGAction (o.op m).G.H.toSG, x.lab = .inl b ∧
        ∀ u, b.Accepts u ∧ ∀ j, b.trans u j = la * u j := by
  rintro o m rfl
  exact ⟨⟨false, true, .inl actA⟩, Or.inl (Or.inl ⟨_, rfl, rfl⟩), rfl, rfl, actA, rfl,
    fun u => ⟨mulAct_accepts u, fun j => mulAct_trans u j⟩⟩

/-- `G^exp` goes from `(b ⊔ 1^inv, s)` to `(a b ⊔ 1^inv, f)` in one step: the copy of `opA` has no
guard on the letters of `x`. -/
theorem exp_step : ((lift R0 (wY lb), (.inl false : St E.toExpOps opY.G)),
    (lift R0 (wY (la * lb)), .inl true)) ∈ (graph R0).REACH (σ0 Unit Bool) := by
  obtain ⟨k, hkt, hkh, hk⟩ := opY.G.exists_pe (t := false) (h := true) (a := actP)
    (Or.inr ⟨(false, true, actP), rfl, rfl⟩)
  obtain ⟨x, hx, ht, hh, b, hb, hbs⟩ := exists_edge (opY.G.peA k).inst.obj (opY.G.peA k).op
    (congrArg (fun a : PAct L.O L.d => a.inst.obj) hk)
  have hL1 : lift R0 (wY lb) ∈ (graph R0).H.toSG.L := lift_mem_L (wY_mem_L lb_mem)
  have hL2 : lift R0 (wY (la * lb)) ∈ (graph R0).H.toSG.L :=
    lift_mem_L (wY_mem_L (mul_mem la_mem lb_mem))
  refine (Graph.mem_REACH_iff _ _).2 ⟨by rw [Graph.GL_zero]; exact hL1, .single
    ⟨expEdge R0 k x, (mem_E_iff R0).2 (.inr ⟨k, x, hx, rfl⟩), false, true, ?_, ?_,
      by rw [Graph.GL_zero]; exact hL1, by rw [Graph.GL_zero]; exact hL2, ?_⟩⟩
  · show Sum.inl false = π (X := E.toExpOps) k x.tail
    rw [ht]
    exact ((π_s (X := E.toExpOps) (G := opY.G) k).trans (congrArg Sum.inl hkt)).symm
  · show Sum.inl true = π (X := E.toExpOps) k x.head
    rw [hh]
    exact ((π_f (X := E.toExpOps) (G := opY.G) (hsf0 k)).trans (congrArg Sum.inl hkh)).symm
  · show (graph R0).LIO (σ0 Unit Bool) (expEdge R0 k x).lab false true _ _
    rw [expEdge_lab R0 hb]
    show (graph R0).LIO0 ((ren R0 k).act b) false true (lift R0 (wY lb)) (lift R0 (wY (la * lb)))
    refine ⟨HW.Ren.act_accepts.2 (hbs _).1, ?_⟩
    funext i
    have hj : () ∈ (xop E.toExpOps opY.G k).G.H.I :=
      (xop E.toExpOps opY.G k).ext_sub (mem_ext_xop k ())
    have hi : i = ⟨(ren R0 k).φ (), (ren R0 k).mem () hj⟩ := Subtype.ext rfl
    subst hi
    have e1 := HW.Ren.act_trans_φ (r := ren R0 k) b (lift R0 (wY lb)) hj
    have e2 := (hbs ((ren R0 k).pull (lift R0 (wY lb)))).2 ⟨(), hj⟩
    refine Eq.trans ?_ (e1.trans e2).symm
    show opY.G.ext' (wY (la * lb)) () = la * opY.G.ext' (wY lb) ()
    rw [ext'_opY, ext'_opY]
    rfl

/-! ### Theorem 8.10 (b), (e), (g) as printed fail -/

/-- **Theorem 8.10 (b) fails as printed**: `b ∈ GL_G`, and `G^exp` reaches `(a b ⊔ 1^inv, f)` from
`(b ⊔ 1^inv, s)`, but `G` does not reach `(a b, f)` from `(b, s)` (so no computation of `G` between
them is a generic reduction). -/
theorem theorem_8_10_b_fails : wY lb ∈ opY.G.GL L.σ ∧
    ((lift R0 (wY lb), (.inl false : St E.toExpOps opY.G)), (lift R0 (wY (la * lb)), .inl true)) ∈
      (graph R0).REACH (σ0 Unit Bool) ∧
    ((wY lb, false), (wY (la * lb), true)) ∉ opY.G.REACH L.σ :=
  ⟨gl_opY (wY_mem_L lb_mem), exp_step, fun h => not_good_ab (reach_good h good_b)⟩

theorem valOf_X (c : FreeGroup Bool) :
    (expObj Y RY hsfY).valOf ⟨0, Nat.one_pos⟩ (lift R0 (wY c)) = vY c :=
  (valOf_exp_lift RY hsfY _ _).trans (valOf_wY _ c)

theorem intTriv_X (w : (graph R0).W) : (expObj Y RY hsfY).IntTriv ⟨0, Nat.one_pos⟩ w :=
  fun _ _ hv => (hv (Finset.mem_univ _)).elim

theorem valEdge_X : (expObj Y RY hsfY).ValEdge (σ0 Unit Bool) (vY lb) (vY (la * lb)) :=
  ⟨⟨0, Nat.one_pos⟩, _, _, ⟨exp_step, ⟨false, rfl⟩, ⟨true, rfl⟩, intTriv_X _, intTriv_X _⟩,
    valOf_X lb, valOf_X (la * lb)⟩

theorem b_mem_VAL_X : vY lb ∈ (expObj Y RY hsfY).VAL (σ0 Unit Bool) :=
  theorem_8_10_e_sub RY hsfY hfaY b_mem_VAL_Y

theorem ab_mem_VAL_X : vY (la * lb) ∈ (expObj Y RY hsfY).VAL (σ0 Unit Bool) :=
  Relation.EqvGen.trans _ _ _ b_mem_VAL_X (.rel _ _ valEdge_X)

/-- **Theorem 8.10 (e) fails as printed**: `a b ∈ VAL_{EXP(Y)}`, `a b ∉ VAL_Y`. -/
theorem theorem_8_10_e_fails : (expObj Y RY hsfY).VAL (σ0 Unit Bool) ≠ Y.VAL L.σ := fun h =>
  ab_not_mem_VAL_Y (by rw [← h]; exact ab_mem_VAL_X)

/-- **Theorem 8.10 (g) fails as printed**: `IO_{EXP(op)}` relates `(b, s)` and `(a b, f)`, `IO_op`
does not. -/
theorem theorem_8_10_g_fails : ∃ c c' : OW Bool opY.ext Y.val × Bool,
    (expObj Y RY hsfY).IO (σ0 Unit Bool) ⟨0, Nat.one_pos⟩ c c' ∧
      ¬ Y.IO L.σ ⟨0, Nat.one_pos⟩ c c' := by
  refine ⟨(((expObj Y RY hsfY).extOf ⟨0, Nat.one_pos⟩ (lift R0 (wY lb)), vY lb), false),
    (((expObj Y RY hsfY).extOf ⟨0, Nat.one_pos⟩ (lift R0 (wY (la * lb))), vY (la * lb)), true),
    ⟨_, _, ⟨exp_step, ⟨false, rfl⟩, ⟨true, rfl⟩,
      ⟨lift_mem_L (wY_mem_L lb_mem), by rw [valOf_X]; exact b_mem_VAL_X, intTriv_X _⟩,
      ⟨lift_mem_L (wY_mem_L (mul_mem la_mem lb_mem)), by rw [valOf_X]; exact ab_mem_VAL_X,
        intTriv_X _⟩⟩, Prod.ext rfl (valOf_X lb), Prod.ext rfl (valOf_X (la * lb))⟩,
    fun h => ab_not_mem_VAL_Y (Y.IO_val L.σ h).2⟩

end

end Thm810Counter

end SStar

end SMachineEmulation
