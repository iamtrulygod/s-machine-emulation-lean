/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.Example66
import SMachineEmulation.SGraph.Counter

/-!
# Section 7 at degree `0`, and tools for computations of S*-graphs (CW23, Section 7)

Chornomaz–Wagner (arXiv:2304.07603), Section 7.

## Results

* Steps of S-graphs whose edges are built from base edges (`Graph.buildE`, as in `Graph.build`):
  `Graph.gstep_build` lists the generic steps, `Graph.gstep_build₀`, `Graph.gstep_build₁` construct
  them, and `Graph.iff_of_gstep_build`
  is the criterion used with Propositions 7.16 and 7.17: a set of configurations is closed under
  generic steps if each base edge preserves it in both directions.
* `Obj.IO_iff`: `IO_op` on `ND_op × SF_op` is `REACH_op` read on `ND_op × SF_op`.
* The remark after Definition 7.18: at degree `0`, counters in the sense of Definition 7.18 are the
  counters of Definition 5.7 (`Obj.isCounter_zero_iff`), since `IO^{p,q}_op` on values is the same
  in both sections (`Obj.IOv_zero_iff`).
* A Section 5 operation without value tapes, renamed into `ι` (`ofOperation`), has the Section 7
  relation `IO_op` of Section 5 (`IO_single_ofOperation`); generic computations of its S-graph are
  the computations of Section 5 (`REACH_graphOf_iff`).
* For `copy_A(a, b)` (Example 5.4): Lemma 5.6 in the semantics of Section 7 (`copy_IO_ss`,
  `copy_IO_ff`, `copy_IO_sf`, `copy_IO_fs`), and the tape `a` is immutable in the sense of
  Definition 7.13 (`copy_a_mem_semImm`; for the object of Example 6.6,
  `Ex66.copyObj_a_mem_semImm`).

Lemma 7.22 does not apply to the tape `a` of `copy_A`: the loop at `s₁` changes `a`. The
immutability of `a` comes from Lemma 5.6, transported to Section 7: in each of the four cases the
tape `a` holds the same word before and after.
-/

namespace SMachineEmulation

namespace SStar

open FreeGroup CW

universe u v w

variable {ι α : Type u}

/-! ### Steps of built S-graphs -/

section Build

variable {O : Type v} {d : O → Iface ι α} (σ : ∀ o, Sem (d o))

namespace Graph

variable {S : Type} (G : Graph O d S)

theorem REACH_of_gstep {c c' : G.W × S} (h : G.GStep σ c c') : (c, c') ∈ G.REACH σ :=
  (G.mem_REACH_iff σ).2 ⟨(GStep.gl σ G h).1, .single h⟩

/-- A set of configurations closed under generic steps is closed under `REACH_G`. -/
theorem mem_of_REACH {C : Set (G.W × S)} (hC : ∀ c c', G.GStep σ c c' → c ∈ C → c' ∈ C)
    {c c' : G.W × S} (h : (c, c') ∈ G.REACH σ) (hc : c ∈ C) : c' ∈ C := by
  rw [mem_REACH_iff] at h
  obtain ⟨-, h⟩ := h
  induction h with
  | refl => exact hc
  | tail _ hs ih => exact hC _ _ hs ih

/-- If the instances of `G` have no value tapes, `GL_G = L_H`. -/
theorem GL_eq_L (h : ∀ x ∈ G.INST, (d x.obj).val = ∅) : G.GL σ = G.H.toSG.L := by
  ext w
  refine ⟨fun hw => hw.1, fun hw => ⟨hw, fun x hx => ?_⟩⟩
  have : G.instWord x w = fun _ => 1 :=
    funext fun y => (Finset.eq_empty_iff_forall_notMem.1 (h x hx) y.1 y.2).elim
  rw [this]
  exact (σ x.obj).one_mem_VAL

variable {G} {B0 : Set (S × S × SGAction G.H.toSG)} {B1 : Set (S × S × PAct O d)}

/-- The generic steps of an S-graph whose edges are built from base edges (`build`): the identity,
a base edge of degree `0` applied forwards or backwards, or a generic edge `(p, q, e)` of a base
edge `e` of positive degree. -/
theorem gstep_build (hE : G.E = buildE G.H B0 B1) {c c' : G.W × S} (h : G.GStep σ c c') :
    c = c' ∨
      (∃ p ∈ B0, c.2 = p.1 ∧ c'.2 = p.2.1 ∧ p.2.2.Accepts c.1 ∧ c'.1 = p.2.2.trans c.1) ∨
      (∃ p ∈ B0, c'.2 = p.1 ∧ c.2 = p.2.1 ∧ p.2.2.Accepts c'.1 ∧ c.1 = p.2.2.trans c'.1) ∨
      ∃ p ∈ B1, ∃ pp qq : Bool, c.2 = cond pp p.2.1 p.1 ∧ c'.2 = cond qq p.2.1 p.1 ∧
        G.LIOp σ p.2.2 pp qq c.1 c'.1 := by
  have key : ∀ (a : SGAction G.H.toSG) (x : {i // i ∈ G.H.I} → FreeGroup α), a.inv.Accepts x →
      a.Accepts (a.inv.trans x) ∧ a.trans (a.inv.trans x) = x := fun a x hx => by
    have := hx.inv
    rwa [SGAction.inv_inv] at this
  have key' : ∀ (a : SGAction G.H.toSG) (x x' : {i // i ∈ G.H.I} → FreeGroup α),
      a.inv.inv.Accepts x ∧ x' = a.inv.inv.trans x → a.Accepts x ∧ x' = a.trans x :=
    fun a x x' hx => by rwa [SGAction.inv_inv] at hx
  obtain ⟨e, he, pp, qq, ht, hh, -, -, hio⟩ := h
  rw [hE] at he
  rcases he with ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
  · cases pp <;> cases qq <;> simp only [LIO, LIO0] at hio
    · exact Or.inl (Prod.ext hio (ht.trans hh.symm))
    · exact Or.inr (Or.inl ⟨p, hp, ht, hh, hio.1, hio.2⟩)
    · obtain ⟨h₁, h₂⟩ := key p.2.2 c.1 hio.1
      exact Or.inr (Or.inr (Or.inl ⟨p, hp, hh, ht, by rw [hio.2]; exact h₁,
        by rw [hio.2]; exact h₂.symm⟩))
    · exact Or.inl (Prod.ext hio (ht.trans hh.symm))
  · cases pp <;> cases qq <;> simp only [LIO, LIO0] at hio
    · exact Or.inl (Prod.ext hio (ht.trans hh.symm))
    · obtain ⟨h₁, h₂⟩ := key p.2.2 c.1 hio.1
      exact Or.inr (Or.inr (Or.inl ⟨p, hp, hh, ht, by rw [hio.2]; exact h₁,
        by rw [hio.2]; exact h₂.symm⟩))
    · have hio' := key' p.2.2 c.1 c'.1 hio
      exact Or.inr (Or.inl ⟨p, hp, ht, hh, hio'.1, hio'.2⟩)
    · exact Or.inl (Prod.ext hio (ht.trans hh.symm))
  · exact Or.inr (Or.inr (Or.inr ⟨p, hp, pp, qq, by cases pp <;> exact ht,
      by cases qq <;> exact hh, hio⟩))

/-- A base edge of degree `0` applied forwards is a generic step. -/
theorem gstep_build₀ (hE : G.E = buildE G.H B0 B1) {p : S × S × SGAction G.H.toSG} (hp : p ∈ B0)
    {w : G.W} (hw : w ∈ G.GL σ) (hw' : p.2.2.trans w ∈ G.GL σ) (hacc : p.2.2.Accepts w) :
    G.GStep σ (w, p.1) (p.2.2.trans w, p.2.1) :=
  ⟨⟨p.1, p.2.1, .inl p.2.2⟩, by rw [hE]; exact Or.inl (Or.inl ⟨p, hp, rfl⟩), false, true, rfl,
    rfl, hw, hw', (show LIO0 _ p.2.2 false true w (p.2.2.trans w) from ⟨hacc, rfl⟩)⟩

/-- A generic edge `(p, q, e)` of a base edge `e` of positive degree gives a generic step. -/
theorem gstep_build₁ (hE : G.E = buildE G.H B0 B1) {p : S × S × PAct O d} (hp : p ∈ B1)
    (pp qq : Bool) {w w' : G.W} (hw : w ∈ G.GL σ) (hw' : w' ∈ G.GL σ)
    (hio : G.LIOp σ p.2.2 pp qq w w') :
    G.GStep σ (w, cond pp p.2.1 p.1) (w', cond qq p.2.1 p.1) :=
  ⟨⟨p.1, p.2.1, .inr p.2.2⟩, by rw [hE]; exact Or.inr ⟨p, hp, rfl⟩, pp, qq,
    by cases pp <;> rfl, by cases qq <;> rfl, hw, hw', hio⟩

/-- A set of configurations of a built S-graph is closed under generic steps (in both directions)
if every base edge of degree `0` preserves it in both directions and every generic edge of a base
edge of positive degree does. -/
theorem iff_of_gstep_build (hE : G.E = buildE G.H B0 B1) (C : Set (G.W × S))
    (hC0 : ∀ p ∈ B0, ∀ w, w ∈ G.GL σ → p.2.2.Accepts w →
      ((w, p.1) ∈ C ↔ (p.2.2.trans w, p.2.1) ∈ C))
    (hC1 : ∀ p ∈ B1, ∀ (pp qq : Bool) (w w' : G.W), w ∈ G.GL σ → w' ∈ G.GL σ →
      G.LIOp σ p.2.2 pp qq w w' → ((w, cond pp p.2.1 p.1) ∈ C ↔ (w', cond qq p.2.1 p.1) ∈ C))
    {c c' : G.W × S} (h : G.GStep σ c c') : c ∈ C ↔ c' ∈ C := by
  have hgl := GStep.gl σ _ h
  obtain ⟨w, t⟩ := c
  obtain ⟨w', t'⟩ := c'
  rcases gstep_build σ hE h with heq | ⟨p, hp, h₁, h₂, hacc, he⟩ | ⟨p, hp, h₁, h₂, hacc, he⟩ |
    ⟨p, hp, pp, qq, h₁, h₂, hio⟩
  · rw [heq]
  · simp only at h₁ h₂ hacc he
    subst h₁ h₂ he
    exact hC0 p hp w hgl.1 hacc
  · simp only at h₁ h₂ hacc he
    subst h₁ h₂ he
    exact (hC0 p hp w' hgl.2 hacc).symm
  · simp only at h₁ h₂
    subst h₁ h₂
    exact hC1 p hp pp qq w w' hgl.1 hgl.2 hio

end Graph

namespace Obj

variable (X : Obj O d)

theorem mkWord_mem_ND1_iff {m : Fin X.k} {c : OW α (X.op m).ext X.val} :
    X.mkWord m c ∈ X.ND1 σ m ↔ c ∈ X.ND σ m := by
  refine ⟨fun h => ⟨fun y => ?_, ?_⟩, X.mkWord_mem_ND1 σ⟩
  · have hy := (Graph.mem_L_iff _).1 h.1 ⟨y.1, (X.op m).ext_sub y.2⟩
    have e : X.extOf m (X.mkWord m c) y = c.1 y := by rw [X.extOf_mkWord]
    rw [X.extOf_apply] at e
    rw [e] at hy
    exact hy
  · have := h.2.1
    rwa [X.valOf_mkWord] at this

/-- `IO_op` is `REACH_op` read on `ND_op × SF_op`. -/
theorem IO_iff {m : Fin X.k} {c c' : OW α (X.op m).ext X.val × Bool} :
    X.IO σ m c c' ↔
      c.1 ∈ X.ND σ m ∧ c'.1 ∈ X.ND σ m ∧ (X.cfg m c, X.cfg m c') ∈ (X.op m).G.REACH σ := by
  constructor
  · intro h
    have hn := X.IO_nd1 σ h
    exact ⟨(X.mkWord_mem_ND1_iff σ).1 hn.1, (X.mkWord_mem_ND1_iff σ).1 hn.2,
      (X.IO_iff_REACH σ hn.1 hn.2).1 h⟩
  · rintro ⟨h₁, h₂, h⟩
    exact (X.IO_iff_REACH σ (X.mkWord_mem_ND1 σ h₁) (X.mkWord_mem_ND1 σ h₂)).2 h

/-- Without value tapes, every value word is a value. -/
theorem mem_VAL_of_val_eq_empty (h : X.val = ∅) (v : Wd α X.val) : v ∈ X.VAL σ := by
  have : v = fun _ => 1 :=
    funext fun y => (Finset.eq_empty_iff_forall_notMem.1 h y.1 y.2).elim
  rw [this]
  exact Relation.EqvGen.refl _

end Obj

end Build

/-! ### Counters of degree `0` (the remark after Definition 7.18) -/

section Deg0

theorem Op.kind0_eq_ext (X : Op0 ι α) {i : {i // i ∈ X.G.H.I}} :
    X.kind0 i = .ext ↔ i.1 ∈ X.ext := by
  unfold Op.kind0
  split_ifs <;> simp_all

namespace Obj

variable (Y : Obj0 ι α)

theorem st_mem_SF (m : Fin Y.k) (p : Bool) : Y.st m p ∈ (Y.toSObject.op m).SF := by
  cases p
  exacts [Or.inl rfl, Or.inr rfl]

theorem intTrivial_iff (m : Fin Y.k) (w : (Y.op m).G.W) :
    (Y.toSObject.op m).IntTrivial w ↔ Y.IntTriv m w :=
  ⟨fun h i h₁ h₂ => h i ((Y.op m).kind0_eq_int.2 ⟨h₁, h₂⟩), fun h i hi => by
    obtain ⟨h₁, h₂⟩ := (Y.op m).kind0_eq_int.1 hi
    exact h i h₁ h₂⟩

theorem restr_eq_valOf (m : Fin Y.k) (w : (Y.op m).G.W) :
    Y.toSObject.restr m w = Y.valOf m w :=
  funext fun x => (Y.valOf_apply m w x).symm

/-- At degree `0`, `IO^{p,q}_op` on values (Section 7) is `IO^{p,q}_op` on values of Section 5. -/
theorem IOv_zero_iff (m : Fin Y.k) (p q : Bool) (v₁ v₂ : Wd α Y.val) :
    Y.IOv (σ0 ι α) m p q v₁ v₂ ↔ (v₁, v₂) ∈ Y.toSObject.IOv m (Y.st m p) (Y.st m q) := by
  constructor
  · rintro ⟨e₁, e₂, w₁, w₂, ⟨hr, -, -, h₁, h₂⟩, he₁, he₂⟩
    refine ⟨⟨w₁, h₁.1⟩, ⟨w₂, h₂.1⟩, ⟨(Op.REACH_zero_iff (Y.op m) h₁.1 h₂.1).1 hr,
      Y.st_mem_SF m p, Y.st_mem_SF m q, ⟨?_, (Y.intTrivial_iff m w₁).2 h₁.2.2⟩,
      ⟨?_, (Y.intTrivial_iff m w₂).2 h₂.2.2⟩⟩, ?_, ?_⟩
    · rw [restr_eq_valOf, ← Obj.VAL_zero]
      exact h₁.2.1
    · rw [restr_eq_valOf, ← Obj.VAL_zero]
      exact h₂.2.1
    · rw [restr_eq_valOf]
      exact congrArg Prod.snd he₁
    · rw [restr_eq_valOf]
      exact congrArg Prod.snd he₂
  · rintro ⟨w₁, w₂, ⟨hr, -, -, h₁, h₂⟩, rfl, rfl⟩
    refine ⟨Y.extOf m w₁.1, Y.extOf m w₂.1, w₁.1, w₂.1,
      ⟨(Op.REACH_zero_iff (Y.op m) w₁.2 w₂.2).2 hr, ⟨p, rfl⟩, ⟨q, rfl⟩,
        ⟨w₁.2, ?_, (Y.intTrivial_iff m w₁.1).1 h₁.2⟩, ⟨w₂.2, ?_, (Y.intTrivial_iff m w₂.1).1 h₂.2⟩⟩,
      ?_, ?_⟩
    · rw [Obj.VAL_zero, ← restr_eq_valOf]
      exact h₁.1
    · rw [Obj.VAL_zero, ← restr_eq_valOf]
      exact h₂.1
    · exact Prod.ext rfl (Y.restr_eq_valOf m w₁.1).symm
    · exact Prod.ext rfl (Y.restr_eq_valOf m w₂.1).symm

theorem noExt_zero_iff (m : Fin Y.k) :
    (Y.op m).ext = ∅ ↔ ∀ i, (Y.toSObject.op m).kind i ≠ .ext := by
  constructor
  · intro h i hi
    have := (Y.op m).kind0_eq_ext.1 hi
    rw [h] at this
    exact Finset.notMem_empty _ this
  · intro h
    exact Finset.eq_empty_of_forall_notMem fun i hi =>
      h ⟨i, (Y.op m).ext_sub hi⟩ ((Y.op m).kind0_eq_ext.2 hi)

/-- The remark after CW23, Definition 7.18: at degree `0`, a counter in the sense of
Definition 7.18 is a counter in the sense of Definition 5.7, with the same enumeration of values. -/
theorem isCounter_zero_iff (v : ℕ → Wd α Y.val) :
    Y.IsCounter (σ0 ι α) v ↔ Y.toSObject.IsCounter v := by
  constructor
  · intro h
    exact
      { k_eq := h.k_eq
        noExt := fun m => (Y.noExt_zero_iff m).1 (h.noExt m)
        injective := h.injective
        range_eq := h.range_eq.trans (Obj.VAL_zero Y)
        zero := h.zero
        ss := fun m v₁ v₂ => (Y.IOv_zero_iff m false false v₁ v₂).symm.trans
          ((h.ss m v₁ v₂).trans (and_congr_right fun _ => Set.ext_iff.1 (Obj.VAL_zero Y) v₁))
        ff := fun m v₁ v₂ => (Y.IOv_zero_iff m true true v₁ v₂).symm.trans
          ((h.ff m v₁ v₂).trans (and_congr_right fun _ => Set.ext_iff.1 (Obj.VAL_zero Y) v₁))
        inc := fun v₁ v₂ => (Y.IOv_zero_iff _ false true v₁ v₂).symm.trans (h.inc v₁ v₂)
        check := fun v₁ v₂ => (Y.IOv_zero_iff _ false true v₁ v₂).symm.trans (h.check v₁ v₂) }
  · intro h
    exact
      { k_eq := h.k_eq
        noExt := fun m => (Y.noExt_zero_iff m).2 (h.noExt m)
        injective := h.injective
        range_eq := h.range_eq.trans (Obj.VAL_zero Y).symm
        zero := h.zero
        ss := fun m v₁ v₂ => (Y.IOv_zero_iff m false false v₁ v₂).trans
          ((h.ss m v₁ v₂).trans (and_congr_right fun _ => (Set.ext_iff.1 (Obj.VAL_zero Y) v₁).symm))
        ff := fun m v₁ v₂ => (Y.IOv_zero_iff m true true v₁ v₂).trans
          ((h.ff m v₁ v₂).trans (and_congr_right fun _ => (Set.ext_iff.1 (Obj.VAL_zero Y) v₁).symm))
        inc := fun v₁ v₂ => (Y.IOv_zero_iff _ false true v₁ v₂).trans (h.inc v₁ v₂)
        check := fun v₁ v₂ => (Y.IOv_zero_iff _ false true v₁ v₂).trans (h.check v₁ v₂) }

end Obj

end Deg0

/-! ### Section 5 operations renamed into `ι` -/

section ofOperation

variable (op : Operation.{u, w, 0} α) (φ : op.I ↪ ι)

/-- the word of `op` read off the renamed tapes -/
noncomputable def pw (x : (graphOf op φ).W) : op.I → FreeGroup α := fun j => x (equivOf op φ j)

/-- the word on the renamed tapes of a word of `op` -/
noncomputable def unpw (v : op.I → FreeGroup α) : (graphOf op φ).W :=
  fun i => v ((equivOf op φ).symm i)

theorem pw_unpw (v : op.I → FreeGroup α) : pw op φ (unpw op φ v) = v :=
  funext fun j => by simp [pw, unpw]

theorem unpw_pw (x : (graphOf op φ).W) : unpw op φ (pw op φ x) = x :=
  funext fun i => congrArg x (Equiv.apply_symm_apply (equivOf op φ) i)

theorem pw_mem_L {x : (graphOf op φ).W} : pw op φ x ∈ op.H.L ↔ x ∈ (graphOf op φ).H.toSG.L := by
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := (equivOf op φ).surjective i
    have hj := h j
    change x (equivOf op φ j) ∈ wordsOver ((hwOf op φ).toSG.A (equivOf op φ j))
    rw [toSG_A_symm, Equiv.symm_apply_apply]
    exact hj
  · intro h j
    have hj := h (equivOf op φ j)
    change x (equivOf op φ j) ∈ wordsOver ((hwOf op φ).toSG.A (equivOf op φ j)) at hj
    rw [toSG_A_symm, Equiv.symm_apply_apply] at hj
    exact hj

theorem accepts_mapAct (a : SGAction op.H) (x : (graphOf op φ).W) :
    (mapAct op φ a).Accepts x ↔ a.Accepts (pw op φ x) := by
  constructor
  · intro h j u hg
    exact h (equivOf op φ j) u (by simp [mapAct, hg])
  · intro h i u hg
    have := h ((equivOf op φ).symm i) u hg
    simpa [pw] using this

theorem pw_trans (a : SGAction op.H) (x : (graphOf op φ).W) :
    pw op φ ((mapAct op φ a).trans x) = a.trans (pw op φ x) :=
  funext fun j => by simp [pw, SGAction.trans, mapAct]

theorem unpw_trans (a : SGAction op.H) (v : op.I → FreeGroup α) :
    unpw op φ (a.trans v) = (mapAct op φ a).trans (unpw op φ v) :=
  funext fun i => by simp [unpw, SGAction.trans, mapAct]

/-- Generic computations of the renamed S-graph of `op` are the computations of `op`
(CW23, Lemma 7.5). -/
theorem REACH_graphOf_iff {x x' : (graphOf op φ).W} {t t' : op.S} :
    ((x, t), (x', t')) ∈ (graphOf op φ).REACH (σ0 ι α) ↔
      x ∈ (graphOf op φ).H.toSG.L ∧
        Relation.ReflTransGen op.G.FStep (pw op φ x, t) (pw op φ x', t') := by
  rw [Graph.mem_REACH_iff, Graph.GL_zero]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    have key : ∀ y, Relation.ReflTransGen ((graphOf op φ).GStep (σ0 ι α)) (x, t) y →
        Relation.ReflTransGen op.G.FStep (pw op φ x, t) (pw op φ y.1, y.2) := by
      intro y hy
      induction hy with
      | refl => exact .refl
      | @tail b c _ hs ih =>
        rcases ((graphOf op φ).gstep_zero hs).2 with heq | ⟨e, he, ht, hacc, heq⟩
        · rw [← heq]
          exact ih
        · obtain ⟨e₀, he₀, hee⟩ := he
          simp only [mapEdge] at hee
          obtain ⟨h₁, h₂, h₃'⟩ := Edge.mk.inj hee
          have h₃ : mapAct op φ e₀.act = e.act := Sum.inl.inj h₃'
          subst heq
          refine ih.tail ⟨e₀, he₀, by rw [ht, h₁], ?_, Prod.ext ?_ ?_⟩
          · rw [← h₃] at hacc
            exact (accepts_mapAct op φ _ _).1 hacc
          · show pw op φ (e.act.trans b.1) = e₀.act.trans (pw op φ b.1)
            rw [← h₃]
            exact pw_trans op φ e₀.act b.1
          · exact h₂.symm
    exact key _ h
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    have key : ∀ q, Relation.ReflTransGen op.G.FStep (pw op φ x, t) q →
        q.1 ∈ op.H.L ∧
          Relation.ReflTransGen ((graphOf op φ).GStep (σ0 ι α)) (unpw op φ (pw op φ x), t)
            (unpw op φ q.1, q.2) := by
      intro q hq
      induction hq with
      | refl => exact ⟨(pw_mem_L op φ).2 hx, .refl⟩
      | @tail b c _ hs ih =>
        obtain ⟨e₀, he₀, ht, hacc, rfl⟩ := hs
        refine ⟨e₀.act.trans_mem ih.1, ih.2.tail ?_⟩
        show (graphOf op φ).GStep (σ0 ι α) (unpw op φ b.1, b.2)
          (unpw op φ (e₀.act.trans b.1), e₀.head)
        rw [unpw_trans, ht]
        exact (graphOf op φ).gstep_of_step (e := ⟨e₀.tail, e₀.head, mapAct op φ e₀.act⟩)
          ⟨e₀, he₀, rfl⟩ (w := unpw op φ b.1)
          ((pw_mem_L op φ).1 (by rw [pw_unpw]; exact ih.1))
          ((accepts_mapAct op φ _ _).2 (by rw [pw_unpw]; exact hacc))
    obtain ⟨-, h'⟩ := key _ h
    rwa [unpw_pw, unpw_pw] at h'

variable (imm : Finset ι) (himm : imm ⊆ tapesOf op φ .ext)

theorem mem_ext_ofOperation {j : op.I} :
    φ j ∈ (ofOperation op φ imm himm).ext ↔ op.kind j = .ext := by
  refine ⟨fun h => ?_, fun h => (mem_tapesOf op φ).2 ⟨j, h, rfl⟩⟩
  obtain ⟨j', hk, hj⟩ := (mem_tapesOf op φ).1 h
  rw [← φ.injective hj]
  exact hk

theorem mem_val_ofOperation {j : op.I} :
    φ j ∈ (ofOperation op φ imm himm).val ↔ op.kind j = .val := by
  refine ⟨fun h => ?_, fun h => (mem_tapesOf op φ).2 ⟨j, h, rfl⟩⟩
  obtain ⟨j', hk, hj⟩ := (mem_tapesOf op φ).1 h
  rw [← φ.injective hj]
  exact hk

theorem val_ofOperation (hval : ∀ j, op.kind j ≠ .val) : (ofOperation op φ imm himm).val = ∅ :=
  Finset.eq_empty_of_forall_notMem fun i hi => by
    obtain ⟨j, hk, -⟩ := (mem_tapesOf op φ).1 hi
    exact hval j hk

theorem pw_mkWord_ext {m : Fin (Obj.single (ofOperation op φ imm himm)).k}
    (c : OW α (ofOperation op φ imm himm).ext (ofOperation op φ imm himm).val) {j : op.I}
    (h : op.kind j = .ext) :
    pw op φ ((Obj.single (ofOperation op φ imm himm)).mkWord m c) j =
      c.1 ⟨φ j, (mem_ext_ofOperation op φ imm himm).2 h⟩ := by
  show (Obj.single (ofOperation op φ imm himm)).mkWord m c (equivOf op φ j) = _
  dsimp only [Obj.mkWord]
  split
  · rfl
  · next h' => exact absurd ((mem_ext_ofOperation op φ imm himm).2 h) h'

theorem pw_mkWord_int {m : Fin (Obj.single (ofOperation op φ imm himm)).k}
    (c : OW α (ofOperation op φ imm himm).ext (ofOperation op φ imm himm).val) {j : op.I}
    (h : op.kind j = .int) :
    pw op φ ((Obj.single (ofOperation op φ imm himm)).mkWord m c) j = 1 := by
  show (Obj.single (ofOperation op φ imm himm)).mkWord m c (equivOf op φ j) = 1
  dsimp only [Obj.mkWord]
  split
  · next h' => exact absurd (h.symm.trans ((mem_ext_ofOperation op φ imm himm).1 h')) nofun
  · split
    · next h' => exact absurd (h.symm.trans ((mem_val_ofOperation op φ imm himm).1 h')) nofun
    · rfl

/-- For a Section 5 operation without value tapes, renamed into `ι`, the relation `IO_op` of
Section 7 is the relation `IO_op` of Section 5 (CW23, Lemma 7.5): `IO^{p,q}` relates the words
on the external tapes of the words of `L_H` related by `IO^{p,q}` of Section 5. -/
theorem IO_single_ofOperation (hval : ∀ j, op.kind j ≠ .val)
    (m : Fin (Obj.single (ofOperation op φ imm himm)).k)
    {x₁ x₂ : Wd α (ofOperation op φ imm himm).ext} {v₁ v₂ : Wd α (ofOperation op φ imm himm).val}
    {p q : Bool} :
    (Obj.single (ofOperation op φ imm himm)).IO (σ0 ι α) m ((x₁, v₁), p) ((x₂, v₂), q) ↔
      ∃ w₁ w₂ : op.H.L, (w₁, w₂) ∈ yRel op.properIO (cond p op.f op.s) (cond q op.f op.s) ∧
        (∀ j (h : op.kind j = .ext), x₁ ⟨φ j, (mem_ext_ofOperation op φ imm himm).2 h⟩ = w₁.1 j) ∧
        (∀ j (h : op.kind j = .ext),
          x₂ ⟨φ j, (mem_ext_ofOperation op φ imm himm).2 h⟩ = w₂.1 j) := by
  rw [Obj.IO_iff]
  constructor
  · rintro ⟨-, h₂, hr⟩
    obtain ⟨hL, hr⟩ := (REACH_graphOf_iff op φ).1 hr
    have hL₂ := ((Obj.mkWord_mem_ND1_iff _ _).2 h₂).1
    refine ⟨⟨_, (pw_mem_L op φ).2 hL⟩, ⟨_, (pw_mem_L op φ).2 hL₂⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      fun j h => (pw_mkWord_ext op φ imm himm (m := m) (x₁, v₁) h).symm,
      fun j h => (pw_mkWord_ext op φ imm himm (m := m) (x₂, v₂) h).symm⟩
    · cases p
      exacts [Or.inl rfl, Or.inr rfl]
    · cases q
      exacts [Or.inl rfl, Or.inr rfl]
    · exact fun j hj => pw_mkWord_int op φ imm himm _ hj
    · exact fun j hj => pw_mkWord_int op φ imm himm _ hj
    · refine (SGraph.mem_reach_iff_fstep _).2 ?_
      cases p <;> cases q <;> exact hr
  · rintro ⟨w₁, w₂, hy, hm₁, hm₂⟩
    have hv := val_ofOperation op φ imm himm hval
    have hpw : ∀ (x : Wd α (ofOperation op φ imm himm).ext)
        (v : Wd α (ofOperation op φ imm himm).val) (w' : op.H.L), op.IntTrivial w'.1 →
        (∀ j (h : op.kind j = .ext), x ⟨φ j, (mem_ext_ofOperation op φ imm himm).2 h⟩ = w'.1 j) →
        pw op φ ((Obj.single (ofOperation op φ imm himm)).mkWord m (x, v)) = w'.1 := by
      intro x v w' hw' hm
      funext j
      cases hk : op.kind j with
      | ext => exact (pw_mkWord_ext op φ imm himm (m := m) (x, v) hk).trans (hm j hk)
      | val => exact absurd hk (hval j)
      | int => exact (pw_mkWord_int op φ imm himm (m := m) (x, v) hk).trans (hw' j hk).symm
    have e₁ := hpw x₁ v₁ w₁ hy.2.2.1 hm₁
    have e₂ := hpw x₂ v₂ w₂ hy.2.2.2.1 hm₂
    have hnd : ∀ (x : Wd α (ofOperation op φ imm himm).ext)
        (v : Wd α (ofOperation op φ imm himm).val) (w' : op.H.L),
        (∀ j (h : op.kind j = .ext), x ⟨φ j, (mem_ext_ofOperation op φ imm himm).2 h⟩ = w'.1 j) →
        (x, v) ∈ (Obj.single (ofOperation op φ imm himm)).ND (σ0 ι α) m := by
      intro x v w' hm
      refine ⟨fun y => ?_, Obj.mem_VAL_of_val_eq_empty _ _ hv _⟩
      obtain ⟨y, hy⟩ := y
      obtain ⟨j, hk, rfl⟩ := (mem_tapesOf op φ).1 hy
      change x ⟨φ j, hy⟩ ∈ wordsOver (((hwOf op φ).A (φ j) : Finset α) : Set α)
      rw [hm j hk, hwOf_A]
      exact w'.2 j
    refine ⟨hnd x₁ v₁ w₁ hm₁, hnd x₂ v₂ w₂ hm₂, (REACH_graphOf_iff op φ).2 ⟨?_, ?_⟩⟩
    · exact (pw_mem_L op φ).1 (by rw [e₁]; exact w₁.2)
    · have hr := (SGraph.mem_reach_iff_fstep _).1 hy.2.2.2.2
      show Relation.ReflTransGen op.G.FStep
        (pw op φ ((Obj.single (ofOperation op φ imm himm)).mkWord m (x₁, v₁)),
          (Obj.single (ofOperation op φ imm himm)).st m p)
        (pw op φ ((Obj.single (ofOperation op φ imm himm)).mkWord m (x₂, v₂)),
          (Obj.single (ofOperation op φ imm himm)).st m q)
      rw [e₁, e₂]
      cases p <;> cases q <;> exact hr

end ofOperation

/-! ### `copy_A(a, b)` in the semantics of Section 7 -/

section Copy

variable (A : Set α) [Finite A] (φ : Copy.Idx ↪ ι) (imm : Finset ι)
  (himm : imm ⊆ tapesOf (Copy.op A) φ .ext)

theorem copy_mem_ext_a : φ .a ∈ (ofOperation (Copy.op A) φ imm himm).ext :=
  (mem_ext_ofOperation (Copy.op A) φ imm himm (j := Copy.Idx.a)).2 rfl

theorem copy_mem_ext_b : φ .b ∈ (ofOperation (Copy.op A) φ imm himm).ext :=
  (mem_ext_ofOperation (Copy.op A) φ imm himm (j := Copy.Idx.b)).2 rfl

theorem copy_val : (ofOperation (Copy.op A) φ imm himm).val = ∅ :=
  val_ofOperation _ φ imm himm (Copy.kind_ne_val A)

variable {A φ imm himm} in
theorem copy_word_ext {x x' : Wd α (ofOperation (Copy.op A) φ imm himm).ext}
    (ha : x ⟨φ .a, copy_mem_ext_a A φ imm himm⟩ = x' ⟨φ .a, copy_mem_ext_a A φ imm himm⟩)
    (hb : x ⟨φ .b, copy_mem_ext_b A φ imm himm⟩ = x' ⟨φ .b, copy_mem_ext_b A φ imm himm⟩) :
    x = x' := by
  funext y
  obtain ⟨y, hy⟩ := y
  obtain ⟨j, hk, rfl⟩ := (mem_tapesOf (Copy.op A) φ).1 hy
  cases j
  · exact ha
  · exact hb
  · cases hk

variable {A φ imm himm} in
theorem copy_match {x : Wd α (ofOperation (Copy.op A) φ imm himm).ext} {u v : FreeGroup α}
    (ha : x ⟨φ .a, copy_mem_ext_a A φ imm himm⟩ = u)
    (hb : x ⟨φ .b, copy_mem_ext_b A φ imm himm⟩ = v) :
    ∀ j (h : (Copy.op A).kind j = .ext),
      x ⟨φ j, (mem_ext_ofOperation _ φ imm himm).2 h⟩ = Copy.mk3 u v 1 j := by
  intro j h
  cases j
  · exact ha
  · exact hb
  · cases h

/-- **Lemma 5.6** (CW23) in the semantics of Section 7: `IO^{s,s}_copy` is the identity on
`L^ext`. -/
theorem copy_IO_ss (m : Fin (Obj.single (ofOperation (Copy.op A) φ imm himm)).k)
    {x₁ x₂ : Wd α (ofOperation (Copy.op A) φ imm himm).ext}
    {v₁ v₂ : Wd α (ofOperation (Copy.op A) φ imm himm).val} :
    (Obj.single (ofOperation (Copy.op A) φ imm himm)).IO (σ0 ι α) m ((x₁, v₁), false)
        ((x₂, v₂), false) ↔
      x₁ = x₂ ∧ x₁ ⟨φ .a, copy_mem_ext_a A φ imm himm⟩ ∈ wordsOver A ∧
        x₁ ⟨φ .b, copy_mem_ext_b A φ imm himm⟩ ∈ wordsOver A := by
  rw [IO_single_ofOperation _ φ imm himm (Copy.kind_ne_val A)]
  constructor
  · rintro ⟨w₁, w₂, hy, hm₁, hm₂⟩
    obtain ⟨he, -⟩ := (Copy.lemma_5_6_ss A).1 hy
    subst he
    refine ⟨copy_word_ext ((hm₁ .a rfl).trans (hm₂ .a rfl).symm)
      ((hm₁ .b rfl).trans (hm₂ .b rfl).symm), ?_, ?_⟩
    · exact (congrArg (· ∈ wordsOver A) (hm₁ Copy.Idx.a rfl)).mpr (w₁.2 Copy.Idx.a)
    · exact (congrArg (· ∈ wordsOver A) (hm₁ Copy.Idx.b rfl)).mpr (w₁.2 Copy.Idx.b)
  · rintro ⟨rfl, ha, hb⟩
    exact ⟨⟨_, Copy.mk3_mem ha hb (one_mem _)⟩, ⟨_, Copy.mk3_mem ha hb (one_mem _)⟩,
      (Copy.lemma_5_6_ss A).2 ⟨rfl, rfl⟩, copy_match rfl rfl, copy_match rfl rfl⟩

/-- **Lemma 5.6** (CW23) in the semantics of Section 7: `IO^{f,f}_copy` is the identity on
`L^ext`. -/
theorem copy_IO_ff (m : Fin (Obj.single (ofOperation (Copy.op A) φ imm himm)).k)
    {x₁ x₂ : Wd α (ofOperation (Copy.op A) φ imm himm).ext}
    {v₁ v₂ : Wd α (ofOperation (Copy.op A) φ imm himm).val} :
    (Obj.single (ofOperation (Copy.op A) φ imm himm)).IO (σ0 ι α) m ((x₁, v₁), true)
        ((x₂, v₂), true) ↔
      x₁ = x₂ ∧ x₁ ⟨φ .a, copy_mem_ext_a A φ imm himm⟩ ∈ wordsOver A ∧
        x₁ ⟨φ .b, copy_mem_ext_b A φ imm himm⟩ ∈ wordsOver A := by
  rw [IO_single_ofOperation _ φ imm himm (Copy.kind_ne_val A)]
  constructor
  · rintro ⟨w₁, w₂, hy, hm₁, hm₂⟩
    obtain ⟨he, -⟩ := (Copy.lemma_5_6_ff A).1 hy
    subst he
    refine ⟨copy_word_ext ((hm₁ .a rfl).trans (hm₂ .a rfl).symm)
      ((hm₁ .b rfl).trans (hm₂ .b rfl).symm), ?_, ?_⟩
    · exact (congrArg (· ∈ wordsOver A) (hm₁ Copy.Idx.a rfl)).mpr (w₁.2 Copy.Idx.a)
    · exact (congrArg (· ∈ wordsOver A) (hm₁ Copy.Idx.b rfl)).mpr (w₁.2 Copy.Idx.b)
  · rintro ⟨rfl, ha, hb⟩
    exact ⟨⟨_, Copy.mk3_mem ha hb (one_mem _)⟩, ⟨_, Copy.mk3_mem ha hb (one_mem _)⟩,
      (Copy.lemma_5_6_ff A).2 ⟨rfl, rfl⟩, copy_match rfl rfl, copy_match rfl rfl⟩

/-- **Lemma 5.6** (CW23) in the semantics of Section 7:
`IO^{s,f}_copy = {((u, 1), (u, u)) | u ∈ L_A}` on the tapes `(a, b)`. -/
theorem copy_IO_sf (m : Fin (Obj.single (ofOperation (Copy.op A) φ imm himm)).k)
    {x₁ x₂ : Wd α (ofOperation (Copy.op A) φ imm himm).ext}
    {v₁ v₂ : Wd α (ofOperation (Copy.op A) φ imm himm).val} :
    (Obj.single (ofOperation (Copy.op A) φ imm himm)).IO (σ0 ι α) m ((x₁, v₁), false)
        ((x₂, v₂), true) ↔
      ∃ u ∈ wordsOver A, x₁ ⟨φ .a, copy_mem_ext_a A φ imm himm⟩ = u ∧
        x₁ ⟨φ .b, copy_mem_ext_b A φ imm himm⟩ = 1 ∧
        x₂ ⟨φ .a, copy_mem_ext_a A φ imm himm⟩ = u ∧
        x₂ ⟨φ .b, copy_mem_ext_b A φ imm himm⟩ = u := by
  rw [IO_single_ofOperation _ φ imm himm (Copy.kind_ne_val A)]
  constructor
  · rintro ⟨w₁, w₂, hy, hm₁, hm₂⟩
    obtain ⟨u, hu, e₁, e₂⟩ := (Copy.lemma_5_6_sf A).1 hy
    refine ⟨u, hu, ?_, ?_, ?_, ?_⟩
    · exact (hm₁ .a rfl).trans (congrFun e₁ Copy.Idx.a)
    · exact (hm₁ .b rfl).trans (congrFun e₁ Copy.Idx.b)
    · exact (hm₂ .a rfl).trans (congrFun e₂ Copy.Idx.a)
    · exact (hm₂ .b rfl).trans (congrFun e₂ Copy.Idx.b)
  · rintro ⟨u, hu, ha, hb, ha', hb'⟩
    exact ⟨⟨_, Copy.mk3_mem hu (one_mem _) (one_mem _)⟩, ⟨_, Copy.mk3_mem hu hu (one_mem _)⟩,
      (Copy.lemma_5_6_sf A).2 ⟨u, hu, rfl, rfl⟩, copy_match ha hb, copy_match ha' hb'⟩

/-- **Lemma 5.6** (CW23) in the semantics of Section 7:
`IO^{f,s}_copy = {((u, u), (u, 1)) | u ∈ L_A}` on the tapes `(a, b)`. -/
theorem copy_IO_fs (m : Fin (Obj.single (ofOperation (Copy.op A) φ imm himm)).k)
    {x₁ x₂ : Wd α (ofOperation (Copy.op A) φ imm himm).ext}
    {v₁ v₂ : Wd α (ofOperation (Copy.op A) φ imm himm).val} :
    (Obj.single (ofOperation (Copy.op A) φ imm himm)).IO (σ0 ι α) m ((x₁, v₁), true)
        ((x₂, v₂), false) ↔
      ∃ u ∈ wordsOver A, x₁ ⟨φ .a, copy_mem_ext_a A φ imm himm⟩ = u ∧
        x₁ ⟨φ .b, copy_mem_ext_b A φ imm himm⟩ = u ∧
        x₂ ⟨φ .a, copy_mem_ext_a A φ imm himm⟩ = u ∧
        x₂ ⟨φ .b, copy_mem_ext_b A φ imm himm⟩ = 1 := by
  rw [IO_single_ofOperation _ φ imm himm (Copy.kind_ne_val A)]
  constructor
  · rintro ⟨w₁, w₂, hy, hm₁, hm₂⟩
    obtain ⟨u, hu, e₁, e₂⟩ := (Copy.lemma_5_6_fs A).1 hy
    refine ⟨u, hu, ?_, ?_, ?_, ?_⟩
    · exact (hm₁ .a rfl).trans (congrFun e₁ Copy.Idx.a)
    · exact (hm₁ .b rfl).trans (congrFun e₁ Copy.Idx.b)
    · exact (hm₂ .a rfl).trans (congrFun e₂ Copy.Idx.a)
    · exact (hm₂ .b rfl).trans (congrFun e₂ Copy.Idx.b)
  · rintro ⟨u, hu, ha, hb, ha', hb'⟩
    exact ⟨⟨_, Copy.mk3_mem hu hu (one_mem _)⟩, ⟨_, Copy.mk3_mem hu (one_mem _) (one_mem _)⟩,
      (Copy.lemma_5_6_fs A).2 ⟨u, hu, rfl, rfl⟩, copy_match ha hb, copy_match ha' hb'⟩

/-- The tape `a` is immutable in `copy_A(a, b)` in the sense of CW23, Definition 7.13 (Lemma 5.6,
transported to Section 7). -/
theorem copy_a_mem_semImm (m : Fin (Obj.single (ofOperation (Copy.op A) φ imm himm)).k) :
    φ .a ∈ (Obj.single (ofOperation (Copy.op A) φ imm himm)).semImm (σ0 ι α) m := by
  refine (Obj.mem_semImm _ _).2 ⟨copy_mem_ext_a A φ imm himm, fun ha c c' h => ?_⟩
  obtain ⟨⟨x₁, v₁⟩, p⟩ := c
  obtain ⟨⟨x₂, v₂⟩, q⟩ := c'
  show x₁ ⟨φ .a, ha⟩ = x₂ ⟨φ .a, ha⟩
  cases p <;> cases q
  · exact congrFun ((copy_IO_ss A φ imm himm m).1 h).1 _
  · obtain ⟨u, -, h₁, -, h₂, -⟩ := (copy_IO_sf A φ imm himm m).1 h
    exact h₁.trans h₂.symm
  · obtain ⟨u, -, h₁, -, h₂, -⟩ := (copy_IO_fs A φ imm himm m).1 h
    exact h₁.trans h₂.symm
  · exact congrFun ((copy_IO_ff A φ imm himm m).1 h).1 _

end Copy

/-- The tape `a` is immutable (Definition 7.13) in the object `copy_A` of Example 6.6. -/
theorem Ex66.copyObj_a_mem_semImm {α : Type} (A : Set α) [Finite A] :
    Ex66.Tape.a ∈ (Ex66.copyObj A).semImm (σ0 Ex66.Tape α) ⟨0, Nat.one_pos⟩ :=
  copy_a_mem_semImm A Ex66.φc {.a} (Ex66.copy_imm_sub A) ⟨0, Nat.one_pos⟩

end SStar

end SMachineEmulation
