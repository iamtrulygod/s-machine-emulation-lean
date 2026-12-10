/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SGraph.Expansion

/-!
# Theorem 8.10 of CW23: computations of an S*-graph and of its expansion

Chornomaz–Wagner (arXiv:2304.07603), Theorem 8.10. The theorem is proved by induction on the degree;
here it is proved one degree at a time, over a level `L` of the hierarchy (objects with interfaces
and the semantic data of Section 7) together with expanded operations of the objects of `L`.

## Encoding

* `SemExp L`: expanded operations of the objects of `L` (`ExpOps`, Definition 8.1 (2)), which form,
  for each object `o`, an object `SemExp.obj o` of degree `0` (the paper's `EXP(Obj)`).
* `SemExp.FaithfulAt o`: parts (e) and (g) of Theorem 8.10 for `o`: `VAL_{EXP(Obj)} = VAL_Obj` and
  `IO_{EXP(op)} = IO_op` for every operation. This is the induction hypothesis: Theorem 8.10 at
  degree `n + 1` uses (e) and (g) for the objects of the instances.
* `Graph.ExtExact`: the alphabets of `G` on the renamed external tapes of an action of positive
  degree are those of the operation (see the corrections below).
* `Expand.lift w = w ⊔ 1^inv` and `Expand.restr` between the words of `G` and of `G^exp`.

## Results

For an S-graph `G` over `L` with internal tape renaming maps `R`, the pasting assumption `hsf`
(Section 8 of `notes/CW23.md`) and objects of the instances of `G` satisfying (e) and (g):

* (a) `theorem_8_10_a`: `REACH^{S_G}_{G^exp}` is properly restricted to `GL_G × 1^inv`;
* (b) `theorem_8_10_b`: a computation of `G^exp` between configurations of `(GL_G × 1^inv) × S_G`
  has a generic reduction (`IsGenRed`) that is a computation of `G` between the corresponding
  configurations; `theorem_8_10_b_REACH`;
* (c) `theorem_8_10_c_1`, `theorem_8_10_c_2`;
* (d) `theorem_8_10_d`.

For an object `Y` over `L` (an object of degree `n + 1`) with expansion `expObj Y R hsf`:

* (e) `theorem_8_10_e`: `VAL_{EXP(Y)} = VAL_Y`;
* (f) `theorem_8_10_f`: `REACH^{SF}_{EXP(op)}` is properly restricted to `ND¹_op × 1^inv`;
* (g) `theorem_8_10_g`: `IO_{EXP(op)} = IO_op`.

The induction over the degree: `SemExp.zero` (`EXP⁰`, faithful by `SemExp.zero_faithful`),
`SemExp.expSucc` (the next level, for the objects that come with expansion data `ExpData`: renaming
maps, `hsf`, `ExtExact`), `SemExp.faithfulAt_expSucc` (the induction step), and `EAvail n`, the
levels with faithful expanded operations at every degree.

## Corrections

* Definition 6.3 (3) lets the alphabet of `G` on a renamed external tape `ν(y)` of an action
  `(inst, op, ν)` be larger than the alphabet of `op` on `y`. A copy of `op^exp` in `G^exp` can then
  run with letters outside the alphabet of `op` on an unguarded tape, which `IO_op` (defined on
  `L^ext_op × VAL`) does not allow. Parts (a), (b), (e), (g) are proved for S-graphs with
  `Graph.ExtExact` (equal alphabets on renamed external tapes); parts (c), (d), the inclusions
  `IO_op ⊆ IO_{EXP(op)}` and `VAL_Obj ⊆ VAL_{EXP(Obj)}` hold without it. The counterexample to
  (b), (e) and (g) as printed is in `SGraph/Theorem810Counter.lean`.
* `hsf` (for every edge `e` of positive degree, `op_e^s ≠ op_e^f` or `e` is a loop) is assumed, as
  for Lemma 8.5 (`Expand.connected`).
-/

namespace SMachineEmulation

open FreeGroup

universe u

namespace SStar

variable {ι α : Type u}

/-- reindexing words along an equality of tape sets -/
def Wd.cast {s t : Finset ι} (h : s = t) (w : Wd α s) : Wd α t :=
  fun y => w ⟨y.1, by rw [h]; exact y.2⟩

/-- **Expanded objects** of a level `L`: expanded operations of the objects of `L` (Definition 8.1
(2)) that form objects of degree `0` (`SemExp.obj`). -/
structure SemExp (L : Level ι α) extends ExpOps L.O L.d where
  k_pos : ∀ o, 0 < (L.d o).k
  A_val : ∀ o m m', ∀ i ∈ (L.d o).val, (op o m).G.H.A i = (op o m').G.H.A i

namespace SemExp

variable {L : Level ι α} (E : SemExp L)

/-- the expanded object `EXP(Obj)` of degree `0` of an object of `L` -/
abbrev obj (o : L.O) : Obj0 ι α where
  val := (L.d o).val
  INST := ∅
  k := (L.d o).k
  k_pos := E.k_pos o
  op := E.op o
  INST_eq _ := Graph.INST_eq_empty_of_degree_zero _
  val_eq m := E.val_eq o m
  A_eq m m' i hi := E.A_val o m m' i hi

/-- a pair (external and value word, state) of the expanded operation read as one of the
interface -/
def toI (o : L.O) (m : Fin (L.d o).k) (c : OW α ((E.obj o).op m).ext (E.obj o).val × Bool) :
    OW α ((L.d o).ext m) (L.d o).val × Bool :=
  ((Wd.cast (E.ext_eq o m) c.1.1, c.1.2), c.2)

/-- a pair of the interface read as one of the expanded operation -/
def ofI (o : L.O) (m : Fin (L.d o).k) (c : OW α ((L.d o).ext m) (L.d o).val × Bool) :
    OW α ((E.obj o).op m).ext (E.obj o).val × Bool :=
  ((Wd.cast (E.ext_eq o m).symm c.1.1, c.1.2), c.2)

theorem toI_ofI (o : L.O) (m : Fin (L.d o).k) (c : OW α ((L.d o).ext m) (L.d o).val × Bool) :
    E.toI o m (E.ofI o m c) = c := rfl

/-- **Theorem 8.10 (e) and (g)** for the object `o` (the induction hypothesis of the theorem):
`VAL_{EXP(Obj)} = VAL_Obj` and `IO_{EXP(op)} = IO_op` for every operation. -/
structure FaithfulAt (o : L.O) : Prop where
  VAL_eq : (E.obj o).VAL (σ0 ι α) = (L.σ o).VAL
  IO_iff : ∀ m c c', (E.obj o).IO (σ0 ι α) m c c' ↔ (L.σ o).IO m (E.toI o m c) (E.toI o m c')

end SemExp

/-- The alphabets of `H` on the renamed external tapes of `a` are contained in those of the
operation (`H_act ≤ H` gives the other inclusion). -/
def PAct.ExtExact {O : Type*} {d : O → Iface ι α} (H : HW ι α) (a : PAct O d) : Prop :=
  ∀ y ∈ (d a.inst.obj).ext a.op, H.A (a.ν y) ⊆ ((d a.inst.obj).hw a.op).A y

/-- Every action of positive degree of `G` is `ExtExact`. -/
def Graph.ExtExact {O : Type*} {d : O → Iface ι α} {S : Type} (G : Graph O d S) : Prop :=
  ∀ e ∈ G.E, ∀ a, e.lab = .inr a → a.ExtExact G.H

namespace Expand

variable {L : Level ι α} {E : SemExp L} {S : Type} {G : Graph L.O L.d S}
  (R : IntRen E.toExpOps G)

/-- `w ⊔ 1^inv`: a word of `G` as a word of `G^exp` -/
noncomputable def lift (w : G.W) : (graph R).W := fun i => G.ext' w i.1

/-- the restriction of a word of `G^exp` to the tapes of `G` -/
def restr (w : (graph R).W) : G.W := fun i => w ⟨i.1, (hw_le R).1 i.2⟩

variable {R}

theorem lift_apply_mem (w : G.W) {i : (graph R).H.I} (hi : i.1 ∈ G.H.I) :
    lift R w i = w ⟨i.1, hi⟩ := by
  simp [lift, Graph.ext', hi]

theorem lift_apply_not (w : G.W) {i : (graph R).H.I} (hi : i.1 ∉ G.H.I) : lift R w i = 1 := by
  simp [lift, Graph.ext', hi]

theorem restr_lift (w : G.W) : restr R (lift R w) = w := by
  funext i
  exact lift_apply_mem w i.2

theorem lift_restr {v : (graph R).W} (h : ∀ i : (graph R).H.I, i.1 ∉ G.H.I → v i = 1) :
    lift R (restr R v) = v := by
  funext i
  by_cases hi : i.1 ∈ G.H.I
  · rw [lift_apply_mem _ hi]; rfl
  · rw [lift_apply_not _ hi, h i hi]

theorem lift_inv (w : G.W) (i : (graph R).H.I) (hi : i.1 ∉ G.H.I) : lift R w i = 1 :=
  lift_apply_not w hi

theorem lift_injective {w w' : G.W} (h : lift R w = lift R w') : w = w' := by
  rw [← restr_lift (R := R) w, h, restr_lift]

theorem lift_mem_L {w : G.W} (hwL : w ∈ G.H.toSG.L) : lift R w ∈ (graph R).H.toSG.L := by
  intro i
  by_cases hi : i.1 ∈ G.H.I
  · rw [lift_apply_mem _ hi]
    show _ ∈ wordsOver ((hw R).A i.1 : Set α)
    rw [hw_A_of_mem R hi]
    exact hwL ⟨i.1, hi⟩
  · rw [lift_apply_not _ hi]
    exact one_mem _

theorem restr_mem_L {v : (graph R).W} (hv : v ∈ (graph R).H.toSG.L) :
    restr R v ∈ G.H.toSG.L := by
  intro i
  have := hv ⟨i.1, (hw_le R).1 i.2⟩
  show _ ∈ wordsOver (G.H.A i.1 : Set α)
  rw [← hw_A_of_mem R i.2]
  exact this

/-! ### Proper edges -/

theorem pull_lift (w : G.W) : (liftR R).pull (lift R w) = w := by
  funext i
  exact lift_apply_mem w (i := ⟨i.1, (hw_le R).1 i.2⟩) i.2

theorem liftR_trans_lift (a : SGAction G.H.toSG) (w : G.W) :
    ((liftR R).act a).trans (lift R w) = lift R (a.trans w) := by
  funext i
  by_cases hi : i.1 ∈ G.H.I
  · have h1 := HW.Ren.act_trans_φ (r := liftR R) a (lift R w) hi
    rw [pull_lift] at h1
    rw [lift_apply_mem _ hi]
    exact h1
  · have hn : ¬ ∃ j ∈ G.H.I, (liftR R).φ j = i.1 := fun ⟨j, hj, e⟩ => hi (e ▸ hj)
    have h1 := HW.Ren.act_trans_of_not (r := liftR R) a (lift R w) hn i.2
    exact h1.trans ((lift_apply_not w hi).trans (lift_apply_not _ hi).symm)

theorem liftR_inv_trans_lift (a : SGAction G.H.toSG) (w : G.W) :
    ((liftR R).act a).inv.trans (lift R w) = lift R (a.inv.trans w) := by
  rw [HW.Ren.act_inv, liftR_trans_lift]

theorem liftR_LIO0 {a : SGAction G.H.toSG} {p q : Bool} {w w' : G.W} :
    (graph R).LIO0 ((liftR R).act a) p q (lift R w) (lift R w') ↔ G.LIO0 a p q w w' := by
  cases p <;> cases q <;> simp only [Graph.LIO0]
  · exact ⟨fun h => lift_injective h, fun h => h ▸ rfl⟩
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, lift_injective (h2.trans (liftR_trans_lift a w))⟩
      have := (HW.Ren.act_accepts (r := liftR R)).1 h1
      rwa [pull_lift] at this
    · rintro ⟨h1, rfl⟩
      exact ⟨(HW.Ren.act_accepts (r := liftR R)).2 (by rwa [pull_lift]),
        (liftR_trans_lift a w).symm⟩
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, lift_injective (h2.trans (liftR_inv_trans_lift a w))⟩
      have := (HW.Ren.act_inv_accepts (r := liftR R)).1 h1
      rwa [pull_lift] at this
    · rintro ⟨h1, rfl⟩
      exact ⟨(HW.Ren.act_inv_accepts (r := liftR R)).2 (by rwa [pull_lift]),
        (liftR_inv_trans_lift a w).symm⟩
  · exact ⟨fun h => lift_injective h, fun h => h ▸ rfl⟩

/-! ### Edges of positive degree: the pulled words -/

variable (R)

/-- the `k`-th edge of positive degree -/
noncomputable def peE (k : Fin G.nPE) : Edge L.O L.d G.H S := ⟨G.peT k, G.peH k, .inr (G.peA k)⟩

/-- the starting (`false`) and finishing (`true`) states of `op_e^exp` -/
noncomputable def xst (_R : IntRen E.toExpOps G) (k : Fin G.nPE) : Bool → (xop E.toExpOps G k).S
  | false => (xop E.toExpOps G k).s
  | true => (xop E.toExpOps G k).f

variable {R}

variable (R) in
theorem π_xst {k : Fin G.nPE}
    (hsf : (xop E.toExpOps G k).s ≠ (xop E.toExpOps G k).f ∨ G.peT k = G.peH k) (p : Bool) :
    π k (xst R k p) = .inl ((peE k).pick p) := by
  cases p
  · exact π_s k
  · exact π_f hsf

variable (R) in
theorem exists_xst {k : Fin G.nPE}
    (hsf : (xop E.toExpOps G k).s ≠ (xop E.toExpOps G k).f ∨ G.peT k = G.peH k)
    {q : (xop E.toExpOps G k).S} {t : S} (h : π k q = .inl t) :
    ∃ p, q = xst R k p ∧ t = (peE k).pick p := by
  rcases π_eq_inl_iff.1 ⟨t, h⟩ with hq | hq
  · refine ⟨false, hq, ?_⟩
    rw [hq, π_s] at h
    exact (Sum.inl.inj h).symm
  · refine ⟨true, hq, ?_⟩
    rw [hq, π_f hsf] at h
    exact (Sum.inl.inj h).symm

variable (R) in
theorem st_obj (k : Fin G.nPE) (p : Bool) :
    (E.obj (G.peA k).inst.obj).st (G.peA k).op p = xst R k p := by
  cases p <;> rfl

theorem pull_apply (k : Fin G.nPE) (v : (graph R).W) (j : (xop E.toExpOps G k).G.H.I) :
    (ren R k).pull v j = v ⟨renφ R k j.1, (ren R k).mem j.1 j.2⟩ := rfl

theorem pull_lift_apply (k : Fin G.nPE) (w : G.W) (j : (xop E.toExpOps G k).G.H.I) :
    (ren R k).pull (lift R w) j = G.ext' w (renφ R k j.1) := rfl

theorem ext'_restr (v : (graph R).W) {i : ι} (hi : i ∈ G.H.I) :
    G.ext' (restr R v) i = v ⟨i, (hw_le R).1 hi⟩ := by
  simp [Graph.ext', hi, restr]

/-- a tape of `G` in the image of `μ_e` is mentioned by `act_e` -/
theorem mem_act_of_renφ {k : Fin G.nPE} {j : ι} (hj : j ∈ (xop E.toExpOps G k).G.H.I)
    (hi : renφ R k j ∈ G.H.I) :
    renφ R k j ∈ (G.peA k).ext ∨ renφ R k j ∈ (G.peA k).inst.val := by
  rcases tape_cases E.toExpOps G hj with h | h | h
  · rw [renφ_ext R h]
    rw [xop_ext] at h
    exact .inl (Set.mem_image_of_mem _ h)
  · rw [renφ_val R h]
    rw [xop_val] at h
    exact .inr (Set.mem_image_of_mem _ h)
  · rw [renφ_int R h] at hi
    exact (R.not_mem k j h hi).elim

/-- a tape mentioned by `act_e` is in the image of `μ_e` -/
theorem renφ_of_mem_act {k : Fin G.nPE} {i : ι}
    (hi : i ∈ (G.peA k).ext ∨ i ∈ (G.peA k).inst.val) :
    ∃ j ∈ (xop E.toExpOps G k).G.H.I, renφ R k j = i := by
  rcases hi with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · have hy' : y ∈ (xop E.toExpOps G k).ext := by rw [xop_ext]; exact hy
    exact ⟨y, (xop E.toExpOps G k).ext_sub hy', renφ_ext R hy'⟩
  · have hy' : y ∈ (xop E.toExpOps G k).val := by rw [xop_val]; exact hy
    exact ⟨y, (xop E.toExpOps G k).val_sub hy', renφ_val R hy'⟩

/-- the pulled word read as a pair of the interface is `μ_act⁻¹(w(I_act))` -/
theorem toI_proj_pull (k : Fin G.nPE) (v : (graph R).W) (p : Bool) :
    E.toI (G.peA k).inst.obj (G.peA k).op
      (((E.obj (G.peA k).inst.obj).extOf (G.peA k).op ((ren R k).pull v),
        (E.obj (G.peA k).inst.obj).valOf (G.peA k).op ((ren R k).pull v)), p) =
      (G.pull (G.peA k) (restr R v), p) := by
  have hm := G.peA_HWLE k
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · funext y
    have hy : y.1 ∈ (xop E.toExpOps G k).ext := by rw [xop_ext]; exact y.2
    show (xop E.toExpOps G k).G.ext' _ y.1 = G.ext' (restr R v) ((G.peA k).ν y.1)
    rw [ext'_restr v (hm.2 y.1 y.2).1, Graph.ext'_apply _ _ ⟨y.1, (xop E.toExpOps G k).ext_sub hy⟩]
    exact congrArg v (Subtype.ext (renφ_ext R hy))
  · funext y
    have hy : y.1 ∈ (xop E.toExpOps G k).val := by rw [xop_val]; exact y.2
    show (xop E.toExpOps G k).G.ext' _ y.1 = G.ext' (restr R v) ((G.peA k).inst.μ y.1)
    rw [ext'_restr v (hm.1 y.1 y.2).1, Graph.ext'_apply _ _ ⟨y.1, (xop E.toExpOps G k).val_sub hy⟩]
    exact congrArg v (Subtype.ext (renφ_val R hy))

/-- the pulled word `μ_e⁻¹((w ⊔ 1^inv)(I_e))` of a word `w ∈ GL_G` lies in `ND¹_{EXP(op_e)}` -/
theorem pull_lift_mem_ND1 {k : Fin G.nPE} (hfa : E.FaithfulAt (G.peA k).inst.obj)
    (hex : (G.peA k).ExtExact G.H) {w : G.W} (hw : w ∈ G.GL L.σ) :
    (ren R k).pull (lift R w) ∈ (E.obj (G.peA k).inst.obj).ND1 (σ0 ι α) (G.peA k).op := by
  set Y := E.obj (G.peA k).inst.obj
  have hval : Y.valOf (G.peA k).op ((ren R k).pull (lift R w)) ∈ Y.VAL (σ0 ι α) := by
    have h1 : Y.valOf (G.peA k).op ((ren R k).pull (lift R w)) = G.instWord (G.peA k).inst w := by
      funext y
      have hy : y.1 ∈ (xop E.toExpOps G k).val := by rw [xop_val]; exact y.2
      change (xop E.toExpOps G k).G.ext' ((ren R k).pull (lift R w)) y.1 =
        G.ext' w ((G.peA k).inst.μ y.1)
      rw [Graph.ext'_apply _ _ ⟨y.1, (xop E.toExpOps G k).val_sub hy⟩, pull_lift_apply,
        renφ_val R hy]
    rw [h1, hfa.VAL_eq]
    exact hw.2 _ (G.inst_mem _ (G.pe_mem k) _ rfl)
  refine ⟨fun j => ?_, hval, fun j hje hjv => ?_⟩
  · rcases tape_cases E.toExpOps G j.2 with h | h | h
    · have hy : j.1 ∈ (L.d (G.peA k).inst.obj).ext (G.peA k).op := by rw [← xop_ext]; exact h
      have hv := (renφ_vis R (.inl h)).1
      rw [renφ_ext R h] at hv
      show G.ext' w (renφ R k j.1) ∈ wordsOver ((xop E.toExpOps G k).G.H.A j.1 : Set α)
      rw [renφ_ext R h, xop_A E.toExpOps G k (E.ext_sub _ _ hy)]
      simp only [Graph.ext', hv, dite_true]
      exact wordsOver_mono (Finset.coe_subset.2 (hex j.1 hy)) (hw.1 ⟨_, hv⟩)
    · have h' : j.1 ∈ Y.val := by
        show j.1 ∈ (L.d (G.peA k).inst.obj).val
        rw [← xop_val]; exact h
      have := Y.VAL_mem_words (σ0 ι α) hval (G.peA k).op ⟨j.1, h'⟩
      have h2 : Y.valOf (G.peA k).op ((ren R k).pull (lift R w)) ⟨j.1, h'⟩ =
          (ren R k).pull (lift R w) j := Graph.ext'_apply _ _ j
      rw [h2] at this
      exact this
    · show G.ext' w (renφ R k j.1) ∈ _
      rw [renφ_int R h]
      simp only [Graph.ext', R.not_mem k j.1 h, dite_false]
      exact one_mem _
  · show G.ext' w (renφ R k j.1) = 1
    rw [renφ_int R ⟨j.2, hje, hjv⟩]
    simp [Graph.ext', R.not_mem k j.1 ⟨j.2, hje, hjv⟩]

/-- **Exit from a copy of `op_e^exp`**: a computation of `op_e^exp` between states of `SF`, starting
from the pulled word of `w ∈ GL_G`, ends in the pulled word of `w' ⊔ 1^inv` with `(w, w')` related by
`IO_act` (uses (e), (g) for the object of `inst_e`). -/
theorem exit {k : Fin G.nPE}
    (hfa : E.FaithfulAt (G.peA k).inst.obj) (hex : (G.peA k).ExtExact G.H) {w : G.W}
    (hw : w ∈ G.GL L.σ) {p q : Bool} {v : (graph R).W} (hvL : v ∈ (graph R).H.toSG.L)
    (hr : (((ren R k).pull (lift R w), xst R k p), ((ren R k).pull v, xst R k q)) ∈
      (xop E.toExpOps G k).G.REACH (σ0 ι α))
    (hoff : ∀ i : (graph R).H.I, (¬ ∃ j ∈ (xop E.toExpOps G k).G.H.I, renφ R k j = i.1) →
      v i = lift R w i) :
    v = lift R (restr R v) ∧ G.IOl L.σ (.inr (G.peA k)) p q w (restr R v) := by
  set Y := E.obj (G.peA k).inst.obj
  have h1 := pull_lift_mem_ND1 (R := R) hfa hex hw
  have hr' : (((ren R k).pull (lift R w), Y.st (G.peA k).op p),
      ((ren R k).pull v, Y.st (G.peA k).op q)) ∈ (Y.op (G.peA k).op).G.REACH (σ0 ι α) := by
    rw [st_obj R, st_obj R]; exact hr
  have h2 := Y.ND1_of_REACH (σ0 ι α) hr' ⟨p, rfl⟩ ⟨q, rfl⟩ h1
  have hio : Y.IO (σ0 ι α) (G.peA k).op
      ((Y.extOf (G.peA k).op ((ren R k).pull (lift R w)),
        Y.valOf (G.peA k).op ((ren R k).pull (lift R w))), p)
      ((Y.extOf (G.peA k).op ((ren R k).pull v), Y.valOf (G.peA k).op ((ren R k).pull v)), q) :=
    ⟨_, _, ⟨hr', ⟨p, rfl⟩, ⟨q, rfl⟩, h1, h2⟩, rfl, rfl⟩
  have hio' := (hfa.IO_iff _ _ _).1 hio
  rw [toI_proj_pull, toI_proj_pull, restr_lift] at hio'
  have hv1 : v = lift R (restr R v) := by
    refine (lift_restr fun i hi => ?_).symm
    by_cases hex' : ∃ j ∈ (xop E.toExpOps G k).G.H.I, renφ R k j = i.1
    · obtain ⟨j, hj, hji⟩ := hex'
      rcases tape_cases E.toExpOps G hj with h | h | h
      · exact (hi (hji ▸ (renφ_vis R (.inl h)).1)).elim
      · exact (hi (hji ▸ (renφ_vis R (.inr h)).1)).elim
      · have h3 : v ⟨renφ R k j, (ren R k).mem j hj⟩ = 1 := h2.2.2 ⟨j, hj⟩ h.2.1 h.2.2
        rw [show i = ⟨renφ R k j, (ren R k).mem j hj⟩ from Subtype.ext hji.symm]
        exact h3
    · rw [hoff i hex', lift_apply_not _ hi]
  have hrL : restr R v ∈ G.H.toSG.L := restr_mem_L hvL
  have hlio : G.LIO L.σ (.inr (G.peA k)) p q w (restr R v) := by
    refine ⟨fun i hie hiv => ?_, hio'⟩
    have hn : ¬ ∃ j ∈ (xop E.toExpOps G k).G.H.I, renφ R k j = i.1 := by
      rintro ⟨j, hj, hji⟩
      rcases mem_act_of_renφ (R := R) hj (hji ▸ i.2) with h | h
      · exact hie (hji ▸ h)
      · exact hiv (hji ▸ h)
    have := hoff ⟨i.1, (hw_le R).1 i.2⟩ hn
    rw [lift_apply_mem w i.2] at this
    exact this.symm
  refine ⟨hv1, hw, ?_, hlio⟩
  exact (G.lemma_7_4_1 L.σ (G.pe_mem k) hw.1 hrL hlio).1 hw

/-- `μ_e(v) ⊔ (w ⊔ 1^inv)(I' − I_e)` for the word `v = μ_act⁻¹(w'(I_act)) ⊔ 1^int` is
`w' ⊔ 1^inv` when `w`, `w'` agree off `I_act` -/
theorem paste_mkWord (k : Fin G.nPE) {u v : G.W}
    (hoff : ∀ i : G.H.I, i.1 ∉ (G.peA k).ext → i.1 ∉ (G.peA k).inst.val → u i = v i) (p : Bool) :
    (ren R k).paste (lift R u) ((E.obj (G.peA k).inst.obj).mkWord (G.peA k).op
      (E.ofI (G.peA k).inst.obj (G.peA k).op (G.pull (G.peA k) v, p)).1) = lift R v := by
  have hm := G.peA_HWLE k
  funext i
  by_cases hex : ∃ j ∈ (xop E.toExpOps G k).G.H.I, renφ R k j = i.1
  · obtain ⟨j, hj, hji⟩ := hex
    have hi : i = ⟨(ren R k).φ j, (ren R k).mem j hj⟩ := Subtype.ext hji.symm
    subst hi
    have e1 : (ren R k).paste (lift R u) ((E.obj (G.peA k).inst.obj).mkWord (G.peA k).op
        (E.ofI (G.peA k).inst.obj (G.peA k).op (G.pull (G.peA k) v, p)).1)
        ⟨(ren R k).φ j, (ren R k).mem j hj⟩ =
        (E.obj (G.peA k).inst.obj).mkWord (G.peA k).op
        (E.ofI (G.peA k).inst.obj (G.peA k).op (G.pull (G.peA k) v, p)).1 ⟨j, hj⟩ :=
      HW.Ren.lift_apply (ren R k) _ _ hj
    refine e1.trans ?_
    have e2 : lift R v ⟨(ren R k).φ j, (ren R k).mem j hj⟩ = G.ext' v (renφ R k j) := rfl
    refine Eq.trans ?_ e2.symm
    simp only [Obj.mkWord]
    split_ifs with h1 h2
    · have h : j ∈ (xop E.toExpOps G k).ext := h1
      show G.ext' v ((G.peA k).ν j) = G.ext' v (renφ R k j)
      rw [renφ_ext R h]
    · have h : j ∈ (xop E.toExpOps G k).val := by rw [xop_val]; exact h2
      show G.ext' v ((G.peA k).inst.μ j) = G.ext' v (renφ R k j)
      rw [renφ_val R h]
    · have h : j ∈ Iint E.toExpOps G k := ⟨hj, h1, by rw [xop_val]; exact h2⟩
      rw [renφ_int R h]
      simp [Graph.ext', R.not_mem k j h]
  · refine (HW.Ren.paste_of_not (r := ren R k) _ _ (i := i) hex).trans ?_
    by_cases hi : i.1 ∈ G.H.I
    · rw [lift_apply_mem _ hi, lift_apply_mem _ hi]
      refine hoff ⟨i.1, hi⟩ (fun h => hex (renφ_of_mem_act (.inl h)))
        (fun h => hex (renφ_of_mem_act (.inr h)))
    · rw [lift_apply_not _ hi, lift_apply_not _ hi]

/-- **Entry into a copy of `op_e^exp`**: a step of `G` along the generic edge `(p, q, e)` of an
edge of positive degree gives a computation of `G^exp` between `(w ⊔ 1^inv, ·)` and
`(w' ⊔ 1^inv, ·)` (uses (g) for the object of `inst_e`). -/
theorem entry {k : Fin G.nPE}
    (hsf : (xop E.toExpOps G k).s ≠ (xop E.toExpOps G k).f ∨ G.peT k = G.peH k)
    (hfa : E.FaithfulAt (G.peA k).inst.obj) {w w' : G.W} (hwL : w ∈ G.H.toSG.L) {p q : Bool}
    (h : G.LIOp L.σ (G.peA k) p q w w') :
    Relation.ReflTransGen ((graph R).GStep (σ0 ι α)) (lift R w, .inl ((peE k).pick p))
      (lift R w', .inl ((peE k).pick q)) := by
  set Y := E.obj (G.peA k).inst.obj
  set c := E.ofI (G.peA k).inst.obj (G.peA k).op (G.pull (G.peA k) w, p)
  set c' := E.ofI (G.peA k).inst.obj (G.peA k).op (G.pull (G.peA k) w', q)
  have hio : Y.IO (σ0 ι α) (G.peA k).op c c' := (hfa.IO_iff _ c c').2 h.2
  have hr := (Y.IO_iff_REACH (σ0 ι α) (Y.IO_nd1 (σ0 ι α) hio).1 (Y.IO_nd1 (σ0 ι α) hio).2).1 hio
  rw [Graph.mem_REACH_iff] at hr
  have := lemma_8_9_1 R hr.2 (lift_mem_L hwL)
  have e1 : (ren R k).paste (lift R w) (Y.mkWord (G.peA k).op c.1) = lift R w :=
    paste_mkWord k (fun _ _ _ => rfl) p
  have e2 : (ren R k).paste (lift R w) (Y.mkWord (G.peA k).op c'.1) = lift R w' :=
    paste_mkWord k h.1 q
  simp only [Obj.cfg] at this
  rw [e1, e2, st_obj R, st_obj R, π_xst R hsf, π_xst R hsf] at this
  exact this

/-! ### Computations of `G^exp` (parts (a) and (b)) -/

variable (R) in
/-- a computation of `G^exp` given by `ℕ`-indexed configurations and generic edges, valid for the
first `N` steps -/
def IsRun (N : ℕ) (c : ℕ → (graph R).W × St E.toExpOps G)
    (e : ℕ → Edge0 (hw R) (St E.toExpOps G)) (p q : ℕ → Bool) : Prop :=
  ∀ j < N, e j ∈ (graph R).E ∧ (c j).2 = (e j).pick (p j) ∧ (c (j + 1)).2 = (e j).pick (q j) ∧
    (graph R).IOl (σ0 ι α) (e j).lab (p j) (q j) (c j).1 (c (j + 1)).1

variable (R) in
/-- the edge `e'` of `G^exp` lies over the edge `e` of `G`: `e'` is the proper edge built from `e`,
or an expanded edge of `e` -/
def Over (e : Edge L.O L.d G.H S) (e' : Edge0 (hw R) (St E.toExpOps G)) : Prop :=
  (∃ a, e.lab = .inl a ∧ e' = ⟨.inl e.tail, .inl e.head, .inl ((liftR R).act a)⟩) ∨
    ∃ k, e = peE k ∧ e' ∈ expE R k

theorem LIO0_liftR_lift {a : SGAction G.H.toSG} {p q : Bool} {w : G.W} {v : (graph R).W}
    (h : (graph R).LIO0 ((liftR R).act a) p q (lift R w) v) : v = lift R (restr R v) := by
  cases p <;> cases q <;> simp only [Graph.LIO0] at h
  · rw [← h, restr_lift]
  · have e1 : v = lift R (a.trans w) := h.2.trans (liftR_trans_lift a w)
    rw [e1, restr_lift]
  · have e1 : v = lift R (a.inv.trans w) := h.2.trans (liftR_inv_trans_lift a w)
    rw [e1, restr_lift]
  · rw [← h, restr_lift]

theorem LIO0_mem_L {O' : Type*} {d' : O' → Iface ι α} {T : Type} {G' : Graph O' d' T}
    {b : SGAction G'.H.toSG} {p q : Bool} {v v' : G'.W} (h : G'.LIO0 b p q v v')
    (hv : v ∈ G'.H.toSG.L) : v' ∈ G'.H.toSG.L := by
  cases p <;> cases q <;> simp only [Graph.LIO0] at h
  · exact h ▸ hv
  · rw [h.2]; exact b.trans_mem hv
  · rw [h.2]; exact b.inv.trans_mem hv
  · exact h ▸ hv

/-- **The first segment** of a computation of `G^exp` that starts at `(w ⊔ 1^inv, t)` with
`w ∈ GL_G` and returns to a proper state for the first time after `r` steps: it lies over one edge
`e₀` of `G` and gives the step of `G` along a generic edge `(p₀, q₀, e₀)`. -/
theorem segment (hsf : ∀ k, (xop E.toExpOps G k).s ≠ (xop E.toExpOps G k).f ∨ G.peT k = G.peH k)
    (hfa : ∀ k, E.FaithfulAt (G.peA k).inst.obj) (hex : G.ExtExact)
    {N : ℕ} {c : ℕ → (graph R).W × St E.toExpOps G} {e : ℕ → Edge0 (hw R) (St E.toExpOps G)}
    {p q : ℕ → Bool} (hrun : IsRun R N c e p q) {w : G.W} {s : S} (hw : w ∈ G.GL L.σ)
    (h0 : c 0 = (lift R w, .inl s)) {r : ℕ} (hr0 : 0 < r) (hrN : r ≤ N) {s₁ : S}
    (hr : (c r).2 = .inl s₁) (hin : ∀ j, 0 < j → j < r → ∀ t, (c j).2 ≠ .inl t) :
    ∃ e₀ ∈ G.E, ∃ p₀ q₀ : Bool, s = e₀.pick p₀ ∧ s₁ = e₀.pick q₀ ∧
      (c r).1 = lift R (restr R (c r).1) ∧ G.IOl L.σ e₀.lab p₀ q₀ w (restr R (c r).1) ∧
      ∀ j < r, Over R e₀ (e j) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hvL : (c (r' + 1)).1 ∈ (graph R).H.toSG.L := by
    have := (hrun r' (by omega)).2.2.2.2.1
    rw [Graph.GL_zero] at this
    exact this
  obtain ⟨hE0, ht0, hh0, hio0⟩ := hrun 0 (by omega)
  have ht0' : Sum.inl s = (e 0).pick (p 0) := by rw [← ht0, h0]
  rcases (mem_E_iff R).1 hE0 with ⟨t, h, a, he, he0⟩ | ⟨k, x, hx, he0⟩
  · -- a proper edge: the segment has one step
    have hr1 : r' = 0 := by
      by_contra hne
      have h1 := hin 1 one_pos (by omega)
      rw [hh0, he0] at h1
      cases hq : q 0 <;> rw [hq] at h1
      · exact h1 t rfl
      · exact h1 h rfl
    subst hr1
    have hl' : (graph R).LIO0 ((liftR R).act a) (p 0) (q 0) (lift R w) (c 1).1 := by
      have := hio0.2.2
      rw [he0, h0] at this
      exact this
    have hv := LIO0_liftR_lift hl'
    have hG : G.LIO0 a (p 0) (q 0) w (restr R (c 1).1) := by
      rw [hv] at hl'
      exact liftR_LIO0.1 hl'
    refine ⟨⟨t, h, .inl a⟩, he, p 0, q 0, ?_, ?_, hv, ⟨hw, ?_, hG⟩, fun j hj => ?_⟩
    · rw [he0] at ht0'
      cases hp : p 0 <;> rw [hp] at ht0' <;> exact Sum.inl.inj ht0'
    · rw [hh0, he0] at hr
      cases hq : q 0 <;> rw [hq] at hr <;> exact (Sum.inl.inj hr).symm
    · exact (G.lemma_7_4_1 L.σ he hw.1 (restr_mem_L hvL) hG).1 hw
    · obtain rfl : j = 0 := by omega
      exact .inl ⟨a, rfl, he0⟩
  · -- an expanded edge of the `k`-th edge of positive degree
    have hexk : (G.peA k).ExtExact G.H := hex _ (G.pe_mem k) _ rfl
    have hπ0 : π k (x.pick (p 0)) = .inl s := by
      rw [← expEdge_pick, ← he0]; exact ht0'.symm
    obtain ⟨p₀, hq₀s, hs⟩ := exists_xst R (hsf k) hπ0
    have hstart := pull_lift_mem_ND1 (R := R) (hfa k) hexk hw
    have key : ∀ j ≤ r' + 1, ∃ qj : (xop E.toExpOps G k).S, π k qj = (c j).2 ∧
        (j = 0 → qj = x.pick (p 0)) ∧
        (((ren R k).pull (lift R w), x.pick (p 0)), ((ren R k).pull (c j).1, qj)) ∈
          (xop E.toExpOps G k).G.REACH (σ0 ι α) ∧
        (∀ i : (graph R).H.I, (¬ ∃ j' ∈ (xop E.toExpOps G k).G.H.I, renφ R k j' = i.1) →
          (c j).1 i = lift R w i) ∧
        ∀ j' < j, e j' ∈ expE R k := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨x.pick (p 0), by rw [hπ0, h0], fun _ => rfl, ?_, fun i _ => by rw [h0],
          fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
        rw [h0]
        exact Graph.REACH_refl _ _ (by rw [Graph.GL_zero]; exact hstart.1)
      | succ j ih =>
        intro hj
        obtain ⟨qj, hπj, hq0, hreach, hoff, hprev⟩ := ih (by omega)
        obtain ⟨hEj, htj, hhj, hioj⟩ := hrun j (by omega)
        obtain ⟨x', hx', hxe, hxp⟩ : ∃ x' ∈ (xop E.toExpOps G k).G.E, e j = expEdge R k x' ∧
            x'.pick (p j) = qj := by
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · exact ⟨x, hx, he0, (hq0 rfl).symm⟩
          · have hnot : ¬ (qj = (xop E.toExpOps G k).s ∨ qj = (xop E.toExpOps G k).f) := by
              rw [← π_eq_inl_iff, hπj]
              rintro ⟨t, ht⟩
              exact hin j hjpos (by omega) t ht
            push Not at hnot
            have hcj : (c j).2 = .inr ⟨k, qj, hnot.1, hnot.2⟩ := by
              rw [← hπj, π_of_ne hnot.1 hnot.2]
            obtain ⟨x', hx', hxe⟩ := edge_of_inr R hEj (k := k) (q := ⟨qj, hnot.1, hnot.2⟩) (by
              rw [htj] at hcj
              cases hp : p j
              · rw [hp] at hcj; exact .inl hcj
              · rw [hp] at hcj; exact .inr hcj)
            refine ⟨x', hx', hxe, π_injOn hnot.1 hnot.2 ?_ |>.symm⟩
            rw [hπj, htj, hxe, expEdge_pick]
        obtain ⟨b, hb⟩ := Graph.lab_inl_of_degree_zero (xop E.toExpOps G k).G x'
        have hl0 : (graph R).LIO0 ((ren R k).act b) (p j) (q j) (c j).1 (c (j + 1)).1 := by
          have := hioj.2.2
          rw [hxe, expEdge_lab R hb] at this
          exact this
        have hl1 := lemma_8_9_2_step R hl0
        have hgl := (Graph.REACH_gl _ _ hreach).2
        rw [Graph.GL_zero] at hgl
        have hgl' := LIO0_mem_L hl1 hgl
        refine ⟨x'.pick (q j), ?_, fun h => absurd h (Nat.succ_ne_zero j), ?_, fun i hi => ?_,
          fun j' hj' => ?_⟩
        · rw [hhj, hxe, expEdge_pick]
        · refine Graph.REACH_trans _ _ hreach ((Graph.mem_REACH_iff _ _).2 ⟨?_, .single ?_⟩)
          · rw [Graph.GL_zero]; exact hgl
          · refine ⟨x', hx', p j, q j, hxp.symm, rfl, ?_, ?_, ?_⟩
            · rw [Graph.GL_zero]; exact hgl
            · rw [Graph.GL_zero]; exact hgl'
            · show (xop E.toExpOps G k).G.LIO (σ0 ι α) x'.lab _ _ _ _
              rw [hb]
              exact hl1
        · exact (lemma_8_9_2_off R hl0 hi).trans (hoff i hi)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
          · exact hprev j' hj'
          · exact ⟨x', hx', hxe.symm⟩
    obtain ⟨qr, hπr, -, hreach, hoff, hall⟩ := key (r' + 1) le_rfl
    rw [hr] at hπr
    obtain ⟨p₁, hqr, hs₁⟩ := exists_xst R (hsf k) hπr
    rw [hq₀s, hqr] at hreach
    obtain ⟨hv, hio⟩ := exit (hfa k) hexk hw hvL hreach hoff
    exact ⟨peE k, G.pe_mem k, p₀, p₁, hs, hs₁, hv, hio, fun j hj => .inr ⟨k, rfl, hall j hj⟩⟩

/-- `0, r + b 0, r + b 1, …` -/
def shiftB (r : ℕ) (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => r + b i

/-- **Generic reductions** (CW23, before Definition 8.4), for `ℕ`-indexed computations: a
computation of `G^exp` from `(w ⊔ 1^inv, s)` with `w ∈ GL_G` to a proper state is cut at its visits
to proper states (the positions `b i`); each segment lies over one edge of `G` and gives the step of
a computation `δ'` of `G` along a generic edge of it. -/
theorem reduce (hsf : ∀ k, (xop E.toExpOps G k).s ≠ (xop E.toExpOps G k).f ∨ G.peT k = G.peH k)
    (hfa : ∀ k, E.FaithfulAt (G.peA k).inst.obj) (hex : G.ExtExact) :
    ∀ (N : ℕ) (c : ℕ → (graph R).W × St E.toExpOps G) (e : ℕ → Edge0 (hw R) (St E.toExpOps G))
      (p q : ℕ → Bool), IsRun R N c e p q → ∀ (w : G.W) (s : S), w ∈ G.GL L.σ →
      c 0 = (lift R w, .inl s) → ∀ s' : S, (c N).2 = .inl s' →
    ∃ (t : ℕ) (δ' : G.GComp L.σ t) (b : ℕ → ℕ), b 0 = 0 ∧ b t = N ∧ (∀ i < t, b i < b (i + 1)) ∧
      (∀ i : Fin (t + 1), c (b i) = (lift R (δ'.c i).1, .inl (δ'.c i).2)) ∧
      (∀ j ≤ N, (∀ i ≤ t, b i ≠ j) → ∀ s, (c j).2 ≠ .inl s) ∧
      ∀ i : Fin t, ∀ j, b i ≤ j → j < b (i.1 + 1) → Over R (δ'.e i) (e j) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c e p q hrun w s hw h0 s' hN
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · refine ⟨0, ⟨fun _ => (w, s), fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hw⟩, fun _ => 0,
      rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ => h0, fun j hj hb => ?_,
      fun i => i.elim0⟩
    exact (hb 0 le_rfl (by show 0 = j; omega)).elim
  classical
  have hex' : ∃ r, 0 < r ∧ r ≤ N ∧ ∃ t, (c r).2 = .inl t := ⟨N, hNpos, le_rfl, s', hN⟩
  obtain ⟨hr0, hrN, s₁, hs₁⟩ := Nat.find_spec hex'
  have hmin : ∀ j, 0 < j → j < Nat.find hex' → ∀ t, (c j).2 ≠ .inl t := fun j hj hjr t ht =>
    Nat.find_min hex' hjr ⟨hj, by omega, t, ht⟩
  set r := Nat.find hex'
  obtain ⟨e₀, he₀, p₀, q₀, hs, hs₁', hv, hio, hover⟩ :=
    segment hsf hfa hex hrun hw h0 hr0 hrN hs₁ hmin
  have hcr : c r = (lift R (restr R (c r).1), .inl s₁) := Prod.ext hv hs₁
  have hrun' : IsRun R (N - r) (fun j => c (j + r)) (fun j => e (j + r)) (fun j => p (j + r))
      (fun j => q (j + r)) := fun j hj => by
    have := hrun (j + r) (by omega)
    rw [show j + r + 1 = j + 1 + r by omega] at this
    exact this
  obtain ⟨t, δ'', b, hb0, hbt, hbm, hbc, hbin, hbo⟩ := ih (N - r) (by omega) _ _ _ _ hrun'
    (restr R (c r).1) s₁ hio.2.1 (by show c (0 + r) = _; rw [zero_add]; exact hcr) s'
    (by show (c (N - r + r)).2 = _; rw [Nat.sub_add_cancel hrN]; exact hN)
  have hd0 : δ''.c 0 = (restr R (c r).1, s₁) := by
    have h1 := hbc 0
    simp only [Fin.val_zero, hb0, zero_add] at h1
    rw [hcr] at h1
    exact Prod.ext (lift_injective (Prod.mk.inj h1).1).symm (Sum.inl.inj (Prod.mk.inj h1).2).symm
  refine ⟨t + 1, Graph.GComp.cons L.σ G δ'' (w, s) e₀ p₀ q₀ he₀ hs (by rw [hd0]; exact hs₁')
    (by rw [hd0]; exact hio), shiftB r b, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show r + b t = N
    omega
  · intro i hi
    rcases i with _ | i
    · show 0 < r + b 0
      omega
    · show r + b i < r + b (i + 1)
      have := hbm i (by omega)
      omega
  · refine Fin.cases ?_ (fun i => ?_)
    · simp only [Fin.val_zero, Graph.GComp.cons, Fin.cons_zero]
      exact h0
    · simp only [Fin.val_succ, Graph.GComp.cons, Fin.cons_succ]
      exact (congrArg c (show shiftB r b (↑i + 1) = b ↑i + r from Nat.add_comm _ _)).trans (hbc i)
  · intro j hj hb s₂
    by_cases hjr : j < r
    · have hj0 : j ≠ 0 := fun h => hb 0 (Nat.zero_le _) (by rw [h]; rfl)
      exact hmin j (by omega) hjr s₂
    · have hb' : ∀ i ≤ t, b i ≠ j - r := fun i hi h =>
        hb (i + 1) (by omega) (show r + b i = j by omega)
      have := hbin (j - r) (by omega) hb' s₂
      intro hcj
      refine this ?_
      show (c (j - r + r)).2 = _
      rw [Nat.sub_add_cancel (not_lt.1 hjr)]
      exact hcj
  · refine Fin.cases ?_ (fun i => ?_)
    · intro j hj hj'
      have hjr : j < r := by
        change j < r + b 0 at hj'
        omega
      simp only [Graph.GComp.cons, Fin.cons_zero]
      exact hover j hjr
    · intro j hj hj'
      change r + b ↑i ≤ j at hj
      change j < r + b (↑i + 1) at hj'
      have := hbo i (j - r) (by omega) (by omega)
      simp only [Graph.GComp.cons, Fin.cons_succ]
      have e1 : e (j - r + r) = e j := congrArg e (by omega)
      rw [← e1]
      exact this

theorem isRun_of_GComp {n : ℕ} (δ : (graph R).GComp (σ0 ι α) (n + 1)) :
    IsRun R (n + 1) (fun j => δ.c ⟨min j (n + 1), by omega⟩) (fun j => δ.e ⟨min j n, by omega⟩)
      (fun j => δ.p ⟨min j n, by omega⟩) (fun j => δ.q ⟨min j n, by omega⟩) := by
  intro j hj
  have e1 : (⟨min j n, by omega⟩ : Fin (n + 1)) = ⟨j, hj⟩ := Fin.ext (by simp; omega)
  have e2 : (⟨min j (n + 1), by omega⟩ : Fin (n + 2)) = (⟨j, hj⟩ : Fin (n + 1)).castSucc :=
    Fin.ext (by simp; omega)
  have e3 : (⟨min (j + 1) (n + 1), by omega⟩ : Fin (n + 2)) = (⟨j, hj⟩ : Fin (n + 1)).succ :=
    Fin.ext (by simp; omega)
  simp only [e1, e2, e3]
  exact ⟨δ.mem _, δ.tail _, δ.head _, δ.io _⟩

theorem _root_.SMachineEmulation.SStar.Graph.GComp.gl_all {O' : Type*} {d' : O' → Iface ι α}
    {T : Type} {G' : Graph O' d' T} {σ' : ∀ o, Sem (d' o)} {n : ℕ} (δ : G'.GComp σ' n)
    (i : Fin (n + 1)) : (δ.c i).1 ∈ G'.GL σ' := by
  cases i using Fin.cases with
  | zero => exact δ.gl
  | succ j => exact (δ.io j).2.1

theorem strict_of_succ {b : ℕ → ℕ} {t : ℕ} (h : ∀ i < t, b i < b (i + 1)) :
    ∀ i j, i < j → j ≤ t → b i < b j := by
  intro i j hij hjt
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h' | rfl
    · exact (ih h' (by omega)).trans (h j (by omega))
    · exact h i (by omega)

variable (R) in
/-- `δ'` is a **generic reduction** of `δ` (CW23, before Definition 8.4): the computation `δ` of
`G^exp` visits proper states exactly at the positions `b i`, where its configurations are those of
`δ'` (`(w ⊔ 1^inv, s)` for the configuration `(w, s)` of `δ'`), and the edges of `δ` between `b i`
and `b (i + 1)` lie over the edge of the `i`-th step of `δ'` (the proper edge built from it, or
expanded edges of it). -/
def IsGenRed {N t : ℕ} (δ : (graph R).GComp (σ0 ι α) N) (δ' : G.GComp L.σ t) : Prop :=
  ∃ b : Fin (t + 1) → Fin (N + 1), StrictMono b ∧ b 0 = 0 ∧ b (Fin.last t) = Fin.last N ∧
    (∀ i, δ.c (b i) = (lift R (δ'.c i).1, .inl (δ'.c i).2)) ∧
    (∀ j, (∀ i, b i ≠ j) → ∀ s, (δ.c j).2 ≠ .inl s) ∧
    ∀ (i : Fin t) (j : Fin N), b i.castSucc ≤ j.castSucc → j.castSucc < b i.succ →
      Over R (δ'.e i) (δ.e j)

/-- **Theorem 8.10 (b)** (CW23): a computation `δ` of `G^exp` between `(w ⊔ 1^inv, s)` and
`(w' ⊔ 1^inv, s')` with `w ∈ GL_G` and `s, s' ∈ S_G` has a generic reduction `δ'` that is a
computation of `G` between `(w, s)` and `(w', s')`. -/
theorem theorem_8_10_b
    (hsf : ∀ k, (xop E.toExpOps G k).s ≠ (xop E.toExpOps G k).f ∨ G.peT k = G.peH k)
    (hfa : ∀ k, E.FaithfulAt (G.peA k).inst.obj) (hex : G.ExtExact) {N : ℕ}
    (δ : (graph R).GComp (σ0 ι α) N) {w w' : G.W} {s s' : S} (hw : w ∈ G.GL L.σ)
    (h0 : δ.c 0 = (lift R w, .inl s)) (hN : δ.c (Fin.last N) = (lift R w', .inl s')) :
    ∃ t, ∃ δ' : G.GComp L.σ t, δ'.c 0 = (w, s) ∧ δ'.c (Fin.last t) = (w', s') ∧
      IsGenRed R δ δ' := by
  rcases N with _ | n
  · have hww : (lift R w, (Sum.inl s : St E.toExpOps G)) = (lift R w', .inl s') := h0.symm.trans hN
    obtain ⟨h1, h2⟩ := Prod.mk.inj hww
    refine ⟨0, ⟨fun _ => (w, s), fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hw⟩, rfl, ?_,
      fun i => i, strictMono_id, rfl, rfl, fun i => ?_, fun j hj => (hj j rfl).elim,
      fun i => i.elim0⟩
    · show (w, s) = (w', s')
      rw [lift_injective h1, Sum.inl.inj h2]
    · rw [Fin.fin_one_eq_zero i]
      exact h0
  · have hcj : ∀ j (hj : j < n + 2), δ.c ⟨min j (n + 1), by omega⟩ = δ.c ⟨j, hj⟩ :=
      fun j hj => congrArg δ.c (Fin.ext (by simp; omega))
    obtain ⟨t, δ', b, hb0, hbt, hbm, hbc, hbin, hbo⟩ := reduce hsf hfa hex (n + 1) _ _ _ _
      (isRun_of_GComp δ) w s hw ((hcj 0 (by omega)).trans h0) s'
      (by rw [hcj (n + 1) (by omega)]; exact congrArg Prod.snd hN)
    have hbN : ∀ i : Fin (t + 1), b i < n + 2 := fun i => by
      rcases Nat.lt_or_ge (i : ℕ) t with h | h
      · have := strict_of_succ hbm i t h le_rfl
        omega
      · have : (i : ℕ) = t := by omega
        rw [this]
        omega
    have hc0 : δ'.c 0 = (w, s) := by
      have h1 := (hcj _ (hbN 0)).symm.trans (hbc 0)
      have e0 : (⟨b ((0 : Fin (t + 1)) : ℕ), hbN 0⟩ : Fin (n + 2)) = 0 := Fin.ext (by simp [hb0])
      rw [e0, h0] at h1
      exact Prod.ext (lift_injective (Prod.mk.inj h1).1).symm (Sum.inl.inj (Prod.mk.inj h1).2).symm
    have hcl : δ'.c (Fin.last t) = (w', s') := by
      have h1 := (hcj _ (hbN (Fin.last t))).symm.trans (hbc (Fin.last t))
      have e1 : (⟨b (Fin.last t), hbN (Fin.last t)⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
        Fin.ext (by simp [hbt])
      rw [e1, hN] at h1
      exact Prod.ext (lift_injective (Prod.mk.inj h1).1).symm (Sum.inl.inj (Prod.mk.inj h1).2).symm
    refine ⟨t, δ', hc0, hcl, fun i => ⟨b i, hbN i⟩, fun i j hij => ?_, Fin.ext hb0,
      Fin.ext (by simp [hbt]), fun i => (hcj _ (hbN i)).symm.trans (hbc i), fun j hj s₂ => ?_,
      fun i j h1 h2 => ?_⟩
    · exact Fin.lt_def.2 (strict_of_succ hbm i j hij (by omega))
    · have := hbin j (by omega) (fun i hi h => hj ⟨i, by omega⟩ (Fin.ext h)) s₂
      rwa [hcj j j.2] at this
    · have h1' : b i ≤ j := h1
      have h2' : j < b (i.1 + 1) := h2
      have := hbo i j h1' h2'
      have e1 : (⟨min (j : ℕ) n, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by simp; omega)
      simp only [e1] at this
      exact this

/-- **Theorem 8.10 (b)**, reachability form: if `G^exp` reaches `(v, s')` from `(w ⊔ 1^inv, s)` with
`w ∈ GL_G` and `s, s' ∈ S_G`, then `v = w' ⊔ 1^inv` and `G` reaches `(w', s')` from `(w, s)`. -/
theorem theorem_8_10_b_REACH
    (hsf : ∀ k, (xop E.toExpOps G k).s ≠ (xop E.toExpOps G k).f ∨ G.peT k = G.peH k)
    (hfa : ∀ k, E.FaithfulAt (G.peA k).inst.obj) (hex : G.ExtExact) {w : G.W} {s s' : S}
    {v : (graph R).W} (hw : w ∈ G.GL L.σ)
    (h : ((lift R w, .inl s), (v, .inl s')) ∈ (graph R).REACH (σ0 ι α)) :
    v = lift R (restr R v) ∧ ((w, s), (restr R v, s')) ∈ G.REACH L.σ := by
  obtain ⟨N, δ, h0, hN⟩ := h
  replace h0 : δ.c 0 = (lift R w, .inl s) := h0
  replace hN : δ.c (Fin.last N) = (v, .inl s') := hN
  rcases N with _ | n
  · have hww : (lift R w, (Sum.inl s : St E.toExpOps G)) = (v, .inl s') := h0.symm.trans hN
    obtain ⟨h1, h2⟩ := Prod.mk.inj hww
    subst h1
    rw [restr_lift, ← Sum.inl.inj h2]
    exact ⟨rfl, G.REACH_refl L.σ hw⟩
  · have hcj : ∀ j (hj : j < n + 2), δ.c ⟨min j (n + 1), by omega⟩ = δ.c ⟨j, hj⟩ :=
      fun j hj => congrArg δ.c (Fin.ext (by simp; omega))
    obtain ⟨t, δ', b, hb0, hbt, -, hbc, -, -⟩ := reduce hsf hfa hex (n + 1) _ _ _ _
      (isRun_of_GComp δ) w s hw ((hcj 0 (by omega)).trans h0) s'
      (by rw [hcj (n + 1) (by omega)]; exact congrArg Prod.snd hN)
    have h1 := hbc (Fin.last t)
    simp only [Fin.val_last, hbt] at h1
    rw [hcj (n + 1) (by omega)] at h1
    rw [show (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) from rfl, hN] at h1
    obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1
    have h2 := hbc 0
    simp only [Fin.val_zero, hb0] at h2
    rw [hcj 0 (by omega)] at h2
    rw [show (⟨0, by omega⟩ : Fin (n + 2)) = 0 from rfl, h0] at h2
    obtain ⟨h2a, h2b⟩ := Prod.mk.inj h2
    rw [h1a, restr_lift]
    refine ⟨rfl, t, δ', ?_, ?_⟩
    · show δ'.c 0 = (w, s)
      exact Prod.ext (lift_injective h2a).symm (Sum.inl.inj h2b).symm
    · show δ'.c (Fin.last t) = ((δ'.c (Fin.last t)).1, s')
      exact Prod.ext rfl (Sum.inl.inj h1b).symm

/-- **Theorem 8.10 (a)** (CW23): `REACH^{S_G}_{G^exp}` is properly `L_{H^exp}`-restricted to
`GL_G × 1^inv`: for configurations with proper states joined by a computation of `G^exp`, one word
is `w ⊔ 1^inv` with `w ∈ GL_G` iff the other is. -/
theorem theorem_8_10_a
    (hsf : ∀ k, (xop E.toExpOps G k).s ≠ (xop E.toExpOps G k).f ∨ G.peT k = G.peH k)
    (hfa : ∀ k, E.FaithfulAt (G.peA k).inst.obj) (hex : G.ExtExact)
    {c c' : (graph R).W × St E.toExpOps G} (h : (c, c') ∈ (graph R).REACH (σ0 ι α)) {s s' : S}
    (hs : c.2 = .inl s) (hs' : c'.2 = .inl s') :
    (∃ w ∈ G.GL L.σ, c.1 = lift R w) ↔ ∃ w' ∈ G.GL L.σ, c'.1 = lift R w' := by
  have key : ∀ (c c' : (graph R).W × St E.toExpOps G) (s s' : S),
      (c, c') ∈ (graph R).REACH (σ0 ι α) → c.2 = .inl s → c'.2 = .inl s' →
      (∃ w ∈ G.GL L.σ, c.1 = lift R w) → ∃ w' ∈ G.GL L.σ, c'.1 = lift R w' := by
    rintro ⟨_, _⟩ ⟨v, _⟩ s s' h rfl rfl ⟨w, hw, rfl⟩
    obtain ⟨hv, hr⟩ := theorem_8_10_b_REACH hsf hfa hex hw h
    exact ⟨_, (G.REACH_gl L.σ hr).2, hv⟩
  exact ⟨key c c' s s' h hs hs', key c' c s' s ((graph R).REACH_symm _ h) hs' hs⟩

/-- **Theorem 8.10 (c) (i)** (CW23): for a step of `G` along the generic edge `(p, q, e)` of an edge
`e` of positive degree, the words read through `μ_act` are related by `IO_{EXP(op_e)}`. -/
theorem theorem_8_10_c_1 {k : Fin G.nPE} (hfa : E.FaithfulAt (G.peA k).inst.obj) {w w' : G.W}
    {p q : Bool} (h : G.IOl L.σ (.inr (G.peA k)) p q w w') :
    (E.obj (G.peA k).inst.obj).IO (σ0 ι α) (G.peA k).op
      (E.ofI _ _ (G.pull (G.peA k) w, p)) (E.ofI _ _ (G.pull (G.peA k) w', q)) :=
  (hfa.IO_iff _ _ _).2 h.2.2.2

/-- **Theorem 8.10 (c) (ii)** (CW23): for a step of `G` along the generic edge `(p, q, e)` of an
edge `e` of positive degree from `w` to `w'`, every computation `γ` of `EXP(op_e)` between the
configurations `(μ_act⁻¹(w(I_act)) ⊔ 1^int, op_e^p)` and `(μ_act⁻¹(w'(I_act)) ⊔ 1^int, op_e^q)`
gives a computation of `G^exp` of the same length through the configurations
`(μ_e(γ_j) ⊔ (w ⊔ 1^inv)(I^exp − I_e), π_e(·))`, from `(w ⊔ 1^inv, ·)` to `(w' ⊔ 1^inv, ·)`. -/
theorem theorem_8_10_c_2 {k : Fin G.nPE}
    (hsf : (xop E.toExpOps G k).s ≠ (xop E.toExpOps G k).f ∨ G.peT k = G.peH k) {w w' : G.W}
    (hwL : w ∈ G.H.toSG.L) {p q : Bool} (h : G.LIOp L.σ (G.peA k) p q w w') {n : ℕ}
    (γ : (xop E.toExpOps G k).G.GComp (σ0 ι α) n)
    (hγ0 : γ.c 0 = (E.obj (G.peA k).inst.obj).cfg (G.peA k).op
      (E.ofI _ _ (G.pull (G.peA k) w, p)))
    (hγn : γ.c (Fin.last n) = (E.obj (G.peA k).inst.obj).cfg (G.peA k).op
      (E.ofI _ _ (G.pull (G.peA k) w', q))) :
    ∃ γ' : (graph R).GComp (σ0 ι α) n,
      (∀ j, γ'.c j = ((ren R k).paste (lift R w) (γ.c j).1, π k (γ.c j).2)) ∧
      γ'.c 0 = (lift R w, .inl ((peE k).pick p)) ∧
      γ'.c (Fin.last n) = (lift R w', .inl ((peE k).pick q)) := by
  have hL : ∀ j, (γ.c j).1 ∈ (xop E.toExpOps G k).G.H.toSG.L := fun j => by
    have := γ.gl_all j
    rwa [Graph.GL_zero] at this
  have hlio : ∀ j, (graph R).LIO (σ0 ι α) (expEdge R k (γ.e j)).lab (γ.p j) (γ.q j)
      ((ren R k).paste (lift R w) (γ.c j.castSucc).1) ((ren R k).paste (lift R w) (γ.c j.succ).1) := by
    intro j
    obtain ⟨b, hb⟩ := Graph.lab_inl_of_degree_zero (xop E.toExpOps G k).G (γ.e j)
    have h1 := (γ.io j).2.2
    rw [hb] at h1
    rw [expEdge_lab R hb]
    exact lemma_8_9_1_step R h1 (lift R w)
  refine ⟨⟨fun j => ((ren R k).paste (lift R w) (γ.c j).1, π k (γ.c j).2),
    fun j => expEdge R k (γ.e j), γ.p, γ.q,
    fun j => (mem_E_iff R).2 (.inr ⟨k, _, γ.mem j, rfl⟩),
    fun j => by simp only; rw [γ.tail j]; exact (expEdge_pick (R := R) k _ _).symm,
    fun j => by simp only; rw [γ.head j]; exact (expEdge_pick (R := R) k _ _).symm,
    fun j => ⟨by rw [Graph.GL_zero]; exact HW.Ren.paste_mem_L (lift_mem_L hwL) (hL _),
      by rw [Graph.GL_zero]; exact HW.Ren.paste_mem_L (lift_mem_L hwL) (hL _), hlio j⟩,
    by rw [Graph.GL_zero]; exact HW.Ren.paste_mem_L (lift_mem_L hwL) (hL _)⟩,
    fun j => rfl, ?_, ?_⟩
  · show ((ren R k).paste (lift R w) (γ.c 0).1, π k (γ.c 0).2) = _
    rw [hγ0]
    exact Prod.ext (paste_mkWord k (fun _ _ _ => rfl) p)
      ((congrArg (π k) (st_obj R k p)).trans (π_xst R hsf p))
  · show ((ren R k).paste (lift R w) (γ.c (Fin.last n)).1, π k (γ.c (Fin.last n)).2) = _
    rw [hγn]
    exact Prod.ext (paste_mkWord k h.1 q) ((congrArg (π k) (st_obj R k q)).trans (π_xst R hsf q))

/-- **Theorem 8.10 (d)** (CW23): a computation of `G` from `(w, s)` to `(w', s')` gives a
computation of `G^exp` from `(w ⊔ 1^inv, s)` to `(w' ⊔ 1^inv, s')`. -/
theorem theorem_8_10_d
    (hsf : ∀ k, (xop E.toExpOps G k).s ≠ (xop E.toExpOps G k).f ∨ G.peT k = G.peH k)
    (hfa : ∀ k, E.FaithfulAt (G.peA k).inst.obj) {c c' : G.W × S}
    (h : (c, c') ∈ G.REACH L.σ) :
    ((lift R c.1, .inl c.2), (lift R c'.1, .inl c'.2)) ∈ (graph R).REACH (σ0 ι α) := by
  rw [Graph.mem_REACH_iff] at h ⊢
  obtain ⟨hgl, hr⟩ := h
  refine ⟨by rw [Graph.GL_zero]; exact lift_mem_L hgl.1, ?_⟩
  induction hr with
  | refl => exact .refl
  | @tail c₁ c₂ _ hst ih =>
    refine ih.trans ?_
    obtain ⟨⟨et, eh, el⟩, he, p, q, ht, hh, hio⟩ := hst
    rcases el with a | a
    · refine .single ⟨⟨.inl et, .inl eh, .inl ((liftR R).act a)⟩,
        (mem_E_iff R).2 (.inl ⟨et, eh, a, he, rfl⟩), p, q, ?_, ?_, ?_, ?_, ?_⟩
      · show Sum.inl c₁.2 = _
        rw [ht]; cases p <;> rfl
      · show Sum.inl c₂.2 = _
        rw [hh]; cases q <;> rfl
      · rw [Graph.GL_zero]; exact lift_mem_L hio.1.1
      · rw [Graph.GL_zero]; exact lift_mem_L hio.2.1.1
      · exact liftR_LIO0.2 hio.2.2
    · obtain ⟨k, hkt, hkh, hka⟩ := G.exists_pe he
      subst hka
      have := entry (R := R) (hsf k) (hfa k) hio.1.1 (p := p) (q := q) hio.2.2
      have e1 : (peE k).pick p = c₁.2 := by
        rw [ht]; cases p <;> simp [peE, Edge.pick, hkt, hkh]
      have e2 : (peE k).pick q = c₂.2 := by
        rw [hh]; cases q <;> simp [peE, Edge.pick, hkt, hkh]
      rw [e1, e2] at this
      exact this

/-! ### Expanded objects (parts (e), (f) and (g)) -/

theorem ext'_lift (w : G.W) : (graph R).ext' (lift R w) = G.ext' w := by
  funext i
  by_cases hi : i ∈ (graph R).H.I
  · exact Graph.ext'_apply _ (lift R w) ⟨i, hi⟩
  · have hi' : i ∉ G.H.I := fun h => hi ((hw_le R).1 h)
    simp [Graph.ext', hi, hi']

section Obj

variable {Y : Obj L.O L.d} (RY : ∀ m, IntRen E.toExpOps (Y.op m).G)
  (hsfY : ∀ m k, (xop E.toExpOps (Y.op m).G k).s ≠ (xop E.toExpOps (Y.op m).G k).f ∨
    (Y.op m).G.peT k = (Y.op m).G.peH k)

theorem st_exp (m : Fin Y.k) (p : Bool) :
    (expObj Y RY hsfY).st m p = .inl (Y.st m p) := by
  cases p <;> rfl

theorem valOf_exp_lift (m : Fin Y.k) (w : (Y.op m).G.W) :
    (expObj Y RY hsfY).valOf m (lift (RY m) w) = Y.valOf m w := by
  funext y
  show (graph (RY m)).ext' (lift (RY m) w) y.1 = (Y.op m).G.ext' w y.1
  rw [ext'_lift]

theorem extOf_exp_lift (m : Fin Y.k) (w : (Y.op m).G.W) :
    (expObj Y RY hsfY).extOf m (lift (RY m) w) = Y.extOf m w := by
  funext y
  show (graph (RY m)).ext' (lift (RY m) w) y.1 = (Y.op m).G.ext' w y.1
  rw [ext'_lift]

theorem valOf_exp {m : Fin Y.k} {v : (graph (RY m)).W} (hv : v = lift (RY m) (restr (RY m) v)) :
    (expObj Y RY hsfY).valOf m v = Y.valOf m (restr (RY m) v) :=
  (congrArg _ hv).trans (valOf_exp_lift RY hsfY m _)

theorem extOf_exp {m : Fin Y.k} {v : (graph (RY m)).W} (hv : v = lift (RY m) (restr (RY m) v)) :
    (expObj Y RY hsfY).extOf m v = Y.extOf m (restr (RY m) v) :=
  (congrArg _ hv).trans (extOf_exp_lift RY hsfY m _)

theorem intTriv_exp_lift {m : Fin Y.k} {w : (Y.op m).G.W} (h : Y.IntTriv m w) :
    (expObj Y RY hsfY).IntTriv m (lift (RY m) w) := by
  intro i hie hiv
  by_cases hi : i.1 ∈ (Y.op m).G.H.I
  · exact (lift_apply_mem (R := RY m) w hi).trans (h ⟨i.1, hi⟩ hie hiv)
  · exact lift_apply_not (R := RY m) w hi

theorem restr_of_intTriv_exp {m : Fin Y.k} {v : (graph (RY m)).W}
    (h : (expObj Y RY hsfY).IntTriv m v) :
    v = lift (RY m) (restr (RY m) v) ∧ Y.IntTriv m (restr (RY m) v) :=
  ⟨(lift_restr fun i hi => h i (fun he => hi ((Y.op m).ext_sub he))
    (fun hv => hi ((Y.op m).val_sub hv))).symm,
    fun i hie hiv => h ⟨i.1, (hw_le (RY m)).1 i.2⟩ hie hiv⟩

theorem valEdge_exp_of (hfa : ∀ m k, E.FaithfulAt ((Y.op m).G.peA k).inst.obj)
    {v₁ v₂ : Wd α Y.val} (h : Y.ValEdge L.σ v₁ v₂) :
    (expObj Y RY hsfY).ValEdge (σ0 ι α) v₁ v₂ := by
  obtain ⟨m, c₁, c₂, ⟨hr, ⟨p, hp⟩, ⟨q, hq⟩, ht₁, ht₂⟩, rfl, rfl⟩ := h
  refine ⟨m, (lift (RY m) c₁.1, .inl c₁.2), (lift (RY m) c₂.1, .inl c₂.2),
    ⟨theorem_8_10_d (R := RY m) (hsfY m) (hfa m) hr, ⟨p, ?_⟩, ⟨q, ?_⟩,
      intTriv_exp_lift RY hsfY ht₁, intTriv_exp_lift RY hsfY ht₂⟩,
    valOf_exp_lift RY hsfY m _, valOf_exp_lift RY hsfY m _⟩
  · show Sum.inl c₁.2 = _
    rw [st_exp, hp]
  · show Sum.inl c₂.2 = _
    rw [st_exp, hq]

/-- **Theorem 8.10 (e)**, the inclusion `VAL_Obj ⊆ VAL_{EXP(Obj)}` (without `ExtExact`). -/
theorem theorem_8_10_e_sub (hfa : ∀ m k, E.FaithfulAt ((Y.op m).G.peA k).inst.obj) :
    Y.VAL L.σ ⊆ (expObj Y RY hsfY).VAL (σ0 ι α) := fun _ hv =>
  Relation.EqvGen.mono (fun _ _ h => valEdge_exp_of RY hsfY hfa h) _ _ hv

theorem valEdge_exp_to (hfa : ∀ m k, E.FaithfulAt ((Y.op m).G.peA k).inst.obj)
    (hex : ∀ m, (Y.op m).G.ExtExact) {v₁ v₂ : Wd α Y.val}
    (h : (expObj Y RY hsfY).ValEdge (σ0 ι α) v₁ v₂) (hv₁ : v₁ ∈ Y.VAL L.σ) :
    Y.ValEdge L.σ v₁ v₂ := by
  obtain ⟨m, ⟨w₁, t₁⟩, ⟨w₂, t₂⟩, ⟨hr, ⟨p, hp⟩, ⟨q, hq⟩, ht₁, ht₂⟩, rfl, rfl⟩ := h
  obtain ⟨e₁, ht₁'⟩ := restr_of_intTriv_exp RY hsfY ht₁
  obtain ⟨e₂, ht₂'⟩ := restr_of_intTriv_exp RY hsfY ht₂
  have hp' : t₁ = .inl (Y.st m p) := hp.trans (st_exp RY hsfY m p)
  have hq' : t₂ = .inl (Y.st m q) := hq.trans (st_exp RY hsfY m q)
  subst hp' hq'
  have hgl := Graph.REACH_gl _ _ hr
  rw [Graph.GL_zero] at hgl
  have hv : Y.valOf m (restr (RY m) w₁) ∈ Y.VAL L.σ := by
    rw [← valOf_exp RY hsfY e₁]; exact hv₁
  have hw₁ : restr (RY m) w₁ ∈ (Y.op m).G.GL L.σ :=
    Y.ND1_sub_GL L.σ m ⟨restr_mem_L hgl.1, hv, ht₁'⟩
  have hr' : ((lift (RY m) (restr (RY m) w₁), Sum.inl (Y.st m p)),
      (w₂, Sum.inl (Y.st m q))) ∈ (graph (RY m)).REACH (σ0 ι α) := by
    rw [← e₁]; exact hr
  obtain ⟨-, hreach⟩ := theorem_8_10_b_REACH (R := RY m) (hsfY m) (hfa m) (hex m) hw₁ hr'
  exact ⟨m, (restr (RY m) w₁, Y.st m p), (restr (RY m) w₂, Y.st m q),
    ⟨hreach, ⟨p, rfl⟩, ⟨q, rfl⟩, ht₁', ht₂'⟩, (valOf_exp RY hsfY e₁).symm,
    (valOf_exp RY hsfY e₂).symm⟩

theorem valEdge_symm {O' : Type*} {d' : O' → Iface ι α} {σ' : ∀ o, Sem (d' o)} {X : Obj O' d'}
    {v₁ v₂ : Wd α X.val} (h : X.ValEdge σ' v₁ v₂) : X.ValEdge σ' v₂ v₁ := by
  obtain ⟨m, c₁, c₂, ⟨hr, hp, hq, ht₁, ht₂⟩, e₁, e₂⟩ := h
  exact ⟨m, c₂, c₁, ⟨Graph.REACH_symm _ _ hr, hq, hp, ht₂, ht₁⟩, e₂, e₁⟩

/-- **Theorem 8.10 (e)** (CW23): `VAL_{EXP(Obj)} = VAL_Obj`, given faithful expansions of the
objects of the instances of `Obj` and exact external alphabets (`ExtExact`). -/
theorem theorem_8_10_e (hfa : ∀ m k, E.FaithfulAt ((Y.op m).G.peA k).inst.obj)
    (hex : ∀ m, (Y.op m).G.ExtExact) : (expObj Y RY hsfY).VAL (σ0 ι α) = Y.VAL L.σ := by
  refine Set.Subset.antisymm ?_ (theorem_8_10_e_sub RY hsfY hfa)
  suffices key : ∀ v₁ v₂, Relation.EqvGen ((expObj Y RY hsfY).ValEdge (σ0 ι α)) v₁ v₂ →
      (v₁ ∈ Y.VAL L.σ ↔ v₂ ∈ Y.VAL L.σ) from
    fun v hv => (key _ _ hv).1 (Relation.EqvGen.refl _)
  intro v₁ v₂ h
  induction h with
  | rel a b hab =>
    exact ⟨fun ha => Relation.EqvGen.trans _ _ _ ha
        (.rel _ _ (valEdge_exp_to RY hsfY hfa hex hab ha)),
      fun hb => Relation.EqvGen.trans _ _ _ hb
        (.rel _ _ (valEdge_exp_to RY hsfY hfa hex (valEdge_symm hab) hb))⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem lift_mem_ND1_exp (hfa : ∀ m k, E.FaithfulAt ((Y.op m).G.peA k).inst.obj) {m : Fin Y.k}
    {w : (Y.op m).G.W} (h : w ∈ Y.ND1 L.σ m) :
    lift (RY m) w ∈ (expObj Y RY hsfY).ND1 (σ0 ι α) m :=
  ⟨lift_mem_L h.1, by rw [valOf_exp_lift]; exact theorem_8_10_e_sub RY hsfY hfa h.2.1,
    intTriv_exp_lift RY hsfY h.2.2⟩

theorem mem_ND1_exp (hfa : ∀ m k, E.FaithfulAt ((Y.op m).G.peA k).inst.obj)
    (hex : ∀ m, (Y.op m).G.ExtExact) {m : Fin Y.k} {v : (graph (RY m)).W}
    (h : v ∈ (expObj Y RY hsfY).ND1 (σ0 ι α) m) :
    v = lift (RY m) (restr (RY m) v) ∧ restr (RY m) v ∈ Y.ND1 L.σ m := by
  obtain ⟨hL, hval, ht⟩ := h
  obtain ⟨e, ht'⟩ := restr_of_intTriv_exp RY hsfY ht
  refine ⟨e, restr_mem_L hL, ?_, ht'⟩
  rw [← valOf_exp RY hsfY e, ← theorem_8_10_e RY hsfY hfa hex]
  exact hval

/-- **Theorem 8.10 (f)** (CW23): `REACH^{SF_op}_{EXP(op)}` is properly `L_{H^exp_op}`-restricted to
`ND¹_op × 1^inv_op`. -/
theorem theorem_8_10_f (hfa : ∀ m k, E.FaithfulAt ((Y.op m).G.peA k).inst.obj)
    (hex : ∀ m, (Y.op m).G.ExtExact) {m : Fin Y.k}
    {c c' : (graph (RY m)).W × St E.toExpOps (Y.op m).G}
    (h : (c, c') ∈ ((expObj Y RY hsfY).op m).G.REACH (σ0 ι α))
    (hs : ∃ p, c.2 = (expObj Y RY hsfY).st m p) (hs' : ∃ q, c'.2 = (expObj Y RY hsfY).st m q) :
    (∃ w ∈ Y.ND1 L.σ m, c.1 = lift (RY m) w) ↔ ∃ w' ∈ Y.ND1 L.σ m, c'.1 = lift (RY m) w' := by
  have key : ∀ c c' : (graph (RY m)).W × St E.toExpOps (Y.op m).G,
      (c, c') ∈ ((expObj Y RY hsfY).op m).G.REACH (σ0 ι α) →
      (∃ p, c.2 = (expObj Y RY hsfY).st m p) → (∃ q, c'.2 = (expObj Y RY hsfY).st m q) →
      (∃ w ∈ Y.ND1 L.σ m, c.1 = lift (RY m) w) → ∃ w' ∈ Y.ND1 L.σ m, c'.1 = lift (RY m) w' := by
    rintro ⟨_, t⟩ ⟨v, t'⟩ h ⟨p, hp⟩ ⟨q, hq⟩ ⟨w, hw, rfl⟩
    have hp' : t = .inl (Y.st m p) := hp.trans (st_exp RY hsfY m p)
    have hq' : t' = .inl (Y.st m q) := hq.trans (st_exp RY hsfY m q)
    subst hp' hq'
    obtain ⟨hv, hr⟩ := theorem_8_10_b_REACH (R := RY m) (hsfY m) (hfa m) (hex m)
      (Y.ND1_sub_GL L.σ m hw) h
    exact ⟨_, Y.ND1_of_REACH L.σ hr ⟨p, rfl⟩ ⟨q, rfl⟩ hw, hv⟩
  exact ⟨key c c' h hs hs', key c' c (Graph.REACH_symm _ _ h) hs' hs⟩

/-- **Theorem 8.10 (g)**, the inclusion `IO_op ⊆ IO_{EXP(op)}` (without `ExtExact`). -/
theorem theorem_8_10_g_of (hfa : ∀ m k, E.FaithfulAt ((Y.op m).G.peA k).inst.obj) (m : Fin Y.k)
    {c c' : OW α (Y.op m).ext Y.val × Bool} (h : Y.IO L.σ m c c') :
    (expObj Y RY hsfY).IO (σ0 ι α) m c c' := by
  obtain ⟨w₁, w₂, ⟨hr, -, -, h₁, h₂⟩, e₁, e₂⟩ := h
  refine ⟨lift (RY m) w₁, lift (RY m) w₂, ⟨?_, ⟨c.2, rfl⟩, ⟨c'.2, rfl⟩,
    lift_mem_ND1_exp RY hsfY hfa h₁, lift_mem_ND1_exp RY hsfY hfa h₂⟩, ?_, ?_⟩
  · rw [st_exp, st_exp]
    exact theorem_8_10_d (R := RY m) (hsfY m) (hfa m) hr
  · rw [extOf_exp_lift, valOf_exp_lift]; exact e₁
  · rw [extOf_exp_lift, valOf_exp_lift]; exact e₂

/-- **Theorem 8.10 (g)** (CW23): `IO_{EXP(op)} = IO_op`, given faithful expansions of the objects
of the instances of `Obj` and exact external alphabets (`ExtExact`). -/
theorem theorem_8_10_g (hfa : ∀ m k, E.FaithfulAt ((Y.op m).G.peA k).inst.obj)
    (hex : ∀ m, (Y.op m).G.ExtExact) (m : Fin Y.k) (c c' : OW α (Y.op m).ext Y.val × Bool) :
    (expObj Y RY hsfY).IO (σ0 ι α) m c c' ↔ Y.IO L.σ m c c' := by
  refine ⟨fun h => ?_, theorem_8_10_g_of RY hsfY hfa m⟩
  obtain ⟨w₁, w₂, ⟨hr, -, -, h₁, h₂⟩, e₁, e₂⟩ := h
  obtain ⟨f₁, h₁'⟩ := mem_ND1_exp RY hsfY hfa hex h₁
  obtain ⟨f₂, h₂'⟩ := mem_ND1_exp RY hsfY hfa hex h₂
  have hr' : ((lift (RY m) (restr (RY m) w₁), Sum.inl (Y.st m c.2)),
      (w₂, Sum.inl (Y.st m c'.2))) ∈ (graph (RY m)).REACH (σ0 ι α) := by
    rw [← f₁, ← st_exp RY hsfY, ← st_exp RY hsfY]; exact hr
  obtain ⟨-, hreach⟩ := theorem_8_10_b_REACH (R := RY m) (hsfY m) (hfa m) (hex m)
    (Y.ND1_sub_GL L.σ m h₁') hr'
  refine ⟨_, _, ⟨hreach, ⟨c.2, rfl⟩, ⟨c'.2, rfl⟩, h₁', h₂'⟩, ?_, ?_⟩
  · rw [← extOf_exp RY hsfY f₁, ← valOf_exp RY hsfY f₁]; exact e₁
  · rw [← extOf_exp RY hsfY f₂, ← valOf_exp RY hsfY f₂]; exact e₂

end Obj

end Expand

/-! ### The induction over the degree -/

variable (ι α) in
/-- `EXP⁰`: the expanded operations of the objects of degree `0` are their operations. -/
noncomputable def SemExp.zero : SemExp (Level.zero ι α) where
  op (o : Obj0 ι α) m := o.op m
  ext_eq _ _ := rfl
  val_eq (o : Obj0 ι α) m := o.val_eq m
  hw_le _ _ := le_rfl
  A_eq _ _ _ _ := rfl
  ext_sub (o : Obj0 ι α) m := (o.op m).ext_sub
  val_sub (o : Obj0 ι α) m := by
    have h := (o.op m).val_sub
    rw [o.val_eq m] at h
    exact h
  k_pos (o : Obj0 ι α) := o.k_pos
  A_val (o : Obj0 ι α) := o.A_eq

/-- **Theorem 8.10 (e) and (g) at degree `0`** (CW23): `EXP⁰` is faithful. -/
theorem SemExp.zero_faithful (o : Obj0 ι α) : (SemExp.zero ι α).FaithfulAt o :=
  ⟨rfl, fun _ _ _ => Iff.rfl⟩

variable {L : Level ι α}

/-- the data used to expand an object `Y` of `L` (Definition 8.6): internal tape renaming maps for
its operations, the condition `hsf` on the states of the expanded operations, and exact external
alphabets of its actions of positive degree -/
structure ExpData (E : SemExp L) (Y : Obj L.O L.d) where
  R : ∀ m, Expand.IntRen E.toExpOps (Y.op m).G
  hsf : ∀ m k, (Expand.xop E.toExpOps (Y.op m).G k).s ≠ (Expand.xop E.toExpOps (Y.op m).G k).f ∨
    (Y.op m).G.peT k = (Y.op m).G.peH k
  hex : ∀ m, (Y.op m).G.ExtExact

/-- the level of the objects of `L` and the objects built from instances of objects of `L` that
come with expansion data -/
noncomputable def Level.expSucc (E : SemExp L) : Level ι α where
  O := L.O ⊕ Σ Y : Obj L.O L.d, ExpData E Y
  d := Sum.elim L.d (fun Z => Z.1.semIface L.σ)
  σ
    | .inl o => L.σ o
    | .inr Z => Obj.semSem L.σ Z.1

/-- **Proposition 8.7** (CW23) with semantics: the expanded operations one degree up (the objects of
`L` keep their expansions; a new object `Obj` gets the operations of `EXP(Obj)`). -/
noncomputable def SemExp.expSucc (E : SemExp L) : SemExp (L.expSucc E) where
  op
    | .inl o, m => E.op o m
    | .inr Z, m => Expand.expOp (Z.1.op m) (Z.2.R m) (Z.2.hsf m)
  ext_eq
    | .inl o, m => E.ext_eq o m
    | .inr _, _ => rfl
  val_eq
    | .inl o, m => E.val_eq o m
    | .inr Z, m => Z.1.val_eq m
  hw_le
    | .inl o, m => E.hw_le o m
    | .inr Z, m => Expand.hw_le (Z.2.R m)
  A_eq
    | .inl o, m => E.A_eq o m
    | .inr Z, m => fun _ hj => Expand.hw_A_of_mem (Z.2.R m) hj
  ext_sub
    | .inl o, m => E.ext_sub o m
    | .inr Z, m => (Z.1.op m).ext_sub
  val_sub
    | .inl o, m => E.val_sub o m
    | .inr Z, m => by
      have h := (Z.1.op m).val_sub
      rw [Z.1.val_eq m] at h
      exact h
  k_pos
    | .inl o => E.k_pos o
    | .inr Z => Z.1.k_pos
  A_val
    | .inl o => E.A_val o
    | .inr Z => (Expand.expObj Z.1 Z.2.R Z.2.hsf).A_eq

/-- **Theorem 8.10 (e) and (g)**, the induction step (CW23): if the expansions of the objects of `L`
are faithful, then so are those of the next level. -/
theorem SemExp.faithfulAt_expSucc (E : SemExp L) (hfa : ∀ o, E.FaithfulAt o) :
    ∀ o, E.expSucc.FaithfulAt o
  | .inl o => ⟨(hfa o).VAL_eq, (hfa o).IO_iff⟩
  | .inr Z => ⟨Expand.theorem_8_10_e Z.2.R Z.2.hsf (fun _ _ => hfa _) Z.2.hex,
      Expand.theorem_8_10_g Z.2.R Z.2.hsf (fun _ _ => hfa _) Z.2.hex⟩

variable (ι α) in
/-- a level with faithful expanded operations -/
structure ExpLevel where
  L : Level ι α
  E : SemExp L
  faithful : ∀ o, E.FaithfulAt o

/-- the next level with faithful expanded operations -/
noncomputable def ExpLevel.succ (X : ExpLevel ι α) : ExpLevel ι α :=
  ⟨X.L.expSucc X.E, X.E.expSucc, X.E.faithfulAt_expSucc X.faithful⟩

variable (ι α) in
/-- **Theorem 8.10 (e) and (g) at every degree** (CW23): the objects of degree at most `n` that
come with expansion data (at each degree), with their expanded operations of degree `0`, all
faithful (`VAL_{EXP(Obj)} = VAL_Obj` and `IO_{EXP(op)} = IO_op`). -/
noncomputable def EAvail : ℕ → ExpLevel ι α
  | 0 => ⟨Level.zero ι α, SemExp.zero ι α, SemExp.zero_faithful⟩
  | n + 1 => (EAvail n).succ

end SStar

end SMachineEmulation
