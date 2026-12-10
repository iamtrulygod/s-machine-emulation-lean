/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import Mathlib.Basic.Rel
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Fin.Basic

/-!
# Relations and relational algebra (CW23, Section 4)

Chornomaz–Wagner (arXiv:2304.07603), Section 4. Relations on `X` are Mathlib's `SetRel X X`
(`= Set (X × X)`), with the inverse `R.inv`, the product `R ○ S` (`SetRel.comp`, associative:
`SetRel.comp_assoc`) and the identity `SetRel.id`; reflexive, symmetric and transitive relations are
`SetRel.IsRefl`, `SetRel.IsSymm`, `SetRel.IsTrans`.

* `IsEqvRel`, `rel_comp_not_comm` (the product is not commutative), `isLeast_id` (`I_X` is the
  smallest reflexive relation);
* the powers `R^n`, `n ∈ ℤ` (`npow`, `zpow`);
* closed subsets (`IsClosedUnder`);
* the rst-closure `R*` (`rst`): the smallest equivalence relation containing `R` (`isEqvRel_rst`,
  `subset_rst`, `rst_subset`). The paper's formula `R* = ⋃_{i ∈ ℤ} R^i` is false in general
  (`rst_ne_iUnion_zpow`: the union need not be transitive); the correct formula is
  `R* = ⋃_{n ∈ ℕ} (R ∪ R⁻¹)^n` (`rst_eq_iUnion_npow`), and the paper's formula holds for symmetric
  `R` (`rst_eq_iUnion_zpow_of_isSymm`); in general `⋃_{i ∈ ℤ} R^i ⊆ R*`
  (`iUnion_zpow_subset_rst`);
* **Lemma 4.1** (`lemma_4_1`);
* for relations on `X × Y`: `X`-restrictions (`xRestrict`), proper `X`-restrictions
  (`IsProperXRestrict`, `isProperXRestrict_iff`, `isProperXRestrict_self_iff`,
  `not_isProperXRestrict`), `Y`-restrictions (`yRestrict`, `yRestrict_subset`,
  `isProperXRestrict_yRestrict_iff`), the relations `R_{y₁,y₂}` on `X` (`yRel`,
  `yRestrict_singleton`) and `R = R^Y = ⋃_{(y₁, y₂)} R_{y₁,y₂}` (`yRestrict_univ`,
  `eq_iUnion_yRestrict`).
-/

namespace SMachineEmulation.CW

open SetRel

variable {X Y : Type*}

/-- An *equivalence relation* (CW23, Section 4): reflexive, symmetric and transitive. -/
def IsEqvRel (R : SetRel X X) : Prop := R.IsRefl ∧ R.IsSymm ∧ R.IsTrans

/-- The product of relations is not commutative (CW23, Section 4). -/
theorem rel_comp_not_comm : ∃ R S : SetRel Bool Bool, R ○ S ≠ S ○ R := by
  refine ⟨{(false, true)}, {(true, true)}, fun h => ?_⟩
  have : (false, true) ∈ ({(false, true)} : SetRel Bool Bool) ○ {(true, true)} :=
    SetRel.mem_comp.2 ⟨true, rfl, rfl⟩
  rw [h] at this
  obtain ⟨b, hb, -⟩ := SetRel.mem_comp.1 this
  simp at hb

/-- The identity relation `I_X` is the smallest reflexive relation on `X` (CW23, Section 4). -/
theorem isLeast_id : IsLeast {R : SetRel X X | R.IsRefl} SetRel.id :=
  ⟨SetRel.id_subset_iff.1 subset_rfl, fun _ hR => SetRel.id_subset_iff.2 hR⟩

/-! ### Powers -/

/-- `R^n` for `n ∈ ℕ`: `R^0 = I_X` and `R^{n+1} = R ○ R^n` (CW23, Section 4). -/
def npow (R : SetRel X X) : ℕ → SetRel X X
  | 0 => SetRel.id
  | n + 1 => R ○ npow R n

/-- `R^i` for `i ∈ ℤ`: `R^{-n} = (R⁻¹)^n` (CW23, Section 4). -/
def zpow (R : SetRel X X) : ℤ → SetRel X X
  | Int.ofNat n => npow R n
  | Int.negSucc n => npow R.inv (n + 1)

variable {R S : SetRel X X}

@[simp] theorem npow_zero : npow R 0 = SetRel.id := rfl
theorem npow_succ (n : ℕ) : npow R (n + 1) = R ○ npow R n := rfl
@[simp] theorem npow_one : npow R 1 = R := SetRel.comp_id R
@[simp] theorem zpow_natCast (n : ℕ) : zpow R n = npow R n := rfl
@[simp] theorem zpow_negSucc (n : ℕ) : zpow R (Int.negSucc n) = npow R.inv (n + 1) := rfl

theorem npow_mono (h : R ⊆ S) : ∀ n, npow R n ⊆ npow S n
  | 0 => subset_rfl
  | n + 1 => SetRel.comp_subset_comp h (npow_mono h n)

/-! ### Closed subsets and the rst-closure -/

/-- `A ⊆ X` is *closed under* `R` (CW23, Section 4): for all `(x₁, x₂) ∈ R`, `x₁ ∈ A ↔ x₂ ∈ A`. -/
def IsClosedUnder (A : Set X) (R : SetRel X X) : Prop := ∀ x y, (x, y) ∈ R → (x ∈ A ↔ y ∈ A)

/-- The *rst-closure* `R* = RST R` (CW23, Section 4): the smallest equivalence relation containing
`R`. -/
def rst (R : SetRel X X) : SetRel X X := {p | Relation.EqvGen (fun a b => (a, b) ∈ R) p.1 p.2}

theorem mem_rst {x y : X} : (x, y) ∈ rst R ↔ Relation.EqvGen (fun a b => (a, b) ∈ R) x y := Iff.rfl

theorem isEqvRel_rst (R : SetRel X X) : IsEqvRel (rst R) :=
  ⟨⟨fun x => Relation.EqvGen.refl x⟩, ⟨fun _ _ h => Relation.EqvGen.symm _ _ h⟩,
    ⟨fun _ _ _ h h' => Relation.EqvGen.trans _ _ _ h h'⟩⟩

theorem subset_rst (R : SetRel X X) : R ⊆ rst R := fun ⟨x, y⟩ h => Relation.EqvGen.rel x y h

theorem rst_subset (hS : IsEqvRel S) (h : R ⊆ S) : rst R ⊆ S := by
  rintro ⟨x, y⟩ hxy
  replace hxy : Relation.EqvGen (fun a b => (a, b) ∈ R) x y := hxy
  obtain ⟨h1, h2, h3⟩ := hS
  induction hxy with
  | rel x y hr => exact h hr
  | refl x => exact S.refl x
  | symm x y _ ih => exact S.symm ih
  | trans x y z _ _ ih ih' => exact S.trans ih ih'

/-- `R*` is the smallest equivalence relation containing `R` (CW23, Section 4). -/
theorem isLeast_rst (R : SetRel X X) : IsLeast {S | IsEqvRel S ∧ R ⊆ S} (rst R) :=
  ⟨⟨isEqvRel_rst R, subset_rst R⟩, fun _ hS => rst_subset hS.1 hS.2⟩

theorem reflTransGen_iff_mem_iUnion_npow (S : SetRel X X) {x y : X} :
    Relation.ReflTransGen (fun a b => (a, b) ∈ S) x y ↔ (x, y) ∈ ⋃ n, npow S n := by
  rw [Set.mem_iUnion]
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, SetRel.mem_id.2 rfl⟩
    | head hab _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by rw [npow_succ]; exact SetRel.mem_comp.2 ⟨_, hab, hn⟩⟩
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero =>
      have : x = y := SetRel.mem_id.1 hn
      subst this; exact .refl
    | succ n ih =>
      rw [npow_succ] at hn
      obtain ⟨z, hxz, hzy⟩ := SetRel.mem_comp.1 hn
      exact .head hxz (ih hzy)

/-- `R* = ⋃_{n ∈ ℕ} (R ∪ R⁻¹)^n`: the corrected form of the formula for `R*` in CW23, Section 4. -/
theorem rst_eq_iUnion_npow (R : SetRel X X) : rst R = ⋃ n : ℕ, npow (R ∪ R.inv) n := by
  ext ⟨x, y⟩
  rw [← reflTransGen_iff_mem_iUnion_npow, mem_rst, ← Relation.reflTransGen_symmGen]
  rfl

/-- `⋃_{i ∈ ℤ} R^i ⊆ R*`. -/
theorem iUnion_zpow_subset_rst (R : SetRel X X) : ⋃ i : ℤ, zpow R i ⊆ rst R := by
  rw [rst_eq_iUnion_npow]
  intro p hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
  cases i with
  | ofNat n => exact Set.mem_iUnion.2 ⟨n, npow_mono Set.subset_union_left n hi⟩
  | negSucc n => exact Set.mem_iUnion.2 ⟨n + 1, npow_mono Set.subset_union_right (n + 1) hi⟩

/-- For symmetric `R`, `R* = ⋃_{i ∈ ℤ} R^i` (the formula of CW23, Section 4). -/
theorem rst_eq_iUnion_zpow_of_isSymm (R : SetRel X X) [R.IsSymm] :
    rst R = ⋃ i : ℤ, zpow R i := by
  refine (Set.Subset.antisymm ?_ (iUnion_zpow_subset_rst R))
  rw [rst_eq_iUnion_npow, SetRel.inv_eq_self, Set.union_self]
  intro p hp
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hp
  exact Set.mem_iUnion.2 ⟨n, hn⟩

namespace Counterexample4

/-- the relation `{(0, 1), (2, 1)}` on `{0, 1, 2}` -/
def R₀ : SetRel (Fin 3) (Fin 3) := {(0, 1), (2, 1)}

theorem mem_R {x y : Fin 3} : (x, y) ∈ R₀ ↔ (x = 0 ∨ x = 2) ∧ y = 1 := by
  simp only [R₀, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  tauto

theorem not_mem_npow_one_two : ∀ n, ((1 : Fin 3), (2 : Fin 3)) ∉ npow R₀ n
  | 0 => fun h => absurd (SetRel.mem_id.1 h) (by decide)
  | n + 1 => fun h => by
    rw [npow_succ] at h
    obtain ⟨z, hz, -⟩ := SetRel.mem_comp.1 h
    have := (mem_R.1 hz).1
    revert this; decide

theorem not_mem_zpow (i : ℤ) : ((0 : Fin 3), (2 : Fin 3)) ∉ zpow R₀ i := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => exact fun h => absurd (SetRel.mem_id.1 h) (by decide)
    | succ n =>
      intro h
      change ((0 : Fin 3), (2 : Fin 3)) ∈ npow R₀ (n + 1) at h
      rw [npow_succ] at h
      obtain ⟨z, hz, hz'⟩ := SetRel.mem_comp.1 h
      rw [(mem_R.1 hz).2] at hz'
      exact not_mem_npow_one_two n hz'
  | negSucc n =>
    intro h
    rw [zpow_negSucc, npow_succ] at h
    obtain ⟨z, hz, -⟩ := SetRel.mem_comp.1 h
    have := (mem_R.1 (SetRel.mem_inv.1 hz)).2
    revert this; decide

end Counterexample4

open Counterexample4 in
/-- The formula `R* = ⋃_{i ∈ ℤ} R^i` of CW23, Section 4, is false in general: for
`R = {(0, 1), (2, 1)}` on `{0, 1, 2}`, `(0, 2) ∈ R*` but `(0, 2) ∉ R^i` for every `i ∈ ℤ`. -/
theorem rst_ne_iUnion_zpow : ∃ R : SetRel (Fin 3) (Fin 3), rst R ≠ ⋃ i : ℤ, zpow R i := by
  refine ⟨R₀, fun h => ?_⟩
  have h02 : ((0 : Fin 3), (2 : Fin 3)) ∈ rst R₀ :=
    Relation.EqvGen.trans _ 1 _ (Relation.EqvGen.rel _ _ (mem_R.2 ⟨Or.inl rfl, rfl⟩))
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (mem_R.2 ⟨Or.inr rfl, rfl⟩)))
  rw [h] at h02
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h02
  exact not_mem_zpow i hi

/-- **CW23, Lemma 4.1.** If `A ⊆ X` is closed under every `R_j`, then for `R = RST ⋃_j R_j`, `A` is
closed under `R` and is the union of the equivalence classes of `R` of its elements (a disjoint union
of equivalence classes). -/
theorem lemma_4_1 {J : Type*} (R : J → SetRel X X) (A : Set X) (hA : ∀ j, IsClosedUnder A (R j)) :
    IsClosedUnder A (rst (⋃ j, R j)) ∧ A = ⋃ a ∈ A, {x | (a, x) ∈ rst (⋃ j, R j)} := by
  have hc : IsClosedUnder A (rst (⋃ j, R j)) := by
    intro x y hxy
    replace hxy : Relation.EqvGen (fun a b => (a, b) ∈ ⋃ j, R j) x y := hxy
    induction hxy with
    | rel x y hr =>
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hr
      exact hA j x y hj
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  refine ⟨hc, Set.Subset.antisymm (fun a ha => ?_) ?_⟩
  · exact Set.mem_iUnion₂.2 ⟨a, ha, Relation.EqvGen.refl a⟩
  · intro x hx
    obtain ⟨a, ha, hax⟩ := Set.mem_iUnion₂.1 hx
    exact (hc a x hax).1 ha

/-! ### Restrictions of relations on `X × Y` -/

/-- The `X`-restriction `R|_{A₁,A₂} = {((x₁, y₁), (x₂, y₂)) ∈ R | x₁ ∈ A₁ or x₂ ∈ A₂}` (CW23,
Section 4). -/
def xRestrict (R : SetRel (X × Y) (X × Y)) (A₁ A₂ : Set X) : SetRel (X × Y) (X × Y) :=
  {p | p ∈ R ∧ (p.1.1 ∈ A₁ ∨ p.2.1 ∈ A₂)}

/-- The `X`-restriction is *proper* (CW23, Section 4): `R|_{A₁,A₂} ⊆ (A₁ × Y) × (A₂ × Y)`. -/
def IsProperXRestrict (R : SetRel (X × Y) (X × Y)) (A₁ A₂ : Set X) : Prop :=
  xRestrict R A₁ A₂ ⊆ (A₁ ×ˢ Set.univ) ×ˢ (A₂ ×ˢ Set.univ)

variable {R : SetRel (X × Y) (X × Y)} {A₁ A₂ A : Set X}

/-- `R` is properly `X`-restricted to `(A₁, A₂)` iff the disjunction can be replaced by a
conjunction in the definition of `R|_{A₁,A₂}` (CW23, Section 4). -/
theorem isProperXRestrict_iff :
    IsProperXRestrict R A₁ A₂ ↔ xRestrict R A₁ A₂ = {p | p ∈ R ∧ p.1.1 ∈ A₁ ∧ p.2.1 ∈ A₂} := by
  constructor
  · intro h
    ext p
    constructor
    · intro hp
      have := h hp
      simp only [Set.mem_prod, Set.mem_univ, and_true] at this
      exact ⟨hp.1, this⟩
    · rintro ⟨hp, h1, -⟩
      exact ⟨hp, Or.inl h1⟩
  · intro h p hp
    rw [h] at hp
    simp only [Set.mem_prod, Set.mem_univ, and_true]
    exact hp.2

/-- `R` is properly `X`-restricted to `A` iff `A × Y` is closed under `R` (CW23, Section 4). -/
theorem isProperXRestrict_self_iff : IsProperXRestrict R A A ↔ IsClosedUnder (A ×ˢ Set.univ) R := by
  constructor
  · intro h p q hpq
    simp only [Set.mem_prod, Set.mem_univ, and_true]
    constructor
    · intro hp; exact (Set.mem_prod.1 (h ⟨hpq, Or.inl hp⟩)).2.1
    · intro hq; exact (Set.mem_prod.1 (h ⟨hpq, Or.inr hq⟩)).1.1
  · rintro h ⟨p, q⟩ ⟨hpq, hor⟩
    have := h p q hpq
    simp only [Set.mem_prod, Set.mem_univ, and_true] at this ⊢
    tauto

/-- An `X`-restriction need not be proper (CW23, Section 4). -/
theorem not_isProperXRestrict :
    ∃ R : SetRel (Bool × Unit) (Bool × Unit), ¬ IsProperXRestrict R {true} {true} := by
  refine ⟨{((true, ()), (false, ()))}, fun h => ?_⟩
  have := h (show ((true, ()), (false, ())) ∈ xRestrict _ _ _ from ⟨rfl, Or.inl rfl⟩)
  simp at this

/-- The `Y`-restriction `R^{B₁,B₂} = {((x₁, y₁), (x₂, y₂)) ∈ R | y₁ ∈ B₁ and y₂ ∈ B₂}` (CW23,
Section 4). -/
def yRestrict (R : SetRel (X × Y) (X × Y)) (B₁ B₂ : Set Y) : SetRel (X × Y) (X × Y) :=
  {p | p ∈ R ∧ p.1.2 ∈ B₁ ∧ p.2.2 ∈ B₂}

variable {B₁ B₂ : Set Y}

/-- A `Y`-restriction is always proper in the sense of `X`-restrictions (CW23, Section 4):
`R^{B₁,B₂} ⊆ (X × B₁) × (X × B₂)`. -/
theorem yRestrict_subset : yRestrict R B₁ B₂ ⊆ (Set.univ ×ˢ B₁) ×ˢ (Set.univ ×ˢ B₂) := by
  rintro p ⟨-, h1, h2⟩
  simp only [Set.mem_prod, Set.mem_univ, true_and]
  exact ⟨h1, h2⟩

/-- The `X`-restriction of `R^{B₁,B₂}` to `(A₁, A₂)` is proper iff it is contained in
`(A₁ × B₁) × (A₂ × B₂)` (CW23, Section 4). -/
theorem isProperXRestrict_yRestrict_iff :
    IsProperXRestrict (yRestrict R B₁ B₂) A₁ A₂ ↔
      xRestrict (yRestrict R B₁ B₂) A₁ A₂ ⊆ (A₁ ×ˢ B₁) ×ˢ (A₂ ×ˢ B₂) := by
  constructor
  · intro h p hp
    have h' := h hp
    have h'' := yRestrict_subset hp.1
    simp only [Set.mem_prod, Set.mem_univ, and_true, true_and] at h' h'' ⊢
    tauto
  · intro h p hp
    have h' := h hp
    simp only [Set.mem_prod, Set.mem_univ, and_true] at h' ⊢
    tauto

/-- `R_{y₁,y₂} = {(x₁, x₂) | ((x₁, y₁), (x₂, y₂)) ∈ R}`, as a relation on `X` (CW23, Section 4). -/
def yRel (R : SetRel (X × Y) (X × Y)) (y₁ y₂ : Y) : SetRel X X := {p | ((p.1, y₁), (p.2, y₂)) ∈ R}

/-- `R^{{y₁},{y₂}}` is `R_{y₁,y₂}` placed at `(y₁, y₂)` (CW23, Section 4). -/
theorem yRestrict_singleton (y₁ y₂ : Y) :
    yRestrict R {y₁} {y₂} = (fun p : X × X => ((p.1, y₁), (p.2, y₂))) '' yRel R y₁ y₂ := by
  ext ⟨⟨x₁, z₁⟩, ⟨x₂, z₂⟩⟩
  constructor
  · rintro ⟨h, h1, h2⟩
    simp only [Set.mem_singleton_iff] at h1 h2
    subst h1 h2
    exact ⟨(x₁, x₂), h, rfl⟩
  · rintro ⟨⟨a, b⟩, h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
    exact ⟨h, rfl, rfl⟩

/-- `R = R^Y` (CW23, Section 4). -/
theorem yRestrict_univ : yRestrict R Set.univ Set.univ = R := by
  ext p
  exact ⟨fun h => h.1, fun h => ⟨h, trivial, trivial⟩⟩

/-- `R = ⋃_{(y₁, y₂) ∈ Y²} R_{y₁,y₂}` (CW23, Section 4). -/
theorem eq_iUnion_yRestrict : R = ⋃ y : Y × Y, yRestrict R {y.1} {y.2} := by
  ext p
  constructor
  · intro h
    exact Set.mem_iUnion.2 ⟨(p.1.2, p.2.2), h, rfl, rfl⟩
  · intro h
    obtain ⟨_, hp, -⟩ := Set.mem_iUnion.1 h
    exact hp

end SMachineEmulation.CW
