/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.OneSector
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Primitive machines: definitions

The primitive machines `LR(Y)`, `RL(Y)`, `LR_k(Y)`, `RL_k(Y)` of 2509.17841, Section 2.3 (2010.05381,
Section 4.3, for `LR(Y)` and `RL(Y)`), and the way their rules act on configurations.

## The machines

All four machines have the standard base `Q P R` (parts `Q₀ = Q`, `Q₁ = P`, `Q₂ = R`); the tape
alphabets `Y₁` (of the `QP`-sector) and `Y₂` (of the `PR`-sector) are two copies of an alphabet `Y`,
here `Y ⊕ Y`, with `Sum.inl y = y₁` and `Sum.inr y = y₂`. The letter `P` *runs*: in every phase it
moves all the letters of one sector into the other one, one letter per rule, and a connecting rule
then locks the emptied sector and changes all state letters to the next phase.

The four machines are the instances of one machine `prim Y lr m` with `m + 1` phases `0, …, m`
(the paper's state-letter subscripts `1, …, m + 1`), in which phase `i` moves `P` to the left if
`movesLeft lr i` and to the right otherwise, alternately, starting to the left if `lr = true`:

* `τ_i(y)` (`Sum.inl (i, y)`): in phase `i`, `p_i → y₁⁻¹ p_i y₂` if phase `i` moves left and
  `p_i → y₁ p_i y₂⁻¹` if it moves right, `q_i → q_i`, `r_i → r_i`;
* `ζ_i` (`Sum.inr i`, `i < m`): the connecting rule from phase `i` to phase `i + 1`, which locks the
  sector emptied in phase `i` (the `QP`-sector if phase `i` moves left, the `PR`-sector otherwise).

Then `LR(Y) = prim Y true 1` (`τ₁(y), ζ, τ₂(y)` of the paper are `τ_0(y), ζ_0, τ_1(y)`),
`RL(Y) = prim Y false 1` (`τ_s(y), ξ, τ_f(y)`), `LR_k(Y) = prim Y true (2k - 1)` and
`RL_k(Y) = prim Y false (2k - 1)`. The start letters have phase `0`, the end letters phase `m`.

The paper writes the rules of `LR(Y)` with `q` as the moving letter (`q₁ → y₁⁻¹ q₁ y₂`,
`p₁ →ℓ p₂`), while its standard base is `QPR` and Lemmas 2.6–2.8 let `P` run between `Q` and `R`;
see `notes/DEFINITIONS.md`. Here `P` runs, as in Lemmas 2.6–2.8 and in 2010.05381.

## Rules on configurations

Every rule multiplies the `QP`-sector on the right by `ωL θ` and the `PR`-sector on the left by
`αR θ` (`apply_cfg`); a configuration in phase `i` is `cfg i a b = q_i a p_i b r_i`. Computations
starting from `cfg i a b` are described by `runS` on triples `(phase, a, b)` and the condition
`Ok θ` for a rule to apply (`comp_cfgS_iff`).
-/

namespace SMachineEmulation

namespace Primitive

open FreeGroup

universe u

/-- Phase `i` moves the running letter to the left (`true`) or to the right. Phases alternate;
phase `0` moves left iff `lr`. -/
def movesLeft (lr : Bool) : ℕ → Bool
  | 0 => lr
  | i + 1 => !movesLeft lr i

@[simp] theorem movesLeft_zero (lr : Bool) : movesLeft lr 0 = lr := rfl

@[simp] theorem movesLeft_succ (lr : Bool) (i : ℕ) : movesLeft lr (i + 1) = !movesLeft lr i := rfl

/-- The sector emptied in phase `i`, which the connecting rule after phase `i` locks: the
`QP`-sector (sector `1`) if the phase moves left, the `PR`-sector (sector `2`) otherwise. -/
def srcSec (lr : Bool) (i : ℕ) : Fin 3 := if movesLeft lr i then 1 else 2

section Defs

variable (Y : Type u) [Finite Y]

/-- The hardware of the primitive machines with `m + 1` phases: parts `Q₀ = Q`, `Q₁ = P`,
`Q₂ = R`, the state letter `(j, i)` being the letter of part `j` with phase `i`; tape alphabets
`Y₁ = Sum.inl '' Y` and `Y₂ = Sum.inr '' Y`. Not cyclic. -/
abbrev hw (m : ℕ) : Hardware (Fin 3 × Fin (m + 1)) (Y ⊕ Y) where
  N := 2
  part := Prod.fst
  sec := Sum.elim (fun _ => 1) (fun _ => 2)
  cyclic := false
  finite_Q := inferInstance
  finite_Y := inferInstance
  sec_ne_zero := by
    rintro - (a | a)
    · show (1 : Fin 3) ≠ 0; decide
    · show (2 : Fin 3) ≠ 0; decide

/-- Labels of the positive rules: `Sum.inl (i, y)` is `τ_i(y)` and `Sum.inr i` is the connecting
rule `ζ_i` from phase `i` to phase `i + 1`. -/
abbrev Lbl (m : ℕ) := (Fin (m + 1) × Y) ⊕ Fin m

variable {Y}

/-- The signed letter by which `τ_i(y)` multiplies the `QP`-sector on the right: `y₁⁻¹` if phase
`i` moves left, `y₁` otherwise. -/
def xl (lr : Bool) (i : ℕ) (y : Y) : (Y ⊕ Y) × Bool := (Sum.inl y, !movesLeft lr i)

/-- The signed letter by which `τ_i(y)` multiplies the `PR`-sector on the left: `y₂` if phase `i`
moves left, `y₂⁻¹` otherwise. -/
def xr (lr : Bool) (i : ℕ) (y : Y) : (Y ⊕ Y) × Bool := (Sum.inr y, movesLeft lr i)

theorem mk_single_mem {α : Type*} [DecidableEq α] {S : Set α} {x : α × Bool} (h : x.1 ∈ S) :
    FreeGroup.mk [x] ∈ wordsOver S := by
  rw [mem_wordsOver_iff]
  intro p hp
  rw [FreeGroup.toWord_mk, FreeGroup.reduce_singleton, List.mem_singleton] at hp
  rw [hp]; exact h

variable [DecidableEq Y]

/-- The rule `τ_i(y)`: in phase `i`, `p_i → y₁⁻¹ p_i y₂` (phase moving left) or `p_i → y₁ p_i y₂⁻¹`
(phase moving right); no sector is locked. -/
def tau (lr : Bool) {m : ℕ} (i : Fin (m + 1)) (y : Y) : Rule (hw Y m) where
  src j := (j, i)
  tgt j := (j, i)
  part_src _ := rfl
  part_tgt _ := rfl
  dom := Set.univ
  α j := if j = 2 then FreeGroup.mk [xr lr i y] else 1
  ω j := if j = 1 then FreeGroup.mk [xl lr i y] else 1
  α_mem j := by
    split_ifs with h
    · subst h; exact mk_single_mem ⟨trivial, rfl⟩
    · exact one_mem _
  ω_mem j := by
    split_ifs with h
    · subst h; exact mk_single_mem ⟨trivial, rfl⟩
    · exact one_mem _

/-- The connecting rule `ζ_i` from phase `i` to phase `i + 1`: it locks the sector emptied in
phase `i` (`srcSec lr i`) and changes no tape word. -/
def zeta (lr : Bool) {m : ℕ} (i : Fin m) : Rule (hw Y m) where
  src j := (j, i.castSucc)
  tgt j := (j, i.succ)
  part_src _ := rfl
  part_tgt _ := rfl
  dom := {a | (hw Y m).sec a ≠ srcSec lr i}
  α _ := 1
  ω _ := 1
  α_mem _ := one_mem _
  ω_mem _ := one_mem _

variable (Y)

/-- The primitive machine with `m + 1` phases, the first moving left iff `lr` (2509.17841,
Section 2.3). -/
abbrev prim (lr : Bool) (m : ℕ) : SMachine (Fin 3 × Fin (m + 1)) (Y ⊕ Y) (Lbl Y m) where
  toHardware := hw Y m
  finite_R := inferInstance
  rule := Sum.elim (fun p => tau lr p.1 p.2) (zeta lr)

/-- `LR(Y)` (2509.17841, Section 2.3; 2010.05381, Section 4.3): `P` runs left, then right. -/
abbrev LR := prim Y true 1

/-- `RL(Y)` (2509.17841, Section 2.3; 2010.05381, Section 4.3): `P` runs right, then left. -/
abbrev RL := prim Y false 1

/-- `LR_k(Y)` (2509.17841, Section 2.3): `LR(Y)` concatenated with itself `k` times, `2k` phases.
For `k = 1` it is `LR(Y)`. -/
abbrev LRk (k : ℕ) := prim Y true (2 * k - 1)

/-- `RL_k(Y)` (2509.17841, Section 2.3): `RL(Y)` concatenated with itself `k` times. -/
abbrev RLk (k : ℕ) := prim Y false (2 * k - 1)

theorem LRk_one : LRk Y 1 = LR Y := rfl

theorem RLk_one : RLk Y 1 = RL Y := rfl

/-- The start state letters: phase `0` (the paper's subscript `1`). -/
def startL (m : ℕ) (j : Fin 3) : Fin 3 × Fin (m + 1) := (j, 0)

/-- The end state letters: phase `m` (the paper's subscript `2`, resp. `2k`). -/
def stopL (m : ℕ) (j : Fin 3) : Fin 3 × Fin (m + 1) := (j, Fin.last m)

end Defs

/-! ### Configurations and how the rules act on them -/

section Act

variable {Y : Type u} [Finite Y] [DecidableEq Y] {lr : Bool} {m : ℕ}

/-- The configuration `q_i a p_i b r_i` in phase `i`, with tape word `a` in the `QP`-sector and `b`
in the `PR`-sector. -/
def cfg (i : Fin (m + 1)) (a b : FreeGroup (Y ⊕ Y)) : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y) :=
  ⟨2, fun j => ((j, i), true), ![a, b]⟩

theorem cfg_eq_config (i : Fin (m + 1)) (a b : FreeGroup (Y ⊕ Y)) :
    cfg i a b = (hw Y m).config (fun j => (j, i)) ![a, b] := rfl

/-- The phase in which a signed rule applies. -/
def srcPh : Lbl Y m × Bool → Fin (m + 1)
  | (Sum.inl p, _) => p.1
  | (Sum.inr i, true) => i.castSucc
  | (Sum.inr i, false) => i.succ

/-- The phase after a signed rule. -/
def tgtPh : Lbl Y m × Bool → Fin (m + 1)
  | (Sum.inl p, _) => p.1
  | (Sum.inr i, true) => i.succ
  | (Sum.inr i, false) => i.castSucc

variable (lr) in
/-- What the signed rule `θ` puts at the right end of the `QP`-sector (`ω_{1,θ}`). -/
def ωL (θ : Lbl Y m × Bool) : FreeGroup (Y ⊕ Y) := ((prim Y lr m).rl θ).ω 1

variable (lr) in
/-- What the signed rule `θ` puts at the left end of the `PR`-sector (`α_{2,θ}`). -/
def αR (θ : Lbl Y m × Bool) : FreeGroup (Y ⊕ Y) := ((prim Y lr m).rl θ).α 2

theorem rl_src (θ : Lbl Y m × Bool) (j : Fin 3) : ((prim Y lr m).rl θ).src j = (j, srcPh θ) := by
  obtain ⟨_ | i, _ | _⟩ := θ <;> rfl

theorem rl_tgt (θ : Lbl Y m × Bool) (j : Fin 3) : ((prim Y lr m).rl θ).tgt j = (j, tgtPh θ) := by
  obtain ⟨_ | i, _ | _⟩ := θ <;> rfl

theorem rl_α_one (θ : Lbl Y m × Bool) : ((prim Y lr m).rl θ).α 1 = 1 := by
  obtain ⟨⟨i, y⟩ | i, _ | _⟩ := θ
  · show (if (1 : Fin 3) = 2 then FreeGroup.mk [xr lr i y] else 1)⁻¹ = 1
    rw [ite_eq_right (by decide), inv_one]
  · show (if (1 : Fin 3) = 2 then FreeGroup.mk [xr lr i y] else 1) = 1
    rw [ite_eq_right (by decide)]
  · exact inv_one
  · rfl

theorem rl_ω_two (θ : Lbl Y m × Bool) : ((prim Y lr m).rl θ).ω 2 = 1 := by
  obtain ⟨⟨i, y⟩ | i, _ | _⟩ := θ
  · show (if (2 : Fin 3) = 1 then FreeGroup.mk [xl lr i y] else 1)⁻¹ = 1
    rw [ite_eq_right (by decide), inv_one]
  · show (if (2 : Fin 3) = 1 then FreeGroup.mk [xl lr i y] else 1) = 1
    rw [ite_eq_right (by decide)]
  · exact inv_one
  · rfl

theorem rl_dom_tau (i : Fin (m + 1)) (y : Y) (b : Bool) :
    ((prim Y lr m).rl (Sum.inl (i, y), b)).dom = Set.univ := by
  cases b <;> rfl

theorem rl_dom_zeta (i : Fin m) (b : Bool) :
    ((prim Y lr m).rl (Sum.inr i, b)).dom = {a | (hw Y m).sec a ≠ srcSec lr i} := by
  cases b <;> rfl

theorem ωL_tau (i : Fin (m + 1)) (y : Y) (b : Bool) :
    ωL lr (Sum.inl (i, y), b) = FreeGroup.mk [(Sum.inl y, !(b == movesLeft lr i))] := by
  cases b
  · simp only [ωL, SMachine.rl_false, Rule.inv_ω]
    show (if (1 : Fin 3) = 1 then FreeGroup.mk [xl lr i y] else 1)⁻¹ = _
    rw [ite_eq_left rfl, FreeGroup.inv_mk]
    simp [FreeGroup.invRev, xl]
  · show (if (1 : Fin 3) = 1 then FreeGroup.mk [xl lr i y] else 1) = _
    rw [ite_eq_left rfl]; simp [xl]

theorem αR_tau (i : Fin (m + 1)) (y : Y) (b : Bool) :
    αR lr (Sum.inl (i, y), b) = FreeGroup.mk [(Sum.inr y, b == movesLeft lr i)] := by
  cases b
  · simp only [αR, SMachine.rl_false, Rule.inv_α]
    show (if (2 : Fin 3) = 2 then FreeGroup.mk [xr lr i y] else 1)⁻¹ = _
    rw [ite_eq_left rfl, FreeGroup.inv_mk]
    simp [FreeGroup.invRev, xr]
  · show (if (2 : Fin 3) = 2 then FreeGroup.mk [xr lr i y] else 1) = _
    rw [ite_eq_left rfl]; simp [xr]

theorem ωL_zeta (i : Fin m) (b : Bool) : ωL lr ((Sum.inr i : Lbl Y m), b) = 1 := by
  cases b
  · show (1 : FreeGroup (Y ⊕ Y))⁻¹ = 1; exact inv_one
  · rfl

theorem αR_zeta (i : Fin m) (b : Bool) : αR lr ((Sum.inr i : Lbl Y m), b) = 1 := by
  cases b
  · show (1 : FreeGroup (Y ⊕ Y))⁻¹ = 1; exact inv_one
  · rfl

/-- How a rule changes a configuration: the state letters move to the target phase, the
`QP`-sector is multiplied on the right by `ωL θ` and the `PR`-sector on the left by `αR θ`. This
holds whether or not the rule applies. -/
theorem apply_cfg (θ : Lbl Y m × Bool) (i : Fin (m + 1)) (a b : FreeGroup (Y ⊕ Y)) :
    ((prim Y lr m).rl θ).apply (cfg i a b) = cfg (tgtPh θ) (a * ωL lr θ) (αR lr θ * b) := by
  simp only [Rule.apply, cfg, Word.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · simp only [Rule.move]
    rw [rl_tgt]
  · fin_cases j
    · show ((prim Y lr m).rl θ).α 1 * a * ((prim Y lr m).rl θ).ω 1 = a * ωL lr θ
      rw [rl_α_one, one_mul]; rfl
    · show ((prim Y lr m).rl θ).α 2 * b * ((prim Y lr m).rl θ).ω 2 = αR lr θ * b
      rw [rl_ω_two, mul_one]; rfl

/-- The tape word locked by the connecting rule `ζ_i`: the `QP`-sector if phase `i` moves left,
the `PR`-sector otherwise. -/
def lockedTape (i : ℕ) (a b : FreeGroup (Y ⊕ Y)) : FreeGroup (Y ⊕ Y) :=
  if movesLeft lr i then a else b

variable (lr) in
/-- When the signed rule `θ` applies to `cfg i a b` (`admits_cfg_iff`): the phase is the source
phase of `θ`, and for a connecting rule the locked sector is empty. -/
def Ok : Lbl Y m × Bool → Fin (m + 1) → FreeGroup (Y ⊕ Y) → FreeGroup (Y ⊕ Y) → Prop
  | (Sum.inl p, _), i, _, _ => i = p.1
  | (Sum.inr j, true), i, a, b => i = j.castSucc ∧ lockedTape (lr := lr) j a b = 1
  | (Sum.inr j, false), i, a, b => i = j.succ ∧ lockedTape (lr := lr) j a b = 1

theorem Ok.srcPh {θ : Lbl Y m × Bool} {i : Fin (m + 1)} {a b : FreeGroup (Y ⊕ Y)}
    (h : Ok lr θ i a b) : i = srcPh θ := by
  obtain ⟨_ | j, _ | _⟩ := θ
  · exact h
  · exact h
  · exact h.1
  · exact h.1

theorem Ok.locked {j : Fin m} {c : Bool} {i : Fin (m + 1)} {a b : FreeGroup (Y ⊕ Y)}
    (h : Ok lr (Sum.inr j, c) i a b) : lockedTape (lr := lr) j a b = 1 := by
  cases c
  · exact h.2
  · exact h.2

theorem hw_Ys_one : (hw Y m).Ys 1 = Set.range Sum.inl := by
  ext a
  cases a with
  | inl y => exact ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩
  | inr y => exact ⟨fun h => ((by decide : ¬ ((2 : Fin 3) = 1)) h).elim,
      fun ⟨_, h⟩ => (Sum.inl_ne_inr h).elim⟩

theorem hw_Ys_two : (hw Y m).Ys 2 = Set.range Sum.inr := by
  ext a
  cases a with
  | inl y => exact ⟨fun h => ((by decide : ¬ ((1 : Fin 3) = 2)) h).elim,
      fun ⟨_, h⟩ => (Sum.inr_ne_inl h).elim⟩
  | inr y => exact ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩

/-- `cfg i a b` is admissible iff `a ∈ F(Y₁)` and `b ∈ F(Y₂)`. -/
theorem admissible_cfg_iff (i : Fin (m + 1)) (a b : FreeGroup (Y ⊕ Y)) :
    (hw Y m).Admissible (cfg i a b) ↔ a ∈ wordsOver ((hw Y m).Ys 1) ∧ b ∈ wordsOver ((hw Y m).Ys 2) := by
  have := (hw Y m).isConfig_config_iff (fun j => (j, i)) ![a, b]
  rw [← cfg_eq_config] at this
  constructor
  · intro h
    have h2 := (this.1 ⟨h, rfl⟩).2
    exact ⟨h2 0, h2 1⟩
  · rintro ⟨ha, hb⟩
    refine (this.2 ⟨fun _ => rfl, fun j => ?_⟩).1
    fin_cases j
    · exact ha
    · exact hb

theorem mem_wordsOver_univ {α : Type*} [DecidableEq α] (x : FreeGroup α) :
    x ∈ wordsOver (Set.univ : Set α) := by
  rw [mem_wordsOver_iff]; intro _ _; trivial

theorem eq_one_of_mem_disjoint {α : Type*} [DecidableEq α] {S T : Set α} (hST : Disjoint S T)
    {x : FreeGroup α} (hS : x ∈ wordsOver S) (hT : x ∈ wordsOver T) : x = 1 := by
  rw [← FreeGroup.toWord_eq_nil_iff]
  rw [mem_wordsOver_iff] at hS hT
  rcases hx : x.toWord with _ | ⟨p, L⟩
  · rfl
  · exfalso
    have h1 := hS p (by rw [hx]; exact List.mem_cons_self)
    have h2 := hT p (by rw [hx]; exact List.mem_cons_self)
    exact Set.disjoint_left.1 hST h1 h2

theorem mem_wordsOver_of_subset {α : Type*} [DecidableEq α] {S T : Set α} (hST : S ⊆ T)
    {x : FreeGroup α} (hS : x ∈ wordsOver S) : x ∈ wordsOver T :=
  wordsOver_mono hST hS

/-- A signed rule applies to an admissible configuration `cfg i a b` iff `Ok lr θ i a b`. -/
theorem admits_cfg_iff (θ : Lbl Y m × Bool) {i : Fin (m + 1)} {a b : FreeGroup (Y ⊕ Y)}
    (hadm : (hw Y m).Admissible (cfg i a b)) :
    ((prim Y lr m).rl θ).Admits (cfg i a b) ↔ Ok lr θ i a b := by
  obtain ⟨ha, hb⟩ := (admissible_cfg_iff i a b).1 hadm
  have hsrc : (∀ j, ((cfg i a b).l j).1 =
      ((prim Y lr m).rl θ).src ((prim Y lr m).part ((cfg i a b).l j).1)) ↔ i = srcPh θ := by
    constructor
    · intro h
      have := h 0
      rw [rl_src] at this
      exact (Prod.ext_iff.1 this).2
    · intro h j
      rw [rl_src]; exact Prod.ext rfl h
  unfold Rule.Admits
  rw [hsrc]
  have hwP : ∀ (P : Set (Y ⊕ Y)), (∀ j, (cfg i a b).w j ∈ wordsOver P) ↔
      a ∈ wordsOver P ∧ b ∈ wordsOver P := by
    intro P
    constructor
    · intro h; exact ⟨h ⟨0, Nat.zero_lt_two⟩, h ⟨1, Nat.one_lt_two⟩⟩
    · rintro ⟨h0, h1⟩ ⟨j, hj⟩
      match j, hj with
      | 0, _ => exact h0
      | 1, _ => exact h1
  rw [hwP]
  obtain ⟨⟨k, y⟩ | j, c⟩ := θ
  · rw [rl_dom_tau]
    simp only [mem_wordsOver_univ, and_true]
    exact ⟨fun h => h.2, fun h => ⟨hadm, h⟩⟩
  · rw [rl_dom_zeta]
    have key : (a ∈ wordsOver {x | (hw Y m).sec x ≠ srcSec lr j} ∧
        b ∈ wordsOver {x | (hw Y m).sec x ≠ srcSec lr j}) ↔ lockedTape (lr := lr) j a b = 1 := by
      unfold lockedTape srcSec
      cases hd : movesLeft lr j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨-, h⟩
          refine eq_one_of_mem_disjoint ?_ h hb
          rw [Set.disjoint_left]; intro x hx hx'; exact hx hx'
        · rintro rfl
          refine ⟨mem_wordsOver_of_subset ?_ ha, one_mem _⟩
          intro x hx; simp only [Hardware.Ys, Set.mem_ofPred_eq] at hx ⊢; rw [hx]
          exact (by decide : (1 : Fin 3) ≠ 2)
      · simp only [↓reduceIte]
        constructor
        · rintro ⟨h, -⟩
          refine eq_one_of_mem_disjoint ?_ h ha
          rw [Set.disjoint_left]; intro x hx hx'; exact hx hx'
        · rintro rfl
          refine ⟨one_mem _, mem_wordsOver_of_subset ?_ hb⟩
          intro x hx; simp only [Hardware.Ys, Set.mem_ofPred_eq] at hx ⊢; rw [hx]
          exact (by decide : (2 : Fin 3) ≠ 1)
    rw [key]
    cases c
    · constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨hadm, h1, h2⟩
    · constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨hadm, h1, h2⟩

/-! ### Runs on triples -/

variable (lr) in
/-- One step on triples `(phase, QP-tape, PR-tape)`. -/
def step (θ : Lbl Y m × Bool) (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)) :
    Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y) :=
  (tgtPh θ, s.2.1 * ωL lr θ, αR lr θ * s.2.2)

variable (lr) in
/-- The triple reached from `s` after the rules of `h` (whether or not they apply). -/
def runS (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)) (h : List (Lbl Y m × Bool)) :
    Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y) :=
  h.foldl (fun s θ => step lr θ s) s

@[simp] theorem runS_nil (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)) :
    runS lr s [] = s := rfl

@[simp] theorem runS_cons (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y))
    (θ : Lbl Y m × Bool) (h : List (Lbl Y m × Bool)) :
    runS lr s (θ :: h) = runS lr (step lr θ s) h := rfl

theorem runS_append (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y))
    (h h' : List (Lbl Y m × Bool)) : runS lr s (h ++ h') = runS lr (runS lr s h) h' := by
  simp [runS, List.foldl_append]

theorem runS_take_succ (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y))
    (h : List (Lbl Y m × Bool)) (k : ℕ) (hk : k < h.length) :
    runS lr s (h.take (k + 1)) = step lr h[k] (runS lr s (h.take k)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, runS_append]; rfl

/-- The configuration of a triple. -/
def cfgS (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)) :
    Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y) := cfg s.1 s.2.1 s.2.2

theorem run_cfgS (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y))
    (h : List (Lbl Y m × Bool)) : (prim Y lr m).run (cfgS s) h = cfgS (runS lr s h) := by
  induction h generalizing s with
  | nil => rfl
  | cons θ h ih =>
    rw [SMachine.run_cons, runS_cons, ← ih]
    simp only [cfgS]
    rw [apply_cfg]; rfl

theorem aLen_cfg (i : Fin (m + 1)) (a b : FreeGroup (Y ⊕ Y)) :
    (cfg i a b).aLen = a.norm + b.norm := by
  show (∑ j : Fin 2, (![a, b] j).norm) = _
  rw [Fin.sum_univ_two]; rfl

/-- Computations starting from a configuration in one phase: `cfgS s → ⋯ → W'` with history `h`
iff `cfgS s` is admissible, `W'` is the configuration of `runS s h`, and every rule applies to the
triple reached before it. -/
theorem comp_cfgS_iff {s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y)}
    {h : List (Lbl Y m × Bool)} {W' : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} :
    (prim Y lr m).Comp (cfgS s) h W' ↔ (hw Y m).Admissible (cfgS s) ∧ W' = cfgS (runS lr s h) ∧
      ∀ k (hk : k < h.length), Ok lr h[k] (runS lr s (h.take k)).1 (runS lr s (h.take k)).2.1
        (runS lr s (h.take k)).2.2 := by
  induction h generalizing s with
  | nil =>
    rw [SMachine.comp_nil_iff]
    simp only [runS_nil, List.length_nil, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
      and_true]
  | cons θ h ih =>
    rw [SMachine.comp_cons_iff]
    constructor
    · rintro ⟨hθ, hc⟩
      have hadm : (hw Y m).Admissible (cfgS s) := hθ.1
      have hok := (admits_cfg_iff θ hadm).1 hθ
      have happ : ((prim Y lr m).rl θ).apply (cfgS s) = cfgS (step lr θ s) := apply_cfg θ _ _ _
      rw [happ] at hc
      obtain ⟨-, hW, hk⟩ := ih.1 hc
      refine ⟨hadm, by rw [runS_cons]; exact hW, fun k hk' => ?_⟩
      cases k with
      | zero => simpa using hok
      | succ k =>
        have := hk k (by simpa using hk')
        simpa using this
    · rintro ⟨hadm, hW, hk⟩
      have hok : Ok lr θ s.1 s.2.1 s.2.2 := hk 0 (by simp)
      have hθ := (admits_cfg_iff θ hadm).2 hok
      refine ⟨hθ, ?_⟩
      have happ : ((prim Y lr m).rl θ).apply (cfgS s) = cfgS (step lr θ s) := apply_cfg θ _ _ _
      rw [happ]
      refine ih.2 ⟨?_, by rw [hW, runS_cons], fun k hk' => ?_⟩
      · rw [← happ]; exact hθ.admissible_apply
      · have := hk (k + 1) (by simpa using hk')
        simpa using this

/-- The words of a computation from `cfgS s`. -/
theorem run_take_cfgS (s : Fin (m + 1) × FreeGroup (Y ⊕ Y) × FreeGroup (Y ⊕ Y))
    (h : List (Lbl Y m × Bool)) (k : ℕ) :
    (prim Y lr m).run (cfgS s) (h.take k) = cfgS (runS lr s (h.take k)) := run_cfgS s _

/-- A configuration to which a rule applies is in one phase: it is `cfgS s` for a triple `s`. -/
theorem eq_cfgS_of_admits {W : Word (Fin 3 × Fin (m + 1)) (Y ⊕ Y)} (hW : (hw Y m).IsConfig W)
    {θ : Lbl Y m × Bool} (hθ : ((prim Y lr m).rl θ).Admits W) :
    ∃ a b, W = cfgS (srcPh θ, a, b) := by
  obtain ⟨q, w, rfl⟩ := hW.exists_eq_config
  have hq : ∀ j : Fin 3, q j = (j, srcPh θ) := by
    intro j
    have h1 : q j = ((prim Y lr m).rl θ).src (q j).1 := hθ.2.1 j
    have hp : (q j).1 = j := (((hw Y m).isConfig_config_iff q w).1 hW).1 j
    rw [h1, hp, rl_src]
  refine ⟨w 0, w 1, ?_⟩
  simp only [cfgS, cfg, Hardware.config, Word.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun j => by rw [hq], funext fun j => ?_⟩
  fin_cases j <;> rfl

end Act

end Primitive

end SMachineEmulation
