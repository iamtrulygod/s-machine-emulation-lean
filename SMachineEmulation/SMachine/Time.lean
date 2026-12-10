/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The time function

The maximum in `TM_S(n)` (2509.17841, Section 2.1) is over a finite set: there are finitely many
input configurations `W` with `|W|_a ≤ n`, as `Y` is finite. Hence `TM_S(W) ≤ TM_S(n)` for every
accepted input configuration with `|W|_a ≤ n`, and `TM_S(W)` is the length of a shortest accepting
computation.
-/

namespace SMachineEmulation

universe u v w

variable {Q : Type u} {Y : Type v} {R : Type w}

/-- There are finitely many elements of length at most `n` in a free group of finite rank. -/
theorem finite_norm_le [DecidableEq Y] [Finite Y] (n : ℕ) :
    {x : FreeGroup Y | x.norm ≤ n}.Finite :=
  (List.finite_length_le (Y × Bool) n).preimage FreeGroup.toWord_injective.injOn

namespace RecSMachine

variable (S : RecSMachine Q Y R)

variable {S} in
/-- An accepted configuration has an accepting computation of length `TM_S(W)`. -/
theorem Accepts.exists_comp_time {W : Word Q Y} (h : S.Accepts W) :
    ∃ h', S.Comp W h' S.accConfig ∧ h'.length = S.time W := by
  obtain ⟨h', c⟩ := h
  exact Nat.sInf_mem (s := {t | ∃ h, S.Comp W h S.accConfig ∧ h.length = t})
    ⟨h'.length, h', c, rfl⟩

variable [DecidableEq Y]

/-- There are finitely many accepted input configurations `W` with `|W|_a ≤ n`. -/
theorem finite_inputConfigs (n : ℕ) :
    {W | S.IsInputConfig W ∧ S.Accepts W ∧ W.aLen ≤ n}.Finite := by
  have := S.finite_Y
  have hfin : (Set.pi Set.univ fun _ : Fin S.N => {x : FreeGroup Y | x.norm ≤ n}).Finite :=
    Set.Finite.pi fun _ => finite_norm_le n
  refine (hfin.image fun w => S.config S.start w).subset ?_
  rintro W ⟨⟨⟨hc, hst⟩, -⟩, -, hlen⟩
  obtain ⟨q, w, rfl⟩ := hc.exists_eq_config
  have hq := (S.isConfig_config_iff q w).1 hc
  refine ⟨w, fun j _ => ?_, ?_⟩
  · exact le_trans (Finset.single_le_sum_of_canonicallyOrdered (f := fun i => (w i).norm)
      (Finset.mem_univ j)) hlen
  · show S.config S.start w = S.config q w
    congr 1
    funext i
    have := hst i
    simp only [Hardware.config, hq.1 i] at this
    exact this.symm

/-- `TM_S(W) ≤ TM_S(n)` for an accepted input configuration with `|W|_a ≤ n`. -/
theorem time_le_TM {W : Word Q Y} (hW : S.IsInputConfig W) (hacc : S.Accepts W) {n : ℕ}
    (hn : W.aLen ≤ n) : S.time W ≤ S.TM n :=
  le_csSup ((S.finite_inputConfigs n).image _).bddAbove ⟨W, ⟨hW, hacc, hn⟩, rfl⟩

end RecSMachine

end SMachineEmulation
