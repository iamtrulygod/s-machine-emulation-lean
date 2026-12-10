/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.Basic
import Batteries.Data.List.Lemmas

/-!
# Bases of admissible words

For a non-cyclic hardware, a reduced base of an admissible word runs monotonically along the
standard base: all its letters have the same sign and consecutive parts differ by one. Hence a
revolving base (2509.17841, Sections 2.1 and 5.9) of an admissible word is unreduced, so for a
non-cyclic machine the faulty bases of Section 2.1 (revolving bases) are the revolving unreduced
bases of Section 5.9 (`Hardware.IsFaulty`).
-/

namespace SMachineEmulation

universe u v

variable {Q : Type u} {Y : Type v}

namespace Hardware

variable (H : Hardware Q Y)

/-- In a non-cyclic hardware, along an admissible word with reduced base, the signs of the state
letters are constant and the parts move by one in the direction given by the sign. -/
theorem monotone_of_isReduced_base (hc : H.cyclic = false) {W : Word Q Y} (hW : H.Admissible W)
    (hr : FreeGroup.IsReduced (H.base W)) :
    ∀ j (hj : j < W.s + 1), (W.l ⟨j, hj⟩).2 = (W.l 0).2 ∧
      (if (W.l 0).2 then (H.part (W.l ⟨j, hj⟩).1).val = (H.part (W.l 0).1).val + j
        else (H.part (W.l ⟨j, hj⟩).1).val + j = (H.part (W.l 0).1).val) := by
  have hlast : ∀ p : Fin (H.N + 1), H.HasRight p → (p + 1).val = p.val + 1 := by
    intro p hp
    rcases hp with hp | hp
    · rw [hc] at hp; exact absurd hp (by simp)
    · exact Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last p) hp)
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨ihs, ihp⟩ := ih (by omega)
    have hsec := hW ⟨j, by omega⟩
    simp only [Fin.castSucc_mk, Fin.succ_mk] at hsec
    have hred := (hr.getElem j (by simp [base_length]; omega))
    simp only [base, List.getElem_ofFn] at hred
    revert hred ihs ihp
    generalize W.l ⟨j, by omega⟩ = l at hsec ⊢
    generalize W.l ⟨j + 1, hj⟩ = l' at hsec ⊢
    intro ihs ihp hred
    cases hsec with
    | @pos q q' w hp hrt hw =>
      simp only at ihs
      refine ⟨ihs, ?_⟩
      rw [← ihs] at ihp ⊢
      simp only [↓reduceIte] at ihp ⊢
      rw [hp, hlast _ hrt, ihp]; ring
    | @neg q q' w hp hrt hw =>
      simp only at ihs
      refine ⟨ihs, ?_⟩
      rw [← ihs] at ihp ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at ihp ⊢
      rw [hp, hlast _ hrt] at ihp; omega
    | @right q w _ _ _ => exact absurd (hred rfl) (by simp)
    | @left q w _ _ _ => exact absurd (hred rfl) (by simp)

/-- In a non-cyclic hardware, a revolving base of an admissible word is unreduced; so it is
faulty in the sense of `Hardware.IsFaulty`. -/
theorem not_isReduced_of_isRevolving (hc : H.cyclic = false) {W : Word Q Y}
    (hW : H.Admissible W) (hrev : IsRevolving (H.base W)) : ¬ FreeGroup.IsReduced (H.base W) := by
  intro hr
  obtain ⟨⟨hlen, hends⟩, -⟩ := hrev
  rw [base_length] at hlen
  have hs := H.monotone_of_isReduced_base hc hW hr W.s (by omega)
  have hhead : (H.base W).head? = some (H.part (W.l 0).1, (W.l 0).2) := by
    simp [base, List.ofFn_succ]
  have hlast' : (H.base W).getLast? =
      some (H.part (W.l (Fin.last W.s)).1, (W.l (Fin.last W.s)).2) := by
    rw [List.getLast?_eq_getElem?, base_length, Nat.add_sub_cancel, base, List.getElem?_ofFn,
      dite_eq_left (Nat.lt_succ_self W.s)]
    rfl
  rw [hhead, hlast'] at hends
  simp only [Option.some.injEq, Prod.mk.injEq] at hends
  have e : (⟨W.s, by omega⟩ : Fin (W.s + 1)) = Fin.last W.s := rfl
  rw [e] at hs
  rw [← hends.1] at hs
  split_ifs at hs <;> omega

theorem isFaulty_iff_isRevolving (hc : H.cyclic = false) {W : Word Q Y} (hW : H.Admissible W) :
    IsFaulty (H.base W) ↔ IsRevolving (H.base W) :=
  ⟨fun h => h.1, fun h => ⟨h, H.not_isReduced_of_isRevolving hc hW h⟩⟩

end Hardware

end SMachineEmulation
