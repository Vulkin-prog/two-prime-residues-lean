module

public import PrimeResidues.EightEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Only six free labels under two different pair equalities -/

namespace Residues
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Repeats

open Matrix

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
variable {A B D : Matrix I I ℝ} {τ : I → L} {R K a b : ℝ} {n m k : ℕ}

abbrev Pair := {p : Pos × Pos // p.1 < p.2}

theorem pairs_le : Fintype.card Pair ≤ 64 :=
  le_trans (Fintype.card_subtype_le _) (by simp [Pos])

def hit (p : Pair) (t : Pos → L) := t p.val.1 = t p.val.2

def dropped (p r : Pair) : Finset Pos :=
  if p.val.2 = r.val.2 then {p.val.1,p.val.2} else {p.val.2,r.val.2}

def double (L : Type*) [Fintype L] (p r : Pair) :=
  univ.filter (fun t : Pos → L ↦ hit p t ∧ hit r t)

variable {p r : Pair} {t u : Pos → L}

theorem dropped_size (p r : Pair) : (dropped p r).card = 2 := by
  unfold dropped
  split
  · exact card_pair p.property.ne
  · rename_i h; exact card_pair h

omit [Fintype L] [DecidableEq L] in
theorem recover (hp : p ≠ r) (ht : hit p t ∧ hit r t) (hu : hit p u ∧ hit r u)
    (he : ∀ i ∉ dropped p r, t i = u i) : t = u := by
  obtain ⟨⟨a,b⟩,hab⟩ := p
  obtain ⟨⟨c,d⟩,hcd⟩ := r
  change a < b at hab
  change c < d at hcd
  change t a = t b ∧ t c = t d at ht
  change u a = u b ∧ u c = u d at hu
  by_cases h : b = d
  · subst d
    have hn : a ≠ c := fun h ↦ hp (by subst c; rfl)
    simp only [dropped,↓reduceIte,mem_insert,mem_singleton] at he
    have hc := he c (not_or.mpr ⟨hn.symm,hcd.ne⟩)
    funext i
    by_cases ha : i = a
    · subst i; exact ht.1.trans (ht.2.symm.trans (hc.trans (hu.2.trans hu.1.symm)))
    by_cases hb : i = b
    · subst i; exact ht.2.symm.trans (hc.trans hu.2)
    exact he i (not_or.mpr ⟨ha,hb⟩)
  · simp only [dropped,h,↓reduceIte,mem_insert,mem_singleton] at he
    have ha : t a = u a := by
      by_cases h' : a = d
      · have hc := he c (not_or.mpr ⟨(hcd.trans (h' ▸ hab)).ne,hcd.ne⟩)
        rw [h']; exact ht.2.symm.trans (hc.trans hu.2)
      · exact he a (not_or.mpr ⟨hab.ne,h'⟩)
    have hc : t c = u c := by
      by_cases h' : c = b
      · rw [h']; exact ht.1.symm.trans (ha.trans hu.1)
      · exact he c (not_or.mpr ⟨h',hcd.ne⟩)
    funext i
    by_cases hb : i = b
    · subst i; exact ht.1.symm.trans (ha.trans hu.1)
    by_cases hd : i = d
    · subst i; exact ht.2.symm.trans (hc.trans hu.2)
    exact he i (not_or.mpr ⟨hb,hd⟩)

omit [DecidableEq L] in
theorem double_count (L : Type*) [Fintype L] (hp : p ≠ r) :
    (double L p r).card ≤ (Fintype.card L)^6 := by
  let T := (dropped p r)ᶜ
  let f (t : Pos → L) (i : ↥T) := t i
  have he : Set.InjOn f ↑(double L p r) := by
    intro t ht u hu h
    exact recover hp (mem_filter.mp ht).2 (mem_filter.mp hu).2 (fun i hi ↦
      congrFun h ⟨i,mem_compl.mpr hi⟩)
  have hc : T.card = 6 := by unfold T; rw [card_compl,dropped_size];simp [Pos]
  have hi := card_le_card_of_injOn f (t:=univ) (fun _ _ ↦ mem_univ _) he
  rwa [card_univ,Fintype.card_fun,Fintype.card_coe,hc] at hi


end Repeats

end
end
end Residues
