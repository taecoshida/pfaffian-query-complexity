import Six
import Step
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

variable {t : K} {H : Graph V}

theorem necessity (ht : t ≠ 0) (nd : l.Nodup) (len : l.length = 2*n+6)
    (w : Live H l (n+2) t) : Shape H l := by
  induction n generalizing l t with
  | zero => exact six ht nd len w
  | succ m ih =>
    obtain ⟨a,b,r,p,e⟩ := hasEdge (n:=m+2) nd (by omega) w
    apply step (by omega) nd _ p e
    intro i j s q ij
    obtain ⟨u,hu,v⟩ := reduce ht nd w q ij
    have dr := (List.nodup_cons.mp (List.nodup_cons.mp (q.nodup_iff.mp nd)).2).2
    have eq := q.length_eq
    simp only [List.length_cons] at eq
    exact ih hu dr (by omega) v

theorem classify (ht : t ≠ 0) (nd : l.Nodup) (len : l.length = 2*n+6) :
    Win H l (n+2) t ↔ Shape H l := by
  rw [win_iff_live nd]
  exact ⟨necessity ht nd len,shapeLive nd ht⟩

theorem classification (ht : t ≠ 0) (nd : l.Nodup) (len : l.length = 2*n+4) :
    Win H l (n+1) t ↔ Shape H l ∨ (l.length = 4 ∧ Star H l) := by
  cases n with
  | zero =>
    have e : l.length = 4 := by omega
    rw [four ht nd e,e]; simp
  | succ n =>
    have ne : l.length ≠ 4 := by omega
    rw [classify (n:=n) ht nd (by omega)]
    simp [ne]
#print axioms classification
end D3
