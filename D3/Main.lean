import Optimal
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

-- Ordered labels 0,...,2n+3. Each query reads one off-diagonal entry.
-- No restriction on characteristic or cardinality.
theorem exactTwoBatches (n : Nat) (t : K) (ht : t ≠ 0) :
    let d := 2*n+4
    let L := List.finRange d
    (∀ H : Graph (Fin d), Batches H L (n+2) t (N d - 1) ↔
        Shape H L ∨ (d = 4 ∧ Star H L)) ∧
    (∀ H : Graph (Fin d), ∀ q, Batches H L (n+2) t q → N d - 1 ≤ q) ∧
    (∀ H : Graph (Fin d), Batches H L (n+2) t (N d - 1) →
      cost H L + d = N d ∨ cost H L + d = N d + 1) ∧
    (∃ H : Graph (Fin d), Batches H L (n+2) t (N d - 1) ∧ cost H L = N d - d) ∧
    (∀ H : Graph (Fin d), Batches H L (n+2) t (N d - 1) → N d - d ≤ cost H L) := by
  let L := List.finRange (2*n+4)
  have nd : L.Nodup := List.nodup_finRange _
  have e : L.length = 2*n+4 := List.length_finRange
  refine ⟨?_,?_,?_,?_⟩
  · intro H
    simpa only [e] using (theoremD3 (H:=H) ht nd e)
  · intro H q h
    simpa only [e] using (totalLower (H:=H) (bgt:=q) ht nd e h)
  · intro H
    simpa only [e] using (sizes (H:=H) ht nd e)
  · simpa only [e] using (firstMinimum t ht nd e)
#print axioms win_iff_live
#print axioms holePivot
#print axioms deletePair
#print axioms six
#print axioms step
#print axioms sizes
#print axioms exactTwoBatches
end D3
