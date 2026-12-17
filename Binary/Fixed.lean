import Difference
import Lower
namespace MTG
set_option autoImplicit false
variable {n r : Nat}
def Separates (f : Alt n → V r) :=
  ∀ A B, A.nd → B.nd → f A = f B → A = B
def LinearTests (f : Alt n → V r) :=
  ∀ A B, f (A.sum B) = f A ⊹ f B
theorem fixedLower (m : Nat) (f : Alt (2*m+4) → V r)
    (lin : LinearTests f) (inj : Separates f) : N (2*m+4) ≤ r := by
  have big : Inj f := by
    intro A B eq
    obtain ⟨X,Y,hx,hy,h⟩ := everyDifference m (A.sum B)
    have u : f X ⊹ f Y = z := by rw [← lin,h,lin,eq,add_self]
    have xy := inj X Y hx hy (add_eq_z.mp u)
    apply Alt.ext; intro x y
    have a := congrArg (fun D : Alt (2*m+4) => D x y) h
    simp [xy,Alt.sum] at a
    exact a
  have h := ((sizeAlt _).pack.map f big).le (sizeV r)
  exact Nat.le_of_not_gt fun h' => Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide) h') h

def probes (a b : Fin r → V n) (A : Alt n) : V r := fun i => A (a i) (b i)
theorem probeLinear (a b : Fin r → V n) : LinearTests (probes a b) := fun _ _ => rfl
theorem fixedProbeLower (m : Nat) (a b : Fin r → V (2*m+4))
    (inj : Separates (probes a b)) : N (2*m+4) ≤ r :=
  fixedLower m _ (probeLinear a b) inj

abbrev Edge (n : Nat) := Fin n × Fin n
def edges : (n : Nat) → List (Edge n)
  | 0 => []
  | n+1 => ((List.finRange n).map (fun i => (0,i.succ))) ++
             (edges n).map (fun p => (p.1.succ,p.2.succ))
def readEdges (es : List (Edge n)) (A : Alt n) : List Bool :=
  es.map (fun p => A (axis p.1) (axis p.2))
theorem lenEdges (n : Nat) : (edges n).length = N n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [edges,N,ih]
theorem validEdges (n : Nat) : ∀ p ∈ edges n, p.1 ≠ p.2 := by
  induction n with
  | zero => simp [edges]
  | succ n ih =>
    intro p h
    rw [edges,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact fun he => Nat.succ_ne_zero _ (congrArg Fin.val he.symm)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact fun he => ih _ hi (Fin.succ_inj.mp he)
theorem readInj (n : Nat) : Inj (readEdges (edges n)) := by
  induction n with
  | zero =>
    intro A B _; apply Alt.ext; intro x y; rw [empty_eq x,A.zero,B.zero]
  | succ n ih =>
    intro A B h
    apply byBlocks
    · apply Lin.byAxis; intro i
      have a := List.map_inj_left.mp h (0,i.succ) (by
        rw [edges,List.mem_append]; exact Or.inl (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
      simpa [Alt.top,Lin.rest,Alt.row] using a
    · apply ih; apply List.map_congr_left
      intro p hp
      have a := List.map_inj_left.mp h (p.1.succ,p.2.succ) (by
        rw [edges,List.mem_append]; exact Or.inr (List.mem_map.mpr ⟨p,hp,rfl⟩))
      simpa [Alt.sub] using a
theorem fixedUpper (n : Nat) : ∃ es : List (Edge n), es.length = N n ∧
    (∀ p ∈ es, p.1 ≠ p.2) ∧ Inj (readEdges es) :=
  ⟨edges n,lenEdges n,validEdges n,readInj n⟩
#print axioms fixedProbeLower
#print axioms fixedUpper
end MTG
