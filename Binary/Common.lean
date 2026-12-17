import Holes
namespace MTG
set_option autoImplicit false
variable {n : Nat}

namespace Holes

def Family (n : Nat) (t : List Bool) :=
  { A : Alt (n+5) // A.nd ∧ readEdges (firstList n) A = t }

theorem common (n : Nat) (t : List Bool) :
    ∃ (F : Lin (n+4)) (j : Fin (n+4)), F (axis j) = true ∧
      ∀ A : Alt (n+5), A.nd → readEdges (firstList n) A = t →
        ∀ x, Rad A.sub x → F x = true := by
  by_cases e : Nonempty (Family n t)
  case neg =>
    exact ⟨coord 0,0,by simp only [coord,axis,decide_true],fun A m h => False.elim (e ⟨⟨A,m,h⟩⟩)⟩
  obtain ⟨ref⟩ := e
  have choose (i j : Bool) : ∃ Q : Family n t, ∀ B : Family n t,
      bit1 B.val = i → bit2 B.val = j → Q.val.sub = B.val.sub := by
    by_cases ok : ∃ Q : Family n t, bit1 Q.val = i ∧ bit2 Q.val = j
    · obtain ⟨Q,u,v⟩ := ok
      exact ⟨Q,fun B m h => interior (Q.property.2.trans B.property.2.symm)
        (u.trans m.symm) (v.trans h.symm)⟩
    · exact ⟨ref,fun B m h => False.elim (ok ⟨B,m,h⟩)⟩
  let R := fun i j => Classical.choose (choose i j)
  let x := fun i j => Classical.choose (radical (R i j).property.1)
  have r (i j : Bool) : Rad (R i j).val.sub (x i j) :=
    Classical.choose_spec (radical (R i j).property.1)
  have tri (i j k l m p : Bool) : x i j ⊹ x k l ≠ x m p :=
    no3 (R i j).property.1 (R k l).property.1 (R m p).property.1
      ((R i j).property.2.trans (R k l).property.2.symm)
      ((R i j).property.2.trans (R m p).property.2.symm)
      (r i j) (r k l) (r m p)
  obtain ⟨F,h1,h2,h3,h4⟩ := fourLin (x false false) (x false true) (x true false) (x true true)
    (r _ _).1 (r _ _).1 (r _ _).1 (r _ _).1 (tri _ _ _ _ _ _) (tri _ _ _ _ _ _)
    (tri _ _ _ _ _ _) (tri _ _ _ _ _ _)
  have all (i j : Bool) : F (x i j) = true := by
    cases i <;> cases j <;> assumption
  have pivot : ∃ j, F (axis j) = true := by
    apply Classical.byContradiction; intro no
    have u : F = zeroL := by
      apply Lin.byAxis; intro j
      cases k : F (axis j)
      · rfl
      · exact False.elim (no ⟨j,k⟩)
    rw [u] at h1; contradiction
  obtain ⟨j,h⟩ := pivot
  refine ⟨F,j,h,?_⟩
  intro A ha ht y hy
  let B : Family n t := ⟨A,ha,ht⟩
  have u : (R (bit1 A) (bit2 A)).val.sub = A.sub :=
    Classical.choose_spec (choose _ _) B rfl rfl
  have rr := r (bit1 A) (bit2 A)
  rw [u] at rr
  rw [radicalUnique ha hy rr,all]

def dir (F : Lin n) (j i : Fin n) : V n :=
  if F (axis i) then axis i ⊹ axis j else axis i

theorem recover {F : Lin n} {j : Fin n} {x : V n} {P Q : Lin n}
    (j1 : F (axis j) = true) (x1 : F x = true) (eq : P x = Q x)
    (h : ∀ i, i ≠ j → P (dir F j i) = Q (dir F j i)) : P = Q := by
  have u : P.sum Q = scaleL (P (axis j) ^^ Q (axis j)) F := by
    apply Lin.byAxis; intro i
    by_cases ij : i = j
    · subst i; simp [Lin.sum,scaleL,j1]
    specialize h i ij
    cases k : F (axis i)
    · simp [dir,k] at h
      simp [Lin.sum,scaleL,k,h]
    · simp only [dir,k,ite_true,P.plus,Q.plus] at h
      simp only [Lin.sum,scaleL,k,Bool.true_and]
      exact (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d) by decide)
        _ _ _ _ h
  have v := congrArg (fun L : Lin n => L x) u
  simp only [Lin.sum,scaleL,x1,eq,Bool.xor_self,Bool.true_and] at v
  have w := xor0.mp v.symm
  apply Lin.ext; intro a
  have e := congrArg (fun L : Lin n => L a) u
  simp only [Lin.sum,scaleL,w,Bool.xor_self,Bool.and_false] at e
  exact xor0.mp e

theorem nonzeroDir (F : Lin n) {i j : Fin n} (ne : i ≠ j) : dir F j i ≠ z := by
  have v : (dir F j i) i = true := by unfold dir; split <;> simp [axis,add,ne]
  intro h; rw [h] at v; contradiction
end Holes
end MTG
