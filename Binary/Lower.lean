import Arith
namespace MTG
set_option autoImplicit false
variable {n : Nat}
abbrev Good (n : Nat) := { A : Alt n // A.nd }
abbrev NZ (n : Nat) := { a : Lin n // a ≠ zeroL }
theorem rowBasis (a : NZ (n+1)) :
    ∃ T : Twist (n+1), ∀ x, linCons true (zeroL : Lin n) (T x) = a.val x := by
  apply matchLin _ _ _ a.property
  intro h
  have c := congrArg (fun l : Lin (n+1) => l e) h
  simp [zeroL] at c
noncomputable def align (a : NZ (n+1)) : Twist (n+1) := Classical.choose (rowBasis a)
noncomputable def insertPair (t : NZ (n+1) × Lin n × Good n) : Good (n+2) :=
  ⟨(pair true zeroL t.2.1 t.2.2.val).pull (liftT (align t.1)),
   ndPull (ndPair t.2.2.property _ _ (.inl rfl)) _⟩
theorem insertTop (t : NZ (n+1) × Lin n × Good n) :
    (insertPair t).val.top = t.1.val := by
  apply Lin.ext; intro x
  simp only [insertPair,pullTop,pair,border_top]
  exact Classical.choose_spec (rowBasis t.1) x
theorem insertInj : Inj (@insertPair n) := by
  rintro ⟨a,k,A⟩ ⟨b,l,B⟩ h
  have he := congrArg (fun t : Good (n+2) => t.val.top) h
  simp only [insertTop] at he
  have hab : a = b := Subtype.ext he
  subst b
  have eq := congrArg (fun t : Good (n+2) => (t.val.pull (liftT (align a))).sub) h
  simp only [insertPair,pullTwice,pair,border_sub] at eq
  have kl : k = l := by simpa using congrArg Alt.top eq
  have ab : A = B := Subtype.ext (by simpa using congrArg Alt.sub eq)
  rw [kl,ab]
theorem many (m : Nat) : ∃ k, Pack (Good (2*m)) k ∧
    (2^(2*m)+2)*2^N (2*m) ≤ 3*k*2^(2*m) := by
  induction m with
  | zero =>
    have ok : (nullA : Alt 0).nd := fun x _ => empty_eq x
    exact ⟨1,⟨[⟨nullA,ok⟩],by simp,rfl⟩,by decide⟩
  | succ m ih =>
    rw [Nat.mul_succ]
    obtain ⟨k,pk,hk⟩ := ih
    let n := 2*m
    have r := ((excl (sizeLin (n+1)) zeroL).times ((sizeLin n).pack.times pk)).map insertPair insertInj
    refine ⟨_,r,?_⟩
    have hd := density (2^n) k (2^N n) (Nat.two_pow_pos _) hk
    have hs : 2^(n+2) = 4*2^n := by rw [Nat.pow_add,Nat.mul_comm]
    have ht : 2^(n+1) = 2*2^n := by rw [Nat.pow_succ,Nat.mul_comm]
    have hu : 2^(N (n+2)) = 2*2^n*2^n*2^(N n) := by
      simp only [N,Nat.pow_add,ht]; grind
    change (2^(n+2)+2)*2^N (n+2) ≤ 3*((2^(n+1)-1)*(2^n*k))*2^(n+2)
    rw [hs,hu,ht]
    exact hd
theorem adaptiveLower (m r : Nat) (f : Good (2*m) → V r) (inj : Inj f) : N (2*m) ≤ r+1 := by
  obtain ⟨k,pk,hk⟩ := many m
  have l := (pk.map f inj).le (sizeV r)
  apply Classical.byContradiction; intro h
  have h2 : 4*2^r ≤ 2^N (2*m) := by
    rw [Nat.mul_comm,show 4 = 2^2 by rfl,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hu : 2^N (2*m) ≤ 3*k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (2*m))
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ 2)) hk
  have := Nat.two_pow_pos r
  omega
#print axioms adaptiveLower
end MTG
