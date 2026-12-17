import Genesis
/- A smaller first batch. Leave both the star at 0 and the edge (1,2) unknown. -/
namespace MTG
set_option autoImplicit false
variable {n : Nat}
def samePart (C D : Alt (n+2)) := C.top.rest = D.top.rest ∧ C.sub = D.sub
def bit (C : Alt (n+2)) := C.top e
theorem agree {C D : Alt (n+2)} (h : samePart C D) (b : bit C = bit D) : C = D := by
  apply byBlocks _ h.2
  apply Lin.byAxis; intro i; cases i using Fin.cases with
  | zero => rw [axis0]; exact b
  | succ i =>
    rw [axisS]
    exact congrArg (fun f : Lin n => f (axis i)) h.1

theorem radicalUnique {A : Alt (n+1)} (h : A.nd) {x y : V n}
    (u : Rad A.sub x) (v : Rad A.sub y) : x = y := by
  apply add_eq_z.mp
  apply Classical.byContradiction; intro t
  have r : Rad A.sub (x ⊹ y) := ⟨t,fun a => by rw [A.sub.plus,u.2,v.2]; rfl⟩
  have q := forced h r
  rw [A.top.plus,forced h u,forced h v] at q
  contradiction

def wedge (x y : V (n+2)) := ((hd x && hd (tl y)) ^^ (hd y && hd (tl x)))
theorem variation {C D : Alt (n+2)} (h : samePart C D) (b : bit C ≠ bit D)
    (x y : V (n+2)) : (C x y ^^ D x y) = wedge x y := by
  have v (u : V (n+1)) : (C.top u ^^ D.top u) = hd u := by
    have eq : C.top.sum D.top = coord 0 := by
      apply Lin.byAxis; intro i
      cases i using Fin.cases with
      | zero =>
        rw [axis0]; change (bit C ^^ bit D) = true
        cases a : bit C <;> cases d : bit D <;> simp_all
      | succ i =>
        rw [axisS]; change (C.top.rest (axis i) ^^ D.top.rest (axis i)) = false
        rw [h.1,Bool.xor_self]
    exact congrArg (fun k : Lin (n+1) => k u) eq
  have u : (C.sum D) x y = (border (C.top.sum D.top) (C.sub.sum D.sub)) x y := by
    exact congrArg (fun R : Alt (n+2) => R x y) (blocks (C.sum D)).symm
  change (C.sum D) x y = _
  rw [u]
  simp [border,Alt.sum,Lin.sum,h.2,v,wedge]

theorem commonPivot {A B : Alt (n+3)} (ha : A.nd) (hb : B.nd)
    (h : samePart A.sub B.sub) {x y : V (n+2)} (u : Rad A.sub x) (v : Rad B.sub y) :
    ∃ i, x i = true ∧ y i = true := by
  have one : ∃ i, x i = true := by
    apply Classical.byContradiction; intro t; apply u.1; funext i
    change x i = false; cases a : x i
    · rfl
    · exact False.elim (t ⟨i,a⟩)
  by_cases eq : x = y
  · obtain ⟨i,hi⟩ := one; exact ⟨i,hi,eq ▸ hi⟩
  have b : bit A.sub ≠ bit B.sub := fun k => eq (radicalUnique ha u ((agree h k).symm ▸ v))
  have E := variation h b
  have nzx : hd x = true ∨ hd (tl x) = true := by
    apply Classical.byContradiction; intro t
    simp at t
    apply eq; apply radicalUnique hb _ v
    refine ⟨u.1,fun a => ?_⟩
    have r := E x a
    simpa [wedge,u.2,t.1,t.2] using r
  have nzy : hd y = true ∨ hd (tl y) = true := by
    apply Classical.byContradiction; intro t
    simp at t
    apply eq; apply radicalUnique ha u
    refine ⟨v.1,fun a => ?_⟩
    have r := E y a
    simpa [wedge,v.2,t.1,t.2] using r
  have w := E x y
  rw [u.2,B.sub.sym x y,v.2] at w
  unfold wedge at w
  have both : (hd x = true ∧ hd y = true) ∨ (hd (tl x) = true ∧ hd (tl y) = true) := by
    exact (show ∀ a b c d : Bool, (false ^^ false) = ((a && d) ^^ (c && b)) →
      (a = true ∨ b = true) → (c = true ∨ d = true) →
      ((a = true ∧ c = true) ∨ (b = true ∧ d = true)) by decide) _ _ _ _ w nzx nzy
  rcases both with p | p
  · exact ⟨0,p⟩
  · exact ⟨Fin.succ 0,p⟩
#print axioms commonPivot
end MTG
