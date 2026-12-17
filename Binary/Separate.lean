import Pivot
namespace MTG
set_option autoImplicit false
variable {n : Nat}

-- A constructive separation step over F2.
def Sep (a : V n) (s : List (V n)) :=
  ∃ F : Lin n, F a = true ∧ ∀ x ∈ s, F x = false

theorem sep0 (a : V n) (h : a ≠ z) : Sep a [] := by
  have e : ∃ i, a i = true := by
    apply Classical.byContradiction; intro k
    apply h; funext i; change a i = false
    cases e : a i
    · rfl
    · exact False.elim (k ⟨i,e⟩)
  obtain ⟨i,u⟩ := e
  exact ⟨coord i,u,by simp⟩

theorem addSep (a x : V n) (s : List (V n)) (u : Sep a s) (v : Sep (a ⊹ x) s) :
    Sep a (x::s) := by
  obtain ⟨F,hf,u⟩ := u
  obtain ⟨G,hg,v⟩ := v
  rw [G.plus] at hg
  cases e : F x
  · exact ⟨F,hf,by intro j m; rcases List.mem_cons.mp m with rfl|m; exact e; exact u j m⟩
  · cases k : G a
    · have m : G x = true := by simpa [k] using hg
      refine ⟨F.sum G,by simp [Lin.sum,k,hf],?_⟩
      intro j h
      rcases List.mem_cons.mp h with rfl|h
      · simp [Lin.sum,e,m]
      · simp [Lin.sum,u j h,v j h]
    · have m : G x = false := by simpa [k] using hg
      exact ⟨G,k,by intro j h; rcases List.mem_cons.mp h with rfl|h; exact m; exact v j h⟩

theorem fourLin (a b c d : V n) (ha : a ≠ z) (hb : b ≠ z) (hc : c ≠ z) (hd : d ≠ z)
    (t1 : a ⊹ b ≠ c) (t2 : a ⊹ b ≠ d) (t3 : a ⊹ c ≠ d) (t4 : b ⊹ c ≠ d) :
    ∃ F : Lin n, F a = true ∧ F b = true ∧ F c = true ∧ F d = true := by
  have s : Sep a [a ⊹ b, a ⊹ c, a ⊹ d] := by
    apply addSep
    · apply addSep
      · apply addSep
        · exact sep0 _ ha
        · rw [← add_assoc,add_self,z_add]; exact sep0 _ hd
      · rw [← add_assoc,add_self,z_add]
        apply addSep
        · exact sep0 _ hc
        · apply sep0; rw [← add_assoc,add_comm c a,ne_eq,add_eq_z]; exact t3
    · rw [← add_assoc,add_self,z_add]
      apply addSep
      · apply addSep
        · exact sep0 _ hb
        · apply sep0; rw [← add_assoc,add_comm b a,ne_eq,add_eq_z]; exact t2
      · apply addSep
        · apply sep0; rw [← add_assoc,add_comm b a,ne_eq,add_eq_z]; exact t1
        · apply sep0
          rw [add_assoc b,← add_assoc (a ⊹ c),add_comm a c,undo,← add_assoc,ne_eq,add_eq_z]
          exact t4
  obtain ⟨F,h,f⟩ := s
  have eq (x : V n) (m : a ⊹ x ∈ [a ⊹ b, a ⊹ c, a ⊹ d]) : F x = true :=
    (xor0.mp ((F.plus a x).symm.trans (f _ m))).symm.trans h
  exact ⟨F,h,eq b (by simp),eq c (by simp),eq d (by simp)⟩

theorem tripleFree {A B C : Alt (n+1)} (a : A.nd)
    {x y w : V n} (hx : Rad A.sub x) (hy : Rad B.sub y) (hw : Rad C.sub w)
    (localEq : ∀ i, (∀ u, A.sub u (axis i) = B.sub u (axis i)) ∨
      (∀ u, A.sub u (axis i) = C.sub u (axis i))) : x ⊹ y ≠ w := by
  intro rel
  have radY : Rad A.sub y := by
    refine ⟨hy.1,?_⟩
    have same : A.sub.row y = zeroL := by
      apply Lin.byAxis; intro i
      rcases localEq i with h|h
      · exact (h y).trans (hy.2 _)
      · have e := (h w).trans (hw.2 _)
        rw [← rel,A.sub.plus,hx.2,Bool.false_xor] at e; exact e
    exact fun u => congrArg (fun L : Lin n => L u) same
  have e := radicalUnique a hx radY
  rw [e,add_self] at rel; exact hw.1 rel.symm

theorem majority (a b c d e f : Bool) :
    ((a=b ∨ a=c) ∧ (d=e ∨ d=f)) ∨ ((b=a ∨ b=c) ∧ (e=d ∨ e=f)) ∨
      ((c=a ∨ c=b) ∧ (f=d ∨ f=e)) := by revert a b c d e f; decide
end MTG
