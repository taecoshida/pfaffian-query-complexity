import Block
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

variable {H : Graph V} {e f : V} {t : K}

theorem length2 (h : l.length = 2) : ∃ i j, l = [i,j] := by
  obtain _|⟨i,_|⟨j,_|⟨k,r⟩⟩⟩ := l <;> simp at h
  exact ⟨_,_,rfl⟩

theorem length4 (h : l.length = 4) : ∃ i j k m, l = [i,j,k,m] := by
  obtain _|⟨i,_|⟨j,r⟩⟩ := l <;> simp at h
  obtain ⟨k,m,rfl⟩ := length2 (l:=r) (by omega)
  exact ⟨_,_,_,_,rfl⟩

def Fork (H : Graph V) (l : List V) :=
  ∃ a b c d, l.Perm [a,b,c,d] ∧ H a b ∧ H a c ∧ ¬ H b d ∧ ¬ H c d ∧ (H a d → ¬H b c)

theorem fork (ht : t ≠ 0) (nd : l.Nodup) (len : l.length = 4) (w : Live H l 1 t) :
    Fork H l := by
  obtain ⟨a,b,r,p,h⟩ := hasEdge (n:=0) nd len w
  obtain ⟨c,d,rfl⟩ := length2 (l:=r) (by have := p.length_eq; simp at this; omega)
  have g : ∃ i j k m, l.Perm [i,j,k,m] ∧ H i j ∧ H i k := by
    have nd := p.nodup_iff.mp nd
    obtain ⟨u,_,v⟩ := Live.move p ht w
    have pabdc : [a,b,c,d].Perm [a,b,d,c] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    have pbacd : [a,b,c,d].Perm [b,a,c,d] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    have pbadc : [a,b,c,d].Perm [b,a,d,c] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    by_cases x : H a c
    · exact ⟨_,_,_,_,p,h,x⟩
    by_cases y : H a d
    · exact ⟨_,_,_,_,p.trans pabdc,h,y⟩
    by_cases z : H b c
    · exact ⟨_,_,_,_,p.trans pbacd,H.sym h,z⟩
    by_cases u : H b d
    · exact ⟨_,_,_,_,p.trans pbadc,H.sym h,u⟩
    exact False.elim (cycle4 nd v x y z u)
  obtain ⟨i,j,k,m,q,g1,g2⟩ := g
  have dr := q.nodup_iff.mp nd
  have none (a b c d : V) (v : [i,j,k,m].Perm [a,b,c,d]) (e : H a b) (f : H c d) : False := by
    obtain ⟨_,hu,k⟩ := Live.move (q.trans v) ht w
    exact noFour hu (v.nodup_iff.mp dr) k e f
  have s : [i,j,k,m].Perm [i,k,j,m] := (List.Perm.swap k j _).cons _
  have u : [i,j,k,m].Perm [i,m,j,k] := (((List.Perm.swap m k _).cons j).trans (.swap _ _ _)).cons i
  exact ⟨i,j,k,m,q,g1,g2,none _ _ _ _ s g2,none _ _ _ _ (.refl _) g1,none _ _ _ _ u⟩

theorem four (ht : t ≠ 0) (nd : l.Nodup) (len : l.length = 4) :
    Win H l 1 t ↔ Shape H l ∨ Star H l := by
  rw [win_iff_live nd]
  constructor
  · intro w
    obtain ⟨a,b,c,d,p,x,y,j,k,g⟩ := fork ht nd len w
    by_cases z : H a d
    · exact .inr ⟨a,b,c,d,p,x,y,z,g z,j,k⟩
    left
    have nd := p.nodup_iff.mp nd
    have pdabc : [a,b,c,d].Perm [d,a,b,c] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    refine ⟨d,[a,b,c],p.trans pdabc,?_,?_⟩
    · intro i hi m; have := H.sym m; simp at hi; grind
    · have := H.sym x; have := H.sym y
      unfold Close edge; simp only [List.mem_cons,List.not_mem_nil]; grind
  · rintro (g|g)
    · exact shapeLive nd ht g
    · exact starLive ht g
end D3
