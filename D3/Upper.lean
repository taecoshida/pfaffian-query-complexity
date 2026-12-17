import Query
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

variable {H : Graph V} {A B : Mat V K} {t : K} {x y z i : V}
theorem Same.sub (h : Same A B l) (f : r ⊆ l) : Same A B r :=
  fun _ hi _ hj => h _ (f hi) _ (f hj)

theorem holePivot (nd : (z::x::y::l).Nodup)
    (e : pf A (n+2) (z::x::y::l) ≠ 0) :
    ∃ i s, (x::y::l).Perm (i::s) ∧ ∀ B : Mat V K,
      pf B (n+2) (z::x::y::l) ≠ 0 →
      Same A B (x::l) → Same A B (y::l) → pf B (n+1) s ≠ 0 := by
  by_cases hy : pf A (n+1) (y::l) = 0
  case neg => exact ⟨x,_,.refl _,fun _ _ _ h => (pfEq h) ▸ hy⟩
  by_cases hx : pf A (n+1) (x::l) = 0
  case neg => exact ⟨y,_,.swap _ _ _,fun _ _ h _ => (pfEq h) ▸ hx⟩
  suffices h : ∃ j s, l.Perm (j::s) ∧ ∀ B : Mat V K,
      pf B (n+2) (z::x::y::l) ≠ 0 →
      Same A B (x::l) → Same A B (y::l) → pf B (n+1) (x::y::s) ≠ 0 by
    obtain ⟨j,s,p,f⟩ := h
    exact ⟨j,_,((p.cons y).cons x).trans (((List.Perm.swap j y s).cons x).trans (.swap _ _ _)),f⟩
  by_cases g : ∃ j s, l.Perm (j::s) ∧ pf A n s ≠ 0
  · obtain ⟨j,s,p,f⟩ := g
    refine ⟨j,s,p,?_⟩
    intro B nz X Y
    have u := (nzPerm (((p.cons y).cons x).cons z)).mp nz
    have v : pf B n s ≠ 0 := by
      rw [← pfEq (X.sub (r:=s) (fun _ k => .tail _ (p.mem_iff.mpr (.tail _ k))))]
      exact f
    have x0 : pf B (n+1) (x::j::s) = 0 := by
      apply Classical.byContradiction; intro ne
      apply ((nzPerm (p.cons x)).mpr ne); rw [← pfEq X,hx]
    have y0 : pf B (n+1) (y::j::s) = 0 := by
      apply Classical.byContradiction; intro ne
      apply ((nzPerm (p.cons y)).mpr ne); rw [← pfEq Y,hy]
    have rel := overlap B n z x y j s x0 y0
    intro zero; rw [zero] at rel; grind
  · have ne : cut (fun j s => A z j * pf A (n+1) (x::y::s)) l ≠ 0 := by
      simp only [pf,cut] at e
      intro zero
      apply e
      change A z x * pf A (n+1) (y::l) - (A z y * pf A (n+1) (x::l) -
        cut (fun j s => A z j * pf A (n+1) (x::y::s)) l) = 0
      rw [hx,hy,zero]; grind
    obtain ⟨j,s,p,f⟩ := pick ne
    refine ⟨j,s,p,?_⟩
    intro B _ X Y
    have v : pf A n s = 0 := Classical.byContradiction (fun ne => g ⟨j,s,p,ne⟩)
    have w := linear (A:=A) (B:=B) (l:=s) x y n (by
      intro a ha b hb
      have sub (i : V) (k : i ∈ s) : i ∈ l := p.mem_iff.mpr (.tail _ k)
      rcases List.mem_cons.mp hb with rfl|h
      · exact X a (.tail _ (sub a ha)) _ (.head _)
      rcases List.mem_cons.mp h with rfl|h
      · exact Y a (.tail _ (sub a ha)) _ (.head _)
      · exact X a (.tail _ (sub a ha)) b (.tail _ (sub b h)))
    rw [v] at w
    intro zero; rw [zero] at w; grind

theorem fullPivot (e : pf A (n+1) (a::l) ≠ 0) :
    ∃ i s, l.Perm (i::s) ∧ pf A n s ≠ 0 := by
  rw [pf] at e
  obtain ⟨i,s,p,h⟩ := pick e
  exact ⟨i,s,p,by intro he; rw [he] at h; grind⟩

theorem shapeLive (nd : l.Nodup) (ht : t ≠ 0) (h : Shape H l) :
    Live H l (n+1) t := by
  obtain ⟨z,s,p,iso,cl⟩ := h
  by_cases k : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ¬H x y
  · obtain ⟨x,X,y,Y,d,m⟩ := k
    obtain ⟨r,q⟩ := pull2 X Y d
    have cp := p.trans (q.cons z)
    have gn := cp.nodup_iff.mp nd
    apply Live.back cp ht
    intro u hu A e
    obtain ⟨i,w,j,f⟩ := holePivot (n:=n) gn (A:=A) (by rw [e]; exact hu)
    refine ⟨z,i,w,j.cons _,iso i (q.mem_iff.mpr (j.mem_iff.mpr (.head _))),?_⟩
    intro B be ag
    apply f B (by rw [be]; exact hu)
    all_goals
      have g := cl x X y Y d m
      have sub (i : V) (hi : i ∈ x::y::r) := q.mem_iff.mpr hi
      simp only [List.nodup_cons,List.mem_cons] at gn
      intro a ha b hb
      by_cases eq : a = b
      · subst b; rw [A.diag,B.diag]
      have ha' : a ∈ x::y::r := by simp only [List.mem_cons] at *; grind
      have hb' : b ∈ x::y::r := by simp only [List.mem_cons] at *; grind
      apply ag _ (.tail _ ha') _ (.tail _ hb')
      apply Classical.byContradiction; intro bad
      have o := g a (sub _ ha') b (sub _ hb') eq bad
      unfold edge at o; simp only [List.mem_cons] at ha hb; grind
  · apply Live.back p ht
    intro u hu A e
    obtain ⟨i,r,q,f⟩ := fullPivot (n:=n+1) (a:=z) (l:=s) (A:=A) (by rw [e]; exact hu)
    refine ⟨z,i,r,q.cons _,iso i (q.mem_iff.mpr (.head _)),?_⟩
    intro B _ ag
    have sub (a : V) (ha : a ∈ r) := q.mem_iff.mpr (.tail _ ha)
    have sa : Same A B r := by
      intro a ha b hb
      by_cases d : a = b
      · subst b; rw [A.diag,B.diag]
      exact ag _ (.tail _ (sub _ ha)) _ (.tail _ (sub _ hb))
        (Classical.byContradiction fun m => k ⟨a,sub _ ha,b,sub _ hb,d,m⟩)
    rw [← pfEq sa]; exact f
end D3
