import Sizes
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

variable {H : Graph V} {t : K} {x y z : V} {bgt : Nat}
def addEdge (H : Graph V) (a b : V) : Graph V :=
  ⟨fun i j => H i j ∨ edge a b i j,fun h => by
    rcases h with h|h
    · exact .inl (H.sym h)
    · right; unfold edge at *; grind⟩

theorem addCost (nd : l.Nodup) (p : l.Perm (a::b::r)) (m : ¬ H a b) :
    cost (addEdge H a b) l = cost H l + 1 := by
  have g : N l.length = cost (addEdge H a b) l + cost (remaining H a b) l := by
    apply countSum Eq (by intros; omega) rfl nd
    intro i hi j hj _
    simp only [wt,remaining,addEdge]; grind
  have := remainCost nd p m; omega

theorem promote (nd : l.Nodup) (h : Batches H l (n+1) t bgt)
    (lt : bgt+1 < N l.length) (p : l.Perm (a::b::r)) (m : ¬H a b) :
    Win (addEdge H a b) l n t := by
  obtain ⟨S,g⟩ := h
  intro A ha
  let D := addEdge H a b
  have costD : cost D l = cost H l + 1 := addCost nd p m
  have small : cost D l + cost (S (view H l A)) l < N l.length := by have := (g A ha).1; omega
  obtain ⟨i,j,s,q,u,v⟩ := enough nd small
  refine ⟨i,j,s,q,u,?_⟩
  intro B C hb hc ab ac ex
  have y : view H l A = view H l B := viewEq.mpr (fun a x b z k => ab a x b z (.inl k))
  have z : view H l A = view H l C := viewEq.mpr (fun a x b z k => ac a x b z (.inl k))
  have k : agree (S (view H l A)) l B C := by
    intro x hx w hw f
    have := (S (view H l A)).sym f
    apply ex _ hx _ hw; unfold edge; grind
  have same := (g B hb).2 C hc (y.symm.trans z) (by rw [← y]; exact viewEq.mpr k)
  exact same _ (q.mem_iff.mpr (.head _)) _ (q.mem_iff.mpr (.tail _ (.head _)))

theorem noMatch4 (ht : t ≠ 0) (nd : l.Nodup) (p : l.Perm [a,b,c,d])
    (win : Win H l 1 t) (x : H a b) (y : H c d) : False := by
  obtain ⟨_,g,h⟩ := Live.move p ht ((win_iff_live nd).mp win)
  exact noFour g (p.nodup_iff.mp nd) h x y

theorem totalLower (ht : t ≠ 0) (nd : l.Nodup) (len : l.length = 2*n+4)
    (w : Batches H l (n+2) t bgt) : N l.length - 1 ≤ bgt := by
  apply Classical.byContradiction; intro no
  have win := firstWin nd (by omega) w
  have pr {i j : V} {s : List V} (p : l.Perm (i::j::s)) (m : ¬ H i j) := promote nd w (by omega) p m
  rcases (classification ht nd len).mp win with big|⟨l4,st⟩
  · obtain ⟨z,s,p,iso,cl⟩ := big
    have size := p.length_eq
    simp only [List.length_cons] at size
    have ds := List.nodup_cons.mp (p.nodup_iff.mp nd)
    obtain ⟨b,mb,_⟩ := fresh (r:=[]) ds.2 (by simp; omega)
    obtain ⟨c,mc,bc,e⟩ := pairClose cl (by omega) ds.2 mb
    obtain ⟨a,ma,ne⟩ := fresh (r:=[b,c]) ds.2 (by simp; omega)
    simp at ne
    obtain ⟨r,q⟩ := pull ma
    have pq := p.trans (q.cons z)
    have u := pr pq (iso a ma)
    have za : addEdge H z a z a := .inr (.inl ⟨rfl,rfl⟩)
    rcases (classification ht nd len).mp u with h|⟨l4,_⟩
    · obtain ⟨i,y,g,k,_⟩ := h
      have mi := p.mem_iff.mp (g.mem_iff.mpr (.head _))
      rcases List.mem_cons.mp mi with rfl|h
      · exact isoAny g k (p.mem_iff.mpr (.tail _ ma)) (by have := ds.1; grind) za
      obtain ⟨j,mj,d,f⟩ := pairClose cl (by omega) ds.2 h
      exact isoAny g k (p.mem_iff.mpr (.tail _ mj)) d (.inl f)
    · have hn : n = 0 := by omega
      subst n
      have x := (List.mem_cons.mp (q.mem_iff.mp mb)).resolve_left (Ne.symm ne.1)
      have y := (List.mem_cons.mp (q.mem_iff.mp mc)).resolve_left (Ne.symm ne.2)
      obtain ⟨r',q'⟩ := pull2 x y bc
      have nr : r' = [] := by
        have := q.length_eq; have := q'.length_eq
        apply List.eq_nil_of_length_eq_zero
        simp only [List.length_cons] at *; omega
      subst r'
      exact noMatch4 ht nd (pq.trans ((q'.cons a).cons z)) u za (.inl e)
  · obtain ⟨a,b,c,d,p,_,_,h,m,_,_⟩ := st
    have hn : n = 0 := by omega
    subst n
    have q : [a,b,c,d].Perm [b,c,a,d] :=
      (List.Perm.swap b a _).trans ((List.Perm.swap c a _).cons b)
    have u := pr (p.trans q) m
    exact noMatch4 ht nd (p.trans q) u (.inr (.inl ⟨rfl,rfl⟩)) (.inl h)

#print axioms totalLower
end D3
