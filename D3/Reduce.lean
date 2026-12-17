import Upper
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

variable {H : Graph V} {A B : Mat V K} {t : K}

noncomputable def pad (a b : V) (A : Mat V K) : Mat V K := by
  classical
  exact ⟨fun i j => if i = j then 0 else if i = a ∧ j = b then 1 else
    if i = b ∧ j = a then -1 else if i = a ∨ i = b ∨ j = a ∨ j = b then 0 else A i j,
    by intro i j; have := A.skew i j; grind,
    by intro i; simp⟩

theorem padPf (nd : (a::b::l).Nodup) (A : Mat V K) (n : Nat) :
    pf (pad a b A) (n+1) (a::b::l) = pf A n l := by
  simp only [List.nodup_cons,List.mem_cons] at nd
  have h : Same (pad a b A) A l := by
    intro i hi j hj
    have k := A.diag i
    simp only [pad]; grind
  have u : ex ((pad a b A) a) (fun s => pf (pad a b A) n (b::s)) l = 0 := by
    apply cut0; intro i s p
    have m := p.mem_iff.mpr (List.Mem.head _)
    have w : (pad a b A) a i = 0 := by simp only [pad]; grind
    rw [w]; grind
  have w : (pad a b A) a b = 1 := by simp only [pad]; grind
  rw [two,w,u,pfEq h]; grind

theorem lone (h : pf A (n+1) l ≠ 0) (ha : a ∈ l)
    (zero : ∀ i, i ≠ b → A a i = 0) : b ∈ l := by
  obtain ⟨r,p⟩ := pull ha
  obtain ⟨i,s,q,f⟩ := pick (l:=r) (F:=fun i s => A a i * pf A n s) ((nzPerm p).mp h)
  by_cases eq : i = b
  · subst i; exact p.mem_iff.mpr (.tail _ (q.mem_iff.mpr (.head _)))
  rw [zero i eq] at f; grind

theorem deletePair (nd : (a::b::l).Nodup) (e : H a b)
    (w : Live H (a::b::l) (n+1) t) : Live H l n t := by
  intro A ha
  let D := pad a b A
  have f : pf D (n+2) (a::b::l) = t := (padPf nd A _).trans ha
  obtain ⟨x,y,s,p,k,u⟩ := w D f
  have nz := u D f (fun _ _ _ _ _ => rfl)
  have h : a ∈ s ↔ b ∈ s :=
    ⟨fun ma => lone nz ma (by intro i hi; simp only [D,pad]; grind),
     fun mb => lone nz mb (by intro i hi; simp only [D,pad]; grind)⟩
  have ea := p.mem_iff.mp (List.Mem.head _)
  have eb := p.mem_iff.mp (List.Mem.tail _ (List.Mem.head _))
  have ex := p.mem_iff.mpr (List.Mem.head _)
  have ey := p.mem_iff.mpr (List.Mem.tail _ (List.Mem.head _))
  have ds := p.nodup_iff.mp nd
  have ed := H.sym e
  simp only [List.nodup_cons,List.mem_cons] at ea eb ex ey ds nd
  have ma : a ∈ s := by grind
  have mb := h.mp ma
  have mx : x ∈ l := by grind
  have my : y ∈ l := by grind
  obtain ⟨r,q⟩ := pull2 mx my (by grind)
  have rearr : s.Perm (a::b::r) := by
    have z : (a::b::x::y::r).Perm (x::y::a::b::r) :=
      (((List.Perm.swap x b _).cons a).trans (.swap x a _)).trans
        (((List.Perm.swap y b _).cons a).trans (.swap y a _)|>.cons x)
    exact (p.symm.trans (((q.cons b).cons a).trans z)).cons_inv.cons_inv
  have dr := rearr.nodup_iff.mp ds.2.2
  refine ⟨x,y,r,q,k,?_⟩
  intro B hb ag
  have g : agree H (a::b::l) D (pad a b B) := by
    intro i hi j hj hij
    simp only [List.mem_cons] at hi hj
    simp only [D,pad]
    by_cases m : i ∈ l ∧ j ∈ l
    · rw [ag i m.1 j m.2 hij]
    · grind
  have v := (nzPerm rearr).mp (u (pad a b B) ((padPf (by simp only [List.nodup_cons,List.mem_cons]; exact nd) B _).trans hb) g)
  rw [padPf dr] at v
  exact v

theorem reduce (ht : t ≠ 0) (nd : l.Nodup) (w : Live H l (n+1) t)
    (p : l.Perm (a::b::r)) (e : H a b) : ∃ u : K, u ≠ 0 ∧ Live H r n u := by
  obtain ⟨u,h,g⟩ := Live.move p ht w
  exact ⟨u,h,deletePair (p.nodup_iff.mp nd) e g⟩
end D3
