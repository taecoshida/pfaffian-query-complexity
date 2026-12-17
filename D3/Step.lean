import Dense
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

variable {H : Graph V} {x y z : V}

theorem Close.sub (h : Close H l) (sub : r ⊆ l) : Close H r :=
  fun a ha b hb n m i hi j hj => h a (sub ha) b (sub hb) n m i (sub hi) j (sub hj)

theorem isoAny (p : l.Perm (z::r)) (iso : Iso H z r)
    (ma : a ∈ l) (d : z ≠ a) : ¬H z a :=
  iso a ((List.mem_cons.mp (p.mem_iff.mp ma)).resolve_left (Ne.symm d))

theorem removeIso (h : Shape H (z::l)) (iso : Iso H z l) (nd : (z::l).Nodup)
    (len : 3 ≤ l.length) : Close H l := by
  obtain ⟨i,r,p,_,cl⟩ := h
  have dr := p.nodup_iff.mp nd
  by_cases e : z = i
  · subst i; exact cl.sub (fun _ m => p.cons_inv.mem_iff.mp m)
  have m : z ∈ r := (List.mem_cons.mp (p.mem_iff.mp (.head _))).resolve_left e
  have size := p.length_eq
  simp only [List.length_cons] at size
  obtain ⟨j,hj,n,f⟩ := pairClose cl (by omega) (List.nodup_cons.mp dr).2 m
  exact False.elim (isoAny (List.Perm.refl (z::l)) iso (p.mem_iff.mpr (.tail _ hj)) n f)

theorem restore (e : H a b) (nd : (a::b::z::l).Nodup) (h : Shape H (a::b::z::l))
    (cl : Close H l) (len : 3 ≤ l.length) : ¬H z a ∧ ¬H z b := by
  obtain ⟨i,s,p,iso,_⟩ := h
  have m := p.mem_iff.mpr (List.Mem.head _)
  have f {u : V} (m : u ∈ a::b::z::l) := isoAny p iso m
  have dr := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).2
  have ab : a ≠ b := by simp at nd; exact nd.1.1
  rcases List.mem_cons.mp m with rfl|m
  · exact False.elim (f (by simp : b ∈ _::b::z::l) ab e)
  rcases List.mem_cons.mp m with rfl|m
  · exact False.elim (f (by simp : a ∈ a::_::z::l) (Ne.symm ab) (H.sym e))
  rcases List.mem_cons.mp m with rfl|m
  · simp at nd
    exact ⟨f (by simp) (by grind),f (by simp) (by grind)⟩
  obtain ⟨j,u,n,g⟩ := pairClose cl len dr m
  exact False.elim (f (.tail _ (.tail _ (.tail _ u))) n g)

theorem jump (a b : V) (u l : List V) :
    (u ++ a::b::l).Perm (a::b::(u ++ l)) :=
  List.perm_middle.trans (List.perm_middle.cons _)

def Next (H : Graph V) (l : List V) :=
  ∀ a b s, l.Perm (a::b::s) → H a b → Shape H s

theorem step (len : 8 ≤ l.length) (nd : l.Nodup) (g : Next H l)
    (p : l.Perm (a::b::r)) (e : H a b) : Shape H l := by
  obtain ⟨z,C,q,iso,cl⟩ := g a b r p e
  have base := p.trans ((q.cons b).cons a)
  have dn := base.nodup_iff.mp nd
  have size := base.length_eq
  simp only [List.length_cons] at size
  have dC := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp dn).2).2).2
  obtain ⟨x,m,_⟩ := fresh (r:=[]) dC (by simp; omega)
  obtain ⟨y,my,n,h⟩ := pairClose cl (by omega) dC m
  obtain ⟨D,v⟩ := pull2 m my n
  have sub : D ⊆ C := fun _ k => v.mem_iff.mpr (.tail _ (.tail _ k))
  have j := (base.trans (((v.cons z).cons b).cons a)).trans (jump x y [a,b,z] D)
  have dd := (List.nodup_cons.mp (List.nodup_cons.mp (j.nodup_iff.mp nd)).2).2
  have u := v.length_eq
  simp only [List.length_cons] at u
  have o := restore e (z:=z) (l:=D) dd (g x y _ j h) (cl.sub sub) (by omega)
  have big : Iso H z (a::b::C) := by
    intro i mi; rcases List.mem_cons.mp mi with rfl|mi
    · exact o.1
    rcases List.mem_cons.mp mi with rfl|mi
    · exact o.2
    exact iso _ mi
  have pz : l.Perm (z::a::b::C) := base.trans (List.perm_middle (l₁:=[a,b]) (l₂:=C))
  have ds := (List.nodup_cons.mp (pz.nodup_iff.mp nd)).2
  refine ⟨z,_,pz,big,?_⟩
  apply closeOfDelete ds (by simp; omega)
  · intro i j r pr ij
    have r0 := (pz.trans (pr.cons z)).trans (jump i j [z] r)
    have d0 := (List.nodup_cons.mp (List.nodup_cons.mp (r0.nodup_iff.mp nd)).2).2
    have t := pr.length_eq
    simp only [List.length_cons] at t
    exact removeIso (g _ _ _ r0 ij) (fun x mx => big x (pr.mem_iff.mpr (.tail _ (.tail _ mx))))
      d0 (by omega)
  · have ab : a ≠ b := by simp at dn; grind
    exact ⟨a,.head _,b,.tail _ (.head _),ab,e⟩
end D3
