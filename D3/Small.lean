import Reduce
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

variable {H : Graph V} {A B : Mat V K} {t : K}

def zeroMat (V K : Type) [Field K] : Mat V K :=
  ⟨fun _ _ => 0,by intros; grind,by intros; rfl⟩

theorem twoPf (A : Mat V K) (a b : V) : pf A 1 [a,b] = A a b := by
  simp only [pf,cut]; grind
theorem fourPf (A : Mat V K) (a b c d : V) :
    pf A 2 [a,b,c,d] = A a b * A c d - A a c * A b d + A a d * A b c := by
  simp only [pf,cut]; grind

theorem existsPf (nd : l.Nodup) (len : l.length = 2*n+2) (t : K) :
    ∃ A : Mat V K, pf A (n+1) l = t := by
  induction n generalizing l with
  | zero =>
    obtain _|⟨a,_|⟨b,_|⟨c,r⟩⟩⟩ := l <;> simp at len
    simp at nd
    exact ⟨put (zeroMat _ _) a b t, (twoPf _ _ _).trans (putHere _ _ nd)⟩
  | succ n ih =>
    obtain _|⟨a,_|⟨b,r⟩⟩ := l <;> simp at len
    have dr := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    obtain ⟨B,h⟩ := ih dr (by omega)
    exact ⟨pad a b B,(padPf nd _ _).trans h⟩

theorem hasEdge (nd : l.Nodup) (len : l.length = 2*n+4)
    (w : Live H l (n+1) t) : ∃ a b r, l.Perm (a::b::r) ∧ H a b := by
  obtain ⟨A,e⟩ := existsPf (n:=n+1) nd (by omega) t
  obtain ⟨a,b,s,p,_,f⟩ := w A e
  apply Classical.byContradiction; intro no
  have sl := p.length_eq
  obtain _|⟨c,r⟩ := s
  · simp at sl; omega
  have q := p.trans ((List.Perm.swap c b r).cons a)
  have dq := q.nodup_iff.mp nd
  obtain ⟨k,h,g⟩ := permPf K q
  have dr := (List.nodup_cons.mp (List.nodup_cons.mp dq).2).2
  obtain ⟨C,ec⟩ := existsPf (n:=n) dr (by simp at sl ⊢; omega) (t/k)
  let B := pad a c C
  have eb : pf B (n+2) l = t := by
    have eq : pf B (n+2) l = k * pf B (n+2) (a::c::b::r) := g B _ []
    rw [eq,padPf dq,ec]; grind
  have sa : agree H l A B := by
    intro i hi j hj z
    by_cases d : i = j
    · subst j; rw [A.diag,B.diag]
    obtain ⟨s,u⟩ := pull2 hi hj d
    exact False.elim (no ⟨i,j,s,u,z⟩)
  have m := lone (b:=a) (f B eb sa) (List.Mem.head _) (by intro i hi; simp only [B,pad]; grind)
  simp at dq m; grind

theorem noPair (nd : [a,b].Nodup) (w : Live H [a,b] 0 t) (e : H a b) : False := by
  obtain ⟨A,u⟩ := existsPf (n:=0) nd rfl t
  obtain ⟨i,j,s,p,k,_⟩ := w A u
  have x := p.mem_iff.mpr (List.Mem.head _)
  have y := p.mem_iff.mpr (List.Mem.tail _ (List.Mem.head _))
  have z := p.nodup_iff.mp nd
  have := H.sym e
  simp at x y z; grind

theorem noFour (ht : t ≠ 0) (nd : [a,b,c,d].Nodup) (w : Live H [a,b,c,d] 1 t)
    (u : H a b) (v : H c d) : False := by
  obtain ⟨j,_,g⟩ := reduce (r:=[c,d]) ht nd w (.refl _) u
  exact noPair (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2 g v

theorem starLive (ht : t ≠ 0) (st : Star H l) : Live H l 1 t := by
  obtain ⟨a,b,c,d,p,h1,h2,h3,g1,g2,g3⟩ := st
  apply Live.back p ht; intro u hu A e
  rw [fourPf] at e
  by_cases ha : A a b ≠ 0
  · have q : [a,b,c,d].Perm [c,d,a,b] :=
      (((List.Perm.swap c b _).cons a).trans (.swap c a _)).trans
        (((List.Perm.swap d b _).cons a).trans (.swap d a _)|>.cons c)
    refine ⟨c,d,_,q,g3,?_⟩
    intro B _ ag; rw [twoPf,← ag a (by simp) b (by simp) h1]; exact ha
  by_cases hb : A a c ≠ 0
  · have q : [a,b,c,d].Perm [b,d,a,c] :=
      (List.Perm.swap b a _).trans (((List.Perm.swap d c _).cons a).trans (.swap d a _)|>.cons b)
    refine ⟨b,d,_,q,g2,?_⟩
    intro B _ ag; rw [twoPf,← ag a (by simp) c (by simp) h2]; exact hb
  · have q : [a,b,c,d].Perm [b,c,a,d] :=
      (List.Perm.swap b a _).trans ((List.Perm.swap c a _).cons b)
    refine ⟨b,c,_,q,g1,?_⟩
    intro B _ ag; rw [twoPf,← ag a (by simp) d (by simp) h3]; grind

theorem exclude {i j x y : V} {s : List V}
    (u : l.Perm (x::y::s)) (v : l.Perm (i::j::r))
    (g : ¬H x y) (f : pf A n s ≠ 0) (e : pf B n s ≠ 0)
    (h : H i j ∨ pf A n r = 0 ∨ pf B n r = 0) : ¬edge i j x y := by
  intro k
  have p : s.Perm r := by
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (u.symm.trans v).cons_inv.cons_inv
    · exact (u.symm.trans (v.trans (.swap _ _ _))).cons_inv.cons_inv
  rcases h with a|b|c
  · have := H.sym a; unfold edge at k; grind
  · exact (nzPerm p |>.mp f) b
  · exact (nzPerm p |>.mp e) c

noncomputable def sparse : List (V × V × K) → Mat V K
| [] => zeroMat V K
| (i,j,k)::s => put (sparse s) i j k

theorem sparseEq (s : List (V × V × K)) (k : K) (x y : V) [DecidableEq V] :
    (sparse ((a,b,k)::s)) x y = if x = a ∧ y = b ∧ x ≠ y then k else
      if x = b ∧ y = a ∧ x ≠ y then -k else (sparse s) x y := by
  rw [sparse]; have h := (sparse s).diag x; simp only [put]; grind

theorem otherAgree {s : List (V × V × K)} (h : agree H l (sparse s) B)
    (g : ¬ H a b) (x : K) : agree H l (sparse ((a,b,x)::s)) B := by
  intro i hi j hj m
  rw [sparse,putOther]
  · exact h i hi j hj m
  · have := H.sym m; unfold edge; grind
theorem agree.symm (e : agree H l A B) : agree H l B A :=
  fun i hi j hj m => (e i hi j hj m).symm
theorem agree.refl (H : Graph V) (l : List V) (A : Mat V K) : agree H l A A :=
  fun _ _ _ _ _ => rfl
end D3
