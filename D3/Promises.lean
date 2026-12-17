import Main
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

variable {t : K} {H : Graph V} {S : K → Prop} {bgt : Nat}

def Single (S : K → Prop) := ∃ t, t ≠ 0 ∧ ∀ x, S x ↔ x = t
def Plan (H : Graph V) (l : List V) (m : Nat) (S : K → Prop) (bgt : Nat) :=
  ∃ R : (V → V → Option K) → Graph V, ∀ A : Mat V K, S (pf A m l) →
    cost H l + cost (R (view H l A)) l ≤ bgt ∧
    ∀ B : Mat V K, S (pf B m l) → view H l A = view H l B →
      view (R (view H l A)) l A = view (R (view H l A)) l B → Same A B l
def Fixed (H : Graph V) (l : List V) (m : Nat) (S : K → Prop) :=
  ∀ A B : Mat V K, S (pf A m l) → S (pf B m l) → view H l A = view H l B → Same A B l
def noneG (V : Type) : Graph V := ⟨fun _ _ => False, fun h => h⟩
def allG (V : Type) : Graph V := ⟨fun _ _ => True, fun h => h⟩

theorem fixed_all (l : List V) (m : Nat) (S : K → Prop) : Fixed (allG V) l m S :=
  fun _ _ _ _ h i hi j hj => viewEq.mp h i hi j hj True.intro

theorem fullPlan (nd : l.Nodup) (m : Nat) (S : K → Prop) :
    Plan (noneG V) l m S (N l.length) := by
  refine ⟨fun _ => allG V,?_⟩
  intro A ha
  rw [costNone (H:=noneG V) (fun _ _ _ _ _ h => h) nd,
    costAll (H:=allG V) (fun _ _ _ _ _ => True.intro) nd,Nat.zero_add]
  exact ⟨Nat.le_refl _,fun B hb _ => fixed_all l m S A B ha hb⟩

theorem fixed_lower (nd : l.Nodup) (len : l.length = 2*n+4) (ne : ∃ t, S t)
    (h : Fixed H l (n+2) S) : N l.length ≤ cost H l := by
  obtain ⟨t,ht⟩ := ne
  have w : Batches (noneG V) l (n+2) t (cost H l) := by
    refine ⟨fun _ => H,?_⟩
    intro A ha
    rw [costNone (H:=noneG V) (fun _ _ _ _ _ k => k) nd,Nat.zero_add]
    exact ⟨Nat.le_refl _,fun B hb _ => h A B (ha.symm ▸ ht) (hb.symm ▸ ht)⟩
  apply Nat.le_of_not_gt; intro lt
  obtain ⟨i,j,r,_,k⟩ := hasEdge nd len ((win_iff_live nd).mp (firstWin nd lt w))
  exact k

theorem changeFormula (A : Mat V K) (nd : l.Nodup) (p : l.Perm (a::b::r)) (n : Nat) :
    ∃ u : K, ∀ x, pf (put A a b x) (n+1) l = pf A (n+1) l + (x - A a b)*u := by
  obtain ⟨k,_,g⟩ := permPf K p
  have f (B : Mat V K) : pf B (n+1) l = k * pf B (n+1) (a::b::r) := g B _ []
  have ab : a ≠ b := by have := p.nodup_iff.mp nd; simp at this; grind
  refine ⟨k*pf A n r,?_⟩; intro x
  have e : except l a b A (put A a b x) := fun _ _ _ _ h => (putOther _ _ h).symm
  have q := decomp (n:=n) p nd e
  rw [putHere _ _ ab] at q
  rw [f,f A]; grind

theorem zeroPf (n : Nat) (l : List V) : pf (zeroMat V K) (n+1) l = 0 := by
  cases l with
  | nil => rfl
  | cons a l =>
    rw [pf]; apply cut0; intro i s _
    exact Semiring.zero_mul _

theorem wiggle (nd : l.Nodup) (len : l.length = 2*n+4) (ne : ∃ t, S t) (h : ¬ Single S) :
    ∃ A : Mat V K, S (pf A (n+2) l) ∧ ∀ a b r, l.Perm (a::b::r) →
      ∃ x, x ≠ A a b ∧ S (pf (put A a b x) (n+2) l) := by
  by_cases z : S 0
  · refine ⟨zeroMat _ _,by rw [zeroPf]; exact z,?_⟩
    intro a b r p
    refine ⟨1,Ne.symm Field.zero_ne_one,?_⟩
    have e : except l a b (zeroMat V K) (put (zeroMat V K) a b 1) :=
      fun _ _ _ _ m => (putOther _ _ m).symm
    have f := decomp (n:=n+1) p nd e
    rw [zeroPf,zeroPf] at f
    have v : pf (put (zeroMat V K) a b 1) (n+2) (a::b::r) = 0 := by grind
    have u : pf (put (zeroMat V K) a b 1) (n+2) l = 0 :=
      Classical.byContradiction fun m => (nzPerm p).mp m v
    rw [u]; exact z
  obtain ⟨t,ht⟩ := ne
  have nt : t ≠ 0 := by intro e; exact z (e ▸ ht)
  have other : ∃ y, S y ∧ y ≠ t := by
    apply Classical.byContradiction; intro k
    exact h ⟨t,nt,fun x => ⟨fun sx => Classical.byContradiction (fun d => k ⟨x,sx,d⟩),
      fun e => e.symm ▸ ht⟩⟩
  obtain ⟨y,hy,d⟩ := other
  obtain ⟨A,hA⟩ := existsPf (n:=n+1) nd (by omega) t
  refine ⟨A,by rw [hA]; exact ht,?_⟩
  intro a b r p
  obtain ⟨u,f⟩ := changeFormula A nd p (n+1)
  by_cases k : u = 0
  · refine ⟨A a b + 1,by grind,?_⟩
    rw [f,hA,k,Semiring.mul_zero,Semiring.add_zero]; exact ht
  · refine ⟨A a b + (y-t)/u,by grind,?_⟩
    rw [f,hA,show t + (A a b + (y-t)/u - A a b)*u = y from by grind]
    exact hy

theorem unchanged {A : Mat V K} (x : K) (k : ¬ H a b) :
    view H l A = view H l (put A a b x) := by
  apply viewEq.mpr
  intro i hi j hj g
  symm; apply putOther
  have := H.sym g; unfold edge; grind

theorem otherLower (nd : l.Nodup) (len : l.length = 2*n+4) (ne : ∃ t, S t)
    (h : ¬Single S) (plan : Plan H l (n+2) S bgt) : N l.length ≤ bgt := by
  obtain ⟨A,ha,f⟩ := wiggle nd len ne h
  obtain ⟨R,g⟩ := plan
  apply Nat.le_of_not_gt; intro bad
  obtain ⟨a,b,r,p,m,k⟩ := enough nd (Nat.lt_of_le_of_lt (g A ha).1 bad)
  obtain ⟨x,d,u⟩ := f a b r p
  have v := (g A ha).2 _ u (unchanged _ m) (unchanged _ k)
  have e := v a (p.mem_iff.mpr (.head _)) b (p.mem_iff.mpr (.tail _ (.head _)))
  have ab : a ≠ b := by have := p.nodup_iff.mp nd; simp at this; grind
  rw [putHere _ _ ab] at e
  exact d e.symm

theorem savings (nd : l.Nodup) (len : l.length = 2*n+4) (ne : ∃ t, S t) :
    (∃ H, Plan H l (n+2) S (N l.length - 1)) ↔ Single S := by
  constructor
  · rintro ⟨H,w⟩
    apply Classical.byContradiction; intro k
    have := otherLower nd len ne k w
    have pos : 0 < N l.length := by rw [len,Ns]; omega
    omega
  · rintro ⟨t,ht,g⟩
    obtain ⟨H,⟨R,f⟩,_⟩ := attained t ht nd len
    exact ⟨H,R,fun A h => ⟨(f A ((g _).mp h)).1,fun B v => (f A ((g _).mp h)).2 B ((g _).mp v)⟩⟩
#print axioms fixed_lower
#print axioms fullPlan
#print axioms otherLower
#print axioms savings
end D3
