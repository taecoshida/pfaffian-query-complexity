import Std
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

structure Mat (V K : Type) [Field K] where
  f : V → V → K
  skew : ∀ i j, f i j = - f j i
  diag : ∀ i, f i i = 0

instance : CoeFun (Mat V K) (fun _ => V → V → K) := ⟨Mat.f⟩

def cut (F : V → List V → K) : List V → K
| [] => 0
| i::s => F i s - cut (fun j r => F j (i::r)) s

def pf (A : Mat V K) : Nat → List V → K
| 0, [] => 1
| 0, _::_ => 0
| _+1, [] => 0
| m+1, i::s => cut (fun j r => A i j * pf A m r) s
variable {A B : Mat V K}

theorem cutEq {F G : V → List V → K} (h : ∀ i s, l.Perm (i::s) → F i s = G i s) :
    cut F l = cut G l := by
  induction l generalizing F G with
  | nil => rfl
  | cons a l ih =>
    rw [cut,cut,h a l (.refl _)]
    congr 1
    exact ih (fun i s p => h i _ ((p.cons _).trans (.swap _ _ _)))

theorem cut0 {F : V → List V → K} (h : ∀ i s, l.Perm (i::s) → F i s = 0) :
    cut F l = 0 := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    have u := ih (F:=fun i s => F i (a::s)) (fun i s p => h i _ ((p.cons _).trans (.swap _ _ _)))
    rw [cut,h a l (.refl _),u]; grind

theorem cutScale {F G : V → List V → K} (k : K)
    (h : ∀ i s, l.Perm (i::s) → F i s = k * G i s) :
    cut F l = k * cut G l := by
  induction l generalizing F G with
  | nil => simp [cut, Semiring.mul_zero]
  | cons a l ih =>
    have u := ih (F:=fun i s => F i (a::s)) (G:=fun i s => G i (a::s))
      (fun i s p => h i _ ((p.cons _).trans (.swap _ _ _)))
    rw [cut,cut,h a l (.refl _),u]; grind

theorem cutNeg {F G : V → List V → K} (h : ∀ i s, l.Perm (i::s) → F i s = -G i s) :
    cut F l = -cut G l := by
  have u : cut F l = (-1 : K) * cut G l := cutScale _ (by intro i s p; rw [h i s p]; grind)
  rw [u]; grind

theorem cutSub (F G : V → List V → K) (l : List V) :
    cut (fun i s => F i s - G i s) l = cut F l - cut G l := by
  induction l generalizing F G with
  | nil => simp only [cut]; grind
  | cons a l ih =>
    simp only [cut]; rw [ih (fun i s => F i (a::s)) (fun i s => G i (a::s))]; grind

def ex (w : V → K) (f : List V → K) (s : List V) := cut (fun i r => w i * f r) s
theorem excons (w : V → K) (f : List V → K) :
    ex w f (a::l) = w a * f l - ex w (fun s => f (a::s)) l := rfl
theorem exSub (w : V → K) (f g : List V → K) :
    ex w (fun s => f s - g s) l = ex w f l - ex w g l := by
  unfold ex
  rw [← cutSub]; apply cutEq; intros; grind
theorem exScale (w : V → K) (f : List V → K) (k : K) :
    ex w (fun r => k * f r) l = k * ex w f l := by
  apply cutScale; intros; grind

theorem anti (v w : V → K) (f : List V → K) (s : List V) :
    ex v (ex w f) s = - ex w (ex v f) s := by
  induction s generalizing f with
  | nil => simp only [ex,cut]; grind
  | cons i s ih =>
    simp only [excons,exSub,exScale]
    rw [ih (fun r => f (i::r))]; grind

theorem sq (v : V → K) (f : List V → K) (s : List V) :
    ex v (ex v f) s = 0 := by
  induction s generalizing f with
  | nil => rfl
  | cons i s ih =>
    simp only [excons,exSub,exScale]
    rw [ih (fun r => f (i::r))]; grind

theorem two (A : Mat V K) (n : Nat) (a b : V) (l : List V) :
    pf A (n+1) (a::b::l) = A a b * pf A n l -
      ex (A a) (fun s => pf A n (b::s)) l := rfl

theorem swap0 (A : Mat V K) (n : Nat) (a b : V) (l : List V) :
    pf A n (a::b::l) = - pf A n (b::a::l) := by
  match n with
  | 0 => simp only [pf]; grind
  | 1 =>
    have h (i j : V) : ex (A i) (fun s => pf A 0 (j::s)) l = 0 := by
      apply cut0; intros; simp only [pf]; grind
    rw [two,two,h,h,A.skew a b]; grind
  | n+2 =>
    rw [two,two,A.skew a b]
    change _ - ex (A a) (ex (A b) (pf A n)) l = - (_ - ex (A b) (ex (A a) (pf A n)) l)
    rw [anti (A a)]; grind

theorem dup0 (A : Mat V K) (n : Nat) (a : V) (l : List V) :
    pf A n (a::a::l) = 0 := by
  match n with
  | 0 => rfl
  | 1 =>
    have h : ex (A a) (fun s => pf A 0 (a::s)) l = 0 := by
      apply cut0; intros; simp only [pf]; grind
    rw [two,h,A.diag]; grind
  | n+2 =>
    rw [two,A.diag]; change _ - ex (A a) (ex (A a) (pf A n)) l = _
    rw [sq]; grind

theorem swapPf (A : Mat V K) (n : Nat) (u : List V) (a b : V) (l : List V) :
    pf A n (u ++ a::b::l) = -pf A n (u ++ b::a::l) := by
  induction n generalizing u l with
  | zero => cases u <;> simp only [List.nil_append,List.cons_append,pf] <;> grind
  | succ n ih =>
    cases u with
    | nil => exact swap0 _ _ _ _ _
    | cons i u =>
      suffices h : ∀ (v : List V) (F : V → List V → K),
          (∀ j w t, F j (w ++ a::b::t) = -F j (w ++ b::a::t)) →
          cut F (v ++ a::b::l) = -cut F (v ++ b::a::l) by
        apply h u (fun j r => A i j * pf A n r)
        intro j w t; rw [ih]; grind
      intro v
      induction v with
      | nil =>
        intro F h
        have z : cut (fun j s => F j (a::b::s)) l = -cut (fun j s => F j (b::a::s)) l := by
          apply cutNeg; intro j s _; exact h j [] s
        simp only [List.nil_append,cut]; rw [z]; grind
      | cons x v hv =>
        intro F h
        have z := hv (fun j s => F j (x::s)) (fun j w => h j (x::w))
        simp only [List.cons_append,cut]; rw [h x v l,z]; grind

theorem permPf (K : Type) [Field K] (p : l.Perm r) :
    ∃ k : K, k ≠ 0 ∧ ∀ (A : Mat V K) (n : Nat) (u : List V),
      pf A n (u ++ l) = k * pf A n (u ++ r) := by
  induction p with
  | nil => exact ⟨1,Ne.symm Field.zero_ne_one,fun _ _ _ => (Semiring.one_mul _).symm⟩
  | cons x p ih =>
    obtain ⟨k,h,f⟩ := ih
    exact ⟨k,h,fun A n u => by rw [List.append_cons, f]; simp only [List.append_assoc,List.cons_append,List.nil_append]⟩
  | swap a b s =>
    refine ⟨-1,by grind,?_⟩
    intro A n u; rw [swapPf]; grind
  | trans p q f g =>
    obtain ⟨k,h,f⟩ := f
    obtain ⟨j,hj,g⟩ := g
    exact ⟨k*j,by grind,fun A n u => by rw [f,g]; grind⟩

theorem nzPerm (p : l.Perm r) : pf A n l ≠ 0 ↔ pf A n r ≠ 0 := by
  obtain ⟨k,h,f⟩ := permPf K p
  have e : pf A n l = k * pf A n r := f A n []
  rw [e]; grind

theorem dup (A : Mat V K) (n : Nat) (ha : a ∈ l) : pf A n (a::l) = 0 := by
  classical
  apply Classical.byContradiction; intro h
  exact ((nzPerm ((List.perm_cons_erase ha).cons a)).mp h) (dup0 _ _ _ _)

def Same (A B : Mat V K) (l : List V) := ∀ i ∈ l, ∀ j ∈ l, A i j = B i j
theorem pfEq (e : Same A B l) : pf A n l = pf B n l := by
  induction n generalizing l with
  | zero => cases l <;> rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons i l =>
      simp only [pf]
      apply cutEq; intro j s p
      have sub (k : V) (hk : k ∈ j::s) : k ∈ i::l := .tail _ (p.mem_iff.mpr hk)
      rw [e i (.head _) j (sub _ (.head _)), ih (l:=s) (fun a ha b hb =>
        e a (sub _ (.tail _ ha)) b (sub _ (.tail _ hb)))]

theorem linear (a b : V) (n : Nat)
    (e : ∀ i ∈ l, ∀ j ∈ a::b::l, A i j = B i j) :
    pf A (n+1) (a::b::l) - pf B (n+1) (a::b::l) =
      (A a b - B a b) * pf A n l := by
  have u : ex (A a) (fun s => pf A n (b::s)) l = ex (B a) (fun s => pf B n (b::s)) l := by
    apply cutEq; intro i s p
    have f (x : V) (h : x ∈ s) : x ∈ l := p.mem_iff.mpr (.tail _ h)
    rw [A.skew a i,B.skew a i,e i (p.mem_iff.mpr (.head _)) a (.head _)]
    congr 1; apply pfEq
    intro j hj k hk
    rcases List.mem_cons.mp hj with rfl|h
    · rcases List.mem_cons.mp hk with rfl|h
      · rw [A.diag,B.diag]
      · rw [A.skew,B.skew,e _ (f _ h) _ (.tail _ (.head _))]
    · exact e _ (f _ h) _ (.tail _ (List.mem_cons.mpr ((List.mem_cons.mp hk).imp_right (f _))))
  rw [two,two,u, pfEq (n:=n) (l:=l) (A:=A) (B:=B) (fun i hi j hj => e i hi j (.tail _ (.tail _ hj)))]
  grind

theorem flip (F : V → List V → V → List V → K) :
    cut (fun i s => cut (F i s) r) l =
    cut (fun j t => cut (fun i s => F i s j t) l) r := by
  induction l generalizing F with
  | nil =>
    rw [cut]; symm; apply cut0; intros; rfl
  | cons a l ih =>
    simp only [cut]
    rw [ih (fun i s => F i (a::s)), ← cutSub]

theorem exchange (A : Mat V K) (n m : Nat) (l r : List V) :
    cut (fun i s => pf A n s * pf A (m+1) (i::r)) l =
    -cut (fun j t => pf A m t * pf A (n+1) (j::l)) r := by
  let F := fun i s j t => pf A n s * (A i j * pf A m t)
  refine Eq.trans (b:=cut (fun i s => cut (F i s) r) l) ?_ ?_
  · apply cutEq; intro i s _; symm; apply cutScale; intros; rfl
  rw [flip F]
  apply cutNeg; intro j t _
  have e : cut (fun i s => F i s j t) l = (-pf A m t) * pf A (n+1) (j::l) := by
    apply cutScale; intro i s _; unfold F; rw [A.skew i j]; grind
  rw [e]; grind

theorem overlap (A : Mat V K) (n : Nat) (z x y i : V) (s : List V)
    (hx : pf A (n+1) (x::i::s) = 0) (hy : pf A (n+1) (y::i::s) = 0) :
    pf A (n+2) (z::x::y::i::s) * pf A n s =
      pf A (n+1) (x::y::s) * pf A (n+1) (z::i::s) := by
  have e := exchange A n (n+1) (i::s) (z::x::y::s)
  have u : cut (fun j t => pf A n (i::t) * pf A (n+2) (j::z::x::y::s)) s = 0 := by
    apply cut0; intro j t p
    rw [dup A _ (a:=j) (l:=z::x::y::s) (.tail _ (.tail _ (.tail _ (p.mem_iff.mpr (.head _)))))]
    grind
  have v : cut (fun j t => pf A (n+1) (z::x::y::t) * pf A (n+1) (j::i::s)) s = 0 := by
    apply cut0; intro j t p
    rw [dup A _ (a:=j) (l:=i::s) (.tail _ (p.mem_iff.mpr (.head _)))]
    grind
  have w : pf A (n+2) (i::z::x::y::s) = -pf A (n+2) (z::x::y::i::s) := by
    have f := swap0 A (n+2) i z (x::y::s)
    have g := swapPf A (n+2) [z] i x (y::s)
    have k := swapPf A (n+2) [z,x] i y s
    simp only [List.cons_append,List.nil_append] at g k
    rw [f,g,k]; grind
  simp only [cut,hx,hy,u,v,w] at e
  grind
end D3
