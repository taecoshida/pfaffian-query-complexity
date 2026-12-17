import Forms
namespace MTG
set_option autoImplicit false
variable {n : Nat}
structure Twist (n : Nat) where
  f : V n → V n
  plus : ∀ x y, f (x ⊹ y) = f x ⊹ f y
  inv : ∀ x, f (f x) = x
instance : CoeFun (Twist n) (fun _ => V n → V n) := ⟨Twist.f⟩
def idT : Twist n := ⟨id,fun _ _ => rfl,fun _ => rfl⟩
@[simp] theorem Twist.zero (T : Twist n) : T z = z := by
  have h := T.plus z z; simpa using h
theorem Lin.hit {l : Lin n} (h : l ≠ zeroL) : ∃ x, l x = true := by
  apply Classical.byContradiction; intro h'
  apply h; apply Lin.ext; intro x
  change l x = false
  cases hh : l x
  · rfl
  · exact False.elim (h' ⟨_,hh⟩)
def shear (w : V n) (l : Lin n) (h : l w = false) : Twist n where
  f x := if l x then x ⊹ w else x
  plus x y := by
    rw [l.plus]; cases l x <;> cases l y <;> simp
    · rw [add_assoc]
    · rw [add_assoc,add_assoc,add_comm w]
    · rw [add_assoc,add_comm w,undo]
  inv x := by
    cases hx : l x <;> simp [l.plus,h,hx]
theorem matchLin (a b : Lin n) (ha : a ≠ zeroL) (hb : b ≠ zeroL) :
    ∃ T : Twist n, ∀ x, a (T x) = b x := by
  have hh : ∃ w, a w = true ∧ b w = true := by
    obtain ⟨x,hx⟩ := Lin.hit ha
    obtain ⟨y,hy⟩ := Lin.hit hb
    cases h1 : b x
    · cases h2 : a y
      · exact ⟨x ⊹ y, by simp [a.plus,hx,h2],by simp [b.plus,h1,hy]⟩
      · exact ⟨y,h2,hy⟩
    · exact ⟨x,hx,h1⟩
  obtain ⟨w,u,v⟩ := hh
  refine ⟨shear w (a.sum b) (by simp [Lin.sum,u,v]), ?_⟩
  intro x
  simp only [shear,Lin.sum]
  by_cases hx : a x = true <;> by_cases hy : b x = true <;>
    try simp at hx hy
  all_goals simp [hx,hy,a.plus,u]
def liftT (T : Twist n) : Twist (n+1) where
  f x := cat (hd x) (T (tl x))
  plus x y := by
    rw [hd_add,tl_add,T.plus]
    funext i; cases i using Fin.cases <;> rfl
  inv x := by simp [T.inv]
def Alt.pull (A : Alt n) (T : Twist n) : Alt n where
  f x y := A (T x) (T y)
  plus x y t := by rw [T.plus,A.plus]
  sym _ _ := A.sym ..
  diag _ := A.diag ..
theorem ndPull {A : Alt n} (h : A.nd) (T : Twist n) : (A.pull T).nd := by
  intro x hx
  have ht : T x = z := h _ (fun y => by simpa [Alt.pull,T.inv] using hx (T y))
  rw [← T.inv x,ht,T.zero]
@[simp] theorem pullTwice (A : Alt n) (T : Twist n) : (A.pull T).pull T = A := by
  apply Alt.ext; intro x y; simp [Alt.pull,T.inv]
theorem pullTop (A : Alt (n+1)) (T : Twist n) (x : V n) :
    (A.pull (liftT T)).top x = A.top (T x) := by
  simp [Alt.pull,liftT,Alt.top,Alt.row,Lin.rest,e,up]

def pair (c : Bool) (a b : Lin n) (A : Alt n) := border (linCons c a) (border b A)
theorem ndPair {A : Alt n} (h : A.nd) (a b : Lin n) (k : a = zeroL ∨ b = zeroL) :
    (pair true a b A).nd := by
  intro x hx
  have u := hx e
  have v := hx (up e)
  have w := fun y : V n => hx (up (up y))
  have hz : hd (z : V (n+1)) = false := rfl
  have ht : tl (z : V (n+1)) = z := rfl
  simp [pair,border,linCons,e,up,hz,ht] at u v w
  have t : tl (tl x) = z := by
    rcases k with rfl|rfl
    · simp [zeroL] at u w
      apply h; intro y; have hw := w y; simp [u] at hw; exact hw
    · simp [zeroL] at v w
      apply h; intro y; have hw := w y; simp [v] at hw; exact hw
  simp [t] at u v
  rw [← cat_eta x,← cat_eta (tl x),t,u,v,cat_zero,cat_zero]

def Split (D : Alt n) := ∃ A B : Alt n, A.nd ∧ B.nd ∧ A.sum B = D
theorem splitPull {D : Alt n} (T : Twist n) (h : Split (D.pull T)) : Split D := by
  obtain ⟨A,B,a,b,c⟩ := h
  exact ⟨A.pull T,B.pull T,ndPull a T,ndPull b T,by
    change (A.sum B).pull T = D
    rw [c,pullTwice]⟩
theorem splitStep (D : Alt (n+2)) (h : D.top e = false) (s : Split D.sub.sub) : Split D := by
  obtain ⟨A,B,a,b,c⟩ := s
  refine ⟨pair true zeroL D.sub.top A, pair true D.top.rest zeroL B,
    ndPair a _ _ (.inl rfl),ndPair b _ _ (.inr rfl),?_⟩
  unfold pair
  rw [sum_border,sum_border,c]
  apply byBlocks
  · rw [border_top]
    apply Lin.byAxis; intro i
    cases i using Fin.cases with
    | zero => simp [Lin.sum,h]
    | succ j => simp [Lin.sum,zeroL,Lin.rest]
  · rw [border_sub]
    apply byBlocks
    · rw [border_top]; apply Lin.ext; intro x; simp [Lin.sum,zeroL]
    · rw [border_sub]
theorem nonzeroCoord (i : Fin n) : coord i ≠ zeroL := by
  intro h
  have a := congrArg (fun l : Lin n => l (axis i)) h
  simp [coord,zeroL,axis] at a
theorem firstZero (D : Alt (n+3)) : ∃ T : Twist (n+3), (D.pull T).top e = false := by
  by_cases h : D.top = zeroL
  · exact ⟨idT,congrArg (fun l : Lin (n+2) => l e) h⟩
  obtain ⟨T,t⟩ := matchLin D.top (coord (Fin.succ 0)) h (nonzeroCoord _)
  exact ⟨liftT T,by rw [pullTop,t]; rfl⟩
end MTG
