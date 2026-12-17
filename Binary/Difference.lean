import Split
namespace MTG
set_option autoImplicit false
set_option maxHeartbeats 3000000
def det (a b c d : Bool) := (a && d) ^^ (b && c)
theorem crossBits : ∀ a b c d : Bool, ∃ i j k l : Bool,
    det i j k l = true ∧ det (i ^^ a) (j ^^ b) (k ^^ c) (l ^^ d) = true := by decide
theorem cancel2 : ∀ a b c d x y : Bool, det a b c d = true →
    ((x && a) ^^ (y && b)) = false → ((x && c) ^^ (y && d)) = false →
    x = false ∧ y = false := by decide
def p (a : Lin 2) := a e
def q (a : Lin 2) := a (up e)
def mk2 (a b : Bool) : Lin 2 := linCons a (linCons b zeroL)
theorem eval2 (a : Lin 2) (x : V 2) :
    a x = ((hd x && p a) ^^ (hd (tl x) && q a)) := by
  have h : tl (tl x) = z := empty_eq _
  rw [← cat_eta x,← cat_eta (tl x),h]
  cases hd x <;> cases hd (tl x) <;>
    simp only [hd_cat,tl_cat] <;> simp only [cat_true,a.plus,cat_zero,p,q] <;> simp [up,e]
theorem nd4 (a b : Lin 2) (A : Alt 2) (h : det (p a) (q a) (p b) (q b) = true) :
    (pair false a b A).nd := by
  intro x hx
  have u := hx e
  have v := hx (up e)
  have w := fun y : V 2 => hx (up (up y))
  simp [pair,border,linCons,e,up,show tl (z : V 3) = z from rfl] at u v w
  rw [eval2] at u v
  obtain ⟨s,t⟩ := cancel2 _ _ _ _ _ _ h u v
  have yz : tl (tl x) = z := by
    rw [← cat_eta (tl (tl x)),← cat_eta (tl (tl (tl x))),empty_eq (tl (tl (tl (tl x)))),s,t]
    simp
  have r (y : V 2) : ((hd x && a y) ^^ (hd (tl x) && b y)) = false := by
    rw [xor0]; simpa [yz] using w y
  have hh : det (p a) (p b) (q a) (q b) = true := by
    simpa [det,Bool.and_comm] using h
  obtain ⟨i,j⟩ := cancel2 _ _ _ _ _ _ hh (r e) (r (up e))
  rw [← cat_eta x,← cat_eta (tl x),yz,i,j]; simp
theorem split4zero (D : Alt 4) (h : D.top e = false) : Split D := by
  let a := D.top.rest
  let b := D.sub.top
  obtain ⟨i,j,k,l,u,v⟩ := crossBits (p a) (q a) (p b) (q b)
  let f := mk2 i j
  let g := mk2 k l
  refine ⟨pair false f g nullA,pair false (f.sum a) (g.sum b) D.sub.sub,
    nd4 _ _ _ ?_,nd4 _ _ _ ?_,?_⟩
  · simpa [p,q,f,g,mk2] using u
  · simpa [p,q,f,g,mk2,Lin.sum] using v
  unfold pair
  rw [sum_border,sum_border]
  apply byBlocks
  · rw [border_top]; apply Lin.byAxis; intro r
    cases r using Fin.cases with
    | zero => simp [Lin.sum,h]
    | succ r => simp [Lin.sum,a,Lin.rest]
  · rw [border_sub]; apply byBlocks
    · rw [border_top]; apply Lin.ext; intro x; simp [Lin.sum,b]
    · rw [border_sub]; apply Alt.ext; intro x y; simp [Alt.sum,nullA]

theorem everyDifference (m : Nat) (D : Alt (2*m+4)) : Split D := by
  induction m with
  | zero =>
    obtain ⟨T,h⟩ := firstZero D
    exact splitPull T (split4zero _ h)
  | succ m ih =>
    revert D
    rw [Nat.mul_succ,show 2*m+2+4 = 2*m+4+2 by omega]
    intro D
    obtain ⟨T,h⟩ := firstZero D
    exact splitPull T (splitStep _ h (ih _))
#print axioms everyDifference
end MTG
