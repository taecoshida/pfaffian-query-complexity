import Fixed
namespace MTG
set_option autoImplicit false
variable {n : Nat}
def Rad (C : Alt n) (x : V n) := x ≠ z ∧ ∀ y, C x y = false
theorem forced {A : Alt (n+1)} (h : A.nd) {x : V n} (k : Rad A.sub x) : A.top x = true := by
  cases ht : A.top x
  · have u : A (up x) e = false := by rw [A.sym]; exact ht
    have b : ∀ y, A (up x) (up y) = false := k.2
    have v : up x = z := by
      apply h; intro y
      rw [← cat_eta y]; cases hd y
      · exact b _
      · rw [cat_true,A.right,u,b]; rfl
    exact False.elim (k.1 (congrArg tl v))
  · rfl
theorem radical {A : Alt (n+1)} (h : A.nd) : ∃ x, Rad A.sub x := by
  obtain ⟨v,t⟩ := dual h (coord 0)
  have eq (y : V (n+1)) : A v y = hd y := congrArg (fun l : Lin (n+1) => l y) t
  have a : hd v = false := by rw [← eq v,A.diag]
  have hv : up (tl v) = v := by unfold up; rw [← a,cat_eta]
  refine ⟨tl v,?_,?_⟩
  · intro hz
    have h1 := eq e
    rw [← hv,hz,show up (z : V n) = z from cat_zero,A.zero] at h1
    contradiction
  · intro y
    change A (up (tl v)) (up y) = false
    rw [hv,eq]; rfl
def scaleL (c : Bool) (l : Lin n) : Lin n := ⟨fun x => l x && c, by
  intro x y; rw [l.plus,andX]⟩
theorem omitted {i : Fin n} {x : V n} (hx : x i = true) {a b : Lin n}
    (h : a x = b x) (k : ∀ j, j ≠ i → a (axis j) = b (axis j)) : a = b := by
  have he : a.sum b = scaleL (a (axis i) ^^ b (axis i)) (coord i) := by
    apply Lin.byAxis; intro j
    by_cases r : j = i
    · subst j; simp [Lin.sum,scaleL,axis,coord]
    · simp [Lin.sum,scaleL,coord,axis,Ne.symm r,k j r]
  have t := congrArg (fun f : Lin n => f x) he
  simp only [Lin.sum,h,scaleL,coord,hx] at t
  have u : a (axis i) = b (axis i) := xor0.mp (by simpa only [Bool.xor_self,Bool.true_and] using t.symm)
  apply Lin.byAxis; intro j
  by_cases w : j = i
  · subst j; exact u
  · exact k j w

def first (n : Nat) : List (Edge (n+1)) := (edges n).map fun p => (p.1.succ,p.2.succ)
def second (i : Fin n) : List (Edge (n+1)) :=
  ((List.finRange n).erase i).map fun j => (0,j.succ)
theorem firstEq (A : Alt (n+1)) : readEdges (first n) A = readEdges (edges n) A.sub := by
  simp [readEdges,first,List.map_map,Function.comp_def,Alt.sub]
theorem firstInj {A B : Alt (n+1)} (h : readEdges (first n) A = readEdges (first n) B) :
    A.sub = B.sub := by rw [firstEq,firstEq] at h; exact readInj _ _ _ h

theorem selectIndex (t : List Bool) :
    ∃ i : Fin (n+1), ∀ A B : Alt (n+2), A.nd → B.nd →
      readEdges (first (n+1)) A = t → readEdges (first (n+1)) B = t →
      readEdges (second i) A = readEdges (second i) B → A = B := by
  by_cases ht : ∃ C : Alt (n+2), C.nd ∧ readEdges (first (n+1)) C = t
  · obtain ⟨C,hc,tc⟩ := ht
    obtain ⟨x,hx⟩ := radical hc
    have ex : ∃ i, x i = true := by
      apply Classical.byContradiction; intro no; apply hx.1; funext i
      change x i = false; cases b : x i
      · rfl
      · exact False.elim (no ⟨i,b⟩)
    obtain ⟨i,hi⟩ := ex
    refine ⟨i,?_⟩
    intro A B ha hb ta tb q
    have a := firstInj (ta.trans tc.symm)
    have b := firstInj (tb.trans tc.symm)
    apply byBlocks _ (a.trans b.symm)
    apply omitted hi
    · rw [forced ha (a.symm ▸ hx),forced hb (b.symm ▸ hx)]
    · intro j ne
      have u := List.map_inj_left.mp q (0,j.succ) (List.mem_map.mpr
        ⟨j,(List.mem_erase_of_ne ne).mpr (List.mem_finRange _),rfl⟩)
      simpa [Alt.top,Lin.rest,Alt.row] using u
  · exact ⟨0,fun A _ ha _ ta _ _ => False.elim (ht ⟨A,ha,ta⟩)⟩

theorem twoRounds (n : Nat) : ∃ (xs : List (Edge (n+2))) (ys : List Bool → List (Edge (n+2))),
    (∀ p ∈ xs, p.1 ≠ p.2) ∧
    (∀ t, (∀ p ∈ ys t, p.1 ≠ p.2) ∧ xs.length + (ys t).length + 1 = N (n+2)) ∧
    ∀ A B : Alt (n+2), A.nd → B.nd → readEdges xs A = readEdges xs B →
      readEdges (ys (readEdges xs A)) A = readEdges (ys (readEdges xs A)) B → A = B := by
  refine ⟨first _,fun t => second (Classical.choose (selectIndex (n:=n) t)),?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact fun h => validEdges _ x hx (Fin.succ_inj.mp h)
  · intro t; constructor
    · intro p hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact fun h => Nat.succ_ne_zero _ (congrArg Fin.val h.symm)
    · simp only [first,second,List.length_map,lenEdges,
        List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]
      simp only [N]; omega
  · intro A B ha hb ht
    exact Classical.choose_spec (selectIndex (n:=n) _) A B ha hb rfl ht.symm
#print axioms twoRounds
end MTG
