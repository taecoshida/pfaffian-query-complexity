import Query
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

variable {H : Graph V} {e f : V} {t : K}

theorem fresh (nd : l.Nodup) (h : r.length < l.length) : ∃ i ∈ l, i ∉ r := by
  apply Classical.byContradiction; intro k
  exact Nat.not_le_of_gt h (nd.length_le_of_subset (fun _ hi => Classical.byContradiction fun ne => k ⟨_,hi,ne⟩))

theorem pairClose (cl : Close H l) (len : 3 ≤ l.length) (nd : l.Nodup)
    (hi : a ∈ l) : ∃ b ∈ l, a ≠ b ∧ H a b := by
  obtain ⟨b,hb,ab⟩ := fresh (r:=[a]) nd (by simp; omega)
  obtain ⟨c,hc,ac⟩ := fresh (r:=[a,b]) nd (by simp; omega)
  simp at ab ac
  by_cases h : H a b
  · exact ⟨b,hb,Ne.symm ab,h⟩
  refine ⟨c,hc,Ne.symm ac.1,?_⟩
  apply Classical.byContradiction; intro k
  have := cl a hi b hb (Ne.symm ab) h a hi c hc (Ne.symm ac.1) k
  unfold edge at this; grind

theorem memRest {i : V} (p : l.Perm (a::b::r)) (h : i ∈ l) (ha : i ≠ a) (hb : i ≠ b) :
    i ∈ r := by
  have := p.mem_iff.mp h
  simp at this; grind

theorem indepClose (cl : Close H l) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (x : ¬H a b) (y : ¬H a c) : False := by
  have := cl _ ha _ hb ab x _ ha _ hc ac y
  unfold edge at this; grind

def DenseDel (H : Graph V) (l : List V) :=
  ∀ i j r, l.Perm (i::j::r) → H i j → Close H r

theorem closeOfDelete (nd : l.Nodup) (len : 7 ≤ l.length) (g : DenseDel H l)
    (xy : ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ H i j) : Close H l := by
  intro a ha b hb ab u c hc d hd cd v
  apply Classical.byContradiction; intro k
  let T := [a,b,c,d]
  have out (i : V) (hi : i ∈ l) (j : V) (hj : j ∈ l)
      (di : i ≠ j) (oi : i ∉ T) (oj : j ∉ T) : ¬H i j := by
    intro e
    obtain ⟨r,p⟩ := pull2 hi hj di
    simp [T] at oi oj
    apply k
    exact g i j r p e a (memRest p ha (by grind) (by grind)) b (memRest p hb (by grind) (by grind))
      ab u c (memRest p hc (by grind) (by grind)) d (memRest p hd (by grind) (by grind)) cd v
  obtain ⟨x,hx,X⟩ := fresh (r:=T) nd (by simp [T]; omega)
  obtain ⟨y,hy,Y⟩ := fresh (r:=x::T) nd (by simp [T]; omega)
  obtain ⟨z,hz,Z⟩ := fresh (r:=x::y::T) nd (by simp [T]; omega)
  simp only [List.mem_cons,_root_.not_or] at Y Z
  have inn (i : V) (hi : i ∈ l) (j : V) (hj : j ∈ l)
      (di : i ≠ j) (oi : i ∈ T) (oj : j ∈ T) : ¬ H i j := by
    intro e
    obtain ⟨r,p⟩ := pull2 hi hj di
    have cr := g i j r p e
    have pass (a : V) (ha : a ∈ l) (h : a ∉ T) : a ∈ r := memRest p ha (by grind) (by grind)
    exact indepClose cr (pass _ hx X) (pass _ hy Y.2) (pass _ hz Z.2.2)
      (Ne.symm Y.1) (Ne.symm Z.1) (Ne.symm Z.2.1)
      (out x hx y hy (Ne.symm Y.1) X Y.2) (out x hx z hz (Ne.symm Z.1) X Z.2.2)
  obtain ⟨i,hi,j,hj,di,e,oi,oj⟩ : ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ H i j ∧ i ∈ T ∧ j ∉ T := by
    obtain ⟨i,hi,j,hj,di,e⟩ := xy
    by_cases oi : i ∈ T
    · exact ⟨i,hi,j,hj,di,e,oi,fun oj => inn i hi j hj di oi oj e⟩
    · exact ⟨j,hj,i,hi,Ne.symm di,H.sym e,Classical.byContradiction (fun oj => out i hi j hj di oi oj e),oi⟩
  obtain ⟨r,p⟩ := pull2 hi hj di
  have cr := g i j r p e
  have inside : ∃ s ∈ l, s ∈ T ∧ s ≠ i := by
    by_cases h : a = i
    · exact ⟨b,hb,by simp [T],by grind⟩
    · exact ⟨a,ha,by simp [T],h⟩
  obtain ⟨s,hs,S,si⟩ := inside
  have another : ∃ q ∈ l, q ∈ T ∧ q ≠ i ∧ q ≠ s := by
    apply Classical.byContradiction; intro no
    have f (m : V) (hm : m ∈ l) (h : m ∈ T) : m = i ∨ m = s :=
      Classical.byCases (fun hi => .inl hi) (fun ne => .inr (Classical.byContradiction fun ne' => no ⟨m,hm,h,ne,ne'⟩))
    have A := f a ha (by simp [T])
    have B := f b hb (by simp [T])
    have C := f c hc (by simp [T])
    have D := f d hd (by simp [T])
    unfold edge at k; grind
  obtain ⟨q,hq,Q,qi,qs⟩ := another
  have outside : ∃ m ∈ l, ∃ n ∈ l, m ∉ T ∧ n ∉ T ∧ m ≠ n ∧ m ≠ j ∧ n ≠ j := by
    by_cases xj : x = j
    · exact ⟨y,hy,z,hz,Y.2,Z.2.2,Ne.symm Z.2.1,by grind,by grind⟩
    by_cases yj : y = j
    · exact ⟨x,hx,z,hz,X,Z.2.2,Ne.symm Z.1,xj,by grind⟩
    · exact ⟨x,hx,y,hy,X,Y.2,Ne.symm Y.1,xj,yj⟩
  obtain ⟨m,hm,o,ho,M,O,mo,mj,oj'⟩ := outside
  have z1 := inn q hq s hs qs Q S
  have z2 := out m hm o ho mo M O
  have z3 := cr q (memRest p hq qi (by grind)) s (memRest p hs si (by grind)) qs z1
    m (memRest p hm (by grind) mj) o (memRest p ho (by grind) oj') mo z2
  unfold edge at z3; grind
end D3
