import Pf
import Mixed

namespace MTG.PfaffianBridge
open Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 800000

-- The binary field used by the original D3 concrete characteristic-two test.
local instance : Inv (Fin 2) := ⟨id⟩
local instance : Div (Fin 2) := ⟨fun a b => a*b⟩
local instance : HPow (Fin 2) Int (Fin 2) := ⟨fun a i => a ^ i.natAbs⟩
local instance : Field (Fin 2) where
  div_eq_mul_inv := by intros; rfl
  zero_ne_one := by decide
  inv_zero := rfl
  mul_inv_cancel := by decide
  zpow_zero := by intro x; change x ^ (0 : Nat) = 1; exact Semiring.pow_zero _
  zpow_succ := by
    intro x n; change x ^ ((n:Int)+1).natAbs = x ^ (n:Int).natAbs * x
    rw [show ((n:Int)+1).natAbs = n+1 from by omega,show (n:Int).natAbs = n from rfl]
    exact Semiring.pow_succ _ _
  zpow_neg := by
    intro x m; change x ^ (-m).natAbs = x ^ m.natAbs
    rw [Int.natAbs_neg]

abbrev F₂ := Fin 2
def scalar (b : Bool) : F₂ := if b then 1 else 0
def bit (a : F₂) : Bool := decide (a = 1)
@[simp] theorem scalar_false : scalar false = 0 := rfl
@[simp] theorem scalar_true : scalar true = 1 := rfl
theorem scalar_neg (b : Bool) : scalar b = - scalar b := by cases b <;> decide
theorem scalar_xor (a b : Bool) : scalar (a ^^ b) = scalar a - scalar b := by
  cases a <;> cases b <;> decide
theorem bit_sub (a b : F₂) : bit (a-b) = (bit a ^^ bit b) := by decide +revert
@[simp] theorem bit_zero : bit 0 = false := rfl
@[simp] theorem bit_one : bit 1 = true := rfl
theorem bit_false (a : F₂) : bit a = false ↔ a = 0 := by decide +revert
theorem bit_true (a : F₂) : bit a = true ↔ a = 1 := by decide +revert

variable {n : Nat}
def vectorMat (A : Alt n) : D3.Mat (V n) F₂ :=
  ⟨fun x y => scalar (A x y), fun x y => by rw [A.sym]; exact scalar_neg _,
   fun x => by rw [A.diag]; rfl⟩
def coordMat (A : Alt n) : D3.Mat (Fin n) F₂ :=
  ⟨fun i j => scalar (A (axis i) (axis j)), fun i j => by rw [A.sym]; exact scalar_neg _,
   fun i => by rw [A.diag]; rfl⟩
def vp (A : Alt n) (m : Nat) (l : List (V n)) : F₂ := D3.pf (vectorMat A) m l

-- Naturality of the original signed recursive Pfaffian under a list of labels.
theorem cut_map {U W : Type} (f : U → W) (F : W → List W → F₂) (l : List U) :
    D3.cut (fun i r => F (f i) (r.map f)) l = D3.cut F (l.map f) := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,D3.cut]
    rw [← ih (fun j r => F j (f i::r))]

theorem pf_map {U W : Type} (f : U → W) (A : D3.Mat U F₂) (B : D3.Mat W F₂)
    (h : ∀ i j, A i j = B (f i) (f j)) (m : Nat) (l : List U) :
    D3.pf A m l = D3.pf B m (l.map f) := by
  induction m generalizing l with
  | zero => cases l <;> rfl
  | succ m ih =>
    cases l with
    | nil => rfl
    | cons i l =>
      simp only [D3.pf,List.map_cons]
      rw [← cut_map f]
      apply D3.cutEq
      intro j r _
      rw [h,ih]

theorem coord_eq (A : Alt n) (m : Nat) (l : List (Fin n)) :
    D3.pf (coordMat A) m l = vp A m (l.map axis) :=
  pf_map axis _ _ (fun _ _ => rfl) m l

theorem vp_add (A : Alt n) (m : Nat) (l : List (V n)) (x y : V n) :
    vp A m ((x ⊹ y)::l) = vp A m (x::l) - vp A m (y::l) := by
  cases m with
  | zero => simp [vp,D3.pf]
  | succ m =>
    simp only [vp,D3.pf]
    rw [← D3.cutSub]
    apply D3.cutEq
    intro i s _
    change scalar (A (x ⊹ y) i) * _ = scalar (A x i) * _ - scalar (A y i) * _
    rw [A.plus,scalar_xor]
    grind

def headLin (A : Alt n) (m : Nat) (l : List (V n)) : Lin n :=
  ⟨fun x => bit (vp A m (x::l)), fun x y => by rw [vp_add,bit_sub]⟩

theorem vp_rad (A : Alt n) (m : Nat) (l : List (V n)) (x : V n)
    (h : ∀ y, A x y = false) : vp A m (x::l) = 0 := by
  cases m with
  | zero => rfl
  | succ m =>
    simp only [vp,D3.pf]
    apply D3.cut0
    intro i r _
    change scalar (A x i) * _ = 0
    rw [h]; simp [Semiring.zero_mul]

theorem vp_perm (A : Alt n) (m : Nat) {l r : List (V n)} (p : l.Perm r) :
    vp A m l = vp A m r := by
  obtain ⟨k,hk,h⟩ := D3.permPf F₂ p
  have eq : k = 1 := by
    exact (show ∀ a : F₂, a ≠ 0 → a = 1 by decide) k hk
  have v := h (vectorMat A) m []
  simpa [eq,Semiring.one_mul,vp] using v

theorem vp_dup (A : Alt n) (m : Nat) {x : V n} {l : List (V n)} (h : x ∈ l) :
    vp A m (x::l) = 0 := D3.dup (vectorMat A) m h

-- If a list of coordinate vectors contains repeats, its Pfaffian vanishes.
theorem perm_repeat {U : Type} (l : List U) (h : ¬l.Nodup) :
    ∃ (a : U) (r : List U), l.Perm (a::a::r) := by
  classical
  induction l with
  | nil => exact False.elim (h List.nodup_nil)
  | cons a l ih =>
    by_cases ha : a ∈ l
    · exact ⟨a,l.erase a,(List.perm_cons_erase ha).cons a⟩
    · have hn : ¬l.Nodup := fun nd => h (List.nodup_cons.mpr ⟨ha,nd⟩)
      obtain ⟨b,r,p⟩ := ih hn
      exact ⟨b,a::r,(p.cons a).trans ((List.Perm.swap b a (b::r)).trans ((List.Perm.swap b a r).cons b))⟩

theorem vp_of_not_nodup (A : Alt n) (m : Nat) (l : List (V n)) (h : ¬l.Nodup) :
    vp A m l = 0 := by
  obtain ⟨a,r,p⟩ := perm_repeat l h
  rw [vp_perm A m p]
  exact vp_dup A m (.head _)

theorem axesZero (A : Alt n) (m : Nat)
    (h : vp A m ((List.finRange n).map axis) = 0)
    (l : List (Fin n)) (len : l.length = n) : vp A m (l.map axis) = 0 := by
  classical
  by_cases nd : l.Nodup
  · have incl (i : Fin n) : i ∈ l := by
      by_cases hi : i ∈ l
      · exact hi
      · have b : i::l ⊆ List.finRange n := fun _ _ => List.mem_finRange _
        have u := (List.nodup_cons.mpr ⟨hi,nd⟩).length_le_of_subset b
        simp [len] at u
        omega
    have p : l.Perm (List.finRange n) :=
      (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
        (fun i => ⟨fun _ => List.mem_finRange _,fun _ => incl i⟩)
    rw [vp_perm A m (p.map axis),h]
  · obtain ⟨a,r,p⟩ := perm_repeat l nd
    rw [vp_perm A m (p.map axis)]
    exact vp_dup A m (.head _)

-- By multilinearity, vanishing on the coordinate basis implies vanishing on
-- every list of the same length (not merely on permuted bases).
theorem allZero (A : Alt n) (m : Nat)
    (h : vp A m ((List.finRange n).map axis) = 0)
    (l : List (V n)) (len : l.length = n) : vp A m l = 0 := by
  have go (r : List (V n)) : ∀ c : List (Fin n), r.length+c.length = n →
      vp A m (r ++ c.map axis) = 0 := by
    induction r with
    | nil =>
      intro c hc
      simpa using axesZero A m h c (by simpa using hc)
    | cons x r ih =>
      intro c hc
      have u : headLin A m (r ++ c.map axis) = zeroL := by
        apply Lin.byAxis
        intro i
        change bit (vp A m (axis i :: (r ++ c.map axis))) = false
        apply (bit_false _).mpr
        have p : (axis i :: (r ++ c.map axis)).Perm (r ++ (i::c).map axis) :=
          List.perm_cons_append_cons _ (.refl _)
        rw [vp_perm A m p]
        exact ih (i::c) (by simp only [List.length_cons] at hc ⊢; omega)
      apply (bit_false _).mp
      exact congrArg (fun F : Lin n => F x) u
  simpa using go l [] (by simpa using len)

-- A nonzero Pfaffian on the coordinate list excludes every nonzero radical.
theorem nd_of_vp_one (A : Alt n) (m : Nat)
    (h : vp A m ((List.finRange n).map axis) = 1) : A.nd := by
  intro x hx
  funext i
  let r := ((List.finRange n).erase i).map axis
  let F := headLin A m r
  have p : ((List.finRange n).map axis).Perm (axis i::r) :=
    (List.perm_cons_erase (List.mem_finRange i)).map axis
  have e : F = coord i := by
    apply Lin.byAxis
    intro j
    by_cases hi : j = i
    · subst j
      change bit (vp A m (axis i::r)) = coord i (axis i)
      rw [← vp_perm A m p,h]
      simp [coord,axis]
    · change bit (vp A m (axis j::r)) = coord i (axis j)
      have mem : axis j ∈ r := List.mem_map.mpr
        ⟨j,(List.mem_erase_of_ne hi).mpr (List.mem_finRange j),rfl⟩
      rw [vp_dup A m mem]
      simp [coord,axis,Ne.symm hi]
  have q : F x = false := by change bit (vp A m (x::r)) = false; rw [vp_rad A m r x hx]; rfl
  rw [e] at q
  exact q

-- Pullback of a form agrees with evaluation on the pulled-back vector list.
theorem vp_pull (A : Alt n) (T : Twist n) (m : Nat) (l : List (V n)) :
    vp (A.pull T) m l = vp A m (l.map T) :=
  pf_map T _ _ (fun _ _ => rfl) m l

def liftPair (b : Lin n) (x : V n) : V (n+2) := cat (b x) (up x)
@[simp] theorem hd_z : hd (z : V (n+1)) = false := rfl
@[simp] theorem tl_z : tl (z : V (n+1)) = z := rfl
theorem pair_left (b : Lin n) (C : Alt n) (x : V n) :
    pair true zeroL b C e (liftPair b x) = false := by
  simp [pair,border,linCons,zeroL,e,liftPair,up]
theorem pair_right (b : Lin n) (C : Alt n) (x : V n) :
    pair true zeroL b C (up e) (liftPair b x) = false := by
  simp [pair,border,linCons,zeroL,e,liftPair,up]
theorem pair_tail (b : Lin n) (C : Alt n) (x y : V n) :
    pair true zeroL b C (liftPair b x) (liftPair b y) = C x y := by
  simp [pair,border,linCons,zeroL,liftPair,up]
theorem pair_cross (b : Lin n) (C : Alt n) :
    pair true zeroL b C e (up e) = true := by
  simp [pair,border,linCons,zeroL,e,up]
theorem tail_nd (b : Lin n) (C : Alt n) (h : (pair true zeroL b C).nd) : C.nd := by
  intro x hx
  have w : liftPair b x = z := h _ (fun y => by
    simp [pair,border,linCons,zeroL,liftPair,up,hx,Bool.and_comm])
  exact congrArg (fun v => tl (tl v)) w

theorem pair_vp (b : Lin n) (C : Alt n) (m : Nat) (l : List (V n)) :
    vp (pair true zeroL b C) (m+1) (e::up e::l.map (liftPair b)) = vp C m l := by
  let B := pair true zeroL b C
  change D3.pf (vectorMat B) (m+1) (e::up e::l.map (liftPair b)) = _
  rw [D3.two]
  have q : D3.ex (vectorMat B e) (fun s => D3.pf (vectorMat B) m (up e::s))
      (l.map (liftPair b)) = 0 := by
    apply D3.cut0
    intro i s p
    have mem : i ∈ l.map (liftPair b) := p.mem_iff.mpr (.head _)
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    change scalar (B e (liftPair b x)) * _ = 0
    rw [pair_left]
    simp [Semiring.zero_mul]
  rw [q]
  have cross : vectorMat B e (up e) = 1 := by change scalar (B e (up e)) = 1; rw [pair_cross]; rfl
  rw [cross]
  have zeroSub (a : F₂) : a - 0 = a := by grind
  simp only [Semiring.one_mul,zeroSub]
  exact (pf_map (liftPair b) (vectorMat C) (vectorMat B) (fun x y => by
    change scalar (C x y) = scalar (B (liftPair b x) (liftPair b y))
    rw [pair_tail]) m l).symm

-- Nondegeneracy produces a length-2m vector list with Pfaffian one, by
-- recursively splitting a hyperbolic pair; the two cross terms are eliminated
-- by the explicit liftPair map.
theorem exists_vp_one (m : Nat) (A : Alt (2*m)) (h : A.nd) :
    ∃ l : List (V (2*m)), l.length = 2*m ∧ vp A m l = 1 := by
  induction m with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ m ih =>
    -- 2*(m+1) is definitionally (2*m)+2.
    have ne : A.top ≠ zeroL := by
      intro he
      have ez : (e : V (2*(m+1))) = z := h e (fun y => by
        rw [← cat_eta y]
        cases hd y
        · exact congrArg (fun L : Lin (2*m+1) => L (tl y)) he
        · rw [cat_true,A.right,A.diag]
          simp only [Bool.false_xor]
          change A.top (tl y) = false
          rw [he]
          rfl)
      have q := congrArg hd ez
      contradiction
    obtain ⟨T,t⟩ := matchLin A.top (coord 0) ne (nonzeroCoord _)
    let B := A.pull (liftT T)
    have hb : B.nd := ndPull h _
    have top : B.top = coord 0 := by
      apply Lin.ext
      intro x
      rw [pullTop,t]
    have eq : B = pair true zeroL B.sub.top B.sub.sub := by
      apply byBlocks
      · unfold pair
        rw [border_top,top]
        apply Lin.ext
        intro x
        simp [linCons,zeroL,hd,coord]
      · unfold pair
        rw [border_sub,blocks]
    have hc : B.sub.sub.nd := tail_nd B.sub.top B.sub.sub (eq ▸ hb)
    obtain ⟨l,hl,hp⟩ := ih B.sub.sub hc
    let l' := e :: up e :: l.map (liftPair B.sub.top)
    have u : vp B (m+1) l' = 1 := by
      have p := congrArg (fun C : Alt (2*(m+1)) => vp C (m+1) l') eq
      rw [p]
      change vp (pair true zeroL B.sub.top B.sub.sub) (m+1)
        (e :: up e :: l.map (liftPair B.sub.top)) = 1
      rw [pair_vp,hp]
    refine ⟨l'.map (liftT T),by simp [l',hl]; omega,?_⟩
    rw [← vp_pull]
    exact u

-- The actual promised class in the two original developments is identical.
theorem nd_iff_pf_one (m : Nat) (A : Alt (2*m)) :
    A.nd ↔ D3.pf (coordMat A) m (List.finRange (2*m)) = 1 := by
  rw [coord_eq]
  constructor
  · intro h
    obtain ⟨l,len,hp⟩ := exists_vp_one m A h
    apply Classical.byContradiction
    intro hn
    have hz : vp A m ((List.finRange (2*m)).map axis) = 0 :=
      (show ∀ a : F₂, a ≠ 1 → a = 0 by decide) _ hn
    have q := allZero A m hz l len
    rw [hp] at q
    contradiction
  · exact nd_of_vp_one A m

-- The coordinate matrix represents every alternating matrix, not just a
-- subclass of matrices arising from a promised nondegenerate form.
theorem scalar_bit (a : F₂) : scalar (bit a) = a := by decide +revert
theorem bit_scalar (b : Bool) : bit (scalar b) = b := by cases b <;> rfl
theorem neg_self (a : F₂) : -a = a := by decide +revert
def linOf : (d : Nat) → (Fin d → Bool) → Lin d
  | 0, _ => zeroL
  | d+1, f => linCons (f 0) (linOf d (fun i => f i.succ))
theorem linOf_axis (d : Nat) (f : Fin d → Bool) (i : Fin d) :
    linOf d f (axis i) = f i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rw [axis0]; exact linCons_e _ _
    | succ i => rw [axisS]; change linCons _ _ (up (axis i)) = _
                rw [linCons_up,ih]
def matSub (M : D3.Mat (Fin (n+1)) F₂) : D3.Mat (Fin n) F₂ :=
  ⟨fun i j => M i.succ j.succ,fun i j => M.skew i.succ j.succ,fun i => M.diag i.succ⟩
def fromMat : (d : Nat) → D3.Mat (Fin d) F₂ → Alt d
  | 0, _ => nullA
  | d+1, M => border (linOf d (fun i => bit (M 0 i.succ))) (fromMat d (matSub M))

theorem coord_from (d : Nat) (M : D3.Mat (Fin d) F₂) (i j : Fin d) :
    coordMat (fromMat d M) i j = M i j := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => change scalar (fromMat (d+1) M (axis 0) (axis 0)) = M 0 0
                rw [(fromMat (d+1) M).diag, M.diag]; rfl
      | succ j =>
        change scalar (fromMat (d+1) M (axis 0) (axis j.succ)) = _
        rw [axis0,axisS]
        change scalar ((fromMat (d+1) M).top (axis j)) = _
        simp only [fromMat,border_top,linOf_axis,scalar_bit]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rw [M.skew i.succ 0,neg_self]
        change scalar (fromMat (d+1) M (axis i.succ) (axis 0)) = _
        rw [(fromMat (d+1) M).sym]
        change scalar (fromMat (d+1) M (axis 0) (axis i.succ)) = _
        rw [axis0,axisS]
        change scalar ((fromMat (d+1) M).top (axis i)) = _
        simp only [fromMat,border_top,linOf_axis,scalar_bit]
      | succ j =>
        change scalar (fromMat (d+1) M (axis i.succ) (axis j.succ)) = _
        rw [axisS,axisS]
        change scalar ((fromMat (d+1) M).sub (axis i) (axis j)) = _
        simp only [fromMat,border_sub]
        exact ih (matSub M) i j

theorem coordMat_fromMat (d : Nat) (M : D3.Mat (Fin d) F₂) :
    coordMat (fromMat d M) = M := by
  have e : (coordMat (fromMat d M)).f = M.f := funext fun i => funext (coord_from d M i)
  cases h : coordMat (fromMat d M)
  cases M
  congr
  rw [h] at e
  exact e

theorem coordMat_inj {A B : Alt n} (h : coordMat A = coordMat B) : A = B := by
  have axes (i j : Fin n) : A (axis i) (axis j) = B (axis i) (axis j) := by
    have eq := congrArg (fun M : D3.Mat (Fin n) F₂ => bit (M i j)) h
    change bit (scalar (A (axis i) (axis j))) = bit (scalar (B (axis i) (axis j))) at eq
    simpa only [bit_scalar] using eq
  have row (i : Fin n) : A.row (axis i) = B.row (axis i) := Lin.byAxis (axes i)
  apply Alt.ext
  intro x y
  have r : A.row y = B.row y := by
    apply Lin.byAxis
    intro i
    change A y (axis i) = B y (axis i)
    rw [A.sym,B.sym]
    exact congrArg (fun L : Lin n => L y) (row i)
  rw [A.sym,B.sym]
  exact congrArg (fun L : Lin n => L x) r

theorem fromMat_coordMat (A : Alt n) : fromMat n (coordMat A) = A :=
  coordMat_inj (coordMat_fromMat _ _)

theorem readEdges_matrix (M : D3.Mat (Fin n) F₂) (xs : List (Edge n)) :
    readEdges xs (fromMat n M) = xs.map (fun p => bit (M p.1 p.2)) := by
  apply List.map_congr_left
  intro p _
  have h := congrArg bit (coord_from n M p.1 p.2)
  change bit (scalar (fromMat n M (axis p.1) (axis p.2))) = _ at h
  simpa only [bit_scalar] using h

theorem fromMat_nd_iff (m : Nat) (M : D3.Mat (Fin (2*m)) F₂) :
    (fromMat (2*m) M).nd ↔ D3.pf M m (List.finRange (2*m)) = 1 := by
  rw [nd_iff_pf_one,coordMat_fromMat]

-- Direct corollary on the Pfaffian-one matrix domain, with the same first
-- queries, transcript-dependent second batch and exact counts as Mixed.lean.
theorem strategy_pfaffian (k : Nat) :
    let d := 2*k+6
    ∃ (xs : List (Edge d)) (ys : List Bool → List (Holes.Test d)),
      (∀ r ∈ xs, r.1 ≠ r.2) ∧ xs.length + d + 1 = N d ∧
      (∀ t, (∀ p ∈ ys t, Holes.legalTest p) ∧ (ys t).length = d) ∧
      ∀ A B : D3.Mat (Fin d) F₂,
        D3.pf A (k+3) (List.finRange d) = 1 →
        D3.pf B (k+3) (List.finRange d) = 1 →
        readEdges xs (fromMat d A) = readEdges xs (fromMat d B) →
        Holes.readT (ys (readEdges xs (fromMat d A))) (fromMat d A) =
          Holes.readT (ys (readEdges xs (fromMat d A))) (fromMat d B) → A = B := by
  let n := 2*k+1
  let F := fun t => Classical.choose (Holes.common n t)
  let j := fun t => Classical.choose (Classical.choose_spec (Holes.common n t))
  let ys := fun t => Holes.finish (F t) (j t)
  refine ⟨Holes.firstList n,ys,Holes.legal n,Holes.lens n,fun t => Holes.legalFinish _ _,?_⟩
  intro A B ha hb h g
  let AA := fromMat (2*k+6) A
  let BB := fromMat (2*k+6) B
  have nda : AA.nd := (fromMat_nd_iff (k+3) A).mpr ha
  have ndb : BB.nd := (fromMat_nd_iff (k+3) B).mpr hb
  let t := readEdges (Holes.firstList n) AA
  have u := Classical.choose_spec (Classical.choose_spec (Holes.common n t))
  have eq : AA = BB := Holes.identify nda ndb h u.1 (u.2 AA nda rfl) g
  have v := congrArg coordMat eq
  exact (coordMat_fromMat _ A).symm.trans (v.trans (coordMat_fromMat _ B))

#print axioms nd_iff_pf_one
#print axioms coordMat_fromMat
#print axioms fromMat_coordMat
#print axioms readEdges_matrix
#print axioms fromMat_nd_iff
#print axioms strategy_pfaffian

end MTG.PfaffianBridge
