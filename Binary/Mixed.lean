import Common
namespace MTG
set_option autoImplicit false
variable {n : Nat}

namespace Holes
abbrev Test (k : Nat) := V k × V k
def probe (r : Edge n) : Test n := (axis r.1,axis r.2)
def legalTest (p : Test n) := p.1 ≠ z ∧ p.2 ≠ z ∧ p.1 ≠ p.2
theorem axisNZ (i : Fin n) : axis i ≠ z := by
  intro h; have v := congrFun h i; simp only [axis,z,decide_true] at v; contradiction
theorem probeLegal {p : Edge n} (h : p.1 ≠ p.2) : legalTest (probe p) := by
  refine ⟨axisNZ _,axisNZ _,?_⟩; intro he
  have v := congrFun he p.1
  simp only [probe,axis,h,decide_true] at v
  contradiction
def finish (F : Lin (n+4)) (j : Fin (n+4)) : List (Test (n+5)) :=
  probe (liftE (p n)) :: probe (liftE (q n)) ::
    ((List.finRange (n+4)).erase j).map (fun i => (e,up (dir F j i)))

theorem legalFinish (F : Lin (n+4)) (j : Fin (n+4)) :
    (∀ v ∈ finish F j, legalTest v) ∧ (finish F j).length = n+5 := by
  constructor
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · apply probeLegal; intro h; have k := congrArg Fin.val h; change 1 = 2 at k; omega
    rcases List.mem_cons.mp hv with rfl|hv
    · apply probeLegal; intro h; have k := congrArg Fin.val h; change 3 = 4 at k; omega
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    have d : i ≠ j := by
      intro h; subst i; exact (List.nodup_finRange _).not_mem_erase hi
    refine ⟨?_,?_,?_⟩
    · intro h; have v := congrArg hd h; contradiction
    · intro h; exact nonzeroDir F d (congrArg tl h)
    · intro h; have v := congrArg hd h; contradiction
  · simp only [finish,List.length_cons,List.length_map,List.length_erase_of_mem (List.mem_finRange _),
      List.length_finRange]; omega

def readT (u : List (Test n)) (A : Alt n) := u.map fun r => A r.1 r.2
noncomputable def readQ (u : List (Test n)) (C : Candidate n) :=
  u.map fun r => answer C.f r.1 r.2
theorem readActual (u : List (Test n)) (C : Candidate n) :
    readQ u C = readT u C.A := by simp [readQ,readT,signAnswer C.norm]

theorem identify {A B : Alt (n+5)} (ha : A.nd) (hb : B.nd) (h : same A B)
    {F : Lin (n+4)} {j : Fin (n+4)} (j1 : F (axis j) = true)
    (f : ∀ x, Rad A.sub x → F x = true)
    (eq : readT (finish F j) A = readT (finish F j) B) : A = B := by
  simp only [readT,finish,List.map_cons,List.cons.injEq] at eq
  have u : bit1 A = bit1 B := by
    simpa only [probe,liftE,axisS,bit1,val,Alt.sub] using eq.1
  have v : bit2 A = bit2 B := by
    simpa only [probe,liftE,axisS,bit2,val,Alt.sub] using eq.2.1
  have g := interior h u v
  apply byBlocks _ g
  obtain ⟨x,hx⟩ := radical ha
  apply recover j1 (f x hx)
  · rw [forced ha hx,forced hb (g ▸ hx)]
  · intro i ne
    exact List.map_inj_left.mp eq.2.2 (e,up (dir F j i))
      (List.mem_map.mpr ⟨i,(List.mem_erase_of_ne ne).mpr (List.mem_finRange _),rfl⟩)

theorem strategy (n : Nat) :
    ∃ (xs : List (Edge (n+5))) (ys : List Bool → List (Test (n+5))),
    (∀ r ∈ xs, r.1 ≠ r.2) ∧ xs.length + (n+5) + 1 = N (n+5) ∧
    (∀ t, (∀ p ∈ ys t, legalTest p) ∧ (ys t).length = n+5) ∧
    Recovers (fun c => (readSigns xs c,readQ (ys (readSigns xs c)) c)) := by
  let F := fun t => Classical.choose (common n t)
  let j := fun t => Classical.choose (Classical.choose_spec (common n t))
  let ys := fun t => finish (F t) (j t)
  refine ⟨firstList n,ys,legal n,lens n,fun t => legalFinish _ _,?_⟩
  intro A B eq
  have h : readSigns (firstList n) A = readSigns (firstList n) B := congrArg Prod.fst eq
  have g : readQ (ys (readSigns (firstList n) A)) A =
      readQ (ys (readSigns (firstList n) B)) B := congrArg Prod.snd eq
  rw [← h,reads,readActual,readActual] at g
  rw [reads,reads] at h
  let t := readEdges (firstList n) A.A
  have u := Classical.choose_spec (Classical.choose_spec (common n t))
  apply (familyIff A.good A.norm B.norm).mpr
  exact identify A.good B.good h u.1 (u.2 A.A A.good rfl) g
#print axioms no3
#print axioms common
#print axioms strategy
end Holes
end MTG
