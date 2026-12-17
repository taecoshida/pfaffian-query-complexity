import Cost
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

variable {G H : Graph V} {A B : Mat V K} {t : K} {bgt : Nat}
open scoped Classical

noncomputable def view (H : Graph V) (l : List V) (A : Mat V K) (i j : V) : Option K :=
  if i ∈ l ∧ j ∈ l ∧ H i j ∧ i ≠ j then some (A i j) else none

theorem viewEq : view H l A = view H l B ↔ agree H l A B := by
  constructor
  · intro e i hi j hj q
    by_cases h : i = j
    · subst j; rw [A.diag,B.diag]
    have z := congrFun (congrFun e i) j
    simpa [view,hi,hj,q,h] using z
  · intro h; funext i j; unfold view
    split
    · next g => rw [h _ g.1 _ g.2.1 g.2.2.1]
    · rfl

-- Both calls disclose only field entries at queried unordered pairs.
-- The budget is measured on every feasible branch.
def Batches (H : Graph V) (l : List V) (m : Nat) (t : K) (bgt : Nat) :=
  ∃ S : (V → V → Option K) → Graph V, ∀ A : Mat V K, pf A m l = t →
    cost H l + cost (S (view H l A)) l ≤ bgt ∧
    ∀ B : Mat V K, pf B m l = t → view H l A = view H l B →
      view (S (view H l A)) l A = view (S (view H l A)) l B → Same A B l

theorem firstWin (nd : l.Nodup) (low : bgt < N l.length)
    (h : Batches H l (n+1) t bgt) : Win H l n t := by
  obtain ⟨S,g⟩ := h
  intro A ha
  obtain ⟨i,j,s,p,m,o⟩ := enough nd (Nat.lt_of_le_of_lt (g A ha).1 low)
  refine ⟨i,j,s,p,m,?_⟩
  intro B C hb hc ab ac ex
  have y := viewEq.mpr ab
  have z := viewEq.mpr ac
  have v : agree (S (view H l A)) l B C := by
    intro x hx w hw f
    have := (S (view H l A)).sym f
    apply ex _ hx _ hw
    unfold edge; grind
  have same := (g B hb).2 C hc (y.symm.trans z) (by rw [← y]; exact viewEq.mpr v)
  exact same _ (p.mem_iff.mpr (.head _)) _ (p.mem_iff.mpr (.tail _ (.head _)))

theorem fromWin (nd : l.Nodup) (h : Win H l n t) :
    Batches H l (n+1) t (N l.length - 1) := by
  have existsG (v : V → V → Option K) : ∃ G : Graph V,
      ∀ B : Mat V K, pf B (n+1) l = t → view H l B = v →
        cost H l + cost G l ≤ N l.length - 1 ∧
        ∀ C : Mat V K, pf C (n+1) l = t → view H l B = view H l C →
          view G l B = view G l C → Same B C l := by
    by_cases k : ∃ A : Mat V K, pf A (n+1) l = t ∧ view H l A = v
    case neg => exact ⟨H,fun D y z => False.elim (k ⟨D,y,z⟩)⟩
    obtain ⟨A,e,a⟩ := k
    obtain ⟨i,j,s,p,m,f⟩ := h A e
    refine ⟨remaining H i j,?_⟩
    intro B hb b
    have eq := remainCost nd p m
    refine ⟨by omega,?_⟩
    intro C hc bc r
    have exc : except l i j B C := by
      intro u hu w hw k
      by_cases c : H u w
      · exact viewEq.mp bc _ hu _ hw c
      · exact viewEq.mp r _ hu _ hw ⟨c,k⟩
    have eij := f B C hb hc (viewEq.mp (a.trans b.symm)) (viewEq.mp ((a.trans b.symm).trans bc)) exc
    intro u hu w hw
    by_cases c : edge i j u w
    · rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact eij
      · rw [B.skew,C.skew,eij]
    · exact exc u hu w hw c
  exact ⟨fun v => Classical.choose (existsG v),
    fun A ha => Classical.choose_spec (existsG _) A ha rfl⟩

theorem theoremD3 (ht : t ≠ 0) (nd : l.Nodup) (len : l.length = 2*n+4) :
    Batches H l (n+2) t (N l.length - 1) ↔ Shape H l ∨ (l.length = 4 ∧ Star H l) := by
  have p : 0 < N l.length := by rw [len, Ns]; omega
  rw [← classification ht nd len]
  exact ⟨firstWin nd (by omega),fromWin nd⟩
#print axioms theoremD3
end D3
