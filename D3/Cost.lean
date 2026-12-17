import Classify
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

variable {G H : Graph V} {A B : Mat V K} {t : K}
open scoped Classical

def N (d : Nat) := (d*(d-1))/2
theorem Ns (d : Nat) : N (d+1) = d + N d := by
  unfold N
  cases d with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have f : (n+1+1)*(n+1) = (n+1)*n + 2*(n+1) := by grind
    omega

noncomputable def wt (H : Graph V) (i j : V) : Nat := if H i j then 1 else 0
noncomputable def deg (H : Graph V) (a : V) : List V → Nat
| [] => 0
| b::l => wt H a b + deg H a l
noncomputable def cost (H : Graph V) : List V → Nat
| [] => 0
| a::l => deg H a l + cost H l

theorem degPerm (H : Graph V) (i : V) (p : l.Perm r) : deg H i l = deg H i r := by
  induction p with
  | nil => rfl
  | cons a _ h => simp [deg,h]
  | swap x y s => simp only [deg]; omega
  | trans _ _ u v => exact u.trans v

theorem costPerm (H : Graph V) (p : l.Perm r) : cost H l = cost H r := by
  induction p with
  | nil => rfl
  | cons a p h => simp only [cost,h,degPerm H a p]
  | swap x y s =>
    have e : wt H x y = wt H y x := by
      have k : H x y ↔ H y x := ⟨fun h => H.sym h,fun h => H.sym h⟩
      simp [wt,k]
    simp only [deg,cost,e]; omega
  | trans _ _ u v => exact u.trans v

theorem countSum (P : Nat → Nat → Prop)
    (step : ∀ a b c d : Nat, P a b → P c d → P (a+c) (b+d))
    (z : P 0 0)
    (nd : l.Nodup) (h : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → P 1 (wt H i j + wt G i j)) :
    P (N l.length) (cost H l + cost G l) := by
  induction l with
  | nil => simpa [N,cost] using z
  | cons i l ih =>
    have v := ih (List.nodup_cons.mp nd).2 (fun a ha b hb => h a (.tail _ ha) b (.tail _ hb))
    have help : ∀ s : List V, s ⊆ l → P s.length (deg H i s + deg G i s) := by
      intro s
      induction s with
      | nil => intro; exact z
      | cons j s r =>
        intro sub
        have m := sub (List.Mem.head _)
        have u := r (fun _ k => sub (.tail _ k))
        have f := h i (.head _) j (.tail _ m) (fun q => (List.nodup_cons.mp nd).1 (q.symm ▸ m))
        simp only [List.length_cons,deg]
        rw [show wt H i j + deg H i s + (wt G i j + deg G i s) =
          (deg H i s + deg G i s) + (wt H i j + wt G i j) from by omega]
        exact step _ _ _ _ u f
    simp only [cost,List.length_cons,Ns]
    rw [show deg H i l + cost H l + (deg G i l + cost G l) =
      (deg H i l + deg G i l) + (cost H l + cost G l) from by omega]
    exact step _ _ _ _ (help _ (List.Subset.refl _)) v

theorem enough (nd : l.Nodup) (h : cost H l + cost G l < N l.length) :
    ∃ i j s, l.Perm (i::j::s) ∧ ¬H i j ∧ ¬G i j := by
  apply Classical.byContradiction; intro g
  apply Nat.not_le_of_gt h
  apply countSum (H:=H) (G:=G) (· ≤ ·) (by intros; omega) (Nat.le_refl _) nd
  intro i hi j hj d
  obtain ⟨s,p⟩ := pull2 hi hj d
  have u : ¬(¬H i j ∧ ¬G i j) := fun k => g ⟨_,_,_,p,k⟩
  unfold wt; grind

noncomputable def remaining (H : Graph V) (a b : V) : Graph V :=
  ⟨fun i j => ¬ H i j ∧ ¬ edge a b i j,
    fun {i j} h => ⟨fun g => h.1 (H.sym g),by unfold edge at *; grind⟩⟩

theorem degSplit (H : Graph V) (a b i : V) (s : List V)
    (safe : ∀ j ∈ s, ¬edge a b i j) :
    deg H i s + deg (remaining H a b) i s = s.length := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    have g := ih (fun k m => safe k (.tail _ m))
    have h := safe j (.head _)
    have k : wt H i j + wt (remaining H a b) i j = 1 := by
      by_cases c : H i j <;> simp [wt,remaining,c,h]
    simp only [deg,List.length_cons]; omega

theorem remainCost (nd : l.Nodup) (p : l.Perm (a::b::r)) (m : ¬H a b) :
    cost H l + cost (remaining H a b) l + 1 = N l.length := by
  rw [costPerm H p,costPerm _ p,p.length_eq]
  have d := p.nodup_iff.mp nd
  simp only [List.nodup_cons,List.mem_cons] at d
  have g : N r.length = cost H r + cost (remaining H a b) r := by
    apply countSum Eq (by intros; omega) rfl d.2.2
    intro i hi j hj _
    simp only [wt,remaining,edge]; grind
  have ha := degSplit H a b a r (by intro j hj; unfold edge; grind)
  have hb := degSplit H a b b r (by intro j hj; unfold edge; grind)
  have u : wt H a b = 0 := by simp [wt,m]
  have v : wt (remaining H a b) a b = 0 := by simp [wt,remaining,edge]
  simp only [cost,deg,List.length_cons,Ns,u,v]
  omega
end D3
