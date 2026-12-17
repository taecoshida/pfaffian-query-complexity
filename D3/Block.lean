import Small
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
variable {H : Graph V} {e f : V} {t : K}
theorem sparseNil (i j : V) : (sparse ([] : List (V × V × K))) i j = 0 := rfl
theorem block4 {x y : V} {s : List V} {A B : Mat V K} (nd : [a,b,c,d].Nodup)
    (u : [a,b,c,d].Perm (x::y::s)) (g : ¬H x y) (fa : pf A 1 s ≠ 0) (e0 : pf B 1 s ≠ 0)
    (hab : H a b ∨ pf A 1 [c,d] = 0 ∨ pf B 1 [c,d] = 0)
    (hac : H a c ∨ pf A 1 [b,d] = 0 ∨ pf B 1 [b,d] = 0)
    (had : H a d ∨ pf A 1 [b,c] = 0 ∨ pf B 1 [b,c] = 0)
    (hbc : H b c ∨ pf A 1 [a,d] = 0 ∨ pf B 1 [a,d] = 0)
    (hbd : H b d ∨ pf A 1 [a,c] = 0 ∨ pf B 1 [a,c] = 0)
    (hcd : H c d ∨ pf A 1 [a,b] = 0 ∨ pf B 1 [a,b] = 0)
    : False := by
  have mx := u.mem_iff.mpr (List.Mem.head _)
  have my := u.mem_iff.mpr (List.Mem.tail _ (List.Mem.head _))
  have ne := u.nodup_iff.mp nd
  simp at mx my ne
  have pab : [a,b,c,d].Perm [a,b,c,d] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kab := exclude u pab g fa e0 hab
  have pac : [a,b,c,d].Perm [a,c,b,d] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kac := exclude u pac g fa e0 hac
  have pad : [a,b,c,d].Perm [a,d,b,c] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kad := exclude u pad g fa e0 had
  have pbc : [a,b,c,d].Perm [b,c,a,d] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kbc := exclude u pbc g fa e0 hbc
  have pbd : [a,b,c,d].Perm [b,d,a,c] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kbd := exclude u pbd g fa e0 hbd
  have pcd : [a,b,c,d].Perm [c,d,a,b] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kcd := exclude u pcd g fa e0 hcd
  unfold edge at *; grind
theorem block6 {x y : V} {s : List V} {A B : Mat V K} (nd : [a,b,c,d,e,f].Nodup)
    (u : [a,b,c,d,e,f].Perm (x::y::s)) (g : ¬H x y) (fa : pf A 2 s ≠ 0) (e0 : pf B 2 s ≠ 0)
    (hab : H a b ∨ pf A 2 [c,d,e,f] = 0 ∨ pf B 2 [c,d,e,f] = 0)
    (hac : H a c ∨ pf A 2 [b,d,e,f] = 0 ∨ pf B 2 [b,d,e,f] = 0)
    (had : H a d ∨ pf A 2 [b,c,e,f] = 0 ∨ pf B 2 [b,c,e,f] = 0)
    (hae : H a e ∨ pf A 2 [b,c,d,f] = 0 ∨ pf B 2 [b,c,d,f] = 0)
    (haf : H a f ∨ pf A 2 [b,c,d,e] = 0 ∨ pf B 2 [b,c,d,e] = 0)
    (hbc : H b c ∨ pf A 2 [a,d,e,f] = 0 ∨ pf B 2 [a,d,e,f] = 0)
    (hbd : H b d ∨ pf A 2 [a,c,e,f] = 0 ∨ pf B 2 [a,c,e,f] = 0)
    (hbe : H b e ∨ pf A 2 [a,c,d,f] = 0 ∨ pf B 2 [a,c,d,f] = 0)
    (hbf : H b f ∨ pf A 2 [a,c,d,e] = 0 ∨ pf B 2 [a,c,d,e] = 0)
    (hcd : H c d ∨ pf A 2 [a,b,e,f] = 0 ∨ pf B 2 [a,b,e,f] = 0)
    (hce : H c e ∨ pf A 2 [a,b,d,f] = 0 ∨ pf B 2 [a,b,d,f] = 0)
    (hcf : H c f ∨ pf A 2 [a,b,d,e] = 0 ∨ pf B 2 [a,b,d,e] = 0)
    (hde : H d e ∨ pf A 2 [a,b,c,f] = 0 ∨ pf B 2 [a,b,c,f] = 0)
    (hdf : H d f ∨ pf A 2 [a,b,c,e] = 0 ∨ pf B 2 [a,b,c,e] = 0)
    (hef : H e f ∨ pf A 2 [a,b,c,d] = 0 ∨ pf B 2 [a,b,c,d] = 0)
    : False := by
  have mx := u.mem_iff.mpr (List.Mem.head _)
  have my := u.mem_iff.mpr (List.Mem.tail _ (List.Mem.head _))
  have ne := u.nodup_iff.mp nd
  simp at mx my ne
  have pab : [a,b,c,d,e,f].Perm [a,b,c,d,e,f] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kab := exclude u pab g fa e0 hab
  have pac : [a,b,c,d,e,f].Perm [a,c,b,d,e,f] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kac := exclude u pac g fa e0 hac
  have pad : [a,b,c,d,e,f].Perm [a,d,b,c,e,f] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kad := exclude u pad g fa e0 had
  have pae : [a,b,c,d,e,f].Perm [a,e,b,c,d,f] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kae := exclude u pae g fa e0 hae
  have paf : [a,b,c,d,e,f].Perm [a,f,b,c,d,e] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kaf := exclude u paf g fa e0 haf
  have pbc : [a,b,c,d,e,f].Perm [b,c,a,d,e,f] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kbc := exclude u pbc g fa e0 hbc
  have pbd : [a,b,c,d,e,f].Perm [b,d,a,c,e,f] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kbd := exclude u pbd g fa e0 hbd
  have pbe : [a,b,c,d,e,f].Perm [b,e,a,c,d,f] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kbe := exclude u pbe g fa e0 hbe
  have pbf : [a,b,c,d,e,f].Perm [b,f,a,c,d,e] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kbf := exclude u pbf g fa e0 hbf
  have pcd : [a,b,c,d,e,f].Perm [c,d,a,b,e,f] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kcd := exclude u pcd g fa e0 hcd
  have pce : [a,b,c,d,e,f].Perm [c,e,a,b,d,f] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kce := exclude u pce g fa e0 hce
  have pcf : [a,b,c,d,e,f].Perm [c,f,a,b,d,e] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kcf := exclude u pcf g fa e0 hcf
  have pde : [a,b,c,d,e,f].Perm [d,e,a,b,c,f] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kde := exclude u pde g fa e0 hde
  have pdf : [a,b,c,d,e,f].Perm [d,f,a,b,c,e] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kdf := exclude u pdf g fa e0 hdf
  have pef : [a,b,c,d,e,f].Perm [e,f,a,b,c,d] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  have kef := exclude u pef g fa e0 hef
  unfold edge at *; grind
theorem cycle4 (nd : [a,b,c,d].Nodup) (w : Live H [a,b,c,d] 1 t)
    (hac : ¬H a c) (had : ¬H a d) (hbc : ¬H b c) (hbd : ¬H b d) : False := by
  classical
  let A : Mat V K := sparse [(a,d,t),(b,c,1)]
  let B : Mat V K := sparse [(a,c,-t),(b,d,1)]
  have ag : agree H [a,b,c,d] A B := by
    unfold A B
    apply otherAgree _ had
    apply otherAgree _ hbc
    apply agree.symm
    apply otherAgree _ hac
    apply otherAgree _ hbd
    exact agree.refl _ _ _
  have D := nd
  simp at D
  have nab : a ≠ b := by grind
  have nac : a ≠ c := by grind
  have nad : a ≠ d := by grind
  have nbc : b ≠ c := by grind
  have nbd : b ≠ d := by grind
  have ncd : c ≠ d := by grind
  have ha : pf A 2 [a,b,c,d] = t := by
    simp only [A,B,pf,cut,sparseEq,sparseNil,nab,Ne.symm nab,nac,Ne.symm nac,nad,Ne.symm nad,nbc,Ne.symm nbc,nbd,Ne.symm nbd,ncd,Ne.symm ncd,not_true_eq_false, and_true, and_false, true_and, false_and, ite_true, ite_false, eq_self,Semiring.zero_mul,Semiring.mul_zero,Semiring.mul_one,Semiring.one_mul] <;> grind
  have hb : pf B 2 [a,b,c,d] = t := by
    simp only [A,B,pf,cut,sparseEq,sparseNil,nab,Ne.symm nab,nac,Ne.symm nac,nad,Ne.symm nad,nbc,Ne.symm nbc,nbd,Ne.symm nbd,ncd,Ne.symm ncd,not_true_eq_false, and_true, and_false, true_and, false_and, ite_true, ite_false, eq_self,Semiring.zero_mul,Semiring.mul_zero,Semiring.mul_one,Semiring.one_mul] <;> grind
  obtain ⟨x,y,s,p,m,g⟩ := w A ha
  apply block4 nd p m (g A ha (agree.refl _ _ _)) (g B hb ag)
  all_goals simp only [A,B,pf,cut,sparseEq,sparseNil,nab,Ne.symm nab,nac,Ne.symm nac,nad,Ne.symm nad,nbc,Ne.symm nbc,nbd,Ne.symm nbd,ncd,Ne.symm ncd,not_true_eq_false, and_true, and_false, true_and, false_and, ite_true, ite_false, eq_self,Semiring.zero_mul,Semiring.mul_zero,Semiring.mul_one,Semiring.one_mul] <;> grind
theorem path6 (nd : [a,b,c,d,e,f].Nodup) (w : Live H [a,b,c,d,e,f] 2 t)
    (hbc : ¬H b c) (hac : ¬H a c) (hae : ¬H a e) (hde : ¬H d e) : False := by
  classical
  let A : Mat V K := sparse [(b,c,1),(a,e,-t),(b,f,1),(d,f,1)]
  let B : Mat V K := sparse [(d,e,1),(a,c,-t),(b,f,1),(d,f,1)]
  have ag : agree H [a,b,c,d,e,f] A B := by
    unfold A B
    apply otherAgree _ hbc
    apply otherAgree _ hae
    apply agree.symm
    apply otherAgree _ hde
    apply otherAgree _ hac
    exact agree.refl _ _ _
  have D := nd
  simp at D
  have nab : a ≠ b := by grind
  have nac : a ≠ c := by grind
  have nad : a ≠ d := by grind
  have nae : a ≠ e := by grind
  have naf : a ≠ f := by grind
  have nbc : b ≠ c := by grind
  have nbd : b ≠ d := by grind
  have nbe : b ≠ e := by grind
  have nbf : b ≠ f := by grind
  have ncd : c ≠ d := by grind
  have nce : c ≠ e := by grind
  have ncf : c ≠ f := by grind
  have nde : d ≠ e := by grind
  have ndf : d ≠ f := by grind
  have nef : e ≠ f := by grind
  have ha : pf A 3 [a,b,c,d,e,f] = t := by
    simp only [A,B,pf,cut,sparseEq,sparseNil,nab,Ne.symm nab,nac,Ne.symm nac,nad,Ne.symm nad,nae,Ne.symm nae,naf,Ne.symm naf,nbc,Ne.symm nbc,nbd,Ne.symm nbd,nbe,Ne.symm nbe,nbf,Ne.symm nbf,ncd,Ne.symm ncd,nce,Ne.symm nce,ncf,Ne.symm ncf,nde,Ne.symm nde,ndf,Ne.symm ndf,nef,Ne.symm nef,not_true_eq_false, and_true, and_false, true_and, false_and, ite_true, ite_false, eq_self,Semiring.zero_mul,Semiring.mul_zero,Semiring.mul_one,Semiring.one_mul] <;> grind
  have hb : pf B 3 [a,b,c,d,e,f] = t := by
    simp only [A,B,pf,cut,sparseEq,sparseNil,nab,Ne.symm nab,nac,Ne.symm nac,nad,Ne.symm nad,nae,Ne.symm nae,naf,Ne.symm naf,nbc,Ne.symm nbc,nbd,Ne.symm nbd,nbe,Ne.symm nbe,nbf,Ne.symm nbf,ncd,Ne.symm ncd,nce,Ne.symm nce,ncf,Ne.symm ncf,nde,Ne.symm nde,ndf,Ne.symm ndf,nef,Ne.symm nef,not_true_eq_false, and_true, and_false, true_and, false_and, ite_true, ite_false, eq_self,Semiring.zero_mul,Semiring.mul_zero,Semiring.mul_one,Semiring.one_mul] <;> grind
  obtain ⟨x,y,s,p,m,g⟩ := w A ha
  apply block6 nd p m (g A ha (agree.refl _ _ _)) (g B hb ag)
  all_goals simp only [A,B,pf,cut,sparseEq,sparseNil,nab,Ne.symm nab,nac,Ne.symm nac,nad,Ne.symm nad,nae,Ne.symm nae,naf,Ne.symm naf,nbc,Ne.symm nbc,nbd,Ne.symm nbd,nbe,Ne.symm nbe,nbf,Ne.symm nbf,ncd,Ne.symm ncd,nce,Ne.symm nce,ncf,Ne.symm ncf,nde,Ne.symm nde,ndf,Ne.symm ndf,nef,Ne.symm nef,not_true_eq_false, and_true, and_false, true_and, false_and, ite_true, ite_false, eq_self,Semiring.zero_mul,Semiring.mul_zero,Semiring.mul_one,Semiring.one_mul] <;> grind
theorem kill6 (nd : [a,b,c,d,e,f].Nodup) (w : Live H [a,b,c,d,e,f] 2 t)
    (hac : H a c) (hbd : H b d) (hab : ¬H a b) (hcd : ¬H c d) (hce : ¬H c e) (hdf : ¬H d f) (hef : ¬H e f) : False := by
  classical
  let A : Mat V K := sparse [(e,f,-t),(a,c,1),(b,d,1)]
  let B : Mat V K := sparse [(a,b,1),(c,d,1),(c,e,1),(d,f,-t),(a,c,1),(b,d,1)]
  have ag : agree H [a,b,c,d,e,f] A B := by
    unfold A B
    apply otherAgree _ hef
    apply agree.symm
    apply otherAgree _ hab
    apply otherAgree _ hcd
    apply otherAgree _ hce
    apply otherAgree _ hdf
    exact agree.refl _ _ _
  have D := nd
  simp at D
  have nab : a ≠ b := by grind
  have nac : a ≠ c := by grind
  have nad : a ≠ d := by grind
  have nae : a ≠ e := by grind
  have naf : a ≠ f := by grind
  have nbc : b ≠ c := by grind
  have nbd : b ≠ d := by grind
  have nbe : b ≠ e := by grind
  have nbf : b ≠ f := by grind
  have ncd : c ≠ d := by grind
  have nce : c ≠ e := by grind
  have ncf : c ≠ f := by grind
  have nde : d ≠ e := by grind
  have ndf : d ≠ f := by grind
  have nef : e ≠ f := by grind
  have ha : pf A 3 [a,b,c,d,e,f] = t := by
    simp only [A,B,pf,cut,sparseEq,sparseNil,nab,Ne.symm nab,nac,Ne.symm nac,nad,Ne.symm nad,nae,Ne.symm nae,naf,Ne.symm naf,nbc,Ne.symm nbc,nbd,Ne.symm nbd,nbe,Ne.symm nbe,nbf,Ne.symm nbf,ncd,Ne.symm ncd,nce,Ne.symm nce,ncf,Ne.symm ncf,nde,Ne.symm nde,ndf,Ne.symm ndf,nef,Ne.symm nef,not_true_eq_false, and_true, and_false, true_and, false_and, ite_true, ite_false, eq_self,Semiring.zero_mul,Semiring.mul_zero,Semiring.mul_one,Semiring.one_mul] <;> grind
  have hb : pf B 3 [a,b,c,d,e,f] = t := by
    simp only [A,B,pf,cut,sparseEq,sparseNil,nab,Ne.symm nab,nac,Ne.symm nac,nad,Ne.symm nad,nae,Ne.symm nae,naf,Ne.symm naf,nbc,Ne.symm nbc,nbd,Ne.symm nbd,nbe,Ne.symm nbe,nbf,Ne.symm nbf,ncd,Ne.symm ncd,nce,Ne.symm nce,ncf,Ne.symm ncf,nde,Ne.symm nde,ndf,Ne.symm ndf,nef,Ne.symm nef,not_true_eq_false, and_true, and_false, true_and, false_and, ite_true, ite_false, eq_self,Semiring.zero_mul,Semiring.mul_zero,Semiring.mul_one,Semiring.one_mul] <;> grind
  obtain ⟨x,y,s,p,m,g⟩ := w A ha
  apply block6 nd p m (g A ha (agree.refl _ _ _)) (g B hb ag)
  all_goals simp only [A,B,pf,cut,sparseEq,sparseNil,nab,Ne.symm nab,nac,Ne.symm nac,nad,Ne.symm nad,nae,Ne.symm nae,naf,Ne.symm naf,nbc,Ne.symm nbc,nbd,Ne.symm nbd,nbe,Ne.symm nbe,nbf,Ne.symm nbf,ncd,Ne.symm ncd,nce,Ne.symm nce,ncf,Ne.symm ncf,nde,Ne.symm nde,ndf,Ne.symm ndf,nef,Ne.symm nef,not_true_eq_false, and_true, and_false, true_and, false_and, ite_true, ite_false, eq_self,Semiring.zero_mul,Semiring.mul_zero,Semiring.mul_one,Semiring.one_mul] <;> grind
end D3
