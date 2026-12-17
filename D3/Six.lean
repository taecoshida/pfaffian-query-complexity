import Four
open Lean.Grind
namespace D3
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {V : Type} {n : Nat} {l r : List V} {a b c d : V}

set_option maxHeartbeats 6000000
variable {H : Graph V} {e f : V} {t : K}

private theorem giveOr {P Q : Prop} (h : ¬P → Q) : P ∨ Q := by grind

theorem sixLabel (ht : t ≠ 0) (nd : [a,b,c,d,e,f].Nodup)
    (w : Live H [a,b,c,d,e,f] 2 t)
    (ab : H a b) (cd : H c d) (ce : H c e) (df : ¬H d f) (ef : ¬H e f) :
    Shape H [a,b,c,d,e,f] := by
  have h0 : H a b → H c f → H d e → False := by
    have pabcfde : [a,b,c,d,e,f].Perm [a,b,c,f,d,e] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hab hcf hde
    obtain ⟨_,hu,g⟩ := Live.move pabcfde ht w
    obtain ⟨_,hv,v⟩ := reduce (a:=a) (b:=b) (r:=[c,f,d,e]) hu (pabcfde.nodup_iff.mp nd) g (.refl _) hab
    have ds := (List.nodup_cons.mp (List.nodup_cons.mp (pabcfde.nodup_iff.mp nd)).2).2
    apply noFour hv ds v
    · exact hcf
    · exact hde
  have h1 : H a d → H b f → H c e → False := by
    have padbfce : [a,b,c,d,e,f].Perm [a,d,b,f,c,e] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro had hbf hce
    obtain ⟨_,hu,g⟩ := Live.move padbfce ht w
    obtain ⟨_,hv,v⟩ := reduce (a:=a) (b:=d) (r:=[b,f,c,e]) hu (padbfce.nodup_iff.mp nd) g (.refl _) had
    have ds := (List.nodup_cons.mp (List.nodup_cons.mp (padbfce.nodup_iff.mp nd)).2).2
    apply noFour hv ds v
    · exact hbf
    · exact hce
  have h2 : ¬ H a c → ¬ H a d → ¬ H d f → ¬ H e f → False := by
    have pdcaefb : [a,b,c,d,e,f].Perm [d,c,a,e,f,b] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hac had hdf hef
    obtain ⟨_,hu,g⟩ := Live.move pdcaefb ht w
    apply path6 (pdcaefb.nodup_iff.mp nd) g
    · exact fun s => hac (H.sym s)
    · exact fun s => had (H.sym s)
    · exact hdf
    · exact hef
  have h3 : H a f → H b d → H c e → False := by
    have pafbdce : [a,b,c,d,e,f].Perm [a,f,b,d,c,e] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro haf hbd hce
    obtain ⟨_,hu,g⟩ := Live.move pafbdce ht w
    obtain ⟨_,hv,v⟩ := reduce (a:=a) (b:=f) (r:=[b,d,c,e]) hu (pafbdce.nodup_iff.mp nd) g (.refl _) haf
    have ds := (List.nodup_cons.mp (List.nodup_cons.mp (pafbdce.nodup_iff.mp nd)).2).2
    apply noFour hv ds v
    · exact hbd
    · exact hce
  have h4 : ¬ H b c → ¬ H b d → ¬ H d f → ¬ H e f → False := by
    have pdcbefa : [a,b,c,d,e,f].Perm [d,c,b,e,f,a] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hbc hbd hdf hef
    obtain ⟨_,hu,g⟩ := Live.move pdcbefa ht w
    apply path6 (pdcbefa.nodup_iff.mp nd) g
    · exact fun s => hbc (H.sym s)
    · exact fun s => hbd (H.sym s)
    · exact hdf
    · exact hef
  have h5 : ¬ H a e → ¬ H b f → ¬ H d e → ¬ H d f → False := by
    have pdaebfc : [a,b,c,d,e,f].Perm [d,a,e,b,f,c] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hae hbf hde hdf
    obtain ⟨_,hu,g⟩ := Live.move pdaebfc ht w
    apply path6 (pdaebfc.nodup_iff.mp nd) g
    · exact hae
    · exact hde
    · exact hdf
    · exact hbf
  have h6 : ¬ H a d → ¬ H b e → ¬ H d f → ¬ H e f → False := by
    have pfadbec : [a,b,c,d,e,f].Perm [f,a,d,b,e,c] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro had hbe hdf hef
    obtain ⟨_,hu,g⟩ := Live.move pfadbec ht w
    apply path6 (pfadbec.nodup_iff.mp nd) g
    · exact had
    · exact fun s => hdf (H.sym s)
    · exact fun s => hef (H.sym s)
    · exact hbe
  have h7 : H a f → H b e → H c d → False := by
    have pafbecd : [a,b,c,d,e,f].Perm [a,f,b,e,c,d] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro haf hbe hcd
    obtain ⟨_,hu,g⟩ := Live.move pafbecd ht w
    obtain ⟨_,hv,v⟩ := reduce (a:=a) (b:=f) (r:=[b,e,c,d]) hu (pafbecd.nodup_iff.mp nd) g (.refl _) haf
    have ds := (List.nodup_cons.mp (List.nodup_cons.mp (pafbecd.nodup_iff.mp nd)).2).2
    apply noFour hv ds v
    · exact hbe
    · exact hcd
  have h8 : ¬ H a f → ¬ H b d → ¬ H d e → ¬ H e f → False := by
    have peafbdc : [a,b,c,d,e,f].Perm [e,a,f,b,d,c] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro haf hbd hde hef
    obtain ⟨_,hu,g⟩ := Live.move peafbdc ht w
    apply path6 (peafbdc.nodup_iff.mp nd) g
    · exact haf
    · exact hef
    · exact fun s => hde (H.sym s)
    · exact hbd
  have h9 : H a e → H b d → H c f → False := by
    have paebdcf : [a,b,c,d,e,f].Perm [a,e,b,d,c,f] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hae hbd hcf
    obtain ⟨_,hu,g⟩ := Live.move paebdcf ht w
    obtain ⟨_,hv,v⟩ := reduce (a:=a) (b:=e) (r:=[b,d,c,f]) hu (paebdcf.nodup_iff.mp nd) g (.refl _) hae
    have ds := (List.nodup_cons.mp (List.nodup_cons.mp (paebdcf.nodup_iff.mp nd)).2).2
    apply noFour hv ds v
    · exact hbd
    · exact hcf
  have h10 : ¬ H a c → ¬ H b e → ¬ H c f → ¬ H e f → False := by
    have pfacbed : [a,b,c,d,e,f].Perm [f,a,c,b,e,d] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hac hbe hcf hef
    obtain ⟨_,hu,g⟩ := Live.move pfacbed ht w
    apply path6 (pfacbed.nodup_iff.mp nd) g
    · exact hac
    · exact fun s => hcf (H.sym s)
    · exact fun s => hef (H.sym s)
    · exact hbe
  have h11 : ¬ H a d → ¬ H a e → ¬ H c f → ¬ H d f → False := by
    have pdcfeab : [a,b,c,d,e,f].Perm [d,c,f,e,a,b] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro had hae hcf hdf
    obtain ⟨_,hu,g⟩ := Live.move pdcfeab ht w
    apply path6 (pdcfeab.nodup_iff.mp nd) g
    · exact hcf
    · exact hdf
    · exact fun s => had (H.sym s)
    · exact fun s => hae (H.sym s)
  have h12 : H a c → ¬ H b d → ¬ H b e → ¬ H d f → ¬ H e f → False := by
    have pacbfde : [a,b,c,d,e,f].Perm [a,c,b,f,d,e] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hac hbd hbe hdf hef
    obtain ⟨_,hu,g⟩ := Live.move pacbfde ht w
    obtain ⟨_,hv,v⟩ := reduce (a:=a) (b:=c) (r:=[b,f,d,e]) hu (pacbfde.nodup_iff.mp nd) g (.refl _) hac
    have ds := (List.nodup_cons.mp (List.nodup_cons.mp (pacbfde.nodup_iff.mp nd)).2).2
    apply cycle4 ds v
    · exact hbd
    · exact hbe
    · exact fun s => hdf (H.sym s)
    · exact fun s => hef (H.sym s)
  have h13 : H a e → H b f → H c d → False := by
    have paebfcd : [a,b,c,d,e,f].Perm [a,e,b,f,c,d] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hae hbf hcd
    obtain ⟨_,hu,g⟩ := Live.move paebfcd ht w
    obtain ⟨_,hv,v⟩ := reduce (a:=a) (b:=e) (r:=[b,f,c,d]) hu (paebfcd.nodup_iff.mp nd) g (.refl _) hae
    have ds := (List.nodup_cons.mp (List.nodup_cons.mp (paebfcd.nodup_iff.mp nd)).2).2
    apply noFour hv ds v
    · exact hbf
    · exact hcd
  have h14 : ¬ H b c → ¬ H c f → ¬ H d e → ¬ H e f → False := by
    have pfbcdea : [a,b,c,d,e,f].Perm [f,b,c,d,e,a] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hbc hcf hde hef
    obtain ⟨_,hu,g⟩ := Live.move pfbcdea ht w
    apply path6 (pfbcdea.nodup_iff.mp nd) g
    · exact hbc
    · exact fun s => hcf (H.sym s)
    · exact fun s => hef (H.sym s)
    · exact hde
  have h15 : ¬ H a c → ¬ H a e → ¬ H b f → ¬ H c f → False := by
    have pcbfead : [a,b,c,d,e,f].Perm [c,b,f,e,a,d] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hac hae hbf hcf
    obtain ⟨_,hu,g⟩ := Live.move pcbfead ht w
    apply path6 (pcbfead.nodup_iff.mp nd) g
    · exact hbf
    · exact hcf
    · exact fun s => hac (H.sym s)
    · exact fun s => hae (H.sym s)
  have h16 : ¬ H a e → ¬ H a f → ¬ H b e → ¬ H c f → False := by
    have pabecfd : [a,b,c,d,e,f].Perm [a,b,e,c,f,d] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hae haf hbe hcf
    obtain ⟨_,hu,g⟩ := Live.move pabecfd ht w
    apply path6 (pabecfd.nodup_iff.mp nd) g
    · exact hbe
    · exact hae
    · exact haf
    · exact hcf
  have h17 : H b c → ¬ H a d → ¬ H a f → ¬ H d e → ¬ H e f → False := by
    have pbcaedf : [a,b,c,d,e,f].Perm [b,c,a,e,d,f] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hbc had haf hde hef
    obtain ⟨_,hu,g⟩ := Live.move pbcaedf ht w
    obtain ⟨_,hv,v⟩ := reduce (a:=b) (b:=c) (r:=[a,e,d,f]) hu (pbcaedf.nodup_iff.mp nd) g (.refl _) hbc
    have ds := (List.nodup_cons.mp (List.nodup_cons.mp (pbcaedf.nodup_iff.mp nd)).2).2
    apply cycle4 ds v
    · exact had
    · exact haf
    · exact fun s => hde (H.sym s)
    · exact hef
  have h18 : ¬ H a c → ¬ H a f → ¬ H b c → ¬ H d f → False := by
    have pabcdfe : [a,b,c,d,e,f].Perm [a,b,c,d,f,e] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hac haf hbc hdf
    obtain ⟨_,hu,g⟩ := Live.move pabcdfe ht w
    apply path6 (pabcdfe.nodup_iff.mp nd) g
    · exact hbc
    · exact hac
    · exact haf
    · exact hdf
  have h19 : ¬ H a d → ¬ H a f → ¬ H b d → ¬ H c f → False := by
    have pabdcfe : [a,b,c,d,e,f].Perm [a,b,d,c,f,e] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro had haf hbd hcf
    obtain ⟨_,hu,g⟩ := Live.move pabdcfe ht w
    apply path6 (pabdcfe.nodup_iff.mp nd) g
    · exact hbd
    · exact had
    · exact haf
    · exact hcf
  have h20 : H a b → H c d → ¬ H a c → ¬ H b d → ¬ H b e → ¬ H d f → ¬ H e f → False := by
    have pacbdef : [a,b,c,d,e,f].Perm [a,c,b,d,e,f] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hab hcd hac hbd hbe hdf hef
    obtain ⟨_,hu,g⟩ := Live.move pacbdef ht w
    apply kill6 (pacbdef.nodup_iff.mp nd) g
    · exact hab
    · exact hcd
    · exact hac
    · exact hbd
    · exact hbe
    · exact hdf
    · exact hef
  have h21 : ¬ H a f → ¬ H b e → ¬ H b f → ¬ H d e → False := by
    have pbafdec : [a,b,c,d,e,f].Perm [b,a,f,d,e,c] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro haf hbe hbf hde
    obtain ⟨_,hu,g⟩ := Live.move pbafdec ht w
    apply path6 (pbafdec.nodup_iff.mp nd) g
    · exact haf
    · exact hbf
    · exact hbe
    · exact hde
  have h22 : H a b → H c d → ¬ H a d → ¬ H a e → ¬ H b c → ¬ H d f → ¬ H e f → False := by
    have pbcadef : [a,b,c,d,e,f].Perm [b,c,a,d,e,f] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hab hcd had hae hbc hdf hef
    obtain ⟨_,hu,g⟩ := Live.move pbcadef ht w
    apply kill6 (pbcadef.nodup_iff.mp nd) g
    · exact (H.sym hab)
    · exact hcd
    · exact hbc
    · exact had
    · exact hae
    · exact hdf
    · exact hef
  have h23 : H a d → ¬ H b c → ¬ H b e → ¬ H c f → ¬ H e f → False := by
    have padbfce : [a,b,c,d,e,f].Perm [a,d,b,f,c,e] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro had hbc hbe hcf hef
    obtain ⟨_,hu,g⟩ := Live.move padbfce ht w
    obtain ⟨_,hv,v⟩ := reduce (a:=a) (b:=d) (r:=[b,f,c,e]) hu (padbfce.nodup_iff.mp nd) g (.refl _) had
    have ds := (List.nodup_cons.mp (List.nodup_cons.mp (padbfce.nodup_iff.mp nd)).2).2
    apply cycle4 ds v
    · exact hbc
    · exact hbe
    · exact fun s => hcf (H.sym s)
    · exact fun s => hef (H.sym s)
  have h24 : ¬ H a c → ¬ H b d → ¬ H c f → ¬ H d f → False := by
    have pfacbde : [a,b,c,d,e,f].Perm [f,a,c,b,d,e] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hac hbd hcf hdf
    obtain ⟨_,hu,g⟩ := Live.move pfacbde ht w
    apply path6 (pfacbde.nodup_iff.mp nd) g
    · exact hac
    · exact fun s => hcf (H.sym s)
    · exact fun s => hdf (H.sym s)
    · exact hbd
  have h25 : ¬ H a c → ¬ H c f → ¬ H d e → ¬ H e f → False := by
    have pfacdeb : [a,b,c,d,e,f].Perm [f,a,c,d,e,b] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hac hcf hde hef
    obtain ⟨_,hu,g⟩ := Live.move pfacdeb ht w
    apply path6 (pfacdeb.nodup_iff.mp nd) g
    · exact hac
    · exact fun s => hcf (H.sym s)
    · exact fun s => hef (H.sym s)
    · exact hde
  have h26 : ¬ H a d → ¬ H b c → ¬ H c f → ¬ H d f → False := by
    have pfadbce : [a,b,c,d,e,f].Perm [f,a,d,b,c,e] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro had hbc hcf hdf
    obtain ⟨_,hu,g⟩ := Live.move pfadbce ht w
    apply path6 (pfadbce.nodup_iff.mp nd) g
    · exact had
    · exact fun s => hdf (H.sym s)
    · exact fun s => hcf (H.sym s)
    · exact hbc
  have h27 : ¬ H a e → ¬ H b c → ¬ H c f → ¬ H e f → False := by
    have pfaebcd : [a,b,c,d,e,f].Perm [f,a,e,b,c,d] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hae hbc hcf hef
    obtain ⟨_,hu,g⟩ := Live.move pfaebcd ht w
    apply path6 (pfaebcd.nodup_iff.mp nd) g
    · exact hae
    · exact fun s => hef (H.sym s)
    · exact fun s => hcf (H.sym s)
    · exact hbc
  have h28 : ¬ H a e → ¬ H b d → ¬ H d f → ¬ H e f → False := by
    have pfaebdc : [a,b,c,d,e,f].Perm [f,a,e,b,d,c] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
      intro i; simp <;> grind
    intro hae hbd hdf hef
    obtain ⟨_,hu,g⟩ := Live.move pfaebdc ht w
    apply path6 (pfaebdc.nodup_iff.mp nd) g
    · exact hae
    · exact fun s => hef (H.sym s)
    · exact fun s => hdf (H.sym s)
    · exact hbd
  have g : ¬H a f ∧ ¬H b f ∧ ¬H c f ∧
      (H a c ∨ H a d) ∧
      (H a c ∨ H a e) ∧
      (H a c ∨ H b c) ∧
      (H a c ∨ H b d) ∧
      (H a c ∨ H b e) ∧
      (H a c ∨ H d e) ∧
      (H a d ∨ H a e) ∧
      (H a d ∨ H b c) ∧
      (H a d ∨ H b d) ∧
      (H a d ∨ H b e) ∧
      (H a d ∨ H d e) ∧
      (H a e ∨ H b c) ∧
      (H a e ∨ H b d) ∧
      (H a e ∨ H b e) ∧
      (H a e ∨ H d e) ∧
      (H b c ∨ H b d) ∧
      (H b c ∨ H b e) ∧
      (H b c ∨ H d e) ∧
      (H b d ∨ H b e) ∧
      (H b d ∨ H d e) ∧
      (H b e ∨ H d e) := by
    repeat' apply And.intro
    · exact fun af => (Classical.byCases (p:=H b d) (fun bd => (h3 af bd ce)) (fun bd => (Classical.byCases (p:=H b c) (fun bc => (Classical.byCases (p:=H b e) (fun be => (h7 af be cd)) (fun be => (Classical.byCases (p:=H a d) (fun ad => (Classical.byCases (p:=H b f) (fun bf => (h1 ad bf ce)) (fun bf => (Classical.byCases (p:=H a c) (fun ac => (h12 ac bd be df ef)) (fun ac => (h20 ab cd ac bd be df ef)))))) (fun ad => (h6 ad be df ef)))))) (fun bc => (h4 bc bd df ef)))))
    · exact fun bf => (Classical.byCases (p:=H a d) (fun ad => (h1 ad bf ce)) (fun ad => (Classical.byCases (p:=H a c) (fun ac => (Classical.byCases (p:=H b e) (fun be => (Classical.byCases (p:=H a f) (fun af => (h7 af be cd)) (fun af => (Classical.byCases (p:=H a e) (fun ae => (h13 ae bf cd)) (fun ae => (Classical.byCases (p:=H c f) (fun cf => (Classical.byCases (p:=H d e) (fun de => (h0 ab cf de)) (fun de => (Classical.byCases (p:=H b d) (fun bd => (Classical.byCases (p:=H b c) (fun bc => (h17 bc ad af de ef)) (fun bc => (h22 ab cd ad ae bc df ef)))) (fun bd => (h8 af bd de ef)))))) (fun cf => (h11 ad ae cf df)))))))) (fun be => (h6 ad be df ef)))) (fun ac => (h2 ac ad df ef)))))
    · exact fun cf => (Classical.byCases (p:=H d e) (fun de => (h0 ab cf de)) (fun de => (Classical.byCases (p:=H a d) (fun ad => (Classical.byCases (p:=H b f) (fun bf => (h1 ad bf ce)) (fun bf => (Classical.byCases (p:=H a e) (fun ae => (Classical.byCases (p:=H b d) (fun bd => (h9 ae bd cf)) (fun bd => (Classical.byCases (p:=H b c) (fun bc => (Classical.byCases (p:=H a f) (fun af => (Classical.byCases (p:=H b e) (fun be => (h7 af be cd)) (fun be => (Classical.byCases (p:=H a c) (fun ac => (h12 ac bd be df ef)) (fun ac => (h20 ab cd ac bd be df ef)))))) (fun af => (h8 af bd de ef)))) (fun bc => (h4 bc bd df ef)))))) (fun ae => (h5 ae bf de df)))))) (fun ad => (Classical.byCases (p:=H a c) (fun ac => (Classical.byCases (p:=H b e) (fun be => (Classical.byCases (p:=H a f) (fun af => (h7 af be cd)) (fun af => (Classical.byCases (p:=H b d) (fun bd => (Classical.byCases (p:=H a e) (fun ae => (h9 ae bd cf)) (fun ae => (Classical.byCases (p:=H b f) (fun bf => (Classical.byCases (p:=H b c) (fun bc => (h17 bc ad af de ef)) (fun bc => (h22 ab cd ad ae bc df ef)))) (fun bf => (h5 ae bf de df)))))) (fun bd => (h8 af bd de ef)))))) (fun be => (h6 ad be df ef)))) (fun ac => (h2 ac ad df ef)))))))
    · exact giveOr (fun ac => Classical.byContradiction fun ad => (h2 ac ad df ef))
    · exact giveOr (fun ac => Classical.byContradiction fun ae => (Classical.byCases (p:=H a d) (fun ad => (Classical.byCases (p:=H b f) (fun bf => (h1 ad bf ce)) (fun bf => (Classical.byCases (p:=H d e) (fun de => (Classical.byCases (p:=H c f) (fun cf => (h0 ab cf de)) (fun cf => (h15 ac ae bf cf)))) (fun de => (h5 ae bf de df)))))) (fun ad => (h2 ac ad df ef))))
    · exact giveOr (fun ac => Classical.byContradiction fun bc => (Classical.byCases (p:=H a d) (fun ad => (Classical.byCases (p:=H b f) (fun bf => (h1 ad bf ce)) (fun bf => (Classical.byCases (p:=H b d) (fun bd => (Classical.byCases (p:=H a f) (fun af => (h3 af bd ce)) (fun af => (h18 ac af bc df)))) (fun bd => (h4 bc bd df ef)))))) (fun ad => (h2 ac ad df ef))))
    · exact giveOr (fun ac => Classical.byContradiction fun bd => (Classical.byCases (p:=H a d) (fun ad => (Classical.byCases (p:=H b f) (fun bf => (h1 ad bf ce)) (fun bf => (Classical.byCases (p:=H b c) (fun bc => (Classical.byCases (p:=H b e) (fun be => (Classical.byCases (p:=H a f) (fun af => (h7 af be cd)) (fun af => (Classical.byCases (p:=H d e) (fun de => (Classical.byCases (p:=H c f) (fun cf => (h0 ab cf de)) (fun cf => (h24 ac bd cf df)))) (fun de => (h8 af bd de ef)))))) (fun be => (h20 ab cd ac bd be df ef)))) (fun bc => (h4 bc bd df ef)))))) (fun ad => (h2 ac ad df ef))))
    · exact giveOr (fun ac => Classical.byContradiction fun be => (Classical.byCases (p:=H a d) (fun ad => (Classical.byCases (p:=H b f) (fun bf => (h1 ad bf ce)) (fun bf => (Classical.byCases (p:=H c f) (fun cf => (Classical.byCases (p:=H d e) (fun de => (h0 ab cf de)) (fun de => (Classical.byCases (p:=H a e) (fun ae => (Classical.byCases (p:=H b d) (fun bd => (h9 ae bd cf)) (fun bd => (h20 ab cd ac bd be df ef)))) (fun ae => (h5 ae bf de df)))))) (fun cf => (h10 ac be cf ef)))))) (fun ad => (h2 ac ad df ef))))
    · exact giveOr (fun ac => Classical.byContradiction fun de => (Classical.byCases (p:=H a d) (fun ad => (Classical.byCases (p:=H b f) (fun bf => (h1 ad bf ce)) (fun bf => (Classical.byCases (p:=H a e) (fun ae => (Classical.byCases (p:=H c f) (fun cf => (Classical.byCases (p:=H b d) (fun bd => (h9 ae bd cf)) (fun bd => (Classical.byCases (p:=H b c) (fun bc => (Classical.byCases (p:=H a f) (fun af => (Classical.byCases (p:=H b e) (fun be => (h7 af be cd)) (fun be => (h20 ab cd ac bd be df ef)))) (fun af => (h8 af bd de ef)))) (fun bc => (h4 bc bd df ef)))))) (fun cf => (h25 ac cf de ef)))) (fun ae => (h5 ae bf de df)))))) (fun ad => (h2 ac ad df ef))))
    · exact giveOr (fun ad => Classical.byContradiction fun ae => (Classical.byCases (p:=H a c) (fun ac => (Classical.byCases (p:=H b e) (fun be => (Classical.byCases (p:=H a f) (fun af => (h7 af be cd)) (fun af => (Classical.byCases (p:=H c f) (fun cf => (Classical.byCases (p:=H d e) (fun de => (h0 ab cf de)) (fun de => (Classical.byCases (p:=H b f) (fun bf => (Classical.byCases (p:=H b d) (fun bd => (Classical.byCases (p:=H b c) (fun bc => (h17 bc ad af de ef)) (fun bc => (h22 ab cd ad ae bc df ef)))) (fun bd => (h8 af bd de ef)))) (fun bf => (h5 ae bf de df)))))) (fun cf => (h11 ad ae cf df)))))) (fun be => (h6 ad be df ef)))) (fun ac => (h2 ac ad df ef))))
    · exact giveOr (fun ad => Classical.byContradiction fun bc => (Classical.byCases (p:=H a c) (fun ac => (Classical.byCases (p:=H b d) (fun bd => (Classical.byCases (p:=H a f) (fun af => (h3 af bd ce)) (fun af => (Classical.byCases (p:=H b e) (fun be => (Classical.byCases (p:=H a e) (fun ae => (Classical.byCases (p:=H c f) (fun cf => (h9 ae bd cf)) (fun cf => (h26 ad bc cf df)))) (fun ae => (h22 ab cd ad ae bc df ef)))) (fun be => (h6 ad be df ef)))))) (fun bd => (h4 bc bd df ef)))) (fun ac => (h2 ac ad df ef))))
    · exact giveOr (fun ad => Classical.byContradiction fun bd => (Classical.byCases (p:=H a c) (fun ac => (Classical.byCases (p:=H b c) (fun bc => (Classical.byCases (p:=H b e) (fun be => (Classical.byCases (p:=H a f) (fun af => (h7 af be cd)) (fun af => (Classical.byCases (p:=H d e) (fun de => (Classical.byCases (p:=H c f) (fun cf => (h0 ab cf de)) (fun cf => (h19 ad af bd cf)))) (fun de => (h8 af bd de ef)))))) (fun be => (h6 ad be df ef)))) (fun bc => (h4 bc bd df ef)))) (fun ac => (h2 ac ad df ef))))
    · exact giveOr (fun ad => Classical.byContradiction fun be => (h6 ad be df ef))
    · exact giveOr (fun ad => Classical.byContradiction fun de => (Classical.byCases (p:=H a c) (fun ac => (Classical.byCases (p:=H b e) (fun be => (Classical.byCases (p:=H a f) (fun af => (h7 af be cd)) (fun af => (Classical.byCases (p:=H b d) (fun bd => (Classical.byCases (p:=H b c) (fun bc => (h17 bc ad af de ef)) (fun bc => (Classical.byCases (p:=H c f) (fun cf => (Classical.byCases (p:=H a e) (fun ae => (h9 ae bd cf)) (fun ae => (h22 ab cd ad ae bc df ef)))) (fun cf => (h14 bc cf de ef)))))) (fun bd => (h8 af bd de ef)))))) (fun be => (h6 ad be df ef)))) (fun ac => (h2 ac ad df ef))))
    · exact giveOr (fun ae => Classical.byContradiction fun bc => (Classical.byCases (p:=H b d) (fun bd => (Classical.byCases (p:=H a f) (fun af => (h3 af bd ce)) (fun af => (Classical.byCases (p:=H a c) (fun ac => (Classical.byCases (p:=H a d) (fun ad => (Classical.byCases (p:=H b f) (fun bf => (h1 ad bf ce)) (fun bf => (Classical.byCases (p:=H d e) (fun de => (Classical.byCases (p:=H c f) (fun cf => (h0 ab cf de)) (fun cf => (h27 ae bc cf ef)))) (fun de => (h5 ae bf de df)))))) (fun ad => (h22 ab cd ad ae bc df ef)))) (fun ac => (h18 ac af bc df)))))) (fun bd => (h4 bc bd df ef))))
    · exact giveOr (fun ae => Classical.byContradiction fun bd => (h28 ae bd df ef))
    · exact giveOr (fun ae => Classical.byContradiction fun be => (Classical.byCases (p:=H a d) (fun ad => (Classical.byCases (p:=H b f) (fun bf => (h1 ad bf ce)) (fun bf => (Classical.byCases (p:=H d e) (fun de => (Classical.byCases (p:=H c f) (fun cf => (h0 ab cf de)) (fun cf => (Classical.byCases (p:=H a c) (fun ac => (Classical.byCases (p:=H b d) (fun bd => (Classical.byCases (p:=H a f) (fun af => (h3 af bd ce)) (fun af => (h16 ae af be cf)))) (fun bd => (h12 ac bd be df ef)))) (fun ac => (h10 ac be cf ef)))))) (fun de => (h5 ae bf de df)))))) (fun ad => (h6 ad be df ef))))
    · exact giveOr (fun ae => Classical.byContradiction fun de => (Classical.byCases (p:=H b f) (fun bf => (Classical.byCases (p:=H a d) (fun ad => (h1 ad bf ce)) (fun ad => (Classical.byCases (p:=H a c) (fun ac => (Classical.byCases (p:=H b e) (fun be => (Classical.byCases (p:=H a f) (fun af => (h7 af be cd)) (fun af => (Classical.byCases (p:=H b d) (fun bd => (Classical.byCases (p:=H c f) (fun cf => (Classical.byCases (p:=H b c) (fun bc => (h17 bc ad af de ef)) (fun bc => (h22 ab cd ad ae bc df ef)))) (fun cf => (h11 ad ae cf df)))) (fun bd => (h8 af bd de ef)))))) (fun be => (h6 ad be df ef)))) (fun ac => (h2 ac ad df ef)))))) (fun bf => (h5 ae bf de df))))
    · exact giveOr (fun bc => Classical.byContradiction fun bd => (h4 bc bd df ef))
    · exact giveOr (fun bc => Classical.byContradiction fun be => (Classical.byCases (p:=H b d) (fun bd => (Classical.byCases (p:=H a f) (fun af => (h3 af bd ce)) (fun af => (Classical.byCases (p:=H a d) (fun ad => (Classical.byCases (p:=H b f) (fun bf => (h1 ad bf ce)) (fun bf => (Classical.byCases (p:=H a c) (fun ac => (Classical.byCases (p:=H d e) (fun de => (Classical.byCases (p:=H c f) (fun cf => (h0 ab cf de)) (fun cf => (h23 ad bc be cf ef)))) (fun de => (h21 af be bf de)))) (fun ac => (h18 ac af bc df)))))) (fun ad => (h6 ad be df ef)))))) (fun bd => (h4 bc bd df ef))))
    · exact giveOr (fun bc => Classical.byContradiction fun de => (Classical.byCases (p:=H b d) (fun bd => (Classical.byCases (p:=H a f) (fun af => (h3 af bd ce)) (fun af => (Classical.byCases (p:=H c f) (fun cf => (Classical.byCases (p:=H a e) (fun ae => (h9 ae bd cf)) (fun ae => (Classical.byCases (p:=H b f) (fun bf => (Classical.byCases (p:=H a d) (fun ad => (h1 ad bf ce)) (fun ad => (h22 ab cd ad ae bc df ef)))) (fun bf => (h5 ae bf de df)))))) (fun cf => (h14 bc cf de ef)))))) (fun bd => (h4 bc bd df ef))))
    · exact giveOr (fun bd => Classical.byContradiction fun be => (Classical.byCases (p:=H b c) (fun bc => (Classical.byCases (p:=H a d) (fun ad => (Classical.byCases (p:=H b f) (fun bf => (h1 ad bf ce)) (fun bf => (Classical.byCases (p:=H a c) (fun ac => (h12 ac bd be df ef)) (fun ac => (h20 ab cd ac bd be df ef)))))) (fun ad => (h6 ad be df ef)))) (fun bc => (h4 bc bd df ef))))
    · exact giveOr (fun bd => Classical.byContradiction fun de => (Classical.byCases (p:=H b c) (fun bc => (Classical.byCases (p:=H a f) (fun af => (Classical.byCases (p:=H b e) (fun be => (h7 af be cd)) (fun be => (Classical.byCases (p:=H a d) (fun ad => (Classical.byCases (p:=H b f) (fun bf => (h1 ad bf ce)) (fun bf => (Classical.byCases (p:=H a e) (fun ae => (Classical.byCases (p:=H a c) (fun ac => (h12 ac bd be df ef)) (fun ac => (h20 ab cd ac bd be df ef)))) (fun ae => (h5 ae bf de df)))))) (fun ad => (h6 ad be df ef)))))) (fun af => (h8 af bd de ef)))) (fun bc => (h4 bc bd df ef))))
    · exact giveOr (fun be => Classical.byContradiction fun de => (Classical.byCases (p:=H a d) (fun ad => (Classical.byCases (p:=H b f) (fun bf => (h1 ad bf ce)) (fun bf => (Classical.byCases (p:=H a e) (fun ae => (Classical.byCases (p:=H a f) (fun af => (Classical.byCases (p:=H b d) (fun bd => (h3 af bd ce)) (fun bd => (Classical.byCases (p:=H b c) (fun bc => (Classical.byCases (p:=H a c) (fun ac => (h12 ac bd be df ef)) (fun ac => (h20 ab cd ac bd be df ef)))) (fun bc => (h4 bc bd df ef)))))) (fun af => (h21 af be bf de)))) (fun ae => (h5 ae bf de df)))))) (fun ad => (h6 ad be df ef))))
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 ht w
  have pfabcde : [a,b,c,d,e,f].Perm [f,a,b,c,d,e] := by
    apply (List.perm_ext_iff_of_nodup nd (by simp at nd ⊢; grind)).mpr
    intro i; simp <;> grind
  refine ⟨f,_,pfabcde,?_,?_⟩
  · intro i hi h; have := H.sym h; simp at hi; grind
  · have miss (i : V) (hi : i ∈ [a,b,c,d,e]) (j : V) (hj : j ∈ [a,b,c,d,e]) (ne : i ≠ j)
        (k : ¬H i j) : (edge a c i j ∧ ¬ H a c) ∨
          (edge a d i j ∧ ¬ H a d) ∨
          (edge a e i j ∧ ¬ H a e) ∨
          (edge b c i j ∧ ¬ H b c) ∨
          (edge b d i j ∧ ¬ H b d) ∨
          (edge b e i j ∧ ¬ H b e) ∨
          (edge d e i j ∧ ¬ H d e) := by
      have m : ¬ H j i := fun h => k (H.sym h)
      simp at hi hj
      clear nd g pfabcde
      rcases hi with rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl|rfl <;>
        unfold edge <;> grind
    intro i hi j hj d1 k1 x hx y hy d2 k2
    have m := miss i hi j hj d1 k1
    have o := miss x hx y hy d2 k2
    clear miss hi hj hx hy k1 k2 d1 d2 nd pfabcde
    rcases m with m|m|m|m|m|m|m <;> rcases o with o|o|o|o|o|o|o <;> unfold edge at m o ⊢ <;> grind

theorem six (ht : t ≠ 0) (nd : l.Nodup) (len : l.length = 6)
    (w : Live H l 2 t) : Shape H l := by
  obtain ⟨a,b,s,p,h⟩ := hasEdge (n:=1) nd len w
  obtain ⟨_,hu,v⟩ := reduce ht nd w p h
  have ds := (List.nodup_cons.mp (List.nodup_cons.mp (p.nodup_iff.mp nd)).2).2
  obtain ⟨c,d,e,f,q,x,y,m,o,_⟩ := fork hu ds (by have := p.length_eq; simp at this; omega) v
  have r := p.trans ((q.cons b).cons a)
  obtain ⟨_,hg,g⟩ := Live.move r ht w
  exact Shape.perm r.symm (sixLabel hg (r.nodup_iff.mp nd) g h x y m o)
end D3
