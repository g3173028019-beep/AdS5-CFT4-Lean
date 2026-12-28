import AdS5CFT4.Localization.SurfacePairingFibers
/-! The actual measured off-diagonal Gaussian moment equals the count
of orientation-reversing involutions of the labeled directed word.
Both Gaussian occupation factorials and all matching multiplicities
are counted via the same genuine edge fibers. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace AdS5CFT4.Localization.SurfacePairing
open SurfaceCPO AdS5CFT4.Protected.Gaussian
variable {I:Type*}[Fintype I][LinearOrder I]{q:ℕ}

lemma plus_count(w:Fin q→I×I)(e:I×I):
    plus (List.ofFn w) e=∑i:Fin q,if upper (w i)∧key (w i)=e then 1 else 0:=by
  induction q with
  |zero=>simp [plus]
  |succ q ih=>
    rw [List.ofFn_succ,plus,Fin.sum_univ_succ]
    simp only [Finsupp.add_apply,ih]
    by_cases H:upper (w 0) <;>simp [H,Finsupp.single_apply,eq_comm]
lemma minus_count(w:Fin q→I×I)(e:I×I):
    minus (List.ofFn w) e=∑i:Fin q,if ¬upper (w i)∧key (w i)=e then 1 else 0:=by
  induction q with
  |zero=>simp [minus]
  |succ q ih=>
    rw [List.ofFn_succ,minus,Fin.sum_univ_succ]
    simp only [Finsupp.add_apply,ih]
    by_cases H:upper (w 0) <;>simp [H,Finsupp.single_apply,eq_comm]

lemma plus_fiber(w:Fin q→I×I)(e:Upper I):
    plus (List.ofFn w) e.val=Fintype.card (Fiber w e.val):=by
  rw [plus_count]
  calc
    _=∑i:Fin q,if w i=e.val then (1:ℕ) else 0:=by
      apply sum_congr rfl
      intro i _
      by_cases H:upper (w i)
      · have K:(w i).1<(w i).2:=H
        simp [H,SurfaceCPO.key,K]
      · have X:w i≠e.val:=by intro E;apply H;rw [E];exact e.property
        simp [H,X]
    _=_:=by simpa [Fintype.card_subtype] using (Finset.sum_boole (R:=ℕ) (fun i:Fin q↦w i=e.val) univ)

lemma minus_fiber(w:Fin q→I×I)(e:Upper I):
    minus (List.ofFn w) e.val=Fintype.card (Fiber w e.val.swap):=by
  rw [minus_count]
  calc
    _=∑i:Fin q,if w i=e.val.swap then (1:ℕ) else 0:=by
      apply sum_congr rfl
      intro i _
      by_cases H:upper (w i)
      · have X:w i≠e.val.swap:=by intro E;rw [E] at H;exact e.property.not_gt H
        simp [H,X]
      · have K:¬(w i).1<(w i).2:=H
        have E:w i=e.val.swap↔(w i).swap=e.val:=by
          constructor <;> intro L
          · rw [L,Prod.swap_swap]
          · rw [←L,Prod.swap_swap]
        simp [H,SurfaceCPO.key,K,E]
    _=_:=by simpa [Fintype.card_subtype] using (Finset.sum_boole (R:=ℕ) (fun i:Fin q↦w i=e.val.swap) univ)

lemma key_up(w:Fin q→I×I)(W:∀i,(w i).1≠(w i).2)(i:Fin q):upper (key (w i)):=by
  unfold upper key
  by_cases H:(w i).1<(w i).2
  · simp [H]
  · have K:=lower_upper w W i H
    simp [H,K]
lemma omitted(w:Fin q→I×I)(W:∀i,(w i).1≠(w i).2){e:I×I}(E:¬upper e):
    plus (List.ofFn w) e=0∧minus (List.ofFn w) e=0:=by
  have H(i:Fin q):key (w i)≠e:=by intro A;apply E;rw [←A];exact key_up w W i
  simp [plus_count,minus_count,H]
lemma balance_iff(w:Fin q→I×I)(W:∀i,(w i).1≠(w i).2):
    (∀e:Upper I,Fintype.card (Fiber w e.val)=Fintype.card (Fiber w e.val.swap))↔plus (List.ofFn w)=minus (List.ofFn w):=by
  constructor
  · intro E
    ext e
    by_cases H:upper e
    · exact (plus_fiber w ⟨e,H⟩).trans ((E ⟨e,H⟩).trans (minus_fiber w ⟨e,H⟩).symm)
    · have Q:=omitted w W H
      exact Q.1.trans Q.2.symm
  · intro E e
    rw [←plus_fiber w e,←minus_fiber w e,E]

lemma factor_count(w:Fin q→I×I)(W:∀i,(w i).1≠(w i).2):
    multiplicity (plus (List.ofFn w))=∏e:Upper I,(Fintype.card (Fiber w e.val)).factorial:=by
  unfold AdS5CFT4.Protected.Gaussian.multiplicity
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun e:I×I↦upper e)]
  have H:(∏e:{e:I×I//¬upper e},(plus (List.ofFn w) e.val).factorial)=1:=by
    apply prod_eq_one;intro e _
    rw [(omitted w W e.property).1,Nat.factorial_zero]
  rw [H,mul_one]
  apply prod_congr rfl;intro e _
  rw [plus_fiber w e]

theorem matching_count(w:Fin q→I×I)(W:∀i,(w i).1≠(w i).2):
    Fintype.card (Match w)=if minus (List.ofFn w)=plus (List.ofFn w) then multiplicity (minus (List.ofFn w)) else 0:=by
  by_cases E:minus (List.ofFn w)=plus (List.ofFn w)
  · have A:∀e:Upper I,Fintype.card (Fiber w e.val)=Fintype.card (Fiber w e.val.swap):=(balance_iff w W).mpr E.symm
    rw [if_pos E,Fintype.card_congr (matchingEquiv w W),Fintype.card_pi,E,factor_count w W]
    apply prod_congr rfl;intro e _
    exact Fintype.card_equiv (Fintype.equivOfCardEq (A e))
  · rw [if_neg E]
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun p↦E ((balance_iff w W).mp (fun e↦Fintype.card_congr (fiberEquiv w p e))).symm⟩

theorem actual_involutions(w:Fin q→I×I)(W:∀i,(w i).1≠(w i).2):
    (∫z:State I,∏i:Fin q,raw z (w i) ∂ensemble (I×I))=(Fintype.card (Match w):ℂ):=by
  have E(z:State I): (∏i:Fin q,raw z (w i))=rawWord z (List.ofFn w):=by simp [rawWord,List.map_ofFn,List.prod_ofFn,Function.comp_def]
  simp_rw [E]
  rw [word_moment,matching_count w W]
  by_cases H:minus (List.ofFn w)=plus (List.ofFn w) <;>simp [H]
#print axioms actual_involutions
end AdS5CFT4.Localization.SurfacePairing
