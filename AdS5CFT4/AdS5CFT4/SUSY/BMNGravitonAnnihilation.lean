import AdS5CFT4.SUSY.BMNGravitonWordDegree
import AdS5CFT4.SUSY.BMNGravitonAlgebra
/-! The actual previously verified left-null certificate kills the
whole even-at-f=0 algebra, not just a finite list of candidate
graviton products. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.BMNCohomology

lemma witness_bidegree: ∀w∈witness,w.bos.length=2 ∧ w.odd.length=5:=by
  have H:witness.all (fun w=>decide (w.bos.length=2 ∧ w.odd.length=5))=true:=by decide
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp H w hw)

lemma termRead_even (w:WTerm) (hw:w∈witness) (b o:List Slot)
    (h:Even (b.length+o.length)):
    termRead w (wordRep ⟨1,b,o⟩)=0:=by
  rw [termRead_word]
  have d:=witness_bidegree w hw
  have H:w.bos.length≠b.length ∨ w.odd.length≠o.length:=by
    by_contra! hd
    rw [←hd.1,←hd.2,d.1,d.2] at h
    exact (by decide : ¬Even (2+5:ℕ)) h
  rw [wordValue_degree _ _ H,Int.cast_zero]

lemma certMark_word (m:Exp)(b o:List Slot)
    (h:m=0→Even (b.length+o.length)):certMark (markedWord m b o)=0:=by
  rw [markedWord_read]
  change evaluate witness ((Finsupp.single m (wordRep ⟨1,b,o⟩)) 0)=0
  by_cases hm:m=0
  · subst m
    rw [Finsupp.single_eq_same]
    unfold evaluate
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
    exact termRead_even w hw b o (h rfl)
  · rw [Finsupp.single_eq_of_ne (Ne.symm hm)]
    exact (evalHom witness).map_zero

lemma termRead_C_smul (w:WTerm) (c:ℂ) (e:E):
    termRead w ((MvPolynomial.C c:R) • e)=c*termRead w e:=by
  rw [termRead_apply,termRead_apply,val_apply,val_apply,map_smul,smul_eq_mul,
    MvPolynomial.coeff_C_mul]
  ring

lemma eval_C_smul (ts:List WTerm) (c:ℂ) (e:E):
    evaluate ts ((MvPolynomial.C c:R) • e)=c*evaluate ts e:=by
  induction ts with
  | nil=>simp [evaluate_nil]
  | cons w ts ih=>rw [evaluate_cons,evaluate_cons,termRead_C_smul,ih,mul_add]

lemma certMark_C_smul (c:ℂ)(a:A):
    certMark ((MvPolynomial.C c:R) • a)=c*certMark a:=by
  change evaluate witness ((MvPolynomial.C c:R) • a 0)=c*evaluate witness (a 0)
  exact eval_C_smul witness c (a 0)

theorem certMark_evenZeroF {a:A} (h:EvenZeroF a):certMark a=0:=by
  induction h with
  | zero=>exact map_zero _
  | word m b o h=>exact certMark_word m b o h
  | add _ _ ha hb=>rw [map_add,ha,hb,add_zero]
  | smul c _ ha=>rw [certMark_C_smul,ha,mul_zero]

#print axioms certMark_evenZeroF
end AdS5CFT4.SUSY.BMNCohomology
