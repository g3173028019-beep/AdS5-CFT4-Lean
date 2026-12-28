import AdS5CFT4.Protected.GiantDoubleCofactorExpansion
import AdS5CFT4.Perturbative.TraceProduct
/-! Genuine determinant gradient in the original two-flavor matrix polynomial.
This is a polynomial identity, including singular Z. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open Finset Matrix MvPolynomial
open AdS5CFT4.Perturbative
open scoped Classical
abbrev P(N:ℕ):=Pol (Fin N) ℂ
abbrev E(N:ℕ):=Fin N×Fin N
def Xmat(N:ℕ):Matrix (Fin N) (Fin N) (P N):=letter false
def Zmat(N:ℕ):Matrix (Fin N) (Fin N) (P N):=letter true
def giant(N:ℕ):P N:=(Zmat N).det
def zTag(N:ℕ):E N↪Coord (Fin N) where
 toFun e:=(true,e)
 inj':=by intro x y h;exact congrArg Prod.snd h

lemma original_cofactor {N:ℕ}(a b:Fin N):
 pderiv (a,b) (Exterior.entries N).det=GiantCofactor.cofactor a b:=by
 unfold GiantCofactor.cofactor
 rw [Matrix.det_apply',Matrix.det_apply']
 simp only [map_sum]
 apply sum_congr rfl
 intro p _
 change pderiv (a,b) (((p.sign:ℤ):GiantCofactor.P N)*GiantCofactor.word p univ)=_
 simp only [pderiv_mul,Derivation.map_intCast,zero_mul,zero_add,GiantCofactor.actual_word_deriv,mem_univ,true_and]
 by_cases H:p b=a
 · rw [if_pos H,GiantCofactor.selected_product a b p H]
   rfl
 · rw [if_neg H,GiantCofactor.unselected_product a b p H,mul_zero]

lemma original_tag_matrix(N:ℕ):
 (rename (zTag N)).toRingHom.mapMatrix (Exterior.entries N)=Zmat N:=by
 apply Matrix.ext
 intro i j
 simp [Exterior.entries,Zmat,letter,zTag]
 rfl

lemma original_tag_det(N:ℕ):rename (zTag N) (Exterior.entries N).det=giant N:=by
 rw [giant,←original_tag_matrix,←RingHom.map_det]
 rfl

theorem true_gradient(N:ℕ):grad true (giant N)=(Zmat N).adjugate:=by
 apply Matrix.ext
 intro i j
 unfold grad part
 rw [←original_tag_det]
 change pderiv (zTag N (j,i)) (rename (zTag N) (Exterior.entries N).det)=_
 rw [pderiv_rename (zTag N).injective,original_cofactor]
 have H: (Exterior.entries N).adjugate i j=GiantCofactor.cofactor j i:=
   Matrix.adjugate_apply _ _ _
 rw [←H,←original_tag_matrix,←RingHom.map_adjugate]
 rfl

lemma false_part(N:ℕ)(i j:Fin N):part false i j (giant N)=0:=by
 rw [part,←original_tag_det]
 apply pderiv_eq_zero_of_notMem_vars
 intro h
 obtain ⟨e,_,he⟩:=mem_vars_rename (zTag N) _ h
 have S:=congrArg Prod.fst he
 cases S

theorem false_gradient(N:ℕ):grad false (giant N)=0:=by
 apply Matrix.ext
 intro i j
 exact false_part N i j

theorem giant_protected(N:ℕ):oneLoop (giant N)=0:=by
 have D:derivativeComm (giant N)=0:=by
  apply Matrix.ext
  intro i k
  change (∑ j, (part false i j (part true j k (giant N))-
     part true i j (part false j k (giant N))))=0
  apply sum_eq_zero
  intro j _
  rw [show part false i j (part true j k (giant N))=part true j k (part false i j (giant N)) from
       pderiv_comm _ _ _,false_part,false_part]
  simp [part]
 rw [oneLoop,D,mul_zero,trace_zero,neg_zero]

#print axioms true_gradient
#print axioms giant_protected
end AdS5CFT4.Protected.GiantLoop
