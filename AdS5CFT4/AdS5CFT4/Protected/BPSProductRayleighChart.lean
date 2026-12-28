import AdS5CFT4.Protected.BPSProductGradientSew
import AdS5CFT4.Perturbative.HolomorphicFtermVertex
noncomputable section
namespace AdS5CFT4.Protected.BPSProductGradient
open Finset MeasureTheory MvPolynomial Gaussian IndependentLight
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Perturbative.HolomorphicFterm (Gen Pair low H actual_gram)
open scoped Classical ComplexConjugate
variable {N:ℕ}
abbrev Joint(N:ℕ):=MvPolynomial (Fin 2×E N) ℂ
abbrev Chart(N:ℕ):=(E N→ℂ)×(E N→ℂ)
def law(N:ℕ):Measure (Chart N):=(ensemble (E N)).prod (ensemble (E N))
def colorEquiv(N:ℕ):E N⊕E N≃Fin 2×E N where
 toFun:=Sum.elim (fun e=>(0,e)) (fun e=>(1,e))
 invFun:=fun e=>if e.1=0 then .inl e.2 else .inr e.2
 left_inv:=by intro e;cases e <;>simp
 right_inv:=by rintro ⟨i,e⟩;fin_cases i <;>simp
def jointChart(N:ℕ):Chart N≃ᵐ(Fin 2×E N→ℂ):=
 (MeasurableEquiv.sumPiEquivProdPi (fun _:E N⊕E N=>ℂ)).symm.trans
 (MeasurableEquiv.piCongrLeft (fun _:Fin 2×E N=>ℂ) (colorEquiv N))
lemma jointMP(N:ℕ):MeasurePreserving (jointChart N) (law N) (ensemble (Fin 2×E N)):=by
 unfold law jointChart ensemble
 exact (measurePreserving_sumPiEquivProdPi_symm (fun _:E N⊕E N=>AdS4CFT3.D4FluxActualBargmannProbabilityMeasure.μ)).trans
  (measurePreserving_piCongrLeft (fun _:Fin 2×E N=>AdS4CFT3.D4FluxActualBargmannProbabilityMeasure.μ) (colorEquiv N))
lemma joint_zero(z:Chart N)(e:E N):jointChart N z (0,e)=z.1 e:=by
 change MeasurableEquiv.piCongrLeft (fun _:Fin 2×E N=>ℂ) (colorEquiv N) ((MeasurableEquiv.sumPiEquivProdPi (fun _:E N⊕E N=>ℂ)).symm z) (colorEquiv N (.inl e))=_
 rw [MeasurableEquiv.piCongrLeft_apply_apply];rfl
lemma joint_one(z:Chart N)(e:E N):jointChart N z (1,e)=z.2 e:=by
 change MeasurableEquiv.piCongrLeft (fun _:Fin 2×E N=>ℂ) (colorEquiv N) ((MeasurableEquiv.sumPiEquivProdPi (fun _:E N⊕E N=>ℂ)).symm z) (colorEquiv N (.inr e))=_
 rw [MeasurableEquiv.piCongrLeft_apply_apply];rfl
def tag(a:Fin 2):P N→ₐ[ℂ]Joint N:=rename (fun e=>(a,e))
lemma tag_X(a:Fin 2)(e:E N):tag a (X e)=X (a,e):=by simp [tag]
lemma tag_same(a:Fin 2)(e:E N)(F:P N):pderiv (a,e) (tag a F)=tag a (pderiv e F):=by
 unfold tag;exact pderiv_rename (fun _ _ h=>congrArg Prod.snd h) e F
lemma tag_diff(a b:Fin 2)(hab:a≠b)(e:E N)(F:P N):pderiv (a,e) (tag b F)=0:=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp [tag]
 | add p q hp hq=>rw [map_add,map_add,hp,hq,add_zero]
 | mul_X p j hp=>rw [map_mul,pderiv_mul,hp,tag_X,pderiv_X];simp [Pi.single_apply,hab,Ne.symm hab]
lemma eval_zero(z:Chart N)(F:P N):eval (jointChart N z) (tag 0 F)=eval z.1 F:=by
 unfold tag;rw [eval_rename];congr 1
lemma eval_one(z:Chart N)(F:P N):eval (jointChart N z) (tag 1 F)=eval z.2 F:=by
 unfold tag;rw [eval_rename];congr 1
def state(F G:P N):Joint N:=tag 0 F*tag 1 G
def thePair:Pair (Fin 2):=⟨(0,1),by decide⟩
def mark(i j:Fin N):Gen (Fin 2) (Fin N):=(thePair,i,j)
lemma pair_unique(a:Pair (Fin 2)):a=thePair:=by
 rcases a with ⟨⟨i,j⟩,h⟩;fin_cases i <;>fin_cases j <;>first | rfl | (norm_num at h)
def comm(F G:P N)(z:Chart N):M N:=grad F z.1*grad G z.2-grad G z.2*grad F z.1
lemma original_lower(F G:P N)(i j:Fin N)(z:Chart N):
 eval (jointChart N z) (low (mark i j) (state F G))=comm F G z i j:=by
 simp only [low,mark,thePair,state,pderiv_mul,tag_same,tag_diff 0 1 (by decide),tag_diff 1 0 (by decide),zero_mul,mul_zero,add_zero,zero_add,map_sum,map_sub,map_mul,eval_zero,eval_one,comm,Matrix.mul_apply,Matrix.sub_apply,grad]
 rw [←sum_sub_distrib];apply sum_congr rfl;intro k _;ring
#print axioms jointMP
#print axioms original_lower
end AdS5CFT4.Protected.BPSProductGradient
