import AdS5CFT4.Protected.ThreeScalarWickTable
/-! Actual product complex Gaussian moment of the literal
determinant observable. First retain all six-slot Wick sewings,
then eliminate the antiword color labels exactly. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeScalarGram
open Finset MeasureTheory
open scoped Classical ComplexConjugate

def density{d:ℕ}(p q:Fin 5)(u v:Fin 3→Fin d)(x:Fin 3×Fin d→ℂ):ℂ:=
 conj (∏i:Fin 6,x (label q v i))*(∏i:Fin 6,x (label p u i))

lemma density_integrable{d:ℕ}(p q:Fin 5)(u v:Fin 3→Fin d):
 Integrable (density p q u v) (Gaussian.ensemble (Fin 3×Fin d)):=
 FlavorWick.actual_L1 _ _

lemma pair_density{d:ℕ}(p q:Fin 5)(x:Fin 3×Fin d→ℂ):
 conj (term q x)*term p x=∑u:Fin 3→Fin d,∑v:Fin 3→Fin d,density p q u v x:=by
 simp only [term,map_sum,mul_sum,sum_mul,density]

lemma pair_L1(d:ℕ)(p q:Fin 5):
 Integrable (fun x=>conj (term q x)*term p x) (Gaussian.ensemble (Fin 3×Fin d)):=by
 simp_rw [pair_density]
 exact integrable_finsetSum _ (fun u _=>integrable_finsetSum _ (fun v _=>density_integrable p q u v))

theorem actual_pair_moment(d:ℕ)(p q:Fin 5):
 (∫x,conj (term q x)*term p x ∂Gaussian.ensemble (Fin 3×Fin d))=∑u:Fin 3→Fin d,kernel p q u:=by
 simp_rw [pair_density]
 rw [integral_finsetSum _ (fun u _=>integrable_finsetSum _ (fun v _=>density_integrable p q u v))]
 simp_rw [integral_finsetSum _ (fun v _=>density_integrable p q _ v),density,
   FlavorWick.actual_sewing,actual_sew,Nat.cast_sum]
 apply sum_congr rfl
 intro u _
 rw [sum_comm,kernel]
 apply sum_congr rfl
 intro b _
 calc
  _=(∑v:Fin 3→Fin d,if label p u∘sewingPerm b=label q v then (1:ℂ) else 0):=by
   apply sum_congr rfl
   intro v _
   split_ifs <;>norm_num
  _=_:=eliminate_color p q b u

lemma coeff_conj(p:Fin 5):conj (coeff p)=coeff p:=by
 fin_cases p <;>norm_num [coeff,map_ofNat]

lemma determinant_density{d:ℕ}(x:Fin 3×Fin d→ℂ):
 conj (poly d x)*poly d x=
 ∑q:Fin 5,∑p:Fin 5,(coeff p*coeff q)*(conj (term q x)*term p x):=by
 simp only [poly,map_sum,map_mul,coeff_conj,mul_sum,sum_mul]
 rw [sum_comm]
 apply sum_congr rfl
 intro q _
 apply sum_congr rfl
 intro p _
 ring

theorem actual_all_moment(d:ℕ):
 (∫x,conj (poly d x)*poly d x ∂Gaussian.ensemble (Fin 3×Fin d))=
 ∑p:Fin 5,∑q:Fin 5,(coeff p*coeff q)*∑u:Fin 3→Fin d,kernel p q u:=by
 simp_rw [determinant_density]
 rw [integral_finsetSum _ (fun q _=>integrable_finsetSum _ (fun p _=>(pair_L1 d p q).const_mul _))]
 simp_rw [integral_finsetSum _ (fun p _=>(pair_L1 d p _).const_mul _),integral_const_mul,actual_pair_moment]
 exact sum_comm

#print axioms pair_L1
#print axioms actual_pair_moment
#print axioms actual_all_moment
end AdS5CFT4.Protected.ThreeScalarGram
