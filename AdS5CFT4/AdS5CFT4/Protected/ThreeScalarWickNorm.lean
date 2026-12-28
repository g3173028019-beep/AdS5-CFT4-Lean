import AdS5CFT4.Protected.ThreeScalarWickMoment
/-! Exact finite-dimensional coordinate count and actual complex
Gaussian norm. The polynomial vanishes only for adjoint color
dimension below three; commuting traceless Cartan rank is an
independent, stricter condition. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeScalarGram
open Finset MeasureTheory
open scoped Classical ComplexConjugate

def colorTriple(d:ℕ):(Fin 3→Fin d)≃(Fin d×Fin d×Fin d) where
 toFun b:=(b 0,b 1,b 2)
 invFun c:=![c.1,c.2.1,c.2.2]
 left_inv:=by intro b;funext i;fin_cases i <;>rfl
 right_inv:=by rintro ⟨a,b,c⟩;rfl

def countColor(d:ℕ):Fin 5→ℂ:=![(d:ℂ)^3,(d:ℂ)^2,(d:ℂ)^2,(d:ℂ)^2,d]

lemma sum_delta(d:ℕ)(a:Fin d):(∑b:Fin d,if a=b then (1:ℂ) else 0)=1:=by
 rw [sum_eq_single a] <;>simp_all [eq_comm]

lemma indicator_color_count(d:ℕ)(k:Fin 5):
 (∑u:Fin 3→Fin d,equalIndicators u k)=countColor d k:=by
 rw [←Equiv.sum_comp (colorTriple d).symm,Fintype.sum_prod_type]
 simp_rw [Fintype.sum_prod_type]
 fin_cases k
 · change (∑a:Fin d,∑b:Fin d,∑c:Fin d,(1:ℂ))=(d:ℂ)^3
   simp [pow_succ,mul_assoc]
 · change (∑a:Fin d,∑b:Fin d,∑c:Fin d,if a=b then (1:ℂ) else 0)=(d:ℂ)^2
   have H(a b:Fin d):(∑c:Fin d,if a=b then (1:ℂ) else 0)=d*(if a=b then 1 else 0):=by
    split_ifs <;>simp
   simp_rw [H,←mul_sum,sum_delta]
   simp [pow_two]
 · change (∑a:Fin d,∑b:Fin d,∑c:Fin d,if a=c then (1:ℂ) else 0)=(d:ℂ)^2
   simp_rw [sum_delta]
   simp [pow_two]
 · change (∑a:Fin d,∑b:Fin d,∑c:Fin d,if b=c then (1:ℂ) else 0)=(d:ℂ)^2
   simp_rw [sum_delta]
   simp [pow_two]
 · change (∑a:Fin d,∑b:Fin d,∑c:Fin d,if a=b∧a=c then (1:ℂ) else 0)=(d:ℂ)
   have H(a b:Fin d):(∑c:Fin d,if a=b∧a=c then (1:ℂ) else 0)=if a=b then 1 else 0:=by
    by_cases E:a=b <;>simp [E,sum_delta]
   simp_rw [H,sum_delta]
   simp

theorem measured_kernel(d:ℕ)(p q:Fin 5):
 (∑u:Fin 3→Fin d,kernel p q u)=∑k:Fin 5,table p q k*countColor d k:=by
 simp_rw [actual_table]
 rw [sum_comm]
 simp_rw [←mul_sum,indicator_color_count]

/-- Every finite-dimensional original Gaussian color contraction,
not just the planar contribution. -/
theorem actual_raw_norm(d:ℕ):
 (∫x,conj (detGram d (fun i a=>x (i,a)))*detGram d (fun i a=>x (i,a))
       ∂Gaussian.ensemble (Fin 3×Fin d))=24*(d:ℂ)*((d:ℂ)-1)*((d:ℂ)-2):=by
 simp_rw [←actual_determinant_polynomial]
 rw [actual_all_moment]
 simp_rw [measured_kernel]
 simp [Fin.sum_univ_succ,Fin.sum_univ_two,table,coeff,countColor]
 ring

#print axioms indicator_color_count
#print axioms actual_raw_norm
end AdS5CFT4.Protected.ThreeScalarGram
