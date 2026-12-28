import AdS5CFT4.Protected.BPSProductRayleighChart
noncomputable section
namespace AdS5CFT4.Protected.BPSProductGradient
open Finset MeasureTheory MvPolynomial Gaussian
open scoped Classical ComplexConjugate
variable {N:ℕ}
lemma joint_inner(P Q:Joint N):Gaussian.inner P Q=∫z:Chart N,conj (eval (jointChart N z) P)*eval (jointChart N z) Q ∂law N:=by
 exact ((jointMP N).integral_comp' (fun x:Fin 2×E N→ℂ=>conj (eval x P)*eval x Q)).symm
lemma eval_state(F G:P N)(z:Chart N):eval (jointChart N z) (state F G)=eval z.1 F*eval z.2 G:=by
 unfold state;rw [map_mul,eval_zero,eval_one]
lemma joint_density(F G:P N)(z:Chart N):
 conj (eval (jointChart N z) (state F G))*eval (jointChart N z) (state F G)=
 (conj (eval z.1 F)*eval z.1 F)*(conj (eval z.2 G)*eval z.2 G):=by
 rw [eval_state];simp only [map_mul];ring
lemma sep_integral(F G:P N):
 (∫z:Chart N,(conj (eval z.1 F)*eval z.1 F)*(conj (eval z.2 G)*eval z.2 G) ∂law N)=Gaussian.inner F F*Gaussian.inner G G:=by
 change (∫z:(E N→ℂ)×(E N→ℂ), _ ∂(ensemble (E N)).prod (ensemble (E N)))=_
 exact integral_prod_mul (fun x:E N→ℂ=>conj (eval x F)*eval x F) (fun x:E N→ℂ=>conj (eval x G)*eval x G)
theorem actual_norm(F G:P N):Gaussian.inner (state F G) (state F G)=Gaussian.inner F F*Gaussian.inner G G:=by
 exact (joint_inner (state F G) (state F G)).trans ((integral_congr_ae (Filter.Eventually.of_forall (joint_density F G))).trans (sep_integral F G))
#print axioms joint_inner
#print axioms eval_state
#print axioms joint_density
#print axioms sep_integral
#print axioms actual_norm
end AdS5CFT4.Protected.BPSProductGradient
