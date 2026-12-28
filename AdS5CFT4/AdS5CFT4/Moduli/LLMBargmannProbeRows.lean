import AdS5CFT4.Moduli.LLMComplexSlaterGram
/-! Complex Bargmann fermions and actual probe insertions.
The normalized row pair uses its left-orbital factorial; products
around the direct/exchange rows restore symmetric normalization.
This is not the real Hermitian S4 matrix ensemble. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Ginibre
open AdS5CFT4.Protected.Gaussian (ensemble)
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (μ bare bare_integrable bare_overlap)
open MeasureTheory Finset Complex
open scoped BigOperators ComplexConjugate
def norms{N:ℕ}(u:Fin N→ℕ):ℂ:=∏i,((u i).factorial:ℂ)
lemma norms_ne{N:ℕ}(u:Fin N→ℕ):norms u≠0:=by
 unfold norms
 exact prod_ne_zero_iff.mpr (fun i _=>by exact_mod_cast Nat.factorial_ne_zero (u i))
def pair{N:ℕ}(u:Fin N→ℕ)(a b:Fin N)(z:ℂ):ℂ:=bare (u a) (u b) z/(u a).factorial
lemma pair_int{N:ℕ}(u:Fin N→ℕ)(a b:Fin N):Integrable (pair u a b) μ:=by
 unfold pair
 exact (bare_integrable (u a) (u b)).div_const _
lemma pair_unit{N:ℕ}{u:Fin N→ℕ}(hu:Function.Injective u)(a b:Fin N):
 (∫z,pair u a b z ∂μ)=if a=b then 1 else 0:=by
 unfold pair
 rw [integral_div,bare_overlap]
 by_cases h:a=b
 · subst b
   simp [(Nat.factorial_ne_zero (u a))]
 · simp [h,hu.ne h]
def admissible{N:ℕ}(u:Fin N→ℕ)(f:ℂ→ℂ):Prop:=∀a b:Fin N,Integrable (fun z=>f z*pair u a b z) μ
lemma const_admissible{N:ℕ}(u:Fin N→ℕ)(c:ℂ):admissible u (fun _=>c):=
 fun a b=>(pair_int u a b).const_mul c
def gram{N:ℕ}(u:Fin N→ℕ)(f:ℂ→ℂ)(a b:Fin N):ℂ:=∫z,f z*pair u a b z ∂μ
def weight{N:ℕ}(u:Fin N→ℕ)(x:Fin N→ℂ):ℂ:=
 conj (slater u x)*slater u x/norms u
lemma eps_real{N:ℕ}(p:Perm N):conj (epsilon p)=epsilon p:=by
 rcases Int.units_eq_one_or p.sign with h|h <;>simp [epsilon,h]
lemma eps_square{N:ℕ}(p:Perm N):epsilon p*epsilon p=1:=by
 rcases Int.units_eq_one_or p.sign with h|h <;>simp [epsilon,h]
theorem true_weight{N:ℕ}(u:Fin N→ℕ)(x:Fin N→ℂ):
 weight u x=∑p:Perm N,∑q:Perm N,epsilon p*epsilon q*∏i,pair u (p i) (q i) (x i):=by
 unfold weight
 rw [slater_pair]
 simp_rw [sum_div,rowPair,eps_real,pair,prod_div_distrib]
 have H(p:Perm N):∏i,((u (p i)).factorial:ℂ)=norms u:=
   Equiv.prod_comp p (fun i=>((u i).factorial:ℂ))
 simp_rw [H]
 apply sum_congr rfl;intro p _
 apply sum_congr rfl;intro q _
 ring
theorem total_weight{N:ℕ}(u:Fin N→ℕ)(hu:Function.Injective u):
 (∫x,weight u x ∂ensemble (Fin N))=(N.factorial:ℂ):=by
 unfold weight
 rw [integral_div,slater_norm u hu]
 change (N.factorial:ℂ)*norms u/norms u=_
 exact mul_div_cancel_right₀ _ (norms_ne u)
def inserted{N:ℕ}(u:Fin N→ℕ)(f:Fin N→ℂ→ℂ)(p q:Perm N)(x:Fin N→ℂ):ℂ:=
 epsilon p*epsilon q*∏i,f i (x i)*pair u (p i) (q i) (x i)
theorem exact_inserted_int{N:ℕ}(u:Fin N→ℕ)(f:Fin N→ℂ→ℂ)
  (hf:∀i,admissible u (f i))(p q:Perm N):
 Integrable (inserted u f p q) (ensemble (Fin N)):=
  (Integrable.fintype_prod (fun i:Fin N=>hf i (p i) (q i))).const_mul _
theorem exact_inserted_value{N:ℕ}(u:Fin N→ℕ)(f:Fin N→ℂ→ℂ)(p q:Perm N):
 (∫x,inserted u f p q x ∂ensemble (Fin N))=
 epsilon p*epsilon q*∏i,gram u (f i) (p i) (q i):=by
 unfold inserted ensemble gram
 rw [integral_const_mul]
 rw [integral_fintype_prod_eq_prod (f:=fun i:Fin N=>fun z:ℂ=>f i z*pair u (p i) (q i) z)]
theorem inserted_expansion{N:ℕ}(u:Fin N→ℕ)(f:Fin N→ℂ→ℂ)(x:Fin N→ℂ):
 weight u x*(∏i,f i (x i))=∑p:Perm N,∑q:Perm N,inserted u f p q x:=by
 rw [true_weight,sum_mul]
 apply sum_congr rfl;intro p _
 rw [sum_mul]
 apply sum_congr rfl;intro q _
 unfold inserted
 rw [prod_mul_distrib]
 ring
theorem actual_weight_inserted_int{N:ℕ}(u:Fin N→ℕ)(f:Fin N→ℂ→ℂ)(hf:∀i,admissible u (f i)):
 Integrable (fun x=>weight u x*(∏i,f i (x i))) (ensemble (Fin N)):=by
 simp_rw [inserted_expansion]
 exact integrable_finsetSum _ (fun p _=>integrable_finsetSum _ (fun q _=>exact_inserted_int u f hf p q))
theorem actual_weight_inserted{N:ℕ}(u:Fin N→ℕ)(f:Fin N→ℂ→ℂ)(hf:∀i,admissible u (f i)):
 (∫x,weight u x*(∏i,f i (x i)) ∂ensemble (Fin N))=
   ∑p:Perm N,∑q:Perm N,epsilon p*epsilon q*∏i,gram u (f i) (p i) (q i):=by
 simp_rw [inserted_expansion]
 rw [integral_finsetSum _ (fun p _=>integrable_finsetSum _ (fun q _=>exact_inserted_int u f hf p q))]
 simp_rw [integral_finsetSum _ (fun q _=>exact_inserted_int u f hf _ q),exact_inserted_value]
#print axioms total_weight
#print axioms exact_inserted_int
#print axioms actual_weight_inserted
end AdS5CFT4.Moduli.LLM.Probe
