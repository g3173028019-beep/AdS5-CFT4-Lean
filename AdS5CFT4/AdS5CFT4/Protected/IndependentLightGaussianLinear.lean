import AdS5CFT4.Protected.AdjointGaussian
import Mathlib.Tactic
/-! Original independent Gaussian entries, including all
off-diagonal entries. The elementary finite linear packet
Gram is obtained from the actual measured product moments. -/
noncomputable section
namespace AdS5CFT4.Protected.IndependentLight
open MeasureTheory Finset Gaussian
open scoped Classical ComplexConjugate
variable {ι:Type*}[Fintype ι][DecidableEq ι]

lemma single_wave(a:ι)(x:ι→ℂ):wave (Finsupp.single a 1) x=x a:=by
 unfold wave
 have E(i:ι):x i^(Finsupp.single a 1 i)=if i=a then x a else 1:=by
   by_cases h:i=a <;>simp [Finsupp.single_apply,h]
 simp_rw [E]
 simp

lemma entry_integrable(a b:ι):
 Integrable (fun x:ι→ℂ=>conj (x a)*x b) (ensemble ι):=by
 simpa only [single_wave] using integrable_wave (Finsupp.single a 1) (Finsupp.single b 1)

theorem entry_pair(a b:ι):
 (∫x:ι→ℂ,conj (x a)*x b ∂ensemble ι)=if a=b then 1 else 0:=by
 have H:=wave_moment (Finsupp.single a 1) (Finsupp.single b 1)
 simp only [single_wave] at H
 rw [H]
 by_cases e:a=b
 · subst b
   have M:Gaussian.multiplicity (Finsupp.single a 1)=1:=by
     unfold Gaussian.multiplicity
     apply prod_eq_one;intro i _
     by_cases hi:i=a <;>simp [hi]
   simp [M]
 · have R:(Finsupp.single a 1:Finsupp ι ℕ)≠Finsupp.single b 1:=by
      intro h;have E:=congrArg (fun f:ι→₀ℕ=>f a) h
      simp [Finsupp.single_apply,e,Ne.symm e] at E
   simp [R,e]

def packet(c:ι→ℂ)(x:ι→ℂ):ℂ:=∑a,c a*x a

theorem actual_packet_pair(c d:ι→ℂ):
 Integrable (fun x:ι→ℂ=>conj (packet c x)*packet d x) (ensemble ι) ∧
 (∫x:ι→ℂ,conj (packet c x)*packet d x ∂ensemble ι)=∑a,conj (c a)*d a:=by
 have E(x:ι→ℂ):conj (packet c x)*packet d x=
   ∑ a:ι,∑ b:ι,(conj (c a)*d b)*(conj (x a)*x b):=by
   unfold packet
   rw [map_sum,sum_mul]
   simp_rw [map_mul,mul_sum]
   apply sum_congr rfl;intro a _
   apply sum_congr rfl;intro b _;ring
 simp_rw [E]
 have I(a b:ι):Integrable (fun x:ι→ℂ=>(conj (c a)*d b)*(conj (x a)*x b)) (ensemble ι):=
   (entry_integrable a b).const_mul _
 refine ⟨integrable_finsetSum _ (fun a _=>integrable_finsetSum _ (fun b _=>I a b)),?_⟩
 rw [integral_finsetSum _ (fun a _=>integrable_finsetSum _ (fun b _=>I a b))]
 simp_rw [integral_finsetSum _ (fun b _=>I _ b),integral_const_mul,entry_pair,mul_ite,mul_one,mul_zero]
 simp [eq_comm]

#print axioms entry_pair
#print axioms actual_packet_pair
end AdS5CFT4.Protected.IndependentLight
