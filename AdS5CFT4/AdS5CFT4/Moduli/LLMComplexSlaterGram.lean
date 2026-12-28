import AdS5CFT4.Moduli.LLMBargmannSea
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import AdS5CFT4.Protected.AdjointGaussian

/-! Genuine N-fermion Bargmann Slater norm in the LLM phase plane. The
N integration variables are complex single-particle amplitudes, not
the N² independent entries of the boundary gauge-matrix ensemble.
Its rectangular norm ratio is an independent comparison. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Ginibre
open AdS5CFT4.Protected.Gaussian (ensemble)
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (μ bare bare_integrable bare_overlap)
open Matrix MeasureTheory Finset
open scoped ComplexConjugate BigOperators
abbrev Perm(N:ℕ):=Equiv.Perm (Fin N)
def epsilon {N:ℕ}(p:Perm N):ℂ:=((p.sign:ℤ):ℂ)
def slater {N:ℕ}(u:Fin N→ℕ)(x:Fin N→ℂ):ℂ:=(Matrix.of fun i j↦x j^u i).det
def rowPair {N:ℕ}(u v:Fin N→ℕ)(p q:Perm N)(x:Fin N→ℂ):ℂ:=
  conj (epsilon p)*epsilon q*∏i,bare (u (p i)) (v (q i)) (x i)
theorem slater_expansion {N:ℕ}(u:Fin N→ℕ)(x:Fin N→ℂ):
    slater u x=∑p:Perm N,epsilon p*∏i,x i^u (p i):=by rw [slater,Matrix.det_apply'];rfl
theorem slater_pair {N:ℕ}(u v:Fin N→ℕ)(x:Fin N→ℂ):
    conj (slater u x)*slater v x=∑p:Perm N,∑q:Perm N,rowPair u v p q x:=by
  simp only [slater_expansion,map_sum,map_mul,map_prod,Finset.sum_mul,Finset.mul_sum]
  conv_lhs=>rw [Finset.sum_comm]
  apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _;unfold rowPair bare
  rw [prod_mul_distrib];ring
theorem pair_integrable {N:ℕ}(u v:Fin N→ℕ)(p q:Perm N):Integrable (rowPair u v p q) (ensemble (Fin N)):=
  (Integrable.fintype_prod (fun i:Fin N↦bare_integrable (u (p i)) (v (q i)))).const_mul _
theorem integrated_pair {N:ℕ}(u:Fin N→ℕ)(inj:Function.Injective u)(p q:Perm N):
    (∫x,rowPair u u p q x ∂ensemble (Fin N))=if p=q then ∏i,((u i).factorial:ℂ) else (0:ℂ):=by
  unfold rowPair ensemble;rw [integral_const_mul,integral_fintype_prod_eq_prod]
  simp_rw [bare_overlap]
  by_cases h:p=q
  · subst q
    have sign:conj (epsilon p)*epsilon p=1:=by rcases Int.units_eq_one_or p.sign with v|v <;> simp [epsilon,v]
    simp only [if_true,sign,one_mul];exact Equiv.prod_comp p (fun i:Fin N↦((u i).factorial:ℂ))
  · have diff:∃i,p i≠q i:=by by_contra! same;exact h (Equiv.ext same)
    obtain ⟨i,ne⟩:=diff
    rw [if_neg h,show (∏j,if u (p j)=u (q j) then ((u (p j)).factorial:ℂ) else 0)=0 from
      Finset.prod_eq_zero (mem_univ i) (if_neg (inj.ne ne)),mul_zero]

theorem slater_norm {N:ℕ}(u:Fin N→ℕ)(inj:Function.Injective u):
    (∫x,conj (slater u x)*slater u x ∂ensemble (Fin N))=(N.factorial:ℂ)*∏i,((u i).factorial:ℂ):=by
  simp_rw [slater_pair]
  rw [integral_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦pair_integrable u u p q))]
  simp_rw [integral_finsetSum _ (fun q _↦pair_integrable u u _ q),integrated_pair u inj]
  simp [Fintype.card_perm]

def slaterRatio(N K:ℕ):ℂ:=
  (∫x,conj (slater (fun i:Fin N↦K+i.val) x)*slater (fun i:Fin N↦K+i.val) x ∂ensemble _ )/
  (∫x,conj (slater (fun i:Fin N↦i.val) x)*slater (fun i:Fin N↦i.val) x ∂ensemble _ )
theorem rectangular_slater(N K:ℕ):
    slaterRatio N K=∏i:Fin N,(((K+i.val).factorial:ℂ)/i.val.factorial):=by
  unfold slaterRatio;rw [slater_norm _ (by intro i j h;exact Fin.ext (Nat.add_left_cancel h)),
    slater_norm _ Fin.val_injective,prod_div_distrib]
  rw [mul_div_mul_left _ _ (by exact_mod_cast Nat.factorial_ne_zero N)]
#print axioms slater_norm
#print axioms rectangular_slater
end AdS5CFT4.Moduli.LLM.Ginibre
