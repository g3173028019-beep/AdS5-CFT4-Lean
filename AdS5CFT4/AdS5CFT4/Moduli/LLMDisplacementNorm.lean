import AdS5CFT4.Moduli.LLMDisplacementCenter
/-! The exact displaced finite-N Slater state is normalized in the
original measured Bargmann ensemble. Pairing invariance follows
from the actual one-particle weighted translation and Fubini for
its genuine integrable monomials. Arbitrary occupied sets included. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Displacement
open AdS5CFT4.Protected.Gaussian (ensemble)
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (μ bare bare_overlap bare_integrable)
open Matrix MeasureTheory Finset Ginibre
open scoped ComplexConjugate BigOperators

def slaterShift {N:ℕ}(a:ℂ)(u:Fin N→ℕ)(x:Fin N→ℂ):ℂ:=
    (Matrix.of fun i j:Fin N=>shift a (fun z=>z^u i) (x j)).det
def shiftedRow {N:ℕ}(a:ℂ)(u v:Fin N→ℕ)(p q:Perm N)(x:Fin N→ℂ):ℂ:=
    conj (epsilon p)*epsilon q*∏i,
      conj (shift a (fun z=>z^u (p i)) (x i))*shift a (fun z=>z^v (q i)) (x i)

theorem displaced_expansion {N:ℕ}(a:ℂ)(u:Fin N→ℕ)(x:Fin N→ℂ):
    slaterShift a u x=∑p:Perm N,epsilon p*∏i,shift a (fun z=>z^u (p i)) (x i):=by
  rw [slaterShift,Matrix.det_apply'];rfl

theorem displaced_pair {N:ℕ}(a:ℂ)(u v:Fin N→ℕ)(x:Fin N→ℂ):
    conj (slaterShift a u x)*slaterShift a v x=∑p:Perm N,∑q:Perm N,shiftedRow a u v p q x:=by
  simp only [displaced_expansion,map_sum,map_mul,map_prod,Finset.sum_mul,Finset.mul_sum]
  conv_lhs=>rw [Finset.sum_comm]
  apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _;unfold shiftedRow
  rw [prod_mul_distrib];ring

theorem shifted_row_integrable {N:ℕ}(a:ℂ)(u v:Fin N→ℕ)(p q:Perm N):
    Integrable (shiftedRow a u v p q) (ensemble (Fin N)):=by
  apply (Integrable.fintype_prod (fun i:Fin N=>measured_pair_integrable a
    (fun z=>z^u (p i)) (fun z=>z^v (q i)) (bare_integrable _ _))).const_mul

theorem shifted_row_value {N:ℕ}(a:ℂ)(u v:Fin N→ℕ)(p q:Perm N):
    (∫x,shiftedRow a u v p q x ∂ensemble (Fin N))=∫x,rowPair u v p q x ∂ensemble (Fin N):=by
  unfold shiftedRow rowPair ensemble
  rw [integral_const_mul,integral_const_mul,
    integral_fintype_prod_eq_prod (fun i:Fin N=>fun z:ℂ=>
      conj (shift a (fun z=>z^u (p i)) z)*shift a (fun z=>z^v (q i)) z),
    integral_fintype_prod_eq_prod (fun i:Fin N=>bare (u (p i)) (v (q i)))]
  congr 1
  apply prod_congr rfl
  intro i _
  exact measured_pair a (fun z=>z^u (p i)) (fun z=>z^v (q i))

theorem actual_displaced_slater_pair {N:ℕ}(a:ℂ)(u v:Fin N→ℕ):
    (∫x,conj (slaterShift a u x)*slaterShift a v x ∂ensemble (Fin N))=
      ∫x,conj (slater u x)*slater v x ∂ensemble (Fin N):=by
  simp_rw [displaced_pair,slater_pair]
  rw [integral_finsetSum _ (fun p _=>integrable_finsetSum _ (fun q _=>shifted_row_integrable a u v p q))]
  simp_rw [integral_finsetSum _ (fun q _=>shifted_row_integrable a u v _ q),shifted_row_value]
  rw [integral_finsetSum _ (fun p _=>integrable_finsetSum _ (fun q _=>pair_integrable u v p q))]
  simp_rw [integral_finsetSum _ (fun q _=>pair_integrable u v _ q)]

theorem displaced_norm {N:ℕ}(a:ℂ)(u:Fin N→ℕ)(inj:Function.Injective u):
    (∫x,conj (slaterShift a u x)*slaterShift a u x ∂ensemble (Fin N))=
      (N.factorial:ℂ)*∏i,((u i).factorial:ℂ):=by
  rw [actual_displaced_slater_pair,slater_norm u inj]

theorem filled_displaced_norm {N:ℕ}(a:ℂ):
    (∫x,conj (displacedSea (N:=N) a x)*displacedSea a x ∂ensemble (Fin N))=
      (N.factorial:ℂ)*∏i:Fin N,(i.val.factorial:ℂ):=
  displaced_norm a (fun i:Fin N=>i.val) Fin.val_injective

#print axioms actual_displaced_slater_pair
#print axioms filled_displaced_norm
end AdS5CFT4.Moduli.LLM.Displacement
