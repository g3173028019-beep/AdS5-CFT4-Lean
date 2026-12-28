import AdS5CFT4.Protected.BPSProductRayleighNorm
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
noncomputable section
namespace AdS5CFT4.Protected.BPSProductGradient
open Finset MeasureTheory MvPolynomial Gaussian IndependentLight
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL)
open AdS5CFT4.Perturbative.HolomorphicFterm (Gen Pair low H actual_gram)
open scoped Classical ComplexConjugate
variable {N:ℕ}
lemma original_l1(F G:P N)(i j:Fin N):Integrable (fun z=>conj (comm F G z i j)*comm F G z i j) (law N):=by
 have K:=(jointMP N).integrable_comp_of_integrable (integrable_pair (low (mark i j) (state F G)) (low (mark i j) (state F G)))
 simpa only [Function.comp_def,original_lower] using K
lemma original_entry(F G:P N)(i j:Fin N):
 inner (low (mark i j) (state F G)) (low (mark i j) (state F G))=
 ∫z,conj (comm F G z i j)*comm F G z i j ∂law N:=by
 unfold Gaussian.inner;rw [←(jointMP N).integral_comp'];simp_rw [original_lower]
theorem original_H(F G:P N):inner (H (state F G)) (state F G)=∫x,∫y,normSq (grad F x*grad G y-grad G y*grad F x) ∂ensemble (E N) ∂ensemble (E N):=by
 have I:Integrable (fun z:Chart N=>normSq (comm F G z)) (law N):=by
  unfold normSq;exact integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>original_l1 F G i j))
 have K:inner (H (state F G)) (state F G)=∫z,normSq (comm F G z) ∂law N:=by
  rw [actual_gram,Fintype.sum_prod_type,sum_eq_single thePair]
  · rw [Fintype.sum_prod_type];change (∑i:Fin N,∑j:Fin N,inner (low (mark i j) (state F G)) (low (mark i j) (state F G)))=_
    simp_rw [original_entry];unfold normSq
    rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>original_l1 F G i j))]
    simp_rw [integral_finsetSum _ (fun j _=>original_l1 F G _ j)]
  · intro a _ h;exact False.elim (h (pair_unique a))
  · simp
 rw [K,law,integral_prod _ I];rfl
lemma euler_measure{p:ℕ}(F:P N)(HF:F.IsHomogeneous p):
 (∑i:Fin N,∑j:Fin N,inner (pderiv (i,j) F) (pderiv (i,j) F))=(p:ℂ)*inner F F:=by
 have Euler:(∑e:E N,X e*pderiv e F)=C (p:ℂ)*F:=by simpa [nsmul_eq_mul] using HF.sum_X_mul_pderiv
 rw [←(Fintype.sum_prod_type (fun e:E N=>Gaussian.inner (pderiv e F) (pderiv e F)))]
 simp_rw [←actual_adjoint,←inner_sum_left]
 rw [Euler,inner_scalarL];simp
lemma center_read(F:P N)(h:∑i:Fin N,pderiv (i,i) F=0)(z:E N→ℂ):tr (grad F z)=0:=by
 unfold tr grad;rw [←map_sum,h,map_zero]
/-- Covariance premise is the historical actual centered invariant gradient Gram
InvariantGradientCrossCoefficient.physical_proj, not a new Ward assumption. -/
theorem universal_mean{p q:ℕ}(F G:P N)(HF:F.IsHomogeneous p)(center:∑i:Fin N,pderiv (i,i) F=0)
 (hN:2≤N)(f0:F≠0)(g0:G≠0)(COV:cov G ((q:ℂ)*inner G G/((N:ℂ)^2-1))):
 inner (H (state F G)) (state F G)/inner (state F G) (state F G)=2*(N:ℂ)*p*q/((N:ℂ)^2-1):=by
 let s:ℂ:=(q:ℂ)*inner G G/((N:ℂ)^2-1)
 have B:cov G s:=COV
 have K(x:E N→ℂ):(∫y,normSq (grad F x*grad G y-grad G y*grad F x) ∂ensemble (E N))=(s*2*(N:ℂ))*normSq (grad F x):=by
  rw [(measured_matrix (grad F x) G s B).2,center_read F center x];simp;ring
 have I: (∫x,normSq (grad F x) ∂ensemble (E N))=(p:ℂ)*inner F F:=by
  exact (heavy_norm (fun i j=>pderiv (i,j) F)).2.trans (euler_measure F HF)
 rw [original_H];simp_rw [K];rw [integral_const_mul,I,actual_norm]
 have D:(N:ℂ)^2-1≠0:=by
  have A:(2:ℝ)≤N:=by exact_mod_cast hN
  exact_mod_cast (show (N:ℝ)^2-1≠0 by nlinarith)
 have A:inner F F≠0:=fun h=>f0 ((inner_self_zero_iff F).1 h)
 have B0:inner G G≠0:=fun h=>g0 ((inner_self_zero_iff G).1 h)
 unfold s;field_simp [D,A,B0] <;> ring
#print axioms original_H
#print axioms actual_norm
#print axioms universal_mean
end AdS5CFT4.Protected.BPSProductGradient
