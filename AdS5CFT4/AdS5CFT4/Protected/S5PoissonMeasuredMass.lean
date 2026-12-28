import AdS5CFT4.Protected.S5PoissonExactSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual angular Poisson regulator is positive and unit mass
on the ordinary round measure. The addition-kernel diagonal gives an
absolute uniform majorant; the integration of the full tower is justified
by dominated convergence rather than a formal interchange. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Packet.Poisson
open Complex Finset MeasureTheory Set Filter RoundFive KK.Polarization RoundFive.GeneralMoment TenGreen.Zonal MvPolynomial
open AdS5CFT4.Moduli.Multipoles
open scoped BigOperators ComplexConjugate Topology

lemma gegen_bound{t:ℝ}(ht:|t|≤1)(n:ℕ):‖gegen n (t:ℂ) 1‖≤((n+3).choose 3:ℝ):=by
 let z:=phase t (1^2)
 obtain ⟨sm,pr,nr⟩:=phase_properties (show 0≤(1:ℝ) by norm_num) ht
 change z+star z=2*(t:ℂ) at sm
 have pr':z*star z=1:=by simpa [z] using pr
 have nr':‖z‖=1:=nr
 rw [roots_G n _ _ _ _ sm pr']
 calc ‖∑ij∈antidiagonal n,seq2 z ij.1*seq2 (star z) ij.2‖≤∑ij∈antidiagonal n,‖seq2 z ij.1*seq2 (star z) ij.2‖:=norm_sum_le _ _
      _=∑ij∈antidiagonal n,((ij.1:ℝ)+1)*((ij.2:ℝ)+1):=by
        apply sum_congr rfl;intro ij hij;unfold seq2
        have N (m:ℕ):‖(m:ℂ)+1‖=(m:ℝ)+1:=by rw [←Nat.cast_one (R:=ℂ),←Nat.cast_add,Complex.norm_natCast];norm_cast
        simp [norm_mul,norm_pow,nr',N]
      _=_:=by exact_mod_cast convolution_count n

lemma projector_bound(s t:S)(k:ℕ):‖projector s t k‖≤‖projector s s k‖:=by
 unfold projector;rw [value_is_gegen,value_is_gegen,cos_read,dot_self,gegen_diagonal,norm_mul,norm_mul,Complex.norm_natCast]
 exact mul_le_mul_of_nonneg_left (gegen_bound (cos_bound s t) k) (norm_nonneg _)

lemma projector_continuous(s:S)(k:ℕ):Continuous (fun t:S=>projector s t k):=by
 unfold projector;simp_rw [←evalCF_at]
 exact continuous_const.mul (evalCF (solid (real6 s) k)).continuous

lemma integral_projector(s:S)(k:ℕ):(∫t:S,projector s t k ∂angular)=if k=0 then 1 else 0:=by
 have L:lap (1:P)=0:=by simp [dlap]
 have H:=projector_all_degrees s k 0 (1:P) (isHomogeneous_one Axis ℂ) L
 simp only [map_one,mul_one] at H
 have E:=congrArg conj H
 rw [←integral_conj] at E
 by_cases h:k=0 <;> simp [h,eq_comm] at E ⊢ <;>exact E

theorem actual_mass{r:ℝ}(hr:0<r)(h1:r<1)(s:S):(∫t:S,kernel r s t ∂angular)=1:=by
 let F:=fun k:ℕ=>fun t:S=>(r:ℂ)^k*projector s t k
 let B:=fun k:ℕ=>fun _:S=>‖(r:ℂ)^k*projector s s k‖
 have A:=hasSum_integral_of_dominated_convergence (μ:=angular) (F:=F) (f:=fun t:S=>(kernel r s t:ℂ)) B
  (fun k=>(continuous_const.mul (projector_continuous s k)).aestronglyMeasurable)
  (fun k=>Eventually.of_forall fun t=>by unfold F B;rw [norm_mul,norm_mul];exact mul_le_mul_of_nonneg_left (projector_bound s t k) (norm_nonneg _))
  (Eventually.of_forall fun _=>(actual_series hr h1 s s).summable.norm)
  (by unfold B;exact integrable_const _)
  (Eventually.of_forall fun t=>actual_series hr h1 s t)
 have E(k:ℕ):(∫t:S,F k t ∂angular)=if k=0 then 1 else 0:=by
  unfold F;rw [integral_const_mul,integral_projector]
  by_cases h:k=0 <;> simp [h]
 have H:HasSum (fun k:ℕ=>if k=0 then (1:ℂ) else 0) (1:ℂ):=hasSum_ite_eq (0:ℕ) (1:ℂ)
 simp_rw [E] at A
 have V:=A.unique H
 rw [integral_complex_ofReal (f:=fun t:S=>kernel r s t) (μ:=angular)] at V
 exact_mod_cast V

#print axioms projector_bound
#print axioms actual_mass
end AdS5CFT4.Protected.S5Packet.Poisson
