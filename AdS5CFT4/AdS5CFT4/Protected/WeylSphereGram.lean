import AdS5CFT4.Protected.WeylHermiteSlater
import AdS5CFT4.Protected.CenterFermionGround
/-! # The original real Weyl eigenvalue integral for all protected trace polynomials
The Cartan insertion is the actual Hermite-Slater wave divided by its
vacuum Vandermonde. All coincident eigenvalues are allowed in the weighted
integrand. The overall divisor is the unchanged labelled Mehta partition.
This gives the measured polynomial identity, not an arbitrary-function
Weyl integration formula or a derivation of supersymmetric localization. -/
noncomputable section
namespace AdS5CFT4.Protected.WickReal.Weyl
open MvPolynomial Finset Matrix MeasureTheory
open AdS5CFT4.Localization
open AdS5CFT4.Moduli.LLM.Radial
open AdS5CFT4.Moduli.LLM.Edge (monomialTrace metric)
open AdS4CFT3.D4FluxActualSchurQuotient (sea)
open AdS4CFT3.D4FluxActualSchurChamberBasis (sea_times_alternating)
open AdS4CFT3.D4FluxActualAlternatingCoefficientChamber (Symmetric Alternating)
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open scoped ComplexConjugate Classical
variable {N:ℕ}
lemma ps_invariant(π:Equiv.Perm (Fin N))(k:ℕ):rename π (monomialTrace N k)=monomialTrace N k:=by
 simp only [monomialTrace,map_sum,map_pow,rename_X];exact Equiv.sum_comp π (fun j=>(X j:P N)^k)
lemma invariant (p:Letters):Symmetric (E N p):=by
 intro π;induction p using MvPolynomial.induction_on with
 | C c=>simp [ec]
 | add p q hp hq=>simp [hp,hq]
 | mul_X p k hp=>rw [map_mul,map_mul,hp,cartan_letter,ps_invariant]
def orbital (p:Letters)(u:cartan N):ℂ:=wick (T N p) u / ((vandermonde u).det:ℂ)
lemma normalized_unit(u:cartan N)(h:(vandermonde u).det≠0):orbital (1:Letters) u=1:=by
 rw [orbital,tunit,vacuum,div_self (Complex.ofReal_ne_zero.mpr h)]
theorem density (p q:Letters)(u:cartan N):
 (weylWeight u:ℂ)*(conj (orbital p u)*orbital q u)=conj (wick (T N p) u)*wick (T N q) u:=by
 by_cases h:(vandermonde u).det=0
 · have P:=vanishes (sea_times_alternating (invariant p)) u h
   have Q:=vanishes (sea_times_alternating (invariant q)) u h
   simp [weylWeight,h,T,P,Q]
 · have v:((vandermonde u).det:ℂ)≠0:=Complex.ofReal_ne_zero.mpr h
   simp only [orbital,weylWeight,Complex.ofReal_pow,map_div₀,Complex.conj_ofReal]
   field_simp <;> ring
lemma finite (p q:Letters):Integrable (fun u:cartan N=>(weylWeight u:ℂ)*(conj (orbital p u)*orbital q u)) (gaussianCartan N):=by
 simp_rw [density,expand]
 exact integrable_finsetSum _ (fun d _=>integrable_finsetSum _ (fun e _=>good _ _ d e))
def measured(N:ℕ)(p q:Letters):ℂ:=
 (∫u:cartan N,(weylWeight u:ℂ)*(conj (orbital p u)*orbital q u) ∂gaussianCartan N)/(partition N:ℂ)
lemma partition_sea(N:ℕ):Gaussian.inner (sea N) (sea N)=(partition N:ℂ):=by
 rw [vac_metric,partition_exact];congr 1
theorem all_eigenvalues (N:ℕ)(p q:Letters):measured N p q=Gaussian.inner (M N p) (M N q):=by
 apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (partition_pos N).ne')).mpr
 simp_rw [density]
 change gram (T N p) (T N q)=_
 rw [all_polynomials,←partition_sea,AdS5CFT4.Moduli.LLM.Radial.measured_isometry]
theorem traceless_eigenvalues (N:ℕ)(p q:Letters):
 measured N (Center.shifted N p) (Center.shifted N q)=
 Gaussian.inner (Traceless.project N (M N p)) (Traceless.project N (M N q)):=by
 rw [all_eigenvalues,Center.all_matrix,Center.all_matrix]
theorem real_full_matrix (N:ℕ)(p q:Letters):
 (∫u,conj (Herm.insertion (M N p) u)*Herm.insertion (M N q) u ∂realEnsemble (Herm.Edge N))=measured N p q:=by
 rw [Herm.full_hermitian,all_eigenvalues]
end AdS5CFT4.Protected.WickReal.Weyl
#print axioms AdS5CFT4.Protected.WickReal.Weyl.all_eigenvalues
#print axioms AdS5CFT4.Protected.WickReal.Weyl.traceless_eigenvalues
#print axioms AdS5CFT4.Protected.WickReal.Weyl.real_full_matrix
