import AdS5CFT4.Protected.MixedKKVectorAngular
import AdS5CFT4.Protected.KKVectorMixedAction
/-! Actual mixed (2,p) scalar angular current on the hook-polarized
vector mode. The reduced AF cubic field redefinition of 10d IIB is an
independent input (hep-th/9907085 eqs. 6.63–6.64); its spherical integral
*is evaluated* here. This is a bare reduced-action coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.VectorVertex
open RoundFive MeasureTheory
def hookV(n:ℕ)(y z X:Six):Six:=(scalar y X)^n • ((scalar y X) • z-(scalar z X) • y)
def grad2(u X:Six):Six:=(2*scalar u X) • (u-(scalar u X) • X)
lemma dot_smul (a:ℂ)(u v:Six):scalar (a • u) v=a*scalar u v:=by
 unfold scalar;simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
lemma dot_diff(a b v:Six):scalar (a-b) v=scalar a v-scalar b v:=by
 simp [scalar,sub_mul,Finset.sum_sub_distrib]
lemma test_hook(n:ℕ)(u y z X:Six):scalar (hookV n y z X) u=
 (scalar y X)^n*(scalar y X*scalar z u-scalar z X*scalar y u):=by
 rw [hookV,dot_smul,dot_diff,dot_smul,dot_smul]
lemma tangent(n:ℕ)(y z X:Six):scalar X (hookV n y z X)=0:=by
 rw [scalar_symm,test_hook];ring
lemma contracted(n:ℕ)(u y z X:Six):scalar (grad2 u X) (hookV n y z X)=
 2*scalar u X*(scalar y X)^n*(scalar y X*scalar u z-scalar z X*scalar u y):=by
 rw [grad2,dot_smul,dot_diff,dot_smul,tangent,mul_zero,sub_zero,scalar_symm u (hookV n y z X),test_hook,scalar_symm z u,scalar_symm y u];ring
/-- The s₂ directional derivative before its scalar prefactor is taken. -/
theorem source_derivative (u X T:Six)(tx:scalar X T=0):
 HasDerivAt (fun t:ℂ=>scalar (X+t • T) u^2) (scalar (grad2 u X) T) 0:=by
 simp_rw [dot_add]
 apply ((((hasDerivAt_id' (0:ℂ)).mul_const (scalar T u)).const_add (scalar X u)).pow 2).congr_deriv
 rw [grad2,dot_smul,dot_diff,dot_smul,tx,scalar_symm X u,scalar_symm T u];simp <;>ring
def original_t(n:ℕ)(u v y z:Six):ℂ:=∫s:S,
 harmonic v s^(n+2)*scalar (grad2 u (real6 s)) (hookV n y z (real6 s)) ∂angular
theorem t_value (n:ℕ)(u v y z:Six)(hu:scalar u u=0)(hv:scalar v v=0)(hy:scalar y y=0)
 (hz:scalar z z=0)(yz:scalar y z=0):
 original_t n u v y z=2*(sphereTwo (n+2):ℂ)*scalar u v*scalar y v^n*
  (scalar u z*scalar y v-scalar u y*scalar z v):=by
 have e:original_t n u v y z=integ (((2*scalar u z) • (Y u*Y y^(n+1)*Y v^(n+2)))-
  ((2*scalar u y) • ((Y u*Y v^(n+2))*(Y y^n*Y z)))):=by
  rw [original_t,int_read];apply integral_congr_ae;apply Filter.Eventually.of_forall;intro s
  dsimp only;rw [contracted];simp [Y,harmonic,ContinuousMap.smul_apply,pow_succ,smul_eq_mul];ring
 rw [e,map_sub,map_smul,map_smul,one _ _ _ _ hu hv hy,marked _ _ _ _ _ hu hv hy hz yz]
 simp only [smul_eq_mul,pow_succ];ring
def alpha3(k₁ k₂ k₃:ℝ):ℝ:=(k₁+k₂-k₃)/2
def sumK(k₁ k₂ k₃:ℝ):ℝ:=k₁+k₂+k₃
def AF_light(a b k:ℝ):ℝ:=let S:=sumK a b k;2*(k+1)*(alpha3 a b k-1/2)*(S-1)*(S+1)*(S+3)/((a+1)*(b+1)*(k+2))
def AF_heavy(a b k:ℝ):ℝ:=let x:=alpha3 a b k;8*(k+3)*(x-1/2)*(x-3/2)*(x-5/2)*(sumK a b k+3)/((a+1)*(b+1)*(k+2))
/-- The same S⁵ hook has both mass eigenbranches, but its heavy C field
has identically zero bulk coupling, and A/C of the higher-level hook
likewise vanish, before any near-boundary or Mellin limit. -/
theorem AF_selection {p:ℝ}(hp:2≤p):
 AF_light 2 p (p-1)=16*p^2*(p+2)/(3*(p+1)) ∧ AF_heavy 2 p (p-1)=0 ∧
 AF_light 2 p (p+1)=0 ∧ AF_heavy 2 p (p+1)=0:=by
 unfold AF_light AF_heavy sumK alpha3
 have a:p+1≠0:=by linarith
 have b:p-1+2≠0:=by linarith
 have c:p+1+2≠0:=by linarith
 constructor
 · field_simp [a,b];ring
 constructor
 · field_simp [a,b];ring
 constructor <;>field_simp [a,c] <;>ring
end AdS5CFT4.Protected.MixedExchange.VectorVertex
#print axioms AdS5CFT4.Protected.MixedExchange.VectorVertex.t_value
#print axioms AdS5CFT4.Protected.MixedExchange.VectorVertex.AF_selection
