import AdS5CFT4.Protected.MixedKKHookMetric
/-! A highest-weight crossing component with *Hermitian* norms. Complex
isotropy of the two scalars is not a zero-norm condition. The input
polarizations below maximize the nonzero hook component at fixed y,z,v. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.VectorVertex
open RoundFive MeasureTheory Real
open scoped ComplexConjugate
def balanced:Six:=![1,Complex.I,1,-Complex.I,0,0]
def bar6(v:Six):Six:=fun i=>conj (v i)
lemma bilinear_bar(u v:Six):conj (scalar u v)=scalar (bar6 u) (bar6 v):=by simp [scalar,bar6]
lemma real_fixed (s:S):bar6 (real6 s)=real6 s:=by ext i;fin_cases i <;>simp [bar6,real6]
lemma barHook(n:ℕ)(y z X:Six):bar6 (hookV n y z X)=hookV n (bar6 y) (bar6 z) (bar6 X):=by
 ext i;simp [bar6,hookV,bilinear_bar]
def normScalar(k:ℕ)(u:Six):ℂ:=∫s:S,conj (harmonic u s^k)*harmonic u s^k ∂angular
def normHook(n:ℕ)(y z:Six):ℂ:=∫s:S, scalar (bar6 (hookV n y z (real6 s))) (hookV n y z (real6 s)) ∂angular
lemma normScalar_read(k:ℕ)(u:Six)(h:scalar u u=0):
 normScalar k u=(sphereTwo k:ℂ)*scalar u (bar6 u)^k:=by
 have hb:scalar (bar6 u) (bar6 u)=0:=by rw [←bilinear_bar,h,map_zero]
 rw [normScalar,←two_null u (bar6 u) h hb];apply integral_congr_ae;apply Filter.Eventually.of_forall;intro s
 dsimp only;rw [map_pow,harmonic,bilinear_bar,real_fixed];unfold harmonic;ring
lemma normHook_read(n:ℕ)(y z:Six):normHook n y z=hookMetric n y z (bar6 y) (bar6 z):=by
 apply integral_congr_ae;apply Filter.Eventually.of_forall;intro s;dsimp only
 rw [barHook,real_fixed,scalar_symm]
lemma balancing:scalar balanced balanced=0 ∧ scalar balanced (bar6 balanced)=4 ∧
 scalar em (bar6 em)=1/2 ∧ scalar balanced em=1 ∧ scalar balanced ep=0 ∧
 scalar balanced ez=2 ∧ scalar ep (bar6 ep)=2 ∧ scalar ez (bar6 ez)=2 ∧
 scalar ep (bar6 ez)=0 ∧ scalar ez (bar6 ep)=0:=by
 have h2 : conj (2:ℂ)=2 := map_ofNat _ _
 unfold scalar balanced em ep ez bar6;simp [Fin.sum_univ_succ,h2];ring_nf <;>norm_num [Complex.I_sq]
/-- Raw measured cubic and all three measured angular norms, using
p=n+2, k=p−1. Each is evaluated before dividing to canonical fields. -/
theorem actual_weights (n:ℕ):
 original_t n balanced em ep ez=4*(sphereTwo (n+2):ℂ) ∧
 normScalar 2 balanced=16*(sphereTwo 2:ℂ) ∧
 normScalar (n+2) em=(sphereTwo (n+2):ℂ)*(1/2:ℂ)^(n+2) ∧
 normHook n ep ez=(sphereTwo (n+1):ℂ)*(((n:ℂ)+2)/(n+1))*(2:ℂ)^(n+2):=by
 rcases balancing with ⟨uu,un,vn,uv,uy,uz,ya,zb,yb,za⟩
 rcases actual_tests with ⟨zz,_,_,yz,_,_,_,_,_,_,_,_,_,_⟩
 have hbar(u v:Six)(h:scalar u v=0):scalar (bar6 u) (bar6 v)=0:=by rw [←bilinear_bar,h,map_zero]
 refine ⟨?_,?_,?_,?_⟩
 · rw [t_value _ _ _ _ _ uu tests.2.1 tests.1 zz yz,uv,uy,uz,tests.2.2.1];ring
 · rw [normScalar_read _ _ uu,un];ring
 · rw [normScalar_read _ _ tests.2.1,vn]
 · rw [normHook_read,metric _ _ _ _ _ tests.1 zz yz (hbar _ _ tests.1) (hbar _ _ zz) (hbar _ _ yz),ya,zb,yb,za]
   simp only [pow_succ];ring
end AdS5CFT4.Protected.MixedExchange.VectorVertex
#print axioms AdS5CFT4.Protected.MixedExchange.VectorVertex.actual_weights
