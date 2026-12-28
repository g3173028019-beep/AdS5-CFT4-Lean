import AdS5CFT4.Protected.MixedKKHookMoments
import AdS5CFT4.Protected.MixedKKVectorSource
/-! Original transverse-vector angular metric and an explicit supported
mixed-vector channel. The hook inner product is not the scalar two-point
nor is its inverse implicitly normalized to one. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.VectorVertex
open RoundFive MeasureTheory
def hookMetric (n:ℕ)(y z a b:Six):ℂ:=
 ∫s:S,scalar (hookV n y z (real6 s)) (hookV n a b (real6 s)) ∂angular
lemma hook_contract(n:ℕ)(y z a b X:Six):scalar (hookV n y z X) (hookV n a b X)=
 scalar z b*(scalar y X^(n+1)*scalar a X^(n+1))
 -scalar z a*(scalar y X^(n+1)*(scalar a X^n*scalar b X))
 -scalar y b*(scalar a X^(n+1)*(scalar y X^n*scalar z X))
 +scalar y a*((scalar a X^n*scalar b X)*(scalar y X^n*scalar z X)):=by
 rw [test_hook,scalar_symm z (hookV n a b X),test_hook,scalar_symm y (hookV n a b X),test_hook,scalar_symm b z,scalar_symm a z,
   scalar_symm b y,scalar_symm a y];simp only [pow_succ];ring
private lemma power_shift(n:ℕ)(q:ℂ):(n:ℂ)*q^(n-1)*q=(n:ℂ)*q^n:=by
 cases n with
 | zero => simp
 | succ m=>simp only [Nat.succ_sub_one,pow_succ];ring
/-- For k=n+1 the non-scalar factor is (k+1)/k; the remaining 2×2
determinant is of external *Cartesian* polarizations. -/
theorem metric(n:ℕ)(y z a b:Six)(hy:scalar y y=0)(hz:scalar z z=0)(yz:scalar y z=0)
 (ha:scalar a a=0)(hb:scalar b b=0)(ab:scalar a b=0):
 hookMetric n y z a b=(sphereTwo (n+1):ℂ)*(((n:ℂ)+2)/(n+1))*scalar y a^n*
  (scalar y a*scalar z b-scalar y b*scalar z a):=by
 let F:=Y y^(n+1)*Y a^(n+1)
 let G:=Y y^(n+1)*(Y a^n*Y b)
 let H:=Y a^(n+1)*(Y y^n*Y z)
 let I:=(Y a^n*Y b)*(Y y^n*Y z)
 have e:hookMetric n y z a b=integ (scalar z b • F-scalar z a • G-scalar y b • H+scalar y a • I):=by
  rw [hookMetric,int_read];apply integral_congr_ae;apply Filter.Eventually.of_forall;intro s
  dsimp only;rw [hook_contract];rfl
 have hf:integ F=(sphereTwo (n+1):ℂ)*scalar y a^(n+1):=base _ _ _ hy ha
 have hg:integ G=(sphereTwo (n+1):ℂ)*scalar y a^n*scalar y b:=one_right _ _ _ _ hy ha hb ab
 have hh:=one_right n a y z ha hy hz yz
 change integ H=_ at hh;rw [scalar_symm a y,scalar_symm a z] at hh
 have hi:=two_mark n y z a b hy hz yz ha hb ab
 change ((n:ℂ)+1)*integ I=_ at hi
 rw [e,map_add,map_sub,map_sub,map_smul,map_smul,map_smul,map_smul,hf,hg,hh]
 simp only [smul_eq_mul,pow_succ]
 have nz:(n:ℂ)+1≠0:=by exact_mod_cast (show n+1≠0 by omega)
 field_simp [nz]
 linear_combination (scalar y a)*hi +
  ((sphereTwo (n+1):ℝ):ℂ)*(scalar z a)*(scalar y b)*(power_shift n (scalar y a))
def ez:Six:=![0,0,1,Complex.I,0,0]
def ev:Six:=![1/2,-Complex.I/2,1/2,-Complex.I/2,0,0]
def eu:Six:=![1,Complex.I,1/2,-Complex.I/2,0,0]
def eb:Six:=![0,0,1/2,-Complex.I/2,0,0]
lemma actual_tests:
 scalar ez ez=0 ∧ scalar ev ev=0 ∧ scalar eu eu=0 ∧ scalar ep ez=0 ∧
 scalar eu ev=1 ∧ scalar ep ev=1 ∧ scalar eu ez=1 ∧ scalar eu ep=0 ∧
 scalar ez ev=1 ∧ scalar eb eb=0 ∧ scalar em eb=0 ∧ scalar ez eb=1 ∧
 scalar ep eb=0 ∧ scalar ez em=0:=by
 unfold scalar ez ev eu ep em eb;simp [Fin.sum_univ_succ,Complex.I_sq];ring_nf <;>norm_num [Complex.I_sq]
/-- In this dual highest-weight convention both scalar legs and the
vector give nonzero measured pairing. No claim of unit-normalized
CFT OPE is made by just dividing out this angular norm. -/
theorem supported (n:ℕ):
 original_t n eu ev ep ez=2*(sphereTwo (n+2):ℂ) ∧
 hookMetric n ep ez em eb=(sphereTwo (n+1):ℂ)*(((n:ℂ)+2)/(n+1)):=by
 rcases actual_tests with ⟨zz,vv,uu,yz,uv,yv,uz,uy,zv,bb,ab,zb,yb,za⟩
 constructor
 · rw [t_value _ _ _ _ _ uu vv tests.1 zz yz,uv,yv,uz,uy,zv];ring
 · rw [metric _ _ _ _ _ tests.1 zz yz tests.2.1 bb ab,tests.2.2.1,zb,yb,za];ring
end AdS5CFT4.Protected.MixedExchange.VectorVertex
#print axioms AdS5CFT4.Protected.MixedExchange.VectorVertex.metric
#print axioms AdS5CFT4.Protected.MixedExchange.VectorVertex.supported
