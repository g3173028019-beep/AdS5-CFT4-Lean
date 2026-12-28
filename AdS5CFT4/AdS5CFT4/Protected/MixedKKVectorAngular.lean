import AdS5CFT4.Protected.MixedKKSharedPolarization
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.ContinuousMap.Compact
/-! A transverse hook harmonic couples through a genuine angular derivative
of a scalar KK mode. All moments below are integrals on the original S⁵,
obtained by differentiating one exact compact-space polarization identity.
They do not assume the tabulated Clebsch--Gordan coefficients. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.VectorVertex
open RoundFive Real MeasureTheory Finset
open scoped Topology
def integLin:CF→ₗ[ℂ]ℂ where
 toFun F:=∫s,F s ∂angular
 map_add' F G:=integral_add (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
   (G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
 map_smul' c F:=integral_smul c _
def integ:CF→L[ℂ]ℂ:=integLin.mkContinuous (angular.real Set.univ) (fun F=>by
 change ‖∫s,F s ∂angular‖≤_;rw [mul_comm]
 exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (ContinuousMap.norm_coe_le_norm F)))
lemma int_read(F:CF):integ F=∫s,F s ∂angular:=rfl
def Y(v:Six):CF:=⟨harmonic v,by
 have e:harmonic v=mixedField (left v) (right v):=funext fun s=>(represented v s).symm
 rw [e];exact mixContinuous _ _⟩
lemma dot_add (u v x:Six)(t:ℂ):scalar (u+t • v) x=scalar u x+t*scalar v x:=by
 unfold scalar;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,Finset.mul_sum];congr 1
 apply sum_congr rfl;intro i _;ring
lemma Y_add (u v:Six)(t:ℂ):Y (u+t • v)=Y u+t • Y v:=by ext s;exact dot_add _ _ _ _
lemma null_line {y z:Six}(hy:scalar y y=0)(hz:scalar z z=0)(yz:scalar y z=0)(t:ℂ):scalar (y+t • z) (y+t • z)=0:=by
 have h(a:Six):scalar a (y+t • z)=scalar a y+t*scalar a z:=by rw [scalar_symm a _,dot_add,scalar_symm y a,scalar_symm z a]
 rw [dot_add,h,h,hy,hz,yz,scalar_symm z y,yz];ring
lemma norm_one_mark(n:ℕ):sphereTriple 0 (n+1) 1=sphereTwo (n+2):=by
 unfold sphereTriple sphereTwo magnitude
 simp only [Nat.zero_add,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,mul_one,one_mul]
 rw [show n+1+1=n+2 by omega]
 simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
 have f:((n.factorial:ℕ):ℝ)≠0:=by positivity
 field_simp [f] <;>ring
lemma one(n:ℕ)(u v y:Six)(hu:scalar u u=0)(hv:scalar v v=0)(hy:scalar y y=0):
 integ (Y u*Y y^(n+1)*Y v^(n+2))=(sphereTwo (n+2):ℂ)*scalar u v*scalar y v^(n+1):=by
 have e:=all_null u y v hu hy hv 0 (n+1) 1
 simp only [zero_add,Nat.zero_add,zero_pow,one_pow,add_zero,pow_one,tensorInvariant,pow_zero,one_mul,
  norm_one_mark] at e
 rw [int_read];convert e using 1 <;>first|rfl|ring
lemma int_d (F B C:CF)(n:ℕ):HasDerivAt (fun t:ℂ=>integ (F*(B+t • C)^(n+1)))
 (((n:ℂ)+1)*integ (F*(B^n*C))) 0:=by
 have h:HasDerivAt (fun t:ℂ=>B+t • C) C 0:=by
  apply (((hasDerivAt_id' (0:ℂ)).smul_const C).const_add B).congr_deriv;simp
 have dd:=integ.hasFDerivAt.comp_hasDerivAt (0:ℂ) ((h.pow (n+1)).const_mul F)
 apply dd.congr_deriv
 simp only [zero_smul,add_zero,Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one]
 change integ (F*(((n:CF)+1)*(B+(0:ℂ) • C)^n*C))=_
 have e:(0:ℂ) • C=(0:CF):=by ext x;change (0:ℂ)*C x=0;ring
 rw [e,add_zero]
 rw [show F*(((n:CF)+1)*B^n*C)=((n:ℂ)+1) • (F*(B^n*C)) by ext s;simp <;>ring,map_smul];rfl
/-- ℓ other copies of Y; u marks an external scalar and z the single
hook leg. The null line y+tz allows differentiation without an off-shell
extension of the three-CPO spherical integral. -/
theorem marked(n:ℕ)(u v y z:Six)(hu:scalar u u=0)(hv:scalar v v=0)(hy:scalar y y=0)
 (hz:scalar z z=0)(yz:scalar y z=0):
 integ ((Y u*Y v^(n+2))*(Y y^n*Y z))=
 (sphereTwo (n+2):ℂ)*scalar u v*scalar y v^n*scalar z v:=by
 let A:ℂ:=(sphereTwo (n+2):ℂ)*scalar u v
 have e(t:ℂ):integ ((Y u*Y v^(n+2))*(Y y+t • Y z)^(n+1))=A*(scalar y v+t*scalar z v)^(n+1):=by
  rw [←Y_add,show (Y u*Y v^(n+2))*(Y (y+t • z))^(n+1)=Y u*Y (y+t • z)^(n+1)*Y v^(n+2) by ring,
   one _ _ _ _ hu hv (null_line hy hz yz t),dot_add]
 have a:=int_d (Y u*Y v^(n+2)) (Y y) (Y z) n
 have b:=(((((hasDerivAt_id' (0:ℂ)).mul_const (scalar z v)).const_add (scalar y v)).pow (n+1)).const_mul A)
 rw [funext e] at a
 have H:=a.unique b
 simp only [mul_one,one_mul,zero_mul,add_zero,Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one] at H
 have nz:(n:ℂ)+1≠0:=by exact_mod_cast (show n+1≠0 by omega)
 apply mul_left_cancel₀ nz
 dsimp only [A] at H;linear_combination H
end AdS5CFT4.Protected.MixedExchange.VectorVertex
#print axioms AdS5CFT4.Protected.MixedExchange.VectorVertex.marked
