import AdS5CFT4.Protected.MixedKKHarmonicSlot
import AdS5CFT4.Protected.MixedKKSharedPolarization
/-! The inverse SO(6) two-point metric between two 2+p→p cubic sources,
including the internal trace subtraction. This is the *crossed* mixed
channel, not 22→2 or the reduced singlet Mellin prefactor. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange
open MvPolynomial Finset RoundFive KK.Polarization
lemma marked_dir(n:ℕ)(u v w z:Six):eval v (dir u (mark n w z))=
 scalar u w*scalar z v^(n+1)+((n:ℂ)+1)*scalar w v*scalar z v^n*scalar u z:=by
 rw [ddir];simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_sum,mark,pderiv_mul,dlin,pderiv_pow,map_add,map_mul,eval_C,eval_X,map_pow,
   read_lin,map_one,Nat.add_one_sub_one,map_natCast,Nat.cast_add,Nat.cast_one]
 rw [show scalar u w=∑i,u i*w i from rfl,show scalar u z=∑i,u i*z i from rfl]
 simp only [sum_mul,Finset.mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i hi;ring
lemma dir_C(c:ℂ)(u:Six)(f:P):dir u (C c*f)=C c*dir u f:=by
 rw [C_mul',LinearMap.map_smul,←C_mul']
def exchangeTensor(n:ℕ)(u v w z:Six):ℂ:=
 (scalar u w*scalar v z^(n+1)+((n:ℂ)+1)*(scalar u z*scalar v w)*scalar v z^n-
 (((n:ℂ)+1)/((n:ℂ)+3))*(scalar u v*scalar w z)*scalar v z^n)/((n:ℂ)+2)
theorem inverse_metric(n:ℕ)(u v w z:Six)(hv:scalar v v=0)(hz:scalar z z=0):
 projectedDual n u v (shellSlot n w z)=exchangeTensor n u v w z:=by
 rw [dual_read];change (eval v (dir u (slot n w z))-_ *eval v (lap (slot n w z)))/_=_
 rw [slot_harmonic n w z hz,map_zero,mul_zero,sub_zero,slot,map_sub,dir_C,map_sub,map_mul,eval_C,
  null_metric_dir hv,marked_dir,eval_pow,read_lin,scalar_symm z v,scalar_symm w v]
 unfold exchangeTensor aCoeff
 have nz:(n:ℂ)+3≠0:=by exact_mod_cast (show n+3≠0 by omega)
 have n2:(n:ℂ)+2≠0:=by exact_mod_cast (show n+2≠0 by omega)
 field_simp [nz,n2] <;>ring
theorem selected(n:ℕ):projectedDual n em ep (shellSlot n ep em)=2/(((n:ℂ)+2)*((n:ℂ)+3)):=by
 rw [inverse_metric _ _ _ _ _ tests.1 tests.2.1]
 simp only [exchangeTensor,tests.1,tests.2.1,tests.2.2.1,tests.2.2.2,one_pow,mul_one,zero_mul,mul_zero,add_zero]
 have h:(n:ℂ)+3≠0:=by exact_mod_cast (show n+3≠0 by omega)
 have j:(n:ℂ)+2≠0:=by exact_mod_cast (show n+2≠0 by omega)
 field_simp [h,j];ring
end AdS5CFT4.Protected.MixedExchange
#print axioms AdS5CFT4.Protected.MixedExchange.inverse_metric
#print axioms AdS5CFT4.Protected.MixedExchange.selected
