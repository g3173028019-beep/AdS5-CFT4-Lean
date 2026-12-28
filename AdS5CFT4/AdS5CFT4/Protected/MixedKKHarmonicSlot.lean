import AdS5CFT4.Protected.MixedKKFischerTrace
import AdS5CFT4.Protected.MixedKKSharedPolarization
/-! Recovery reconstruction. A degree p=n+2 crossed scalar polarization
requires the true traceless harmonic projection and the actual differential
covector on the polynomial quotient, not a preassigned SO(6) tensor. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange
open KK.Polarization RoundFive MvPolynomial Finset
def mark(n:ℕ)(w z:Six):P:=lin w*lin z^(n+1)
def aCoeff(n:ℕ)(w z:Six):ℂ:=((n:ℂ)+1)*scalar w z/(2*((n:ℂ)+3))
def slot(n:ℕ)(w z:Six):P:=mark n w z-C (aCoeff n w z)*(radiusSq*lin z^n)
def shellSlot(n:ℕ)(w z:Six):P:=slot n w z
lemma lin_hom(v:Six):(lin v).IsHomogeneous 1:=by
 apply IsHomogeneous.sum;intro i _;exact (isHomogeneous_X ℂ i).C_mul _
lemma cross_linpow(n:ℕ)(w z:Six):
 (∑i:Axis,pderiv i (lin w)*pderiv i (lin z^n))=C (scalar w z)*(n:P)*lin z^(n-1):=by
 have q(i:Axis):pderiv i (lin w)*pderiv i (lin z^n)=C (w i*z i)*(n:P)*lin z^(n-1):=by
  rw [pderiv_pow,dlin,dlin,map_mul];ring
 simp only [q,mul_assoc,←sum_mul,←map_sum,scalar]
lemma linpow_lap (n:ℕ)(z:Six)(hz:scalar z z=0):lap (lin z^n)=0:=by
 induction n with
 | zero=>simp [dlap,pderiv_one]
 | succ k ih=>rw [pow_succ',lap_mul,lap_lin,ih,cross_linpow,hz,map_zero];simp
lemma marked_lap (n:ℕ)(w z:Six)(hz:scalar z z=0):
 lap (mark n w z)=C (2*((n:ℂ)+1)*scalar w z)*lin z^n:=by
 rw [mark,lap_mul,lap_lin,linpow_lap _ z hz,zero_mul,mul_zero,zero_add,cross_linpow,Nat.add_one_sub_one];simp only [zero_add]
 simp [map_mul,map_add,map_ofNat];ring
theorem slot_harmonic(n:ℕ)(w z:Six)(hz:scalar z z=0):lap (slot n w z)=0:=by
 have h: (lin z^n).IsHomogeneous n:=by simpa using (lin_hom z).pow n
 rw [slot,map_sub,C_mul',map_smul,marked_lap _ _ _ hz,homogeneous_metric_lap n _ h,linpow_lap n z hz,mul_zero,add_zero]
 simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq]
 have nz:(n:ℂ)+3≠0:=by exact_mod_cast (show n+3≠0 by omega)
 have e:2*((n:ℂ)+1)*scalar w z=aCoeff n w z*(4*(n:ℂ)+12):=by
  unfold aCoeff;field_simp [nz];ring
 rw [←mul_assoc,←map_mul,←sub_mul,←map_sub,sub_eq_zero.mpr e,map_zero,zero_mul]
def projectedDual(n:ℕ)(u v:Six)(f:P):ℂ:=
 (eval v (dir u f)-(scalar u v)/(2*((n:ℂ)+3))*eval v (lap f))/((n:ℂ)+2)
lemma dual_read(n:ℕ)(u v:Six)(f:P):projectedDual n u v f=
 (eval v (dir u f)-(scalar u v)/(2*((n:ℂ)+3))*eval v (lap f))/((n:ℂ)+2):=rfl
lemma eval_radius(v:Six):eval v radiusSq=scalar v v:=by simp [radiusSq,scalar,pow_two]
lemma dir_mul(u:Six)(a b:P):dir u (a*b)=dir u a*b+a*dir u b:=by
 rw [ddir,ddir,ddir];simp only [pderiv_mul,smul_add,smul_mul_assoc,mul_smul_comm,sum_add_distrib,sum_mul,mul_sum]
lemma null_metric_dir {v:Six}(hv:scalar v v=0)(u:Six)(f:P):
 eval v (dir u (radiusSq*f))=2*scalar u v*eval v f:=by
 rw [dir_mul,dir_metric,map_add,map_mul,map_mul,map_mul,read_lin,eval_radius,hv,zero_mul,add_zero]
 norm_num
theorem metric_annihilated(n:ℕ)(u v:Six)(hv:scalar v v=0)(f:P)(hf:f.IsHomogeneous n):
 projectedDual n u v (radiusSq*f)=0:=by
 rw [dual_read,null_metric_dir hv,homogeneous_metric_lap n f hf,map_add,map_mul,eval_radius,hv,zero_mul,add_zero]
 simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,eval_C]
 have nz:(n:ℂ)+3≠0:=by exact_mod_cast (show n+3≠0 by omega)
 field_simp [nz];ring
end AdS5CFT4.Protected.MixedExchange
#print axioms AdS5CFT4.Protected.MixedExchange.slot_harmonic
#print axioms AdS5CFT4.Protected.MixedExchange.metric_annihilated
