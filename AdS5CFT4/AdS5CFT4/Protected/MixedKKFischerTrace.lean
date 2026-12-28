import AdS5CFT4.Protected.KKPolarizations
import AdS5CFT4.Protected.RoundFiveCartesian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
/-! Recovery reconstruction of the actual Cartesian polynomial differential
operators. No harmonic projection or trace pairing is postulated. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.Polarization
open MvPolynomial Finset RoundFive
def lin (v:Six):P:=∑i,C (v i)*X i
def dir(u:Six):P→ₗ[ℂ]P:=∑i,u i • (pderiv i).toLinearMap
def lap:P→ₗ[ℂ]P:=∑i,(pderiv i).toLinearMap.comp (pderiv i).toLinearMap
lemma ddir(u:Six)(f:P):dir u f=∑i,u i • pderiv i f:=by simp [dir,LinearMap.sum_apply]
lemma dlap(f:P):lap f=∑i,pderiv i (pderiv i f):=by simp [lap,LinearMap.sum_apply]
lemma dlin(v:Six)(i:Axis):pderiv i (lin v)=C (v i):=by
 classical
 simp only [lin,map_sum,pderiv_C_mul,pderiv_X]
 rw [sum_eq_single i]
 · simp
 · intro j _ h; simp [Pi.single_apply,h]
 · simp
lemma read_lin(v w:Six):eval w (lin v)=scalar v w:=by simp [lin,scalar]
lemma dmetric (i:Axis):pderiv i radiusSq=2*X i:=by
 classical
 simp only [radiusSq,map_sum,pderiv_pow,pderiv_X,pow_one,Nat.cast_ofNat]
 rw [sum_eq_single i]
 · simp
 · intro j _ h;simp [Pi.single_apply,h]
 · simp
lemma dir_metric(u:Six):dir u radiusSq=2*lin u:=by
 rw [ddir];simp only [dmetric,lin,Algebra.smul_def,MvPolynomial.algebraMap_eq,Finset.mul_sum]
 apply sum_congr rfl;intro i _;ring
lemma lap_mul(F G:P):lap (F*G)=lap F*G+F*lap G+2*(∑i,pderiv i F*pderiv i G):=by
 have q(i:Axis):pderiv i (pderiv i (F*G))=
   pderiv i (pderiv i F)*G+F*pderiv i (pderiv i G)+2*(pderiv i F*pderiv i G):=by
  simp only [pderiv_mul,map_add];ring
 rw [dlap,dlap,dlap];simp only [q,sum_add_distrib,sum_mul,mul_sum]
lemma lap_lin (v:Six):lap (lin v)=0:=by simp [dlap,dlin,pderiv_C]
lemma lap_radius:lap radiusSq=12:=by
 rw [dlap];simp only [dmetric]
 have q(i:Axis):pderiv i (2*X i:P)=2:=by
   rw [show (2:P)=C (2:ℂ) by exact (map_ofNat C 2).symm,pderiv_C_mul,pderiv_X_self,mul_one] <;>norm_num
 simp [q,Fintype.card_fin] <;> norm_num
lemma metric_lap(f:P):lap (radiusSq*f)=12*f+4*(∑i,X i*pderiv i f)+radiusSq*lap f:=by
 rw [lap_mul,lap_radius]
 simp only [dmetric,mul_assoc,←mul_sum];ring
lemma homogeneous_metric_lap(n:ℕ)(f:P)(hf:f.IsHomogeneous n):
 lap (radiusSq*f)=((4*(n:ℂ)+12) • f)+radiusSq*lap f:=by
 rw [metric_lap,hf.sum_X_mul_pderiv]
 simp [Algebra.smul_def,MvPolynomial.algebraMap_eq]
 simp only [map_ofNat];ring
end AdS5CFT4.Protected.KK.Polarization
