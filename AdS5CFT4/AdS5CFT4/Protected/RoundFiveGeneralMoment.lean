import AdS5CFT4.Protected.RoundFiveLinearFunctional
import AdS5CFT4.Protected.MixedKKVectorAngular
/-! Genuine real six-dimensional spherical measure on arbitrary
homogeneous Cartesian polynomials, derived from the independently
checked linear-power Gaussian moments and literal coefficient
separation. This is a generic mathematical bridge, not an assumed
SO(6) harmonic orthogonality formula. -/
noncomputable section
namespace AdS5CFT4.Protected.RoundFive.GeneralMoment
open KK.Polarization RoundFive MvPolynomial Finset
open MixedExchange MixedExchange.VectorVertex
open scoped ComplexConjugate
open MeasureTheory
def unit6(i:Axis):Six:=Pi.single i 1
lemma unitY(i:Axis)(s:S):Y (unit6 i) s=real6 s i:=by unfold Y harmonic unit6 scalar;simp [Pi.single_apply]
def evalCF:P→ₐ[ℂ]CF:=MvPolynomial.aeval (fun i:Axis=>Y (unit6 i))
def sphereI:P→ₗ[ℂ]ℂ:=integ.toLinearMap.comp evalCF.toLinearMap
lemma evalCF_at(F:P)(s:S):evalCF F s=eval (real6 s) F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp [evalCF]
 | add a b ha hb=>simp only [map_add,ContinuousMap.add_apply,ha,hb]
 | mul_X f i h=>rw [map_mul,map_mul,ContinuousMap.mul_apply,h];simp [evalCF,unitY]
lemma sphereI_read(F:P):sphereI F=∫ s:S,eval (real6 s) F ∂angular:=by
 unfold sphereI;change integ (evalCF F)=_;rw [int_read];simp_rw [evalCF_at]
lemma evalCF_lin(v:Six):evalCF (lin v)=Y v:=by
 ext s;rw [evalCF_at,read_lin];rfl
lemma radial_read(m:ℕ):radialMultiplier m=2*((2*m).factorial:ℂ)/((m.factorial:ℂ)*((m+2).factorial:ℂ)):=by
 unfold radialMultiplier
 have H:(m.factorial:ℂ)≠0:=by positivity
 have J:((m+2).factorial:ℂ)≠0:=by positivity
 field_simp [H,J]
 linear_combination chooseFact m
lemma spherePure(m:ℕ)(v:Six):sphereI ((lin v)^(2*m))=
 (2*(Real.pi:ℂ)^3*((2*m).factorial:ℂ)/(4^m*(m.factorial:ℂ)*((m+2).factorial:ℂ)))*(scalar v v)^m:=by
 have M:=powerMean (left v) (right v) m
 have D:=plane_pair v v
 have E:covariance (left v) (right v)=scalar v v/4:=by linear_combination D/2
 simp_rw [represented,E,radial_read] at M
 unfold mean at M
 rw [sphereI_read]
 simp only [map_pow,read_lin]
 change (∫s:S,harmonic v s^(2*m) ∂angular)=_
 have H:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 have K:(m.factorial:ℂ)≠0:=by positivity
 have J:((m+2).factorial:ℂ)≠0:=by positivity
 have F:(4:ℂ)^m≠0:=pow_ne_zero _ (by norm_num)
 rw [div_pow] at M
 field_simp [H,K,J,F] at M ⊢
 linear_combination (norm:=ring_nf) M
lemma lap_step(m:ℕ)(v:Six):lap (lin v^(m+2))=C (((m:ℂ)+2)*((m:ℂ)+1)*scalar v v)*lin v^m:=by
 rw [dlap]
 have E(i:Axis):pderiv i (pderiv i (lin v^(m+2)))=C (((m:ℂ)+2)*((m:ℂ)+1)*(v i)^2)*lin v^m:=by
   rw [pderiv_pow,show m+2-1=m+1 by omega,dlin]
   simp only [pderiv_mul,pderiv_C,pderiv_pow,dlin,Derivation.map_natCast,zero_mul,mul_zero,zero_add,add_zero,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
   simp only [map_add,map_mul,map_ofNat,map_natCast,map_one,pow_two,pderiv_one,show pderiv i (m:P)=0 from (pderiv i).map_natCast m,show pderiv i (2:P)=0 from (pderiv i).map_natCast 2,zero_mul,mul_zero,zero_add,add_zero]
   ring
 simp_rw [E,←sum_mul,←map_sum,←mul_sum]
 rw [show (∑ i:Axis,v i^2)=scalar v v by simp [scalar,pow_two]]
def lapIter:ℕ→P→ₗ[ℂ]P
 | 0=>LinearMap.id
 | n+1=>(lapIter n).comp lap
lemma lapIter_succ(n:ℕ)(F:P):lapIter (n+1) F=lapIter n (lap F):=rfl
lemma lapIter_pure(m:ℕ)(v:Six):lapIter m ((lin v)^(2*m))=C (((2*m).factorial:ℂ)*(scalar v v)^m):=by
 induction m with
 | zero=>simp [lapIter]
 | succ m ih=>
   rw [lapIter_succ,show 2*(m+1)=2*m+2 by omega,lap_step (2*m) v,C_mul',map_smul,ih]
   simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,←map_mul]
   congr 1
   rw [Nat.factorial_succ (2*m+1),Nat.factorial_succ (2*m),pow_succ]
   push_cast;ring
def lapMoment(m:ℕ):P→ₗ[ℂ]ℂ:= (MvPolynomial.aeval (fun _:Axis=>(0:ℂ))).toLinearMap.comp (lapIter m)
def factor(m:ℕ):ℂ:=2*(Real.pi:ℂ)^3/(4^m*(m.factorial:ℂ)*((m+2).factorial:ℂ))
/-- Actual ordinary round S⁵ integral of every even-degree homogeneous
polynomial, including trace terms; the Gaussian Wick factorials are
not a separate measure assumption. -/
theorem real_moment(m:ℕ)(F:P)(H:F.IsHomogeneous (2*m)):
 sphereI F=factor m*lapMoment m F:=by
 let L:=sphereI-factor m • lapMoment m
 have E(v:Six):L (lin v^(2*m))=0:=by
   change sphereI (lin v^(2*m))-factor m*lapMoment m (lin v^(2*m))=0
   rw [spherePure]
   unfold lapMoment;change _-factor m*MvPolynomial.aeval (fun _:Axis=>(0:ℂ)) (lapIter m (lin v^(2*m)))=0
   rw [lapIter_pure]
   simp only [aeval_C,Algebra.algebraMap_self_apply]
   unfold factor;ring
 have R:=linear_test_ext L (2*m) E F H
 exact sub_eq_zero.mp R
end AdS5CFT4.Protected.RoundFive.GeneralMoment
#print axioms AdS5CFT4.Protected.RoundFive.GeneralMoment.real_moment
