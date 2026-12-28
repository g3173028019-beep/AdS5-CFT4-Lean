import AdS5CFT4.Protected.ShapeTensorSpectrum
import AdS5CFT4.Protected.RoundFiveCartesian
/-! Positive measured shape-tensor angular norm. The actual norm
uses the induced spherical tangent frame, not the polynomial's
coefficient norm. The proof disintegrates the previously verified
ordinary 6-real-dimensional Gaussian measure. -/
noncomputable section
namespace AdS5CFT4.Protected.ShapeTensor
open Finset MeasureTheory Real Complex
open scoped BigOperators ComplexConjugate
lemma pair_conj(z:C)(x:V):
 pair (fun a=>conj (z a)) x=conj (pair z x):=by
 unfold pair;rw [map_sum];simp [map_mul]
lemma hermitian_skew(x:V):
 bil (fun a=>conj (skewRead x a)) (skewRead x)=
 (2*(normSq (Y x)+normSq (pair v x)):ℝ):=by
 unfold bil skewRead
 norm_num [u,v,Fin.sum_univ_six,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,Complex.conj_I,
    normSq_eq_conj_mul_self] <;>ring_nf <;>simp only [Complex.I_sq] <;>ring
lemma induced_covector_norm(x:V)(F:Frame x):
 (∑i:T,normSq (W x (F.E i)))=2*(normSq (Y x)+normSq (pair v x)):=by
 have H:=pair_frame x F (fun a=>conj (skewRead x a)) (skewRead x)
 simp_rw [pair_conj,←normSq_eq_conj_mul_self,hermitian_skew] at H
 rw [show pair (skewRead x) x=0 from W_self x] at H
 simp only [Complex.normSq_zero,Complex.ofReal_zero,sub_zero] at H
 unfold W;exact_mod_cast H
def shapeDensity(q:ℕ)(x:V):ℝ:=4*normSq (Y x)^q*(normSq (Y x)+normSq (pair v x))^2
theorem physical_shape_density(q:ℕ)(x:V)(F:Frame x):
 (∑i:T,∑j:T,normSq (tensor q x (F.E i) (F.E j)))=shapeDensity q x:=by
 unfold tensor shapeDensity
 simp only [normSq_mul,map_pow normSq]
 calc _=(∑i:T,normSq (Y x)^q*normSq (W x (F.E i)))*(∑j:T,normSq (W x (F.E j))):=by
       rw [sum_mul];apply sum_congr rfl;intro i _;rw [mul_sum]
      _=normSq (Y x)^q*(∑i:T,normSq (W x (F.E i)))^2:=by rw [←mul_sum,pow_two];ring
      _=_:=by rw [induced_covector_norm];ring
open RoundFive
def physicalPoint(s:S):V:=fun i=>(real6 s i).re
lemma first_plane(s:S):Y (physicalPoint s)=s.val 0:=by
 unfold Y pair physicalPoint real6;apply Complex.ext <;>simp [u,Fin.sum_univ_six]
lemma second_plane(s:S):pair v (physicalPoint s)=s.val 1:=by
 unfold pair physicalPoint real6;apply Complex.ext <;>simp [v,Fin.sum_univ_six]
def planeMoment(n m:ℕ)(s:S):ℝ:=normSq (s.val 0)^n*normSq (s.val 1)^m
lemma actual_plane_integrable(n m:ℕ):Integrable (planeMoment n m) angular:=by
 apply Continuous.integrable_of_hasCompactSupport
 · unfold planeMoment
   fun_prop
 · exact HasCompactSupport.of_compactSpace _
lemma plane_moment(n m:ℕ):
 (∫s:S,planeMoment n m s ∂angular)=2*π^3*(n.factorial:ℝ)*(m.factorial:ℝ)/(n+m+2).factorial:=by
 let a:Ex:=Finsupp.single 0 n+Finsupp.single 1 m
 have D:deg a=n+m:=by norm_num [a,deg,Fin.sum_univ_three,Finsupp.single_apply]
 have H:=coordinate_pair (n:=n+m) a a (by omega)
 have E(s:S):flatPair a a s.val=(planeMoment n m s:ℂ):=by
   unfold flatPair planeMoment Gaussian.wave a
   norm_num [Fin.prod_univ_three,Finsupp.single_apply,map_mul,map_pow]
   simp only [normSq_eq_conj_mul_self,mul_pow];ring
 simp_rw [E] at H
 norm_num [a,Gaussian.multiplicity,Fin.prod_univ_three,Finsupp.single_apply,mean] at H
 rw [integral_complex_ofReal] at H
 have pi:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 have fn:((n+m+2).factorial:ℂ)≠0:=by positivity
 field_simp [pi,fn] at H
 have K:(∫s:S,planeMoment n m s ∂angular)*(n+m+2).factorial=2*π^3*(n.factorial:ℝ)*m.factorial:=by
   have K':(∫s:S,planeMoment n m s ∂angular)*(n+m+2).factorial=π^3*2*(n.factorial:ℝ)*m.factorial:=by exact_mod_cast H
   rw [K'];ring
 apply (eq_div_iff (show ((n+m+2).factorial:ℝ)≠0 by positivity)).mpr
 exact K
theorem measured_shape_norm(q:ℕ):
 (∫s:S,shapeDensity q (physicalPoint s) ∂angular)=8*π^3/((q:ℝ)+1)/(q+4):=by
 have E(s:S):shapeDensity q (physicalPoint s)=4*planeMoment (q+2) 0 s+8*planeMoment (q+1) 1 s+4*planeMoment q 2 s:=by
   unfold shapeDensity planeMoment;rw [first_plane,second_plane];simp [pow_add];ring
 simp_rw [E]
 rw [integral_add,integral_add,integral_const_mul,integral_const_mul,integral_const_mul,
    plane_moment,plane_moment,plane_moment]
 · simp only [Nat.add_zero,Nat.factorial_zero,Nat.cast_one,mul_one]
   rw [show q+1+1+2=q+4 by omega,show q+2+2=q+4 by omega]
   norm_num [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
   field_simp [show (q.factorial:ℝ)≠0 by positivity,show (q:ℝ)+1≠0 by positivity,
      show (q:ℝ)+2≠0 by positivity,show (q:ℝ)+3≠0 by positivity,show (q:ℝ)+4≠0 by positivity] <;>ring
 · exact (actual_plane_integrable (q+2) 0).const_mul _
 · exact (actual_plane_integrable (q+1) 1).const_mul _
 · exact ((actual_plane_integrable (q+2) 0).const_mul _).add ((actual_plane_integrable (q+1) 1).const_mul _)
 · exact (actual_plane_integrable q 2).const_mul _
end AdS5CFT4.Protected.ShapeTensor
#print axioms AdS5CFT4.Protected.ShapeTensor.physical_shape_density
#print axioms AdS5CFT4.Protected.ShapeTensor.plane_moment
#print axioms AdS5CFT4.Protected.ShapeTensor.measured_shape_norm
