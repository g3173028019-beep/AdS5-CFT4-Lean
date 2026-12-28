import AdS5CFT4.Protected.GlobalKKExtremalOverlap
import AdS5CFT4.Moduli.GlobalKGCenter
noncomputable section
namespace AdS5CFT4.Protected.GlobalCubicUnequal
open Real Polynomial MeasureTheory AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Protected.GlobalKKResonance
open AdS5CFT4.Gauge.GlobalBreathing (inner annihilate_polynomial)
open scoped Polynomial Interval
lemma one_eval(q x:ℝ):(poly q 0 1).eval x=1-(q+1)*x/2:=by
 unfold poly AdS4CFT3.GlobalSpectrum.truncPoly
 simp [Finset.sum_range_succ,AdS4CFT3.GlobalSpectrum.coeff,AdS4CFT3.GlobalSpectrum.coeff_zero,AdS4CFT3.GlobalSpectrum.coeff_succ]
 ring
lemma norm_read(q:ℝ)(hq:2≤q)(n:ℕ):jacobiNorm q 0 n=1/((q+2*n)*((n:ℝ)+1)*(n+q-1)):=by
 have A:=zeroAngular_norm (L:=1) zero_lt_one hq n
 have B:=(positive_measured_KGnorm (L:=1) zero_lt_one hq 0 n).1
 rw [A,←norm_formula hq] at B
 have E:1/(((n:ℝ)+1)*(n+q-1))=(q+2*n)*jacobiNorm q 0 n:=by simpa [omega] using B
 have A0:0<q:=by linarith
 have B0:0<(n:ℝ)+q-1:=by linarith [show 0≤(n:ℝ) by positivity]
 have P:0<(q+2*n)*((n:ℝ)+1)*(n+q-1):=by positivity
 apply (eq_div_iff P.ne').2
 calc _=((q+2*n)*jacobiNorm q 0 n)*(((n:ℝ)+1)*(n+q-1)):=by ring
      _=1:=by rw [←E];field_simp [show 0<(n:ℝ)+1 by positivity,B0.ne']
lemma split_inner(q:ℝ)(hq:2≤q)(n:ℕ):
 inner q 0 n (1-X)=((q-1)/(q+1))*(∫x in (0:ℝ)..1,crossWeight q 0 n 0 x)+(2/(q+1))*(∫x in (0:ℝ)..1,crossWeight q 0 n 1 x):=by
 have HC (j:ℕ):Continuous (crossWeight q 0 n j):=by
  unfold crossWeight
  exact ((weight_cont hq 0).mul (poly q 0 n).differentiable.continuous).mul (poly q 0 j).differentiable.continuous
 unfold AdS5CFT4.Gauge.GlobalBreathing.inner
 rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add (((HC 0).const_mul ((q-1)/(q+1))).intervalIntegrable 0 1) (((HC 1).const_mul (2/(q+1))).intervalIntegrable 0 1)]
 apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
 intro x _
 simp only [eval_sub,eval_one,eval_X,crossWeight,poly_ground hq,one_eval,mul_one]
 field_simp [show q+1≠0 by linarith] <;> ring
lemma jzero(q:ℝ)(hq:2≤q):inner q 0 0 (1-X)=1/(q*(q+1)):=by
 rw [split_inner q hq 0,mode_orthogonal hq 0 0 1 (by decide),mul_zero,add_zero]
 change (q-1)/(q+1)*jacobiNorm q 0 0=_
 rw [norm_read q hq 0]
 norm_num
 field_simp [show q≠0 by linarith,show q-1≠0 by linarith,show q+1≠0 by linarith] <;> ring
lemma jone(q:ℝ)(hq:2≤q):inner q 0 1 (1-X)=1/(q*(q+1)*(q+2)):=by
 rw [split_inner q hq 1,mode_orthogonal hq 0 1 0 (by decide),mul_zero,zero_add]
 change 2/(q+1)*jacobiNorm q 0 1=_
 rw [norm_read q hq 1]
 norm_num
 field_simp [show q≠0 by linarith,show q+1≠0 by linarith,show q+2≠0 by linarith] <;> ring
lemma jtail(q:ℝ)(hq:2≤q)(n:ℕ)(hn:2≤n):inner q 0 n (1-X)=0:=by
 apply annihilate_polynomial hq 0 n
 exact (natDegree_sub_le (1:ℝ[X]) X).trans_lt (by simp;omega)
def rec(q:ℝ)(hq:2≤q)(n:ℕ):Label:=⟨q,0,n,hq⟩
theorem original_overlap(L a b q:ℝ)(ha:2≤a)(hb:2≤b)(hq:2≤q)(hs:a+b=q+4)(n:ℕ):
 cubicOverlap L (ground a ha) (ground b hb) (rec q hq n)=L^5/2*inner q 0 n (1-X):=by
 have H:allowed (ground a ha) (ground b hb) (rec q hq n) 0 1:=by
  unfold allowed ground rec;constructor
  · norm_num
  · norm_num;linarith
 rw [actual_overlap _ _ _ 0 1 H]
 simp [test,ground,rec,poly_ground ha,poly_ground hb]
def squared(L a b q:ℝ)(n:ℕ):ℝ:=L*(a-1)*(b-1)*(n+1)*(n+q-1)*(inner q 0 n (1-X))^2/(8*π^2)
theorem resonant_zero(L a b q:ℝ)(ha:2≤a)(hb:2≤b)(hq:2≤q)(hs:a+b=q+4):
 frequency (rec q hq 2)=frequency (ground a ha)+frequency (ground b hb) ∧ cubicOverlap L (ground a ha) (ground b hb) (rec q hq 2)=0:=by
 constructor
 · simp [frequency,omega,ground,rec];linarith
 · rw [original_overlap L a b q ha hb hq hs,jtail q hq 2 (by decide),mul_zero]
theorem squared_tail(L a b q:ℝ)(hq:2≤q)(n:ℕ)(hn:2≤n):squared L a b q n=0:=by simp [squared,jtail q hq n hn]
theorem pair_second(L a b q g:ℝ)(hq:2≤q):
 g^2*(squared L a b q 0/4+squared L a b q 1/2)=g^2*L*(a-1)*(b-1)/(32*π^2*q^2*(q+1)^2)*((q-1)+4*q/(q+2)^2):=by
 unfold squared
 rw [jzero q hq,jone q hq]
 norm_num
 field_simp [Real.pi_ne_zero,show q≠0 by linarith,show q+1≠0 by linarith,show q+2≠0 by linarith] <;> ring
#print axioms original_overlap
#print axioms resonant_zero
#print axioms pair_second
end AdS5CFT4.Protected.GlobalCubicUnequal
