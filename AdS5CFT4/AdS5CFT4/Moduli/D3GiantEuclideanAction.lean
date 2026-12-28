import AdS5CFT4.Moduli.D3GiantEuclideanCalibration
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Real Set MeasureTheory
namespace AdS5CFT4.Moduli.D3GiantEuclideanCalibration
noncomputable section
/-- Inverse time chart of the true saturating curve. -/
def time(k j u:ℝ):ℝ:=(log u-log (j-u)-log (1+k*u))/2
lemma time_jet{k j u:ℝ}(hu:0<u)(hj:u<j)(hk:0≤k):
 HasDerivAt (time k j) ((1/u+1/(j-u)-k/(1+k*u))/2) u:=by
 have A:=(hasDerivAt_id u).log hu.ne'
 have B:=((hasDerivAt_const u j).sub (hasDerivAt_id u)).log (by linarith: j-u≠0)
 have C:=(((hasDerivAt_id u).const_mul k).const_add 1).log (by positivity:1+k*u≠0)
 unfold time
 convert ((A.sub B).sub C).div_const 2 using 1 <;> simp <;> ring

theorem actual_time_chart{j u:ℝ}(hu:0<u)(hj:u<j):
 HasDerivAt (time 0 j) (j/(2*u*(j-u))) u ∧
 HasDerivAt (time 1 j) ((j+u^2)/(2*u*(1+u)*(j-u))) u:=by
 constructor
 · apply (time_jet hu hj (show 0≤(0:ℝ) by norm_num)).congr_deriv
   field_simp [hu.ne',show j-u≠0 by linarith] <;>ring
 · apply (time_jet hu hj (show 0≤(1:ℝ) by norm_num)).congr_deriv
   field_simp [hu.ne',show j-u≠0 by linarith,show 1+1*u≠0 by positivity,show 1+u≠0 by positivity] <;>ring

/-- Actual primitive of canonical one-form in radius-squared u. -/
def F(s j u:ℝ):ℝ:=((1+s*j)*log (1+s*u)-s*u)/2
lemma F_jet{s j u:ℝ}(ss:s^2=1)(hp:0<1+s*u):HasDerivAt (F s j) (p s j u) u:=by
 have A:HasDerivAt (fun u=>s*u) s u:=by simpa using (hasDerivAt_id u).const_mul s
 have D:=(A.const_add 1).log (by simpa [add_comm] using hp.ne')
 unfold F p
 convert (((D.const_mul (1+s*j)).sub A).div_const 2) using 1 <;> try simp <;> try ring
 have U:1+u*s≠0:=by simpa [mul_comm] using hp.ne'
 field_simp [U,hp.ne'] <;> ring_nf <;> nlinarith [ss, congrArg (fun x:ℝ=>j*x) ss,congrArg (fun x:ℝ=>u*x) ss]

theorem actual_action{s j:ℝ}(ss:s^2=1)(hj:0<j)(h1:j<1)(h:∀u∈Icc 0 j,0<1+s*u):
 (∫ u in 0..j,p s j u)=((1+s*j)*log (1+s*j)-s*j)/2:=by
 have C:ContinuousOn (p s j) (Icc 0 j):=by
  unfold p
  exact (by fun_prop:ContinuousOn (fun u:ℝ=>j-u) (Icc 0 j)).div (by fun_prop) (fun u hu=>by positivity [h u hu])
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu=>F_jet ss (h u (by simpa [uIcc_of_le hj.le] using hu))) (C.intervalIntegrable_of_Icc hj.le)]
 simp [F]

theorem physical_actions{N j:ℝ}(hj:0<j)(h1:j<1):
 N*(∫ u in 0..j,p (-1) j u)=N/2*(j+(1-j)*log (1-j)) ∧
 N*(∫ u in 0..j,p 1 j u)=N/2*((1+j)*log (1+j)-j):=by
 constructor
 · rw [actual_action (s:= -1) (by norm_num) hj h1 (fun u hu=>by linarith [hu.2])]
   rw [show 1+(-1)*j=1-j by ring];ring
 · rw [actual_action (s:=1) (by norm_num) hj h1 (fun u hu=>by linarith [hu.1])]
   rw [one_mul];ring
#print axioms actual_time_chart
#print axioms physical_actions
end
end AdS5CFT4.Moduli.D3GiantEuclideanCalibration
