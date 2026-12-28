import AdS5CFT4.Protected.SPOBMNUniformBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! The finite exponential comparison is exact: its inverse mean
is the ratio of two regularized sinh functions, with no Riemann-sum
or interchange of an infinite genus expansion. -/
noncomputable section
namespace AdS5CFT4.Protected.SPOExact.BMN
open Finset Real Filter
open scoped Classical Topology

def smallArg(N J:ℕ):ℝ:=(J:ℝ)/(2*N)
def largeArg(N J:ℕ):ℝ:=(J:ℝ)^2/(2*N)
def sinhc:ℝ→ℝ:=Function.update (fun x=>sinh x/x) 0 1

lemma sinhc_zero:sinhc 0=1:=by simp [sinhc]
lemma sinhc_ne{t:ℝ}(h:t≠0):sinhc t=sinh t/t:=by simp [sinhc,Function.update_of_ne h]
lemma sinhc_pos{t:ℝ}(h:0≤t):0 < sinhc t:=by
 rcases h.eq_or_lt with h|h
 · simp [←h,sinhc_zero]
 · rw [sinhc_ne h.ne']
   exact div_pos (sinh_pos_iff.mpr h) h

theorem sinhc_continuous:Continuous sinhc:=by
 rw [continuous_iff_continuousAt]
 intro t
 by_cases H:t=0
 · subst t
   have D:HasDerivAt sinh 1 0:=by simpa using hasDerivAt_sinh 0
   simpa [sinhc] using D.continuousAt_div
 · unfold sinhc
   rw [continuousAt_update_of_ne H]
   exact continuous_sinh.continuousAt.div continuousAt_id H

lemma exp_telescope(a h:ℝ)(k:ℕ):
 (∑r∈range k,exp ((a-2*r)*h))*(exp h-exp (-h))=
 exp ((a+1)*h)-exp ((a+1-2*k)*h):=by
 induction k with
 | zero=>simp
 | succ k ih=>
   rw [sum_range_succ,add_mul,ih,mul_sub,←exp_add,←exp_add]
   have A:(a-2*(k:ℝ))*h+h=(a+1-2*k)*h:=by ring
   have B:(a-2*(k:ℝ))*h+ -h=(a+1-2*(k+1))*h:=by ring
   rw [A,B,Nat.cast_succ]
   ring

theorem actual_expMean_sinh{N J:ℕ}(hN:0<N)(hJ:0<J):
 expMean N J=sinh (largeArg N J)/((J:ℝ)*sinh (smallArg N J)):=by
 let h:=smallArg N J
 have hp:0<h:=by unfold h smallArg;positivity
 have JP:(J:ℝ)>0:=by exact_mod_cast hJ
 have E(r:ℕ):meanExponent N J r=((J:ℝ)-1-2*r)*h:=by unfold meanExponent h smallArg;ring
 have L:(J:ℝ)*h=largeArg N J:=by unfold h smallArg largeArg;ring
 have A:(J:ℝ)-1+1=(J:ℝ):=by ring
 have B:((J:ℝ)-2*J)*h= -largeArg N J:=by rw [←L];ring
 have S:=exp_telescope ((J:ℝ)-1) h J
 rw [A,L,B] at S
 have Q:exp h-exp (-h)=2*sinh h:=by rw [sinh_eq];ring
 rw [Q,show exp (largeArg N J)-exp (-largeArg N J)=2*sinh (largeArg N J) by rw [sinh_eq];ring] at S
 unfold expMean
 simp_rw [E]
 have H:(sinh h)≠0:=(sinh_pos_iff.mpr hp).ne'
 change (∑r∈range J,exp ((↑J-1-2*r)*h))/J=sinh (largeArg N J)/(↑J*sinh h)
 field_simp
 linarith

theorem actual_expMean_ratio{N J:ℕ}(hN:0<N)(hJ:0<J):
 (expMean N J)⁻¹=sinhc (smallArg N J)/sinhc (largeArg N J):=by
 have S:0<smallArg N J:=by unfold smallArg;positivity
 have L:0<largeArg N J:=by unfold largeArg;positivity
 rw [actual_expMean_sinh hN hJ,inv_div,sinhc_ne S.ne',sinhc_ne L.ne']
 have E:largeArg N J=(J:ℝ)*smallArg N J:=by unfold largeArg smallArg;ring
 have Q:sinh (largeArg N J)≠0:=(sinh_pos_iff.mpr L).ne'
 field_simp
 rw [E]
#print axioms sinhc_continuous
#print axioms actual_expMean_ratio
end AdS5CFT4.Protected.SPOExact.BMN
