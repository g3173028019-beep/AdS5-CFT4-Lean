import AdS5CFT4.Protected.DoubleTracePlanar

/-! # Every planar extremal single-trace three-point coefficient
Induct on the second winding *after* solving the genuine finite-rank
matrix Ward recursion. The empty outgoing trace contributes the previous
extremal amplitude, the two disconnected pairings contribute 2qr, and
all other double trace splittings are lower order in rank. No genus-zero
matching coefficient is assumed in the induction. -/
noncomputable section
namespace AdS5CFT4.Protected.ExtremeTrace
open Filter Finset TraceSplit
open scoped Topology Classical
def scaled (q r N:ℕ):ℂ:=three N q r/(N:ℂ)^(q+r-1)
def normalizedSplit(q r a N:ℕ):ℂ:=four N q r a (q+r-a)/(N:ℂ)^(q+r)
def ans (q r:ℕ):ℂ:=(q:ℂ)*r*(q+r)
lemma zeroleg (q r N:ℕ):four N q r 0 (q+r)=(N:ℂ)*three N q r:=by
 change Gaussian.inner (group N q r) (tr N 0*tr N (q+r))=_
 rw [tr_zero,←nsmul_eq_mul,right_count];rfl
lemma zero_scaled {q r N:ℕ} (hq:0<q) (hN:0<N):normalizedSplit q r 0 N=scaled q r N:=by
 unfold normalizedSplit scaled;simp only [Nat.sub_zero,zeroleg]
 have e:q+r=(q+r-1)+1:=by omega
 have pw:(N:ℂ)^(q+r)=(N:ℂ)*(N:ℂ)^(q+r-1):=by conv_lhs=>rw [e,pow_succ']
 rw [pw];field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne']
lemma solve_recursion (q r N:ℕ) (hq:0<q) (hr:0<r):
 scaled q (r+1) N=(((q+r+1:ℕ):ℂ)*(∑a∈range (q+r),normalizedSplit q r a N)-
 (q:ℂ)*scaled (q+1) r N)/(r:ℂ):=by
 have h:=congrArg (fun v:ℂ=>v/(N:ℂ)^(q+r)) (measured_ward N q r hq hr)
 try dsimp only at h
 rw [add_div,mul_div_assoc,mul_div_assoc,mul_div_assoc,Finset.sum_div] at h
 unfold normalizedSplit scaled
 rw [show q+(r+1)-1=q+r by omega,show q+1+r-1=q+r by omega]
 apply (eq_div_iff (by exact_mod_cast hr.ne':(r:ℂ)≠0)).mpr
 linear_combination h
lemma weight_sum {q r:ℕ} (hq:0<q) (hr:0<r):
 (∑a∈range (q+r),pairWeight q r a)=2*q*r:=by
 simp [pairWeight,Finset.sum_add_distrib,Finset.sum_ite_eq',show q<q+r by omega,show r<q+r by omega];ring
lemma step_sum {q r:ℕ} (hq:2≤q) (hr:2≤r) (h:Tendsto (scaled q r) atTop (𝓝 (ans q r))):
 Tendsto (fun N=>∑a∈range (q+r),normalizedSplit q r a N) atTop (𝓝 (ans q r+2*q*r)):=by
 let value:=fun a:ℕ=>(if a=0 then ans q r else 0)+(pairWeight q r a:ℂ)
 have piece (a:ℕ) (ha:a∈range (q+r)):
   Tendsto (normalizedSplit q r a) atTop (𝓝 (value a)):=by
   by_cases z:a=0
   · subst a
     have vz:value 0=ans q r:=by simp [value,pairWeight,show (0:ℕ)≠q by omega,show (0:ℕ)≠r by omega]
     rw [vz];apply h.congr';filter_upwards [eventually_ge_atTop 1] with N n using (zero_scaled (by omega:0<q) n).symm
   · have u:=double_metric hq hr (Nat.pos_of_ne_zero z) (show 0<q+r-a by have:=mem_range.mp ha;omega)
        (show a+(q+r-a)=q+r by have:=mem_range.mp ha;omega)
     change Tendsto (fun N=>four N q r a (q+r-a)/(N:ℂ)^(q+r)) atTop (𝓝 (value a))
     simpa only [value,if_neg z,zero_add] using u
 have e: (∑a∈range (q+r),value a)=ans q r+2*q*r:=by
   simp only [value,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_range,show 0<q+r by omega,ite_true]
   rw [←Nat.cast_sum,weight_sum (by omega:0<q) (by omega:0<r)]
   push_cast;ring
 rw [←e];exact tendsto_finsetSum _ piece
theorem all_trace_planar (q r:ℕ) (hq:2≤q) (hr:2≤r):
 Tendsto (scaled q r) atTop (𝓝 (ans q r)):=by
 induction r,hr using Nat.le_induction generalizing q with
 | base=>
   have h:=planar_extremal q hq
   have e:ans q 2=2*(q:ℂ)*(q+2):=by unfold ans;push_cast;ring
   rw [e];apply h.congr;intro N
   unfold scaled three group
   rw [show q+2-1=q+1 by omega,mul_comm (tr N q) (tr N 2)]
 | succ r hr ih=>
   have prev:=step_sum hq hr (ih q hq)
   have carry:=ih (q+1) (by omega)
   have lim:=((prev.const_mul ((q+r+1:ℕ):ℂ)).sub (carry.const_mul (q:ℂ))).div_const (r:ℂ)
   have e:(((q+r+1:ℕ):ℂ)*(ans q r+2*q*r)-(q:ℂ)*ans (q+1) r)/(r:ℂ)=ans q (r+1):=by
     unfold ans;push_cast;field_simp [show (r:ℂ)≠0 by exact_mod_cast (show r≠0 by omega)];ring
   rw [e] at lim
   exact lim.congr (fun N=>(solve_recursion q r N (by omega) (by omega)).symm)
end AdS5CFT4.Protected.ExtremeTrace
#print axioms AdS5CFT4.Protected.ExtremeTrace.all_trace_planar
