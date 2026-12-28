import AdS5CFT4.Protected.ExtremalTracesNormalized
import AdS5CFT4.Protected.SingleTraceGenerators
import AdS5CFT4.Moduli.LLMVacuumFunctional

/-! # Explicit extremal operator mixing in the finite-rank measured Hilbert space
The bare single trace and a product of two traces carry the same charge.
Their ordinary Gaussian Gram determines *one unique subtraction* orthogonal
to this selected product. At unequal windings its large-N coefficient is
(q+r)/N, at equal windings it is (q+r)/(2N). This deliberately changes
the observable, not the value of an unchanged extremal correlator.
There may be additional multitrace states: a one-channel subtraction is
not described as orthogonalization against the whole sector. -/
noncomputable section
namespace AdS5CFT4.Protected.ExtremeTrace
open Filter MvPolynomial Finset TraceSplit
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (readMatrix Mat)
open AdS5CFT4.Moduli.LLM.Radial (coef_right)
open scoped Topology Classical
def corrected (N q r:ℕ) (b:ℂ):P N:=tr N (q+r)-C b*group N q r
def mix (N q r:ℕ):ℂ:=three N q r/four N q r q r
lemma group_nonzero {N:ℕ} (h:0<N) (q r:ℕ):group N q r≠0:=by
 intro bad;have e:=congrArg (eval (readMatrix (1:Mat N))) bad
 simp only [group,map_mul,id_probe,map_zero] at e
 have n:(N:ℂ)≠0:=by exact_mod_cast h.ne'
 exact (mul_ne_zero n n) e
lemma group_norm_ne {N:ℕ} (h:0<N) (q r:ℕ):four N q r q r≠0:=by
 intro v;exact group_nonzero h q r ((Gaussian.inner_self_zero_iff _).mp v)
theorem raw_mix (N q r:ℕ) (b:ℂ):Gaussian.inner (group N q r) (corrected N q r b)=
 three N q r-b*four N q r q r:=by
 rw [corrected,Perturbative.BargmannTransport.inner_sub_right,coef_right];rfl
theorem orthogonal_iff {N:ℕ} (h:0<N) (q r:ℕ) (b:ℂ):
 Gaussian.inner (group N q r) (corrected N q r b)=0 ↔ b=mix N q r:=by
 rw [raw_mix,mix,eq_div_iff (group_norm_ne h q r)];exact sub_eq_zero.trans eq_comm
theorem certified_mixing (q r:ℕ) (hq:2≤q) (hr:2≤r):
 Tendsto (fun N:ℕ=>(N:ℂ)*mix N q r) atTop (𝓝 (((q:ℂ)+r)/(if q=r then 2 else 1))) :=by
 have w:pairWeight q r q=q*r*(if q=r then 2 else 1):=by by_cases e:q=r <;> simp [pairWeight,e] <;> ring
 have pos:0<pairWeight q r q:=by
   rw [w];apply Nat.mul_pos (Nat.mul_pos (by omega) (by omega));split <;> decide
 have h:=(all_trace_planar q r hq hr).div (double_self hq hr) (by exact_mod_cast pos.ne':(pairWeight q r q:ℂ)≠0)
 have v:ans q r/(pairWeight q r q:ℂ)=((q:ℂ)+r)/(if q=r then 2 else 1):=by
   rw [w,ans];by_cases e:q=r <;> simp [e,show (q:ℂ)≠0 by exact_mod_cast (show q≠0 by omega),show (r:ℂ)≠0 by exact_mod_cast (show r≠0 by omega)] <;> field_simp <;> ring
 rw [v] at h
 apply h.congr';filter_upwards [eventually_ge_atTop 1] with N hn
 unfold scaled mix
 have n:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have g:=group_norm_ne hn q r
 have e:(N:ℂ)^(q+r)=(N:ℂ)*(N:ℂ)^(q+r-1):=by conv_lhs=>rw [show q+r=q+r-1+1 by omega,pow_succ']
 change (three N q r/(N:ℂ)^(q+r-1))/(four N q r q r/(N:ℂ)^(q+r))=_
 rw [e];field_simp [n,g]
theorem genuine_corrected {N q r:ℕ} (hq:0<q) (hr:0<r) (hN:q+r≤N) (b:ℂ):
 corrected N q r b≠0:=by
 rintro z;have eq:=sub_eq_zero.mp z
 obtain ⟨n,rfl⟩:∃n,N=n+1:=⟨N-1,by omega⟩
 let j:Fin n:=⟨q+r-2,by omega⟩
 have jval:j.val+2=q+r:=by dsimp [j];omega
 let g:=SingleTrace.probe j 1
 have cmp:SingleTrace.power (n+1) (q+r)=
   algebraMap ℂ (Traceless.SymPoly (n+1)) b*SingleTrace.power (n+1) q*SingleTrace.power (n+1) r:=by
   apply Subtype.ext;apply MvPolynomial.funext;intro v
   have f:=congrArg (eval (readMatrix (Matrix.diagonal v))) eq
   simp only [group,map_mul,eval_C,eval_tr,SingleTrace.actual_matrix] at f
   change eval v (SingleTrace.power (n+1) (q+r)).val=eval v (C b*(SingleTrace.power (n+1) q).val*(SingleTrace.power (n+1) r).val)
   rw [map_mul,map_mul,eval_C,f];ring
 have G:=congrArg g cmp
 have m:0<q+r:=by omega
 simp only [map_mul,g,SingleTrace.probe_power j 1 _ m (by omega),
   SingleTrace.probe_power j 1 _ hq (by omega),SingleTrace.probe_power j 1 _ hr (by omega),jval,
   if_pos rfl,if_neg (show q≠q+r by omega),if_neg (show r≠q+r by omega),mul_one,mul_zero] at G
 exact (mul_ne_zero (pow_ne_zero _ (by norm_num:(-1:ℂ)≠0)) (by exact_mod_cast m.ne')) G
end AdS5CFT4.Protected.ExtremeTrace
#print axioms AdS5CFT4.Protected.ExtremeTrace.certified_mixing
#print axioms AdS5CFT4.Protected.ExtremeTrace.genuine_corrected
