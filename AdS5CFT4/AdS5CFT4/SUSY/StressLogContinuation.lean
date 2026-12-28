import AdS5CFT4.SUSY.StressReggeSheet

/-! # Local holomorphic charts of the wound stress block
The explicit lift is not merely a formal replacement of log by log+2πi:
at every point of the loop it is represented by the principal logarithm
of a quotient near 1. Its starting holomorphic germ is the true OPE seed. -/
open Filter Real
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.StressRegge

def localLog (r t:ℝ)(w:ℂ):=lift r t+Complex.log ((1-w)/(1-path r t))

theorem chart_an {r:ℝ}(p:0<r)(q:r<1)(t:ℝ):AnalyticAt ℂ (localLog r t) (path r t):=by
  have H:1-path r t≠0:=sub_ne_zero.mpr (avoids p q t).2.symm
  unfold localLog
  apply analyticAt_const.add
  apply AnalyticAt.clog
  · fun_prop
  · rw [div_self H];exact Complex.one_mem_slitPlane

theorem chart_path {r:ℝ}(p:0<r)(t u:ℝ)(h:|u-t|<π):
    localLog r t (path r u)=lift r u:=by
  have T:Complex.exp ((u:ℂ)*Complex.I)=Complex.exp (((u:ℂ)-t)*Complex.I)*Complex.exp ((t:ℂ)*Complex.I):=by
    rw [←Complex.exp_add];congr 1;ring
  have K:(1-path r u)/(1-path r t)=Complex.exp (((u:ℂ)-t)*Complex.I):=by
    unfold path;rw [sub_sub_cancel,sub_sub_cancel,T]
    field_simp [Complex.ofReal_ne_zero.mpr p.ne',Complex.exp_ne_zero] <;>ring
  have im:(((u:ℂ)-t)*Complex.I).im=u-t:=by simp [Complex.mul_im]
  rw [localLog,K,Complex.log_exp (by rw [im];exact (abs_lt.mp h).1) (by rw [im];exact (abs_lt.mp h).2.le)]
  unfold lift;ring

theorem chart_seed {r:ℝ}(p:0<r)(q:r<1)(t:ℝ):
    AnalyticAt ℂ (fun w↦seed w (localLog r t w)) (path r t) ∧
    ∀ᶠ u in 𝓝 t,seed (path r u) (localLog r t (path r u))=seed (path r u) (lift r u):=by
  refine ⟨?_,?_⟩
  · have A:=chart_an p q t
    have N:path r t^5≠0:=pow_ne_zero _ (avoids p q t).1
    unfold seed closed;fun_prop (disch := first | assumption | positivity)
  · have C:ContinuousAt (fun u:ℝ↦|u-t|) t:=by fun_prop
    have U:|t-t|<π:=by simpa using pi_pos
    filter_upwards [C.eventually_lt continuousAt_const U] with u h;rw [chart_path p t u h]

theorem starting_germ {r:ℝ}(p:0<r)(q:r<1):
   (fun w:ℂ↦w^3*F w)=ᶠ[𝓝 (path r 0)] (fun w↦seed w (localLog r 0 w)):=by
  rw [(turns r).1]
  have g:=germ (x:=1-r) (by linarith) (by linarith)
  push_cast at g
  have S:1-(1-(r:ℂ))∈Complex.slitPlane:=by rw [sub_sub_cancel];exact Complex.ofReal_mem_slitPlane.mpr p
  have E:AnalyticAt ℂ (fun w:ℂ↦ Complex.log (1-w)) (1-(r:ℂ)):=(analyticAt_const.sub analyticAt_id).clog S
  have A:=chart_an p q 0;rw [(turns r).1] at A
  have R:Complex.exp (localLog r 0 (1-r))=1-(1-(r:ℂ)):=by
    rw [←(turns r).1,chart_path p 0 0 (by simpa using pi_pos),lifted p]
  have P:localLog r 0 (1-r)=Complex.log (1-(1-(r:ℂ))):=by
    rw [sub_sub_cancel,←Complex.ofReal_log p.le,←(turns r).1,chart_path p 0 0 (by simpa using pi_pos),(turns r).2.2.1]
  have Q:∀ᶠ w in 𝓝 (1-(r:ℂ)),localLog r 0 w=Complex.log (1-w):=by
    have U:(localLog r 0 (1-(r:ℂ))).im=0:=by rw [P,sub_sub_cancel,←Complex.ofReal_log p.le];rfl
    have C:ContinuousAt (fun w↦(localLog r 0 w).im) (1-(r:ℂ)):=Complex.continuous_im.continuousAt.comp A.continuousAt
    have N:(1-(r:ℂ))≠1:=by
      intro e;apply Complex.ofReal_ne_zero.mpr p.ne';linear_combination -e
    have D:(localLog r 0 (1-(r:ℂ))).im<π:=by rw [U];exact pi_pos
    have D':-π<(localLog r 0 (1-(r:ℂ))).im:=by rw [U];simpa using pi_pos
    filter_upwards [C.eventually_lt continuousAt_const D,
      continuousAt_const.eventually_lt C D',
      eventually_ne_nhds N] with w (h:(localLog r 0 w).im<π) (j:-π<(localLog r 0 w).im) k
    have ew:Complex.exp (localLog r 0 w)=1-w:=by
      unfold localLog;rw [Complex.exp_add,lifted p,(turns r).1,sub_sub_cancel,Complex.exp_log]
      · field_simp [Complex.ofReal_ne_zero.mpr p.ne']
      · exact div_ne_zero (sub_ne_zero.mpr k.symm) (Complex.ofReal_ne_zero.mpr p.ne')
    rw [←ew,Complex.log_exp j h.le]
  filter_upwards [g,Q] with w h j;rw [h,j];rfl

#print axioms starting_germ
#print axioms chart_seed
end AdS5CFT4.SUSY.StressRegge
