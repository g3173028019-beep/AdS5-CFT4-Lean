import Mathlib
/-! Actual local spatial point-splitting integrals at a marked scalar
Wilson-line vertex. Polchinski--Sully 1104.5077 Eq15--16 and footnote3.
The same-side coordinates are s_+=t₃+t₂, s_-=t₃-t₂>e, with Jacobian
1/2; the cross-mark domain is t,u≥0, e≤t+u≤L. This is the exact local
straight contour with a specified total-separation UV/IR cutoff. -/
noncomputable section
open Real MeasureTheory intervalIntegral
namespace AdS5CFT4.Localization.LineVertex
def sameSide(e L:ℝ):ℝ:=
  (1/2)*(∫s in e..L,∫r in e..s,1/r^2)
def crossed(e L:ℝ):ℝ:=
  (∫t in (0:ℝ)..e,∫u in e-t..L-t,1/(u+t)^2)+
  (∫t in e..L,∫u in (0:ℝ)..L-t,1/(u+t)^2)
theorem invsquare_integral {e L:ℝ}(E:0<e)(EL:e≤L):
    (∫r in e..L,1/r^2)=1/e-1/L:=by
  have C:ContinuousOn (fun r:ℝ↦1/r^2) (Set.uIcc e L):=by
    have D:ContinuousOn (fun r:ℝ↦r^2) (Set.uIcc e L):=(continuous_pow 2).continuousOn
    exact continuousOn_const.div D (fun x X↦by
      rw [Set.uIcc_of_le EL] at X
      change x^2≠0
      exact pow_ne_zero _ (lt_of_lt_of_le E X.1).ne')
  rw [integral_eq_sub_of_hasDerivAt (f:=fun r:ℝ↦ -1/r)
    (fun r R↦?_ ) (C.intervalIntegrable)]
  ring
  rw [Set.uIcc_of_le EL] at R
  have H:0<r:=lt_of_lt_of_le E R.1
  convert (hasDerivAt_const r (-1:ℝ)).fun_div (hasDerivAt_id r) H.ne' using 1 <;>simp [id_eq] <;>ring
theorem inv_integral {e L:ℝ}(E:0<e)(EL:e≤L):
    (∫r in e..L,1/r)=log L-log e:=by
  have C:ContinuousOn (fun r:ℝ↦1/r) (Set.uIcc e L):=by
    apply continuousOn_const.div continuousOn_id
    intro x X;rw [Set.uIcc_of_le EL] at X
    exact (lt_of_lt_of_le E X.1).ne'
  rw [integral_eq_sub_of_hasDerivAt (f:=log) (fun r R↦?_ ) C.intervalIntegrable]
  rw [Set.uIcc_of_le EL] at R
  simpa [one_div] using hasDerivAt_log (lt_of_lt_of_le E R.1).ne'
theorem same_exact {e L:ℝ}(E:0<e)(EL:e≤L):sameSide e L=(L/e-1-log (L/e))/2:=by
  unfold sameSide
  have J:(∫s in e..L,∫r in e..s,1/r^2)=∫s in e..L,1/e-1/s:=by
    apply integral_congr;intro s S;dsimp only
    rw [Set.uIcc_of_le EL] at S
    exact invsquare_integral E S.1
  rw [J]
  have C:ContinuousOn (fun s:ℝ↦1/s) (Set.uIcc e L):=by
    apply continuousOn_const.div continuousOn_id
    intro x X;rw [Set.uIcc_of_le EL] at X
    exact (lt_of_lt_of_le E X.1).ne'
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) C.intervalIntegrable,
    intervalIntegral.integral_const,inv_integral E EL,Real.log_div (lt_of_lt_of_le E EL).ne' E.ne']
  simp [smul_eq_mul]
  field_simp [E.ne'] <;>ring
theorem cross_exact {e L:ℝ}(E:0<e)(EL:e≤L):crossed e L=log (L/e):=by
  have P:0<L:=lt_of_lt_of_le E EL
  have A:(∫t in (0:ℝ)..e,∫u in e-t..L-t,1/(u+t)^2)=∫t in (0:ℝ)..e,1/e-1/L:=by
    apply integral_congr;intro t _;dsimp only
    rw [integral_comp_add_right (fun r:ℝ↦1/r^2) t,sub_add_cancel,sub_add_cancel,invsquare_integral E EL]
  have B:(∫t in e..L,∫u in (0:ℝ)..L-t,1/(u+t)^2)=∫t in e..L,1/t-1/L:=by
    apply integral_congr;intro t T;dsimp only
    rw [Set.uIcc_of_le EL] at T
    rw [integral_comp_add_right (fun r:ℝ↦1/r^2) t,zero_add,sub_add_cancel,invsquare_integral (lt_of_lt_of_le E T.1) T.2]
  unfold crossed
  rw [A,B,intervalIntegral.integral_const]
  have C:ContinuousOn (fun s:ℝ↦1/s) (Set.uIcc e L):=by
    apply continuousOn_const.div continuousOn_id
    intro x X;rw [Set.uIcc_of_le EL] at X
    exact (lt_of_lt_of_le E X.1).ne'
  rw [intervalIntegral.integral_sub C.intervalIntegrable (continuous_const.intervalIntegrable _ _),
    inv_integral E EL,intervalIntegral.integral_const,Real.log_div P.ne' E.ne']
  simp [smul_eq_mul]
  field_simp [E.ne',P.ne'] <;>ring
def originalSameSide(e L:ℝ):ℝ:=
  ∫x in (0:ℝ)..(L-e)/2,∫y in x+e..L-x,1/(y-x)^2
theorem original_same_exact {e L:ℝ}(E:0<e)(EL:e≤L):
    originalSameSide e L=sameSide e L:=by
  have P:0<L:=lt_of_lt_of_le E EL
  have A:0≤(L-e)/2:=by linarith
  unfold originalSameSide
  have J:(∫x in (0:ℝ)..(L-e)/2,∫y in x+e..L-x,1/(y-x)^2)=
      ∫x in (0:ℝ)..(L-e)/2,1/e-1/(L-2*x):=by
    apply integral_congr;intro x X;dsimp only
    rw [Set.uIcc_of_le A] at X
    have R:e≤L-2*x:=by linarith [X.2]
    rw [integral_comp_sub_right (fun t:ℝ↦1/t^2) x,show x+e-x=e by ring,
      show L-x-x=L-2*x by ring,invsquare_integral E R]
  rw [J,same_exact E EL]
  have C:ContinuousOn (fun x:ℝ↦1/(L-2*x)) (Set.uIcc 0 ((L-e)/2)):=by
    have D:Continuous (fun x:ℝ↦L-2*x):=by fun_prop
    apply continuousOn_const.div D.continuousOn
    intro x X;rw [Set.uIcc_of_le A] at X;have H:0<L-2*x:=by linarith [X.2]
    exact H.ne'
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) C.intervalIntegrable,
    intervalIntegral.integral_const]
  have F:∀x∈Set.uIcc 0 ((L-e)/2),HasDerivAt (fun t↦-log (L-2*t)/2) (1/(L-2*x)) x:=by
    intro x X;rw [Set.uIcc_of_le A] at X;have H:0<L-2*x:=by linarith [X.2]
    convert (((((hasDerivAt_id x).const_mul 2).const_sub L).log H.ne').neg).div_const 2 using 1 <;>simp [id_eq] <;>ring
  rw [integral_eq_sub_of_hasDerivAt F C.intervalIntegrable,show L-2*((L-e)/2)=e by ring,
    Real.log_div P.ne' E.ne']
  simp [smul_eq_mul]
  field_simp [E.ne'] <;>ring
#print axioms original_same_exact
#print axioms same_exact
#print axioms cross_exact
end AdS5CFT4.Localization.LineVertex
