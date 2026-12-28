import AdS5CFT4.Moduli.CoulombThresholdInverseMoment
import AdS5CFT4.Moduli.CoulombShearProcaThreshold
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShearSpectralLog
open Real Filter Set MeasureTheory
open scoped Topology Interval BigOperators
open CoulombThreshold (inverseT invT_jet)
/-- Logarithmic primitive of normalized complete-W shear spectral moment. -/
def logPrim(a s:ℝ):ℝ:=log s+2*log (1+inverseT a s)-2*inverseT a s
lemma true_primitive {a s:ℝ}(ap:0<a)(above:a<s):
 HasDerivAt (logPrim a) (inverseT a s/s) s:=by
 let t:=inverseT a s
 have sp:0<s:=ap.trans above
 have P:0<1-a/s:=sub_pos.mpr ((div_lt_one sp).mpr above)
 have tp:0<t:=sqrt_pos.mpr P
 have Q:t^2=1-a/s:=sq_sqrt P.le
 have A:a=s*(1-t^2):=by rw [Q];field_simp [sp.ne'] <;>ring
 have D:=invT_jet ap above
 have B:=((D.const_add 1).log (by change 1+t≠0;positivity)).const_mul 2
 unfold logPrim
 apply (((hasDerivAt_log sp.ne').add B).sub (D.const_mul 2)).congr_deriv
 change s⁻¹+2*(a/(2*s^2*t)/(1+t))-2*(a/(2*s^2*t))=t/s
 calc
  _=s⁻¹-a/(s^2*(1+t)):=by field_simp [sp.ne',tp.ne',show 1+t≠0 by positivity] <;>ring
  _=_:=by rw [A];field_simp [sp.ne',show 1+t≠0 by positivity] <;>ring
lemma inv_cont (a:ℝ){s:ℝ}(sp:0<s):ContinuousAt (inverseT a) s:=by
 unfold inverseT
 exact continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_const.div continuousAt_id sp.ne'))
lemma prim_cont (a:ℝ){s:ℝ}(sp:0<s):ContinuousAt (logPrim a) s:=by
 have T:=inv_cont a sp
 have L : ContinuousAt (fun x=>log (1+inverseT a x)) s:=by
   exact (continuousAt_log (show 1+inverseT a s≠0 by unfold inverseT;positivity)).comp_of_eq (T.const_add 1) rfl
 unfold logPrim
 exact ((continuousAt_log sp.ne').add (L.const_mul 2)).sub (T.const_mul 2)
lemma boundary {a:ℝ}(ap:0<a):logPrim a a=log a:=by simp [logPrim,inverseT,ap.ne']
theorem actual_cutoff_integral {a R:ℝ}(ap:0<a)(ar:a≤R):
 (∫s in a..R,inverseT a s/s)=logPrim a R-log a:=by
 have C:ContinuousOn (logPrim a) (Icc a R):=fun s hs=>(prim_cont a (ap.trans_le hs.1)).continuousWithinAt
 have I:ContinuousOn (fun s=>inverseT a s/s) (uIcc a R):=by
   rw [uIcc_of_le ar];intro s hs
   have sp:=ap.trans_le hs.1
   exact ((inv_cont a sp).div continuousAt_id sp.ne').continuousWithinAt
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ar C (fun s hs=>true_primitive ap hs.1) I.intervalIntegrable,boundary ap]
lemma inv_top(a:ℝ):Tendsto (inverseT a) atTop (𝓝 1):=by
 have I:Tendsto (fun s:ℝ=>a/s) atTop (𝓝 0):=by
   simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero:Tendsto (fun s:ℝ=>s⁻¹) atTop (𝓝 0)).const_mul a
 have A:Tendsto (fun s:ℝ=>1-a/s) atTop (𝓝 1):=by simpa using I.const_sub 1
 have T:Tendsto Real.sqrt (𝓝 (1:ℝ)) (𝓝 1):=by simpa using (continuous_sqrt.continuousAt (x:=(1:ℝ))).tendsto
 exact T.comp A
/-- Tail difference is absolutely integrable, with common cutoff. -/
theorem actual_tail_difference {a b:ℝ}(ap:0<a)(ab:a≤b):
 IntegrableOn (fun s=>inverseT a s/s-inverseT b s/s) (Ioi b) ∧
 (∫s in Ioi b,inverseT a s/s-inverseT b s/s)=log b-logPrim a b:=by
 have bp:=ap.trans_le ab
 let F(s:ℝ):ℝ:=logPrim a s-logPrim b s
 have C:ContinuousWithinAt F (Ici b) b:=((prim_cont a bp).sub (prim_cont b bp)).continuousWithinAt
 have D(s:ℝ)(hs:s∈Ioi b):HasDerivAt F (inverseT a s/s-inverseT b s/s) s:=
   (true_primitive ap (ab.trans_lt hs)).sub (true_primitive bp hs)
 have P (s:ℝ) (hs:s∈Ioi b) : 0 ≤ (inverseT a s / s - inverseT b s / s) := by
   have sp:=bp.trans hs
   apply sub_nonneg.mpr
   exact div_le_div_of_nonneg_right (sqrt_le_sqrt (sub_le_sub_left (div_le_div_of_nonneg_right ab sp.le) 1)) sp.le
 have A(a:ℝ):Tendsto (fun s=>2*log (1+inverseT a s)-2*inverseT a s) atTop (𝓝 (2*log 2-2)):=by
   have J:=inv_top a
   have T:Tendsto (fun s=>1+inverseT a s) atTop (𝓝 2):=by simpa only [one_add_one_eq_two] using J.const_add 1
   have L:=(continuousAt_log (by norm_num: (2:ℝ)≠0)).tendsto.comp T
   simpa [Function.comp_def] using (L.const_mul 2).sub (J.const_mul 2)
 have L:Tendsto F atTop (𝓝 0):=by
   have H:=(A a).sub (A b)
   simp only [sub_self] at H
   apply H.congr;intro s;unfold F logPrim;ring
 have I:=integrableOn_Ioi_deriv_of_nonneg C D P L
 have E:=integral_Ioi_of_hasDerivAt_of_nonneg C D P L
 refine ⟨I,?_⟩
 rw [E];unfold F;rw [boundary bp];ring
def cut(m R:ℝ):ℝ:=∫s in 4*m^2..R,32*π^2*CoulombShearProca.multiplet m s/s^3
def renCut(m R:ℝ):ℝ:=cut m R-log R+2
theorem actual_physical_cut {m R:ℝ}(mp:0<m)(r:4*m^2≤R):cut m R=logPrim (4*m^2) R-log (4*m^2):=by
 have E:EqOn (fun s=>32*π^2*CoulombShearProca.multiplet m s/s^3) (fun s=>inverseT (4*m^2) s/s) (uIcc (4*m^2) R):=by
   rw [uIcc_of_le r];intro s hs
   change 32*π^2*CoulombShearProca.multiplet m s/s^3=inverseT (4*m^2) s/s
   by_cases above:4*m^2<s
   · rw [CoulombShearProca.exact_full_above above]
     unfold inverseT
     have sp:0<s:=by linarith [sq_nonneg m]
     field_simp [sp.ne',pi_ne_zero] <;>ring
   · have x:s=4*m^2:=le_antisymm (le_of_not_gt above) hs.1
     subst s
     rw [CoulombShearProca.exact_full_below le_rfl]
     simp [inverseT,mp.ne']
 unfold cut
 rw [intervalIntegral.integral_congr E,actual_cutoff_integral (by positivity) r]
/-- At a common UV invariant mass cutoff, the finite result is -log(m²). -/
theorem actual_ren_limit {m:ℝ}(mp:0<m):Tendsto (renCut m) atTop (𝓝 (-log (m^2))):=by
 have J:=inv_top (4*m^2)
 have B:Tendsto (fun s=>1+inverseT (4*m^2) s) atTop (𝓝 2):=by simpa only [one_add_one_eq_two] using J.const_add 1
 have L:=(continuousAt_log (by norm_num:(2:ℝ)≠0)).tendsto.comp B
 have T:=(((L.const_mul 2).sub (J.const_mul 2)).sub_const (log (4*m^2))).add_const 2
 have C:log (4*m^2)=2*log 2+log (m^2):=by
   rw [log_mul (by norm_num: (4:ℝ)≠0) (pow_ne_zero _ mp.ne'),show (4:ℝ)=2^2 by norm_num,log_pow]
   norm_num
 have E:2*log 2-2*1-log (4*m^2)+2=-log (m^2):=by rw [C];ring
 rw [E] at T
 apply T.congr'
 filter_upwards [eventually_gt_atTop (4*m^2)] with R hR
 rw [renCut,actual_physical_cut mp hR.le]
 simp only [Function.comp_def,logPrim]
 ring
#print axioms true_primitive
#print axioms actual_cutoff_integral
#print axioms actual_tail_difference
#print axioms actual_ren_limit
end AdS5CFT4.Moduli.CoulombShearSpectralLog
