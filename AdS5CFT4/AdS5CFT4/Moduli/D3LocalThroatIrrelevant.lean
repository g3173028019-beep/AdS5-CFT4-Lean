import AdS5CFT4.Moduli.D3MultiThroatScales
import AdS5CFT4.Moduli.D3MulticenterADM
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace AdS5CFT4.Moduli.LocalThroatIrrelevant
open Real Filter Set Finset
open scoped Topology BigOperators
/-- Smooth remainder of the original finite harmonic warp at source j. -/
def regularWarp {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)(y:D3Transverse):ℝ:=
 h+∑a∈(univ:Finset (Fin K)).erase j,Q a/‖P j-P a+y‖^4
def breathing {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)(y:D3Transverse):ℝ:=
 log (‖y‖^4*multiWarp h P Q (P j+y)/Q j)/4
def amplitude {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K):ℝ:=
 regularWarp h P Q j 0/(4*Q j)
lemma actual_warp_split {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)(y:D3Transverse)(yn:y≠0):
 multiWarp h P Q (P j+y)=Q j/‖y‖^4+regularWarp h P Q j y:=by
 unfold multiWarp regularWarp
 rw [←sum_erase_add univ (fun a=>Q a/‖P j+y-P a‖^4) (mem_univ j)]
 have E:(∑a∈(univ:Finset (Fin K)).erase j,Q a/‖P j+y-P a‖^4)=
     ∑a∈(univ:Finset (Fin K)).erase j,Q a/‖P j-P a+y‖^4:=by
   apply sum_congr rfl;intro a _
   rw [show P j+y-P a=P j-P a+y by abel]
 rw [E,show P j+y-P j=y by abel];ring
lemma actual_warp_ratio {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)(y:D3Transverse)(yn:y≠0)(qn:Q j≠0):
 ‖y‖^4*multiWarp h P Q (P j+y)/Q j=1+‖y‖^4*regularWarp h P Q j y/Q j:=by
 rw [actual_warp_split h P Q j y yn]
 field_simp [(norm_pos_iff.mpr yn).ne',qn] <;>ring
private lemma finite_cont {ι:Type*}(s:Finset ι)(f:ι→D3Transverse→ℝ)
 (H:∀i∈s,ContinuousAt (f i) 0):ContinuousAt (fun y=>∑i∈s,f i y) 0:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp only [sum_empty];exact continuousAt_const
 | @insert a s ha ih=>
   simp only [sum_insert ha]
   exact (H a (mem_insert_self _ _)).add (ih (fun i hi=>H i (mem_insert_of_mem hi)))
lemma regular_cont {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)(sep:Function.Injective P):
 ContinuousAt (regularWarp h P Q j) 0:=by
 unfold regularWarp
 apply continuousAt_const.add
 change ContinuousAt (fun y:D3Transverse=>∑a∈(univ:Finset (Fin K)).erase j,Q a/‖P j-P a+y‖^4) 0
 apply finite_cont
 intro a ha
 have ne:a≠j:=(mem_erase.mp ha).1
 have d:P j-P a≠0:=sub_ne_zero.mpr (fun E=>ne (sep E).symm)
 fun_prop (disch:=simp [d])
/-- Exact actual angular pullback on a sphere of fixed radius. -/
theorem actual_angular_metric {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)(y u v:D3Transverse)
 (yn:y≠0)(qp:0<Q j)(hp:0<multiWarp h P Q (P j+y)):
 d3MetricPair (multiWarp h P Q (P j+y)) 0 0 (‖y‖•u) (‖y‖•v)=
 sqrt (Q j)*exp (2*breathing h P Q j y)*inner ℝ u v:=by
 let H:=multiWarp h P Q (P j+y)
 let U:=breathing h P Q j y
 have E:exp (4*U)=‖y‖^4*H/Q j:=by
   simp only [U,breathing,H]
   rw [show 4*(log (‖y‖^4*multiWarp h P Q (P j+y)/Q j)/4)=log (‖y‖^4*multiWarp h P Q (P j+y)/Q j) by ring]
   exact exp_log (by positivity)
 have F:sqrt (Q j)*exp (2*U)=‖y‖^2*sqrt H:=by
   symm
   have EE:(exp (2*U))^2=exp (4*U):=by rw [pow_two,←exp_add,show 2*U+2*U=4*U by ring]
   apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
   rw [mul_pow,mul_pow,sq_sqrt hp.le,sq_sqrt qp.le,EE,E]
   field_simp [qp.ne'] <;>ring
 change d3MetricPair H 0 0 (‖y‖•u) (‖y‖•v)=sqrt (Q j)*exp (2*U)*inner ℝ u v
 rw [F]
 simp [d3MetricPair,minkowski4,real_inner_smul_left,real_inner_smul_right] <;>ring
/-- Continuous extension of the log secant at zero. -/
def logSlope:ℝ→ℝ:=Function.update (fun t:ℝ=>log (1+t)/t) 0 1
lemma logSlope_cont:ContinuousAt logSlope 0:=by
 unfold logSlope
 apply continuousAt_update_same.mpr
 have D:HasDerivAt (fun t:ℝ=>log (1+t)) 1 0:=by
   simpa using (((hasDerivAt_id (0:ℝ)).const_add (1:ℝ)).log (by norm_num))
 simpa [div_eq_mul_inv,mul_comm] using D.tendsto_slope_zero
lemma logSlope_formula(t:ℝ):log (1+t)=t*logSlope t:=by
 by_cases ht:t=0
 · simp [ht,logSlope]
 · simp only [logSlope,Function.update_of_ne ht]
   field_simp [ht]
/-- Actual punctured six dimensional limit uniform in all angles. -/
theorem actual_local_breathing_limit {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)
 (sep:Function.Injective P)(qn:Q j≠0):
 Tendsto (fun y=>breathing h P Q j y/‖y‖^4) (𝓝[≠] (0:D3Transverse)) (𝓝 (amplitude h P Q j)):=by
 let B (y:D3Transverse):ℝ:=‖y‖^4*regularWarp h P Q j y/Q j
 have C:ContinuousAt B 0:=by
   unfold B
   exact ((continuous_norm.continuousAt.pow 4).mul (regular_cont h P Q j sep)).div_const _
 have B0:B 0=0:=by simp [B]
 have L:ContinuousAt logSlope (B 0):=by rw [B0];exact logSlope_cont
 have D:ContinuousAt (fun y=>logSlope (B y)*(regularWarp h P Q j y/(4*Q j))) 0:=
   (L.comp C).mul ((regular_cont h P Q j sep).div_const _)
 have T:Tendsto (fun y=>logSlope (B y)*(regularWarp h P Q j y/(4*Q j)))
     (𝓝[≠](0:D3Transverse)) (𝓝 (amplitude h P Q j)):=by
   simpa [B0,logSlope,amplitude] using D.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠](0:D3Transverse)≤𝓝 0)
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin] with y hy
 have yn:y≠0:=hy
 rw [breathing,actual_warp_ratio h P Q j y yn qn]
 change logSlope (B y)*(regularWarp h P Q j y/(4*Q j))=log (1+B y)/4/‖y‖^4
 rw [logSlope_formula (B y)]
 unfold B
 field_simp [qn,(norm_pos_iff.mpr yn).ne'] <;>ring
/-- Leading r^4 term solves the radial mass-32 breathing equation. -/
theorem leading_radial_KG {L r:ℝ}(Ln:L≠0)(rn:r≠0)(c:ℝ):
 deriv (fun s:ℝ=>s^5/L^2*deriv (fun z:ℝ=>c*z^4) s) r/r^3=32/L^2*(c*r^4):=by
 have F:(fun s:ℝ=>s^5/L^2*deriv (fun z:ℝ=>c*z^4) s)=fun s=>4*c/L^2*s^8:=by
   funext s;rw [((hasDerivAt_pow 4 s).const_mul c).deriv];ring
 rw [F,((hasDerivAt_pow 8 r).const_mul (4*c/L^2)).deriv]
 field_simp [Ln,rn] <;>ring
def mass {K:ℕ}(α:ℝ)(P:Fin K→D3Transverse)(j a:Fin K):ℝ:=‖P j-P a‖/stringScale α
/-- Subtract the self throat and asymptotically flat constant independently.
Physical normalization equals the previous selected one-loop inverse mass moment. -/
theorem actual_IR_W_strength {K:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)(h:ℝ)(P:Fin K→D3Transverse)(m:Fin K→ℕ)(j:Fin K)
 (jp:0<m j)(sep:Function.Injective P):
 MulticenterADM.T3 gs α*(4*d3Charge gs α (m j)*amplitude h P (fun a=>d3Charge gs α (m a)) j-h)*(stringScale α)^4/8=
 ∑a∈(univ:Finset (Fin K)).erase j,(m a:ℝ)/(16*π^2*mass α P j a^4):=by
 have E:4*d3Charge gs α (m j)*amplitude h P (fun a=>d3Charge gs α (m a)) j-h=
     ∑a∈(univ:Finset (Fin K)).erase j,d3Charge gs α (m a)/‖P j-P a‖^4:=by
   unfold amplitude regularWarp
   simp only [add_zero]
   field_simp [(d3Charge_positive gp ap jp).ne'] <;>ring
 rw [E,mul_sum,sum_mul,sum_div]
 apply sum_congr rfl;intro a ha
 have d:‖P j-P a‖≠0:=(norm_pos_iff.mpr (sub_ne_zero.mpr (fun e=>(mem_erase.mp ha).1 (sep e).symm))).ne'
 unfold MulticenterADM.T3 d3Charge mass stringScale
 field_simp [gp.ne',ap.ne',d,pi_ne_zero] <;>ring
#print axioms actual_warp_split
#print axioms actual_angular_metric
#print axioms actual_local_breathing_limit
#print axioms leading_radial_KG
#print axioms actual_IR_W_strength
end AdS5CFT4.Moduli.LocalThroatIrrelevant
