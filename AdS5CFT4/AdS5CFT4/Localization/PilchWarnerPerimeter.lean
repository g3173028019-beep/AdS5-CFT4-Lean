import AdS5CFT4.Localization.PilchWarnerString
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Actual finite-cutoff PW mass perimeter
The selected original straight F1 has density M/(c²−1)^(3/2).
Integrate from genuine UV c>1 to finite IR c=C, then take
C→∞. Subtract the standard UV quark mass counterterm (per unit
length √λ/(2π ε), c_ε=1+(εM)^2/2). The remainder is finite, not
a formal integral evaluated through the singular c=1 endpoint.
The map between this ε and the asymptotic AdS radius is the
physical coordinate convention of 1301.1597 Eq. (3.9).
-/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.PilchWarnerPerimeter
open PilchWarnerString

def F(c:ℝ):ℝ:=c/sqrt (gap c)
def cutoff(M e:ℝ):ℝ:=1+(M*e)^2/2
def fullArea(M a b:ℝ):ℝ:=∫c in a..b,physical M c 0
def action(M lam a b:ℝ):ℝ:=sqrt lam/(2*π)*fullArea M a b

theorem jet {c:ℝ}(C:1<c):
    HasDerivAt F (-1/(gap c*sqrt (gap c))) c:=by
  have G:=gap_pos C
  have H:HasDerivAt gap (2*c) c:=by unfold gap;simpa using ((hasDerivAt_id c).pow 2).sub_const 1
  have Q:HasDerivAt (fun t ↦sqrt (gap t)) (1/(2*sqrt (gap c))*(2*c)) c:=
    (Real.hasDerivAt_sqrt G.ne').comp c H
  unfold F
  apply ((hasDerivAt_id c).fun_div Q (sqrt_pos.2 G).ne').congr_deriv
  simp only [id_eq]
  have S:=sqrt_pos.2 G
  field_simp [G.ne',S.ne'] 
  rw [sq_sqrt G.le]
  unfold gap
  ring

theorem finite_area {M a b:ℝ}(M0:0<M)(A:1<a)(AB:a≤b):
    fullArea M a b=M*(F a-F b):=by
  rw [fullArea]
  have C (t:ℝ)(T:t∈uIcc a b):1<t:=by
    rw [uIcc_of_le AB] at T;exact A.trans_le T.1
  have E:EqOn (fun c ↦physical M c 0) (fun c ↦straight M c) (uIcc a b):=
    fun c H ↦straight_density M0 (C c H)
  rw [intervalIntegral.integral_congr E]
  have D (t:ℝ)(T:t∈uIcc a b):HasDerivAt (fun c ↦ -M*F c) (straight M t) t:=by
    apply ((jet (C t T)).const_mul (-M)).congr_deriv
    unfold straight;ring
  have I:IntervalIntegrable (straight M) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    intro c H
    have G:=gap_pos (C c H)
    unfold straight gap at *
    fun_prop (disch:=positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D I]
  ring

theorem ir:Tendsto F atTop (𝓝 1):=by
  have X:Tendsto (fun c:ℝ ↦c⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have L:Tendsto (fun c:ℝ ↦(sqrt (1-(c⁻¹)^2))⁻¹) atTop (𝓝 1):=by
    have H:=((tendsto_const_nhds (x:=(1:ℝ))).sub (X.pow 2)).sqrt.inv₀ (by norm_num)
    simpa using H
  apply L.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with c C
  have P:0<c:=by linarith
  have G:=gap_pos C
  have R:0<1-(c⁻¹)^2:=by
    rw [show 1-(c⁻¹)^2=gap c/c^2 by unfold gap;field_simp [P.ne'] <;>ring]
    positivity
  have E:sqrt (gap c)=c*sqrt (1-c⁻¹^2):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt G.le,mul_pow,sq_sqrt R.le]
    unfold gap;field_simp [P.ne'] <;>ring
  unfold F;rw [E];field_simp [P.ne',(sqrt_pos.2 R).ne']

theorem ir_area {M a:ℝ}(M0:0<M)(A:1<a):
    Tendsto (fullArea M a) atTop (𝓝 (M*(F a-1))):=by
  apply ((tendsto_const_nhds.sub ir).const_mul M).congr'
  filter_upwards [eventually_ge_atTop a] with b B
  exact (finite_area M0 A B).symm

theorem uv_gap(M e:ℝ):gap (cutoff M e)=(M*e)^2*(1+(M*e)^2/4):=by
  unfold gap cutoff;ring

theorem uv_difference {M e:ℝ}(M0:0<M)(E:0<e):
    M*F (cutoff M e)-1/e=
      M^2*e*(3/4+(M*e)^2/4)/
        (sqrt (1+(M*e)^2/4)*(1+(M*e)^2/2+sqrt (1+(M*e)^2/4))):=by
  let H:=1+(M*e)^2/4
  have H0:0<H:=by dsimp [H];positivity
  have S:0<sqrt H:=sqrt_pos.2 H0
  have Q:sqrt (gap (cutoff M e))=M*e*sqrt H:=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [uv_gap,sq_sqrt (by positivity)]
    rw [mul_pow,mul_pow,sq_sqrt H0.le]
    dsimp [H];ring
  have D:0<1+(M*e)^2/2+sqrt H:=by positivity
  unfold F
  rw [Q]
  change M*(cutoff M e/(M*e*sqrt H))-1/e=
    M^2*e*(3/4+(M*e)^2/4)/(sqrt H*(1+(M*e)^2/2+sqrt H))
  unfold cutoff
  field_simp [M0.ne',E.ne',S.ne',D.ne']
  ring_nf
  rw [sq_sqrt H0.le]
  dsimp [H]
  ring

theorem uv_limit {M:ℝ}(M0:0<M):
    Tendsto (fun e ↦ M*F (cutoff M e)-1/e) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  let f(e:ℝ):ℝ:=M^2*e*(3/4+(M*e)^2/4)/
        (sqrt (1+(M*e)^2/4)*(1+(M*e)^2/2+sqrt (1+(M*e)^2/4)))
  have H:ContinuousAt f 0:=by dsimp [f];fun_prop (disch:=norm_num)
  have Z:f 0=0:=by simp [f]
  apply (Z ▸ H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).congr'
  filter_upwards [self_mem_nhdsWithin] with e E
  exact (uv_difference M0 E.out).symm

theorem physical_limits {M:ℝ}(M0:0<M)(lam:ℝ):
    (∀e>0,Tendsto (action M lam (cutoff M e)) atTop
      (𝓝 (sqrt lam/(2*π)*M*(F (cutoff M e)-1)))) ∧
    Tendsto (fun e ↦sqrt lam/(2*π)*M*(F (cutoff M e)-1)-sqrt lam/(2*π*e))
      (𝓝[>] (0:ℝ)) (𝓝 (-sqrt lam/(2*π)*M)):=by
  constructor
  · intro e E
    have C:1<cutoff M e:=by unfold cutoff;exact lt_add_of_pos_right _ (div_pos (sq_pos_of_pos (mul_pos M0 E)) (by norm_num))
    unfold action
    convert (ir_area M0 C).const_mul (sqrt lam/(2*π)) using 1 <;>ring
  · have L:=((uv_limit M0).sub_const M).const_mul (sqrt lam/(2*π))
    simp only [zero_sub] at L
    apply (show Tendsto (fun e ↦sqrt lam/(2*π)*(M*F (cutoff M e)-1/e-M))
        (𝓝[>] (0:ℝ)) (𝓝 (-sqrt lam/(2*π)*M)) by convert L using 1 <;>ring).congr'
    filter_upwards [self_mem_nhdsWithin] with e E
    have E0:0<e:=E.out
    field_simp [E0.ne',Real.pi_ne_zero] <;>ring

#print axioms finite_area
#print axioms ir_area
#print axioms uv_limit
#print axioms physical_limits
end AdS5CFT4.Localization.PilchWarnerPerimeter
