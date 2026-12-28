import AdS5CFT4.Localization.SusyRenyiHyperbolic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Smooth charged bolt, actual polar pullback and horizon area
Use the original m=0 charged hyperbolic STU metric, not a planar
black brane. The supplied classical 5d Einstein-frame spatial
metric on the unit H³ slice is h r² times the unit metric, where
h³=P. Local orthonormal H³ frames suffice for the area factor.
Compute the actual proper radius and circumference, not merely
an assigned Hawking temperature.
-/
open Real Filter Set MeasureTheory Matrix
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SusyRenyiBolt
open SusyRenyiHyperbolic

def h(L:ℝ)(w:Weights)(q r:ℝ):ℝ:=exp (log (P L w q r)/3)
theorem h_pos(L:ℝ)(w:Weights)(q r:ℝ):0<h L w q r:=exp_pos _
theorem P_pos{L q r:ℝ}(L0:0<L)(Q:0<q)(w:Weights)(R:rh L w q≤r):0<P L w q r:=by
  unfold P;positivity [harm_pos L0 Q (ax Q w) w R,harm_pos L0 Q (bx Q w) w R,harm_pos L0 Q (cx Q w) w R]
theorem h_cube{L q r:ℝ}(L0:0<L)(Q:0<q)(w:Weights)(R:rh L w q≤r):
    (h L w q r)^3=P L w q r:=by
  unfold h;rw [←exp_natCast_mul];norm_num;rw [show (3:ℝ)*(log (P L w q r)/3)=log (P L w q r) by ring,exp_log (P_pos L0 Q w R)]
theorem h_sqrt{L q r:ℝ}(L0:0<L)(Q:0<q)(w:Weights)(R:rh L w q≤r):
    h L w q r*sqrt (h L w q r)=sqrt (P L w q r):=by
  symm
  apply (sqrt_eq_iff_eq_sq (P_pos L0 Q w R).le (by positivity [h_pos L w q r])).mpr
  rw [mul_pow,sq_sqrt (h_pos L w q r).le,←pow_succ,h_cube L0 Q w R]
theorem radius_density{L q:ℝ}(L0:0<L)(Q:0<q)(w:Weights):
    rh L w q*(h L w q (rh L w q)*sqrt (h L w q (rh L w q)))=L:=by
  rw [h_sqrt L0 Q w le_rfl,horizon_P L0 Q w]
  unfold rh
  rw [sqrt_div (by norm_num : (0:ℝ)≤1),sqrt_one]
  field_simp [(sqrt_pos.mpr (X_pos Q w)).ne']

def br(L:ℝ)(w:Weights)(q s:ℝ):ℝ:=rh L w q+s^2
def bdelta(L:ℝ)(w:Weights)(q s:ℝ):ℝ:=delta L w q (br L w q s)
def F(L:ℝ)(w:Weights)(q s:ℝ):ℝ:=
  (2*rh L w q+s^2)/(rh L w q)^2*poly w q (bdelta L w q s)/(1+bdelta L w q s)^2
theorem br_ge(L:ℝ)(w:Weights)(q s:ℝ):rh L w q≤br L w q s:=by unfold br;linarith [sq_nonneg s]
theorem bdelta_eq {L q:ℝ}(L0:0<L)(Q:0<q)(w:Weights)(s:ℝ):
    bdelta L w q s=s^2*(2*rh L w q+s^2)/(rh L w q)^2:=by
  unfold bdelta br delta;field_simp [(rh_pos L0 Q w).ne'];ring
theorem bdelta_nonneg{L q:ℝ}(L0:0<L)(Q:0<q)(w:Weights)(s:ℝ):0≤bdelta L w q s:=by
  rw [bdelta_eq L0 Q];positivity [rh_pos L0 Q w]
theorem F_pos{L q:ℝ}(L0:0<L)(Q:0<q)(w:Weights)(s:ℝ):0<F L w q s:=by
  unfold F;positivity [rh_pos L0 Q w,bdelta_nonneg L0 Q w s,poly_pos Q (bdelta_nonneg L0 Q w s) w]
theorem F_factor{L q:ℝ}(L0:0<L)(Q:0<q)(w:Weights)(s:ℝ):
    f L w q (br L w q s)=s^2*F L w q s:=by
  rw [exact_factor L0 Q ((rh_pos L0 Q w).trans_le (br_ge L w q s))]
  unfold F
  change bdelta L w q s*poly w q (bdelta L w q s)/(1+bdelta L w q s)^2=_
  nth_rw 1 [bdelta_eq L0 Q]
  ring
theorem F_zero{L q:ℝ}(L0:0<L)(Q:0<q)(w:Weights):F L w q 0=2/(rh L w q*q):=by
  have H:=rh_pos L0 Q w
  have E:bdelta L w q 0=0:=by rw [bdelta_eq L0 Q];ring
  simp [F,E,poly];field_simp [H.ne',Q.ne'] <;>ring

theorem br_cont(L:ℝ)(w:Weights)(q:ℝ):Continuous (br L w q):=continuous_const.add (continuous_id.pow 2)
theorem F_cont{L q:ℝ}(L0:0<L)(Q:0<q)(w:Weights):Continuous (F L w q):=by
  have H:=rh_pos L0 Q w
  have d:Continuous (bdelta L w q):=(((br_cont L w q).pow 2).div_const _).sub continuous_const
  have p:Continuous (fun s:ℝ ↦ poly w q (bdelta L w q s)):=
    (continuous_const.add (d.const_mul _)).add ((d.pow 2).const_mul _)
  exact ((((continuous_id.pow 2).const_add _).div_const _).mul p).div
    ((d.const_add 1).pow 2) (fun s ↦by positivity [bdelta_nonneg L0 Q w s])
theorem h_cont{L q:ℝ}(L0:0<L)(Q:0<q)(w:Weights):Continuous (fun s:ℝ ↦h L w q (br L w q s)):=by
  have E:∀s:ℝ,br L w q s≠0:=fun s ↦((rh_pos L0 Q w).trans_le (br_ge L w q s)).ne'
  have hcH (u:ℝ):Continuous (fun s:ℝ ↦harm L w q u (br L w q s)):=
    (continuous_const.div ((br_cont L w q).pow 2) (fun s ↦pow_ne_zero _ (E s))).const_add _
  have P0:Continuous (fun s:ℝ ↦P L w q (br L w q s)):=(hcH _ |>.mul (hcH _)).mul (hcH _)
  exact continuous_exp.comp ((P0.log (fun s ↦(P_pos L0 Q w (br_ge L w q s)).ne')).div_const 3)

def proper(L:ℝ)(w:Weights)(q s:ℝ):ℝ:=
  ∫t in (0:ℝ)..s,sqrt ((2*t)^2*h L w q (br L w q t)/f L w q (br L w q t))
def circle(L:ℝ)(w:Weights)(q s:ℝ):ℝ:=
  2*π*L*q*sqrt (f L w q (br L w q s))/h L w q (br L w q s)

theorem no_cone{L q:ℝ}(L0:0<L)(Q:0<q)(w:Weights):
    Tendsto (fun s ↦circle L w q s/proper L w q s) (𝓝[>] (0:ℝ)) (𝓝 (2*π)):=by
  have hc:=h_cont L0 Q w
  have fc:=F_cont L0 Q w
  have v:Continuous (fun t:ℝ ↦2*sqrt (h L w q (br L w q t)/F L w q t)):=
    ((hc.div fc (fun s ↦(F_pos L0 Q w s).ne')).sqrt).const_mul 2
  have D:=(intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=0) (v.intervalIntegrable _ _)
    v.aestronglyMeasurable.stronglyMeasurableAtFilter v.continuousAt).tendsto_slope_zero_right
  have T:Tendsto (fun s ↦proper L w q s/s) (𝓝[>] (0:ℝ))
      (𝓝 (2*sqrt (h L w q (rh L w q)/F L w q 0))) := by
    have B:br L w q 0=rh L w q:=by simp [br]
    rw [←B]
    apply D.congr'
    filter_upwards [self_mem_nhdsWithin] with s S
    change 0<s at S
    have E:proper L w q s=∫t in (0:ℝ)..s,2*sqrt (h L w q (br L w q t)/F L w q t):=by
      apply intervalIntegral.integral_congr_Ioo_of_le S.le;intro t T
      dsimp only;rw [F_factor L0 Q w]
      apply (sqrt_eq_iff_eq_sq (by positivity [h_pos L w q (br L w q t),F_pos L0 Q w t])
        (by positivity)).mpr
      simp only [mul_pow,sq_sqrt (show 0≤h L w q (br L w q t)/F L w q t by positivity [h_pos L w q (br L w q t),F_pos L0 Q w t])]
      field_simp [T.1.ne',(F_pos L0 Q w t).ne'] <;>ring
    simp [E,div_eq_inv_mul]
  have C:Tendsto (fun s:ℝ ↦2*π*L*q*sqrt (F L w q s)/h L w q (br L w q s))
      (𝓝[>] (0:ℝ)) (𝓝 (2*π*L*q*sqrt (F L w q 0)/h L w q (rh L w q))) :=by
    have B:br L w q 0=rh L w q:=by simp [br]
    rw [←B]
    exact (((fc.sqrt).const_mul (2*π*L*q)).div hc (fun s ↦(h_pos L w q _).ne')).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have H:=h_pos L w q (rh L w q)
  have F0:=F_pos L0 Q w 0
  have N:2*sqrt (h L w q (rh L w q)/F L w q 0)≠0:=by positivity
  have E:=C.div T N
  have R:2*π*L*q*sqrt (F L w q 0)/h L w q (rh L w q)/
      (2*sqrt (h L w q (rh L w q)/F L w q 0))=2*π:=by
    rw [sqrt_div H.le]
    have S:=sqrt_pos.mpr H
    have J:=sqrt_pos.mpr F0
    have B:=rh_pos L0 Q w
    calc
      _ = π*L*q*(sqrt (F L w q 0))^2/(h L w q (rh L w q)*sqrt (h L w q (rh L w q))) := by
        field_simp [H.ne',S.ne',J.ne'] <;>ring
      _ = 2*π := by
        rw [sq_sqrt F0.le,F_zero L0 Q w]
        nth_rw 1 [←radius_density L0 Q w]
        field_simp [H.ne',S.ne',B.ne',Q.ne'] <;>ring
  rw [R] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  change 0<s at S
  simp only [Pi.div_apply,circle,F_factor L0 Q w,sqrt_mul (sq_nonneg _),sqrt_sq S.le]
  field_simp [S.ne'] <;>ring

#print axioms h_cube
#print axioms no_cone
end AdS5CFT4.Localization.SusyRenyiBolt
