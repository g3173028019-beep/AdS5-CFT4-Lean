import AdS5CFT4.Localization.CommutingShellKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Positive factorization of the measured logarithmic shell kernel
For a logarithmic radius x define the causal profile
f(s−x)=(1−exp(-2 max(s−x,0)))². Two actual profiles' finite overlap
has renormalized limit -K(x,y)-3/4 after subtracting the common
upper cutoff T. This supplies a direct real-space square proof of
conditional negative definiteness for finite signed shell
mixtures, without a Fourier inversion assumption.
-/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CommutingShellOverlap
open CommutingShellKernel

def ep(r:ℝ):ℝ:=exp (-2*r)
def profile(r:ℝ):ℝ:=(1-ep (max r 0))^2
def primitive(a r:ℝ):ℝ:=r-(1+a)*(1-ep r)+(1+4*a+a^2)/4*(1-ep r^2)-
    (a+a^2)/3*(1-ep r^3)+a^2/8*(1-ep r^4)
def overlap(L x y T:ℝ):ℝ:=∫s in L..T,profile (s-x)*profile (s-y)
def ren(a m v:ℝ):ℝ:= -m-(1+a)*(1-v)+(1+4*a+a^2)/4*(1-v^2)-
    (a+a^2)/3*(1-v^3)+a^2/8*(1-v^4)

theorem profile_cont:Continuous profile:=by unfold profile ep;fun_prop
theorem profile_zero {r:ℝ}(R:r≤0):profile r=0:=by simp [profile,max_eq_right R,ep]
theorem profile_pos_chart {r:ℝ}(R:0≤r):profile r=(1-ep r)^2:=by simp [profile,max_eq_left R]
theorem ep_jet(r:ℝ):HasDerivAt ep (-2*ep r) r:=by
  unfold ep;simpa [mul_comm] using (((hasDerivAt_id r).const_mul (-2)).exp)
theorem primitive_jet(a r:ℝ):HasDerivAt (primitive a) ((1-ep r)^2*(1-a*ep r)^2) r:=by
  unfold primitive
  have D:=ep_jet r
  have P1:=((D.const_sub 1).const_mul (1+a))
  have P2:=(((D.pow 2).const_sub 1).const_mul ((1+4*a+a^2)/4))
  have P3:=(((D.pow 3).const_sub 1).const_mul ((a+a^2)/3))
  have P4:=(((D.pow 4).const_sub 1).const_mul (a^2/8))
  apply (((((hasDerivAt_id r).sub P1).add P2).sub P3).add P4).congr_deriv
  ring
theorem primitive_zero(a:ℝ):primitive a 0=0:=by simp [primitive,ep]
theorem factor{x y s:ℝ}(S:max x y≤s):
    profile (s-x)*profile (s-y)=(1-ep (s-max x y))^2*(1-amp x y*ep (s-max x y))^2:=by
  have X:x≤s:=(le_max_left _ _).trans S
  have Y:y≤s:=(le_max_right _ _).trans S
  rw [profile_pos_chart (sub_nonneg.mpr X),profile_pos_chart (sub_nonneg.mpr Y)]
  by_cases H:x≤y
  · rw [max_eq_right H]
    unfold amp ep
    rw [abs_of_nonpos (sub_nonpos.mpr H),←exp_add,show -2*-(x-y)+ -2*(s-y)= -2*(s-x) by ring]
    ring
  · have H':y≤x:=le_of_not_ge H
    rw [max_eq_left H']
    unfold amp ep
    rw [abs_of_nonneg (sub_nonneg.mpr H'),←exp_add,show -2*(x-y)+ -2*(s-x)= -2*(s-y) by ring]

theorem overlap_exact{L x y T:ℝ}(LX:L≤x)(LY:L≤y)(U:max x y≤T):
    overlap L x y T=primitive (amp x y) (T-max x y):=by
  let m:=max x y
  have F:Continuous (fun s:ℝ ↦profile (s-x)*profile (s-y)):=
    (profile_cont.comp (continuous_id.sub continuous_const)).mul (profile_cont.comp (continuous_id.sub continuous_const))
  have H:(∫s in L..m,profile (s-x)*profile (s-y))=0:=by
    rw [intervalIntegral.integral_congr (g:=fun _ ↦(0:ℝ)) (fun s S ↦by
      rw [uIcc_of_le (LX.trans (le_max_left x y))] at S
      have B:s≤x∨s≤y:=le_max_iff.mp (show s≤max x y from S.2)
      rcases B with B|B
      · rw [profile_zero (sub_nonpos.mpr B),zero_mul]
      · rw [profile_zero (sub_nonpos.mpr B),mul_zero])]
    simp
  have P(s:ℝ)(S:s∈uIcc m T):HasDerivAt (fun v ↦primitive (amp x y) (v-m))
      (profile (s-x)*profile (s-y)) s:=by
    rw [uIcc_of_le U] at S
    have E:=factor (show max x y≤s from S.1)
    rw [E]
    apply ((primitive_jet (amp x y) (s-m)).comp s ((hasDerivAt_id s).sub_const m)).congr_deriv
    ring
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt P (F.intervalIntegrable m T)
  unfold overlap
  rw [←intervalIntegral.integral_add_adjacent_intervals (F.intervalIntegrable L m) (F.intervalIntegrable m T),H,E]
  simp [primitive_zero,m]

theorem ep_limit(m:ℝ):Tendsto (fun T:ℝ ↦ep (T-m)) atTop (𝓝 0):=by
  have H:Tendsto (fun T:ℝ ↦ -2*(T-m)) atTop atBot:=by
    apply tendsto_atBot.2;intro b
    filter_upwards [eventually_ge_atTop (m-b/2)] with t T;linarith
  exact tendsto_exp_atBot.comp H
theorem ren_zero(x y:ℝ):ren (amp x y) (max x y) 0= -K x y-3/4:=by
  unfold ren K;ring
theorem actual_overlap_limit{L x y:ℝ}(LX:L≤x)(LY:L≤y):
    Tendsto (fun T:ℝ ↦overlap L x y T-T) atTop (𝓝 (-K x y-3/4)):=by
  have C:Continuous (ren (amp x y) (max x y)):=by unfold ren;fun_prop
  have H:=C.continuousAt.tendsto.comp (ep_limit (max x y))
  rw [ren_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (max x y)] with T U
  rw [overlap_exact LX LY U]
  unfold ren primitive
  dsimp only [Function.comp_apply]
  ring
#print axioms overlap_exact
#print axioms actual_overlap_limit
end AdS5CFT4.Localization.CommutingShellOverlap
