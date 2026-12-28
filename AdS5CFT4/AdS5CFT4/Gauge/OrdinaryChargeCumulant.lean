import AdS5CFT4.Gauge.OrdinaryChargeMoments
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.Abs
/-! Genuine first and second derivatives of the ordinary charged
moments, and failure of the third derivative at zero holonomy
for free conformal scalars on noncompact H³. No finite-angle
analytic continuation to real chemical potential is asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.OrdinaryCharge
open Real Set Filter
open scoped Topology

theorem absCube_jet(x:ℝ):HasDerivAt (fun t:ℝ=>|t|^3) (3 * |x| * x) x:=by
  have H:=hasDerivAt_abs_rpow x (p:=3) (by norm_num)
  convert H using 1
  · funext t;rw [←Real.rpow_natCast (|t|) 3];rfl
  · norm_num
theorem signedAbs_jet(x:ℝ):HasDerivAt (fun t:ℝ=>t*|t|) (2*|x|) x:=by
  rcases lt_trichotomy 0 x with hp|rfl|hn
  · have J:=hasDerivAt_pow 2 x
    have E:(fun t:ℝ=>t*|t|)=ᶠ[𝓝 x] (fun t=>t^2):=by
      filter_upwards [eventually_gt_nhds hp] with t ht
      rw [abs_of_pos ht];ring
    apply (J.congr_of_eventuallyEq E).congr_deriv
    rw [abs_of_pos hp];norm_num
  · norm_num
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have J:Tendsto (fun t:ℝ=>|t|) (𝓝[≠] 0) (𝓝 0):=by
      simpa using (continuous_abs.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    apply J.congr'
    filter_upwards [self_mem_nhdsWithin (s:=({0}:Set ℝ)ᶜ)] with t ht
    have N:t≠0:=by simpa using ht
    simp [smul_eq_mul,N]
  · have J:=(hasDerivAt_pow 2 x).neg
    have E:(fun t:ℝ=>t*|t|)=ᶠ[𝓝 x] (fun t=> -t^2):=by
      filter_upwards [eventually_lt_nhds hn] with t ht
      rw [abs_of_neg ht];ring
    apply (J.congr_of_eventuallyEq E).congr_deriv
    rw [abs_of_neg hn];norm_num

def A(q:ℝ):ℝ:=(q^2+1)/(8*π*q^3)
def B(q:ℝ):ℝ:=1/(6*π*q^3)
def coef4(q:ℝ):ℝ:=1/(16*π*q^3)
def first(q ν:ℝ):ℝ:= -2*A q*ν+3*B q*ν*|ν|-4*coef4 q*ν^3
def second(q ν:ℝ):ℝ:= -2*A q+6*B q*|ν|-12*coef4 q*ν^2

theorem actual_branch_jet(q ν:ℝ):
    HasDerivAt (branch q) (first q ν) ν∧
    HasDerivAt (first q) (second q ν) ν:=by
  have E:(branch q)=(fun x=> -(A q)*x^2+B q*|x|^3-coef4 q*x^4):=by
    funext x;unfold branch A B coef4;ring
  constructor
  · rw [E]
    have J:=(((hasDerivAt_pow 2 ν).const_mul (-(A q))).add
        ((absCube_jet ν).const_mul (B q))).sub
        ((hasDerivAt_pow 4 ν).const_mul (coef4 q))
    apply J.congr_deriv
    unfold first;norm_num;ring
  · have J:=(((hasDerivAt_id' ν).const_mul (-2*A q)).add
        ((signedAbs_jet ν).const_mul (3*B q))).sub
        ((hasDerivAt_pow 3 ν).const_mul (4*coef4 q))
    convert J using 1
    · funext t;unfold first;simp only [Pi.add_apply,Pi.sub_apply];ring
    · unfold second;norm_num;ring

theorem actual_charged_derivatives {q ν:ℝ}(hq:0<q)(hν:|ν|<1):
    HasDerivAt (chargedLog q) (first q ν) ν∧
    HasDerivAt (deriv (chargedLog q)) (second q ν) ν:=by
  have N:∀ᶠ t in 𝓝 ν,|t|<1:=(continuous_abs.continuousAt.eventually_lt continuousAt_const hν)
  have E:chargedLog q=ᶠ[𝓝 ν] branch q:=by
    filter_upwards [N] with t ht;exact actual_charge_log hq ht.le
  have D:(deriv (chargedLog q))=ᶠ[𝓝 ν] first q:=by
    filter_upwards [N] with t ht
    have J:chargedLog q=ᶠ[𝓝 t] branch q:=by
      filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const ht] with x hx
      exact actual_charge_log hq hx.le
    rw [J.deriv_eq,(actual_branch_jet q t).1.deriv]
  exact ⟨(actual_branch_jet q ν).1.congr_of_eventuallyEq E,
    (actual_branch_jet q ν).2.congr_of_eventuallyEq D⟩

theorem actual_second_at_zero {q:ℝ}(hq:0<q):
    deriv (deriv (chargedLog q)) 0= -(q^2+1)/(4*π*q^3):=by
  rw [(actual_charged_derivatives hq (by norm_num)).2.deriv]
  unfold second A;norm_num;ring

theorem genuine_nonanalytic {q:ℝ}(hq:0<q):
    ¬DifferentiableAt ℝ (deriv (deriv (chargedLog q))) 0:=by
  intro H
  have D:deriv (deriv (chargedLog q))=ᶠ[𝓝 (0:ℝ)] second q:=by
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const
      (by norm_num:|(0:ℝ)|<1)] with x hx
    exact (actual_charged_derivatives hq hx).2.deriv
  have K:DifferentiableAt ℝ (second q) 0:=H.congr_of_eventuallyEq D.symm
  have M:6*B q≠0:=by unfold B;positivity
  have P:DifferentiableAt ℝ (fun x:ℝ=> (second q x+2*A q+12*coef4 q*x^2)/(6*B q)) 0:=by
    have F:DifferentiableAt ℝ (fun x:ℝ=>12*coef4 q*x^2) 0:=by fun_prop
    exact ((K.add (differentiableAt_const _)).add F).div_const _
  have E:(fun x:ℝ=> (second q x+2*A q+12*coef4 q*x^2)/(6*B q))=abs:=by
    funext x;unfold second;have b:B q≠0:=by unfold B;positivity
    field_simp [b];ring
  rw [E] at P
  exact not_differentiableAt_abs_zero P

def unitMoment(d q θ:ℝ):ℝ:=d*chargedLog q (θ/(2*π))
def scaledBranch(d q θ:ℝ):ℝ:=d*branch q (θ/(2*π))
def scaledFirst(d q θ:ℝ):ℝ:=d*first q (θ/(2*π))/(2*π)
theorem scale_jet(θ:ℝ):HasDerivAt (fun t:ℝ=>t/(2*π)) (1/(2*π)) θ:=by
  simpa using (hasDerivAt_id' θ).div_const (2*π)
theorem scaled_branch_jet(d q θ:ℝ):
    HasDerivAt (scaledBranch d q) (scaledFirst d q θ) θ:=by
  have J:=(((actual_branch_jet q (θ/(2*π))).1.comp θ (scale_jet θ)).const_mul d)
  apply J.congr_deriv
  unfold scaledFirst;ring
theorem scaled_first_jet(d q θ:ℝ):
    HasDerivAt (scaledFirst d q) (d*second q (θ/(2*π))/(2*π)^2) θ:=by
  have J:=((((actual_branch_jet q (θ/(2*π))).2.comp θ (scale_jet θ)).const_mul d).div_const (2*π))
  apply J.congr_deriv
  ring
theorem local_scaled_branch {q θ:ℝ}(hq:0<q)(hθ:|θ/(2*π)|<1)(d:ℝ):
    unitMoment d q=ᶠ[𝓝 θ] scaledBranch d q:=by
  have C:ContinuousAt (fun t:ℝ=>|t/(2*π)|) θ:=by fun_prop
  filter_upwards [C.eventually_lt continuousAt_const hθ] with t H
  unfold unitMoment scaledBranch
  rw [actual_charge_log hq H.le]
theorem physical_variance {q:ℝ}(hq:0<q)(d:ℝ):
    deriv (deriv (unitMoment d q)) 0= -d*(q^2+1)/(16*π^3*q^3):=by
  have C:ContinuousAt (fun t:ℝ=>|t/(2*π)|) 0:=by fun_prop
  have N:∀ᶠ θ in 𝓝 (0:ℝ),|θ/(2*π)|<1:=C.eventually_lt continuousAt_const (by norm_num)
  have D:deriv (unitMoment d q)=ᶠ[𝓝 (0:ℝ)] scaledFirst d q:=by
    filter_upwards [N] with θ H
    rw [(local_scaled_branch hq H d).deriv_eq,(scaled_branch_jet d q θ).deriv]
  rw [D.deriv_eq,(scaled_first_jet d q 0).deriv]
  unfold second A;norm_num
  field_simp [hq.ne',pi_ne_zero];ring
theorem actual_Rindler_variance(d:ℝ):
    -(deriv (deriv (unitMoment d 1)) 0)=d/(8*π^3):=by
  rw [physical_variance (by norm_num)]
  norm_num;ring
#print axioms actual_charged_derivatives
#print axioms genuine_nonanalytic
#print axioms actual_Rindler_variance
end AdS5CFT4.Gauge.OrdinaryCharge
