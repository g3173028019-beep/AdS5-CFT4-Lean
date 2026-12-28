import AdS5CFT4.Gauge.CenterWallAction
import AdS5CFT4.Gauge.CenterWallPhysical
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Both halves of the actual smooth-profile gradient solution, equal
center first derivatives and exact whole-axis action.  Scope is the
single straight Cartan path, not all paths in SU(N) holonomy space. -/
noncomputable section
namespace AdS5CFT4.Gauge.CenterWall
open Real Set Filter MeasureTheory
open scoped Topology

theorem left_deriv {c z:ℝ} (hc:0<c) (hz:z<0) :
    HasDerivAt (whole c) (c*tail c (-z)*slope (tail c (-z))) z := by
  have a:=(actual_first_order (x:=-z) hc (neg_nonneg.mpr hz.le)).comp z (hasDerivAt_neg z)
  have E : whole c =ᶠ[𝓝 z] (tail c ∘ Neg.neg):=(eventually_lt_nhds hz).mono fun y hy=>by simp [whole,hy.le]
  apply (a.congr_of_eventuallyEq E).congr_deriv
  ring

theorem right_deriv {c z:ℝ} (hc:0<c) (hz:0<z) :
    HasDerivAt (whole c) (c*tail c z*slope (tail c z)) z := by
  have a:=(actual_first_order hc hz.le).const_sub 1
  have E : whole c =ᶠ[𝓝 z] (fun y=>1-tail c y):=(eventually_gt_nhds hz).mono fun y hy=>by simp [whole,not_le.mpr hy]
  apply (a.congr_of_eventuallyEq E).congr_deriv
  ring

theorem profile_reflect {q:ℝ} (hq:q≤1/2) : profile (1-q)=P q := by
  unfold profile
  by_cases h:1-q≤1/2
  · rw [if_pos h,show q=1/2 by linarith]
    norm_num
  · rw [if_neg h]
    congr 1 <;> ring

def actionDensity (A B c z:ℝ) : ℝ :=
  A*(deriv (whole c) z)^2+B*profile (whole c z)

theorem half_relation {A B c t:ℝ} (hAc:A*c^2=B) (h:t≤3/4) :
    A*(c*t*slope t)^2+B*P t=2*B*t^2*slope t^2 := by
  have H:slope t^2=3/2-2*t:=sq_sqrt (by linarith)
  unfold P
  rw [show (c*t*slope t)^2=c^2*t^2*slope t^2 by ring,H]
  linear_combination (norm:=ring_nf) t^2*(3/2-2*t)*hAc

theorem actual_density {A B c:ℝ} (hc:0<c) (hAc:A*c^2=B) (z:ℝ) :
    actionDensity A B c z=halfEnergy B c |z| := by
  unfold actionDensity halfEnergy
  rcases lt_trichotomy z 0 with h|h|h
  · rw [(left_deriv hc h).deriv,abs_of_neg h]
    have range:tail c (-z)≤1/2:=(tail_range hc (by linarith)).2
    rw [whole,if_pos h.le,profile,if_pos range]
    exact half_relation hAc (by linarith)
  · subst z
    rw [(glued_center hc).deriv,whole_center,abs_zero,tail_center,profile,if_pos (by norm_num)]
    have H:slope (1/2)=sqrt (1/2):=by unfold slope;norm_num
    rw [←H,show c/2*slope (1/2)=c*(1/2)*slope (1/2) by ring]
    exact half_relation hAc (by norm_num)
  · rw [(right_deriv hc h).deriv,abs_of_pos h,whole,if_neg (not_le.mpr h),
      profile_reflect (tail_range hc h.le).2]
    exact half_relation hAc (by linarith [(tail_range hc h.le).2])

theorem exact_total {A B c:ℝ} (hB:0<B) (hc:0<c) (hAc:A*c^2=B) :
    (∫ z:ℝ,actionDensity A B c z) = (4*B/c)*(primitive (1/2)-primitive 0) := by
  simp_rw [actual_density hc hAc]
  rw [integral_comp_abs,half_integral hB hc]
  ring

theorem physical_scale {T lam:ℝ} (hT:0<T) (hl:0<lam) {k l:ℕ} (hk:0<k) (hll:0<l) :
    kinetic T lam k l*(2*T*sqrt (lam/3))^2 = potential T k l := by
  unfold kinetic potential
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
  field_simp
  ring

theorem actual_weak_tension {T lam:ℝ} (hT:0<T) (hl:0<lam)
    {k l:ℕ} (hk:0<k) (hll:0<l) :
    (∫ z:ℝ,actionDensity (kinetic T lam k l) (potential T k l) (2*T*sqrt (lam/3)) z)
    = 8*π^2*T^2*k*l*(3*sqrt 3-2)/(5*sqrt (6*lam)) := by
  rw [exact_total (by unfold potential;positivity) (by positivity) (physical_scale hT hl hk hll),
      primitive_jump,potential,sqrt_div hl.le,
      sqrt_mul (by norm_num:0≤(6:ℝ)),show (6:ℝ)=2*3 by norm_num,sqrt_mul (by norm_num:0≤(2:ℝ))]
  have H:=sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have ne:=sqrt_ne_zero'.mpr hl
  have s3:=sqrt_ne_zero'.mpr (show (0:ℝ)<3 by norm_num)
  have s2:=sqrt_ne_zero'.mpr (show (0:ℝ)<2 by norm_num)
  field_simp
  have H3 : sqrt 3^3=3*sqrt 3:=by rw [pow_succ,H]
  ring_nf
  simp only [H,H3]
  ring

#print axioms actual_density
#print axioms exact_total
#print axioms actual_weak_tension
end AdS5CFT4.Gauge.CenterWall
