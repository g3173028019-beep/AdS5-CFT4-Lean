import AdS5CFT4.Perturbative.TimelikeWilsonCusp
import AdS5CFT4.Localization.DefectResponse
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # From a finite-angle gauge exchange to the BPS and lightlike cusp regimes

The previously integrated cusp has two independent physical angles. At small
geometric rapidity β and internal angle θ=kβ the quadratic response is
gYM² C_F(1+k²)/(8π²). For θ=0 this agrees with the independently localized
circle response at every finite SU(N). At large rapidity, every fixed internal
angle drops out; the slope is twice the earlier two-light-ray double-log
coefficient. Neither endpoint assumes the all-coupling defect Ward identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp.Timelike
open Real Filter Set
open scoped Topology Interval
set_option linter.unusedSimpArgs false

def wedge (g cr β θ ep lp R : ℝ) :=∫ x in 0..R,∫ a in ep..lp,exchange g cr β θ a (a*x)*a
theorem cutoff_wedge {ep lp : ℝ} (P : 0<ep) (L : 0<lp) (g cr β θ R : ℝ) :
    wedge g cr β θ ep lp R=g*cr/(4*π^2)*log (lp/ep)*angleCut β θ R :=by
  have E (x : ℝ) : (∫ a in ep..lp,exchange g cr β θ a (a*x)*a) =
      g*cr/(4*π^2)*log (lp/ep)*angular β θ x :=by
    calc _ = ∫ a in ep..lp,g*cr/(4*π^2)*a⁻¹*angular β θ x :=by
             apply intervalIntegral.integral_congr;intro a ha
             exact ray_jacobian (ne_of_mem_of_not_mem ha (notMem_uIcc_of_lt P L)) ..
         _ = _ :=by rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_inv_of_pos P L]
  simp only [wedge,E,angleCut,intervalIntegral.integral_const_mul]

theorem half_angle (β θ : ℝ) :
    cosh β-cos θ=2*((sinh (β/2))^2+(sin (θ/2))^2) :=by
  have a:=Real.cosh_two_mul (β/2)
  have b:=Real.cos_two_mul (θ/2)
  rw [show 2*(β/2)=β by ring] at a
  rw [show 2*(θ/2)=θ by ring] at b
  linear_combination a-b+(Real.cosh_sq_sub_sinh_sq (β/2))-2*(Real.sin_sq_add_cos_sq (θ/2))

theorem slope_pos (f : ℝ→ℝ) {a : ℝ} (h : HasDerivAt f a 0) (z : f 0=0) :
    Tendsto (fun x=>f x/x) (𝓝[>] (0:ℝ)) (𝓝 a) :=by
  simpa only [zero_add,z,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using h.tendsto_slope_zero_right

theorem small_angles (g cr k : ℝ) :
    Tendsto (fun β=>gamma1 g cr β (k*β)/β^2) (𝓝[>] (0:ℝ)) (𝓝 (g*cr/(8*π^2)*(1+k^2))) :=by
  have hs : HasDerivAt (fun t : ℝ=>sinh (t/2)) (1/2) 0:=by
    convert ((hasDerivAt_id' (0:ℝ)).div_const 2).sinh using 1;simp
  have ht : HasDerivAt (fun t : ℝ=>sin (k*t/2)) (k/2) 0:=by
    convert (((hasDerivAt_id' (0:ℝ)).const_mul k).div_const 2).sin using 1;simp
  have A:=slope_pos _ hs (by simp)
  have B:=slope_pos _ ht (by simp)
  have S :=slope_pos _ (show HasDerivAt Real.sinh 1 0 by simpa using Real.hasDerivAt_sinh 0) Real.sinh_zero
  have H:=(((A.pow 2).add (B.pow 2)).div S one_ne_zero).const_mul (g*cr/(4*π^2)*2)
  rw [show (g*cr/(4*π^2)*2)*(((1/2)^2+(k/2)^2)/1)=g*cr/(8*π^2)*(1+k^2) by ring] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with x X
  have pos : 0<x:=X
  unfold gamma1;rw [half_angle];dsimp only [Pi.div_apply,Pi.add_apply,Pi.pow_apply]
  field_simp [pos.ne',(Real.sinh_pos_iff.2 pos).ne'] <;>ring

theorem angle_large (g cr θ : ℝ) :
    Tendsto (fun β=>gamma1 g cr β θ/β) atTop (𝓝 (g*cr/(4*π^2))) :=by
  have h:=Real.tendsto_exp_neg_atTop_nhds_zero
  have u:=((tendsto_const_nhds (x:=(1:ℝ))).add (h.pow 2)).sub ((h.const_mul (2*cos θ)))
  have d:= (tendsto_const_nhds (x:=(1:ℝ))).sub (h.pow 2)
  have ds : (1:ℝ)-0^2≠0:=by norm_num
  have H:=(u.div d ds).const_mul (g*cr/(4*π^2))
  norm_num at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  try dsimp only [Pi.sub_apply,Pi.div_apply,Pi.add_apply,Pi.pow_apply]
  have e :=Real.exp_pos x
  have hE : 1<exp x:=by simpa using (Real.exp_lt_exp.2 X)
  have hn : 1-(exp (-x))^2≠0:=by
    have : 0<exp (-x) ∧ exp (-x)<1:=⟨Real.exp_pos _,by simpa using (Real.exp_lt_exp.2 (neg_neg_of_pos X))⟩
    nlinarith
  unfold gamma1
  field_simp [hn,(Real.sinh_pos_iff.2 X).ne',X.ne']
  rw [Real.cosh_eq,Real.sinh_eq,Real.exp_neg];field_simp [e.ne'] <;>ring

theorem nearBPS_localization {N : ℕ} (hN : 0<N) :
    Tendsto (fun β=>gamma1 (1/(N:ℝ)) (Cf N) β 0/β^2) (𝓝[>] (0:ℝ)) (𝓝 ((1-1/(N:ℝ)^2)/(16*π^2))) ∧
    Tendsto (fun lam=>AdS5CFT4.Localization.circleResponse (AdS5CFT4.Localization.circleSU N) lam/lam)
      (𝓝[>] (0:ℝ)) (𝓝 ((1-1/(N:ℝ)^2)/(16*π^2))) :=by
  refine ⟨?_,AdS5CFT4.Localization.weak_responseSU hN⟩
  have n : (N:ℝ)≠0:=by exact_mod_cast hN.ne'
  have h:=small_angles (1/(N:ℝ)) (Cf N) 0
  simp only [zero_mul,zero_pow (by decide : 2≠0),add_zero,mul_one] at h
  rwa [show 1/(N:ℝ)*Cf N/(8*π^2)=(1-1/(N:ℝ)^2)/(16*π^2) by unfold Cf;field_simp [n];ring] at h

end AdS5CFT4.Perturbative.NullCusp.Timelike
#print axioms AdS5CFT4.Perturbative.NullCusp.Timelike.small_angles
#print axioms AdS5CFT4.Perturbative.NullCusp.Timelike.angle_large
#print axioms AdS5CFT4.Perturbative.NullCusp.Timelike.nearBPS_localization
