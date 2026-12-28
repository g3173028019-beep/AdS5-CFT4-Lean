import AdS5CFT4.Protected.TenGreenLocalFlat
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
/-! The limiting flat mass-one Green is a genuine nonnegative L¹
kernel over the original ℝ5 volume, of exact mass one. This also
checks the source normalization without a fitted comparison. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Local
open Real MeasureTheory Set

lemma radial_flat{s:ℝ}(hs:0<s):
 s^4*flat s=(1/(8*π^2))*(exp (-s)*s+exp (-s)*s^2):=by
 unfold flat
 field_simp [pi_ne_zero,hs.ne'] <;>ring

lemma moment_integrable(n:ℕ):IntegrableOn (fun s:ℝ=>exp (-s)*s^n) (Ioi 0):=by
 have H:=Real.GammaIntegral_convergent (s:=(n:ℝ)+1) (by positivity)
 apply H.congr
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
 change exp (-s)*s^((n:ℝ)+1-1)=_
 rw [add_sub_cancel_right,Real.rpow_natCast]

lemma moment(n:ℕ):(∫ s:ℝ in Ioi 0,exp (-s)*s^n)=n.factorial:=by
 have H:=Real.Gamma_eq_integral (s:=(n:ℝ)+1) (by positivity)
 rw [show ((n:ℝ)+1)-1=(n:ℝ) by ring] at H
 simp_rw [Real.rpow_natCast] at H
 rw [←H,Real.Gamma_nat_eq_factorial]

lemma radial_integrable:IntegrableOn (fun s:ℝ=>s^4*flat s) (Ioi 0):=by
 have H:=((moment_integrable 1).add (moment_integrable 2)).const_mul (1/(8*π^2))
 apply H.congr
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
 simpa using (radial_flat hs).symm

theorem true_flat_mass:
 Integrable (fun v:V5=>flat ‖v‖) ∧ (∫ v:V5,flat ‖v‖)=1:=by
 have fdim:Module.finrank ℝ V5=5:=by simp [V5]
 have H:5*(volume:Measure V5).real (Metric.ball 0 1)=sphere4Area:=by
   rw [sphere4Area,Measure.toSphere_real_apply_univ,fdim];norm_num
 constructor
 · rw [integrable_fun_norm_addHaar volume,fdim]
   simpa [smul_eq_mul] using radial_integrable
 · rw [integral_fun_norm_addHaar volume,fdim]
   simp only [Nat.reduceSub,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
   rw [←mul_assoc,H,true_area]
   have E:(∫ s:ℝ in Ioi 0,s^4*flat s)=
      (1/(8*π^2))*(∫ s:ℝ in Ioi 0,exp (-s)*s+exp (-s)*s^2):=by
     rw [←integral_const_mul]
     apply setIntegral_congr_fun measurableSet_Ioi
     intro s hs
     exact radial_flat hs
   rw [E,integral_add (by simpa [IntegrableOn] using moment_integrable 1) (moment_integrable 2)]
   rw [show (∫ s:ℝ in Ioi 0,exp (-s)*s)=1 by simpa using moment 1,moment 2]
   norm_num
   field_simp [pi_ne_zero]

#print axioms true_flat_mass
end AdS5CFT4.Protected.TenGreen.Local
