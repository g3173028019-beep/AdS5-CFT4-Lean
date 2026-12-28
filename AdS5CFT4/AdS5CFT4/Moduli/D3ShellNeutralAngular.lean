import AdS5CFT4.Moduli.D3ShellNeutralMoment
import AdS5CFT4.Moduli.CoulombThresholdPhase
/-! Exact angular-to-invariant-mass change of variables for the
previously measured normalized neutral W-pair spectral density. -/
noncomputable section
namespace AdS5CFT4.Moduli.ShellNeutral
open MeasureTheory Real Set Filter CoulombThreshold
open scoped Interval Topology

def massCoord(v θ:ℝ):ℝ:=2*v*sin (θ/2)
def massJac(v m:ℝ):ℝ:=m^4/v^5*(sqrt (1-(m/(2*v))^2))^3

def angularSpectrum(v a:ℝ):ℝ:=
 (8/(3*π))*∫θ in (0:ℝ)..π,sin θ^4*threshold (massCoord v θ) (4*a^2)

theorem threshold_sqrt {a:ℝ}(ap:0<a)(m:ℝ):
 threshold m (4*a^2)=sqrt (1-(m/a)^2)/(16*π^2):=by
 unfold threshold
 have E:4*m^2/(4*a^2)=(m/a)^2:=by field_simp [ap.ne'] <;> ring
 rw [E]
 split_ifs with h
 · rfl
 · have S:1-(m/a)^2≤0:=by
    rw [div_pow,sub_nonpos,le_div_iff₀ (sq_pos_of_pos ap)]
    linarith
   rw [sqrt_eq_zero_of_nonpos S,zero_div]

theorem actual_mass_jet(v θ:ℝ):
 HasDerivAt (massCoord v) (v*cos (θ/2)) θ:=by
 have J:=((Real.hasDerivAt_sin (θ/2)).comp θ ((hasDerivAt_id θ).div_const 2)).const_mul (2*v)
 convert J using 1
 · rfl
 · simp;ring

theorem actual_mass_jac {v θ:ℝ}(vp:0<v)(h:θ∈Icc (0:ℝ) π):
 massJac v (massCoord v θ)*(v*cos (θ/2))=sin θ^4:=by
 have C:0≤cos (θ/2):=Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1,Real.pi_pos],by linarith [h.2]⟩
 have hR:(massCoord v θ)/(2*v)=sin (θ/2):=by unfold massCoord;field_simp [vp.ne']
 have S:sqrt (1-sin (θ/2)^2)=cos (θ/2):=by
  rw [show 1-sin (θ/2)^2=cos (θ/2)^2 by nlinarith [sin_sq_add_cos_sq (θ/2)],sqrt_sq C]
 rw [massJac,hR,S]
 unfold massCoord
 rw [show θ=2*(θ/2) by ring,sin_two_mul]
 -- The half-angle on the LHS is unchanged after simplification.
 rw [show 2*(θ/2)/2=θ/2 by ring]
 field_simp [vp.ne'] <;> ring

theorem actual_mass_spectrum {v a:ℝ}(vp:0<v)(ap:0<a):
 angularSpectrum v a=(8/(3*π))*∫m in (0:ℝ)..(2*v),massJac v m*threshold m (4*a^2):=by
 have E:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
  (f:=massCoord v) (f':=fun θ=>v*cos (θ/2))
  (g:=fun m=>massJac v m*threshold m (4*a^2)) (a:=0) (b:=π)
  (by unfold massCoord;fun_prop)
  (fun θ _=>actual_mass_jet v θ)
  (fun θ ht=>by
    simp only [min_eq_left Real.pi_pos.le,max_eq_right Real.pi_pos.le] at ht
    exact mul_nonneg vp.le (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [ht.1,Real.pi_pos],by linarith [ht.2]⟩))
 have P:massCoord v 0=0:=by simp [massCoord]
 have Q:massCoord v π=2*v:=by simp [massCoord]
 rw [P,Q] at E
 unfold angularSpectrum
 congr 1
 rw [←E]
 apply intervalIntegral.integral_congr
 intro θ ht
 rw [uIcc_of_le Real.pi_pos.le] at ht
 simp only [Function.comp_apply]
 rw [mul_right_comm,actual_mass_jac vp ht]

theorem scaled_actual_spectrum {v a:ℝ}(vp:0<v)(ap:0<a)(av:a≤2*v):
 angularSpectrum v a=(8/(3*π))*(a^5/(16*π^2*v^5))*
  ∫t in (0:ℝ)..1,shellMomentKernel v a t:=by
 rw [actual_mass_spectrum vp ap]
 have C:Continuous (fun m=>massJac v m*threshold m (4*a^2)):=by
  simp_rw [threshold_sqrt ap]
  unfold massJac
  fun_prop
 have E:(∫m in (0:ℝ)..(2*v),massJac v m*threshold m (4*a^2))=
   ∫m in (0:ℝ)..a,massJac v m*threshold m (4*a^2):=by
  have Z:(∫m in a..(2*v),massJac v m*threshold m (4*a^2))=0:=by
   rw [←show (∫ _ in a..(2*v),(0:ℝ))=0 by simp]
   apply intervalIntegral.integral_congr
   intro m hm
   rw [uIcc_of_le av] at hm
   have G:4*a^2≤4*m^2:=by nlinarith [hm.1,ap]
   dsimp only
   rw [exact_below_threshold G,mul_zero]
  rw [←intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable ..) (C.intervalIntegrable ..),Z,add_zero]
 rw [E]
 have H:=intervalIntegral.integral_comp_mul_left (a:=0) (b:=1)
   (fun m:ℝ=>massJac v m*threshold m (4*a^2)) ap.ne'
 simp only [mul_zero,mul_one,smul_eq_mul] at H
 have K:(∫t in (0:ℝ)..1,massJac v (a*t)*threshold (a*t) (4*a^2))=
  (a^4/(16*π^2*v^5))*∫t in (0:ℝ)..1,shellMomentKernel v a t:=by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  have A:a*t/a=t:=by field_simp [ap.ne']
  rw [threshold_sqrt ap,A]
  unfold massJac shellMomentKernel betaWeight
  field_simp [vp.ne',pi_ne_zero]
  <;>ring
 rw [K] at H
 have coeff: (∫m in (0:ℝ)..a,massJac v m*threshold m (4*a^2))=
  (a^5/(16*π^2*v^5))*∫t in (0:ℝ)..1,shellMomentKernel v a t:=by
  -- multiply the rescaled equality by a.
  have Q:=congrArg (fun z:ℝ=>a*z) H
  rw [←mul_assoc a a⁻¹,mul_inv_cancel₀ ap.ne',one_mul] at Q
  rw [←Q]
  ring
 rw [coeff]
 ring

theorem low_angular_spectrum {v:ℝ}(vp:0<v):
 Tendsto (fun a=>angularSpectrum v a/(2*a)^5) (𝓝[>]0) (𝓝 (1/(6144*π^2*v^5))) :=by
 have J: Tendsto (fun a=>(8/(3*π))/(512*π^2*v^5)*
     (∫t in (0:ℝ)..1,shellMomentKernel v a t)) (𝓝[>]0)
  (𝓝 ((8/(3*π))/(512*π^2*v^5)*(π/32))) :=
  (moment_limit vp).const_mul _
 have H:(8/(3*π))/(512*π^2*v^5)*(π/32)=1/(6144*π^2*v^5):=by
  field_simp [vp.ne',pi_ne_zero];ring
 rw [H] at J
 apply J.congr'
 filter_upwards [Ioo_mem_nhdsGT (show 0<2*v by positivity)] with a ha
 rw [scaled_actual_spectrum vp ha.1 ha.2.le]
 field_simp [ha.1.ne',vp.ne',pi_ne_zero];ring

#print axioms actual_mass_spectrum
#print axioms scaled_actual_spectrum
#print axioms low_angular_spectrum
end AdS5CFT4.Moduli.ShellNeutral
