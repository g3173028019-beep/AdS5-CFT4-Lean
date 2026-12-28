import AdS5CFT4.Gauge.BulkSoundEvans

/-! # Nonconstant sound-channel thermal moment
The next longitudinal dispersion coefficient comes from the complete D3
radial kernel, not the transverse fourth-order shear result. Its single log
is a genuine radial integral all the way from UV to the horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Real Complex Filter Set MeasureTheory
open ShearVolterra (Seg)
open scoped Topology

def oscillatorIntegral (u : ℝ) : ℝ := u^2*(u^2-2*u-2)/(3*(1+u)*(u^2-2)^2)
def oscillatorPrimitive (u : ℝ) := (2*u-2)/(3*u^2-6)+Real.log (1+u)/3

private theorem real_moment_deriv {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    HasDerivAt oscillatorPrimitive (oscillatorIntegral u) u := by
  have gp : u^2-2≠0 := by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
  have gn : 3*u^2-6≠0 := by intro z;apply gp;linarith
  have p : 1+u≠0:=by linarith [hu.1]
  have x:=hasDerivAt_id' u
  have A:=((x.const_mul 2).sub_const 2).div (((x.pow 2).const_mul 3).sub_const 6) gn
  have B:=((x.const_add 1).log p).div_const 3
  apply (A.add B).congr_deriv;unfold oscillatorIntegral
  simp only [Pi.pow_apply];field_simp [p,gp,gn];ring

theorem next_sound_moment {c : ℂ} (hs : c^2=1/3) : h3 c 0=((Real.log 2:ℂ)-1)/3 := by
  rw [h3,(center_actual hs).2.1,mul_one,moment_integral]
  have eq (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : (t:ℂ)^2*extn (w3 c) t=(oscillatorIntegral t:ℂ) := by
    let u : Seg:=⟨t,ht⟩
    have e : rMap c u=r c t := by change _*1+_*((t:ℂ)^4-6)+_*(t:ℂ)^3+_*(t:ℂ)^2+_*(t:ℂ)+3=_;unfold r;ring
    rw [show extn (w3 c) t=w3 c u from ext_val (w3 c) u]
    change (t:ℂ)^2*(rMap c u*(1+(t:ℂ))⁻¹*(invDen c u)^3)=_
    rw [e,iv_val (sound_good hs).1]
    have gp : (t:ℂ)^2-2≠0 := by exact_mod_cast (show t^2-2≠0 by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
    have p : 1+(t:ℂ)≠0:= by exact_mod_cast (show 1+t≠0 by linarith [ht.1])
    have cf : c^4=(1/3:ℂ)^2 := by rw [←hs];ring
    have G:g c u=(t:ℂ)^2-2 := by unfold g;rw [hs];change 3*(1/3:ℂ)+(t:ℂ)^2-3=_;ring
    rw [G];unfold oscillatorIntegral r;rw [cf,hs];push_cast;field_simp [gp,p];ring
  have i:=((Complex.continuous_ofReal.pow 2).mul (ext_cont (w3 c))).intervalIntegrable (μ:=volume) 0 1
  have der (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) : HasDerivAt (fun t : ℝ=>(oscillatorPrimitive t:ℂ))
      ((t:ℂ)^2*extn (w3 c) t) t := by
    rw [uIcc_of_le zero_le_one] at ht;rw [eq t ht];exact (real_moment_deriv ht).ofReal_comp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der i];norm_num [oscillatorPrimitive];push_cast;ring

#print axioms next_sound_moment
end AdS5CFT4.Gauge.BulkSound
