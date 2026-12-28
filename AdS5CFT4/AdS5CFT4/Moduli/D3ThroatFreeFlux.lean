import AdS5CFT4.Moduli.D3OutgoingReference
import AdS5CFT4.Moduli.D3ConservedWaves
/-! Absolute free reference flux using only the already certified free
radial solution and its two actual asymptotic Cauchy data. No
asymptotically-flat interacting Jost construction is imported. -/
noncomputable section
open Complex Real Filter Set
open scoped Topology
namespace AdS5CFT4.Moduli.Absorb.Throat
open Jost
def freeHat(x:ℝ):ℂ:=freeG x/(phase x*((x^p:ℝ):ℂ))
def slopeHat(x:ℝ):ℂ:=freeV x/(phase x*((x^p:ℝ):ℂ))
lemma power_three{x:ℝ}(hx:0<x):((x^p:ℝ):ℂ)^2=(x:ℂ)^3:=by
 have H:(x^p)^2=x^3:=by
  rw [sq,←Real.rpow_add hx,show p+p=(3:ℝ) by norm_num [p]]
  norm_num
 exact_mod_cast H
lemma phase_unit(x:ℝ):star (phase x)*phase x=1:=by
 rw [mul_comm,Complex.star_def,Complex.mul_conj']
 have E:‖phase x‖=1:=by unfold phase;rw [Complex.norm_exp_I_mul_ofReal]
 rw [E];norm_num
lemma free_wronskian_hat{x:ℝ}(hx:0<x):
 Near.scaledW (Near.cc freeData) freeData x=
   star (freeHat x)*slopeHat x-star (slopeHat x)*freeHat x:=by
 let k:ℂ:=((x^p:ℝ):ℂ)
 have hk:k≠0:=by dsimp [k];exact_mod_cast (Real.rpow_pos_of_pos hx p).ne'
 have ph:phase x≠0:=Complex.exp_ne_zero _
 have sph:star (phase x)≠0:=by simpa using ph
 have E:(star (phase x)*phase x)*
    (star (freeG x)/(star (phase x)*k)*(freeV x/(phase x*k))-
     star (freeV x)/(star (phase x)*k)*(freeG x/(phase x*k)))=
    (star (freeG x)*freeV x-star (freeV x)*freeG x)/k^2:=by
  field_simp <;> ring
 rw [phase_unit,one_mul] at E
 unfold Near.scaledW Near.cc freeData freeHat slopeHat
 change (star (freeG x)*freeV x-star (freeV x)*freeG x)/(x:ℂ)^3=_
 rw [←power_three hx]
 simpa [k,star_div₀,star_mul',Complex.star_def] using E.symm
theorem actual_free_flux{x:ℝ}(hx:0<x):
 Near.scaledW (Near.cc freeData) freeData x=2*Complex.I:=by
 have A:Tendsto freeHat atTop (𝓝 1):=outgoing_amplitude
 have B:Tendsto slopeHat atTop (𝓝 I):=outgoing_slope
 have H: Tendsto (fun x=>star (freeHat x)*slopeHat x-star (slopeHat x)*freeHat x)
    atTop (𝓝 (2*I)):=by
  have E:star (1:ℂ)*I-star I*1=2*I:=by simp [Complex.star_def];ring
  rw [←E]
  exact (A.star.mul B).sub (B.star.mul A)
 apply Near.eval_infty _ _ _ hx
 apply H.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
 exact (free_wronskian_hat ht).symm
#print axioms actual_free_flux
end AdS5CFT4.Moduli.Absorb.Throat
