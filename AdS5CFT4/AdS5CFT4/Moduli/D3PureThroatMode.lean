import AdS5CFT4.Moduli.D3ThroatFreeFlux
import AdS5CFT4.Moduli.D3DilatonWave
/-! Actual source-normalized incoming massless scalar in one isolated
pure D3 throat. Construct from the certified free reference using the
exact inverse radial coordinate, including its derivatives and flux
normalization. Not an assumed Hankel matching constant. -/
noncomputable section
open Complex Real Filter Set
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Moduli.Absorb.Throat
open Jost
def radialArgument(c r:ℝ):ℝ:=c/r
def mode(c r:ℝ):ℂ:=freeG (radialArgument c r)/freeDatum
def modeSlope(c r:ℝ):ℂ:=(-(radialArgument c r:ℂ)/(r:ℂ))*freeV (radialArgument c r)/freeDatum
lemma datum_ne:freeDatum≠0:=by
 intro H
 have E:=datum_norm
 rw [H,norm_zero,zero_pow (by decide:2≠0)] at E
 exact (div_pos (by norm_num:0<(8:ℝ)) Real.pi_pos).ne' E.symm
lemma argument_jet(c:ℝ){r:ℝ}(hr:0<r):
 HasDerivAt (radialArgument c) (-radialArgument c r/r) r:=by
 convert (hasDerivAt_const r c).div (hasDerivAt_id r) hr.ne' using 1
 · rfl
 · unfold radialArgument;simp only [id_eq];field_simp <;> ring
lemma mode_jet{c r:ℝ}(hc:0<c)(hr:0<r):HasDerivAt (mode c) (modeSlope c r) r:=by
 have H:0<radialArgument c r:=div_pos hc hr
 have j:=(waveJet H).scomp r (argument_jet c hr)
 apply (j.div_const freeDatum).congr_deriv
 simp [modeSlope,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_neg]
lemma mode_second{c r:ℝ}(hc:0<c)(hr:0<r):
 HasDerivAt (modeSlope c)
   ((5*(radialArgument c r:ℂ)/(r:ℂ)^2*freeV (radialArgument c r)-
      (radialArgument c r:ℂ)^2/(r:ℂ)^2*freeG (radialArgument c r))/freeDatum) r:=by
 have H:0<radialArgument c r:=div_pos hc hr
 have X:=argument_jet c hr
 have D:=((X.neg).div (hasDerivAt_id r) hr.ne').ofReal_comp
 have V:=(waveCurv H).scomp r X
 have E:(modeSlope c)=(fun t=>((-radialArgument c t/t:ℝ):ℂ)*freeV (radialArgument c t)/freeDatum):=by
  funext t;simp [modeSlope,Complex.ofReal_div]
 rw [E]
 apply ((D.fun_mul V).div_const freeDatum).congr_deriv
 have nr:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
 have nx:(radialArgument c r:ℂ)≠0:=by exact_mod_cast H.ne'
 simp [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_neg]
 field_simp
 ring
theorem actual_pure_throat_KG{c r:ℝ}(hc:0<c)(hr:0<r):
 deriv (fun s:ℝ=>(s:ℂ)^5*deriv (mode c) s) r+
 (c:ℂ)^2*(r:ℂ)*mode c r=0:=by
 have E:∀ᶠ s:ℝ in 𝓝 r,(s:ℂ)^5*deriv (mode c) s=(s:ℂ)^5*modeSlope c s:=by
  filter_upwards [Ioi_mem_nhds hr] with s hs
  rw [(mode_jet hc hs).deriv]
 rw [Filter.EventuallyEq.deriv_eq E]
 have P:HasDerivAt (fun s:ℝ=>(s:ℂ)^5) (5*(r:ℂ)^4) r:=by
  simpa using ((hasDerivAt_id r).fun_pow 5).ofReal_comp
 rw [(P.fun_mul (mode_second hc hr)).deriv]
 unfold modeSlope mode radialArgument
 simp only [Complex.ofReal_div]
 field_simp
 ring
lemma boundary_source_one{c:ℝ}(hc:0<c):
 Tendsto (mode c) atTop (𝓝 1):=by
 have E:Tendsto (radialArgument c) atTop (𝓝[>] (0:ℝ)):=by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · change Tendsto (fun r:ℝ=>c/r) atTop (𝓝 0)
    simpa [div_eq_mul_inv] using
     ((tendsto_inv_atTop_zero : Tendsto (fun x:ℝ=>x⁻¹) atTop (𝓝 0)).const_mul c)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact div_pos hc hr
 have H:=(free_origin.comp E).div_const freeDatum
 change Tendsto (fun r:ℝ=>freeG (radialArgument c r)/freeDatum) atTop (𝓝 1)
 simpa only [div_self datum_ne,Function.comp_apply] using H
theorem actual_ingoing_phase{c:ℝ}(hc:0<c):
 Tendsto (fun r:ℝ=>freeDatum*mode c r/(phase (radialArgument c r)*((radialArgument c r)^p:ℝ)))
   (𝓝[>] 0) (𝓝 1):=by
 have E:Tendsto (radialArgument c) (𝓝[>] (0:ℝ)) atTop:=by
  change Tendsto (fun r:ℝ=>c/r) (𝓝[>] 0) atTop
  simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hc
 apply (outgoing_amplitude.comp E).congr'
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hr
 change freeG (radialArgument c r)/(phase (radialArgument c r)*((radialArgument c r)^p:ℝ))=_
 rw [mode,mul_comm freeDatum,div_mul_cancel₀ _ datum_ne]

def inwardRadialFlux(c r:ℝ):ℂ:=
 -(r:ℂ)^5*(star (mode c r)*modeSlope c r-star (modeSlope c r)*mode c r)/(2*I)
theorem actual_throat_inward_flux{c r:ℝ}(hc:0<c)(hr:0<r):
 inwardRadialFlux c r=(Real.pi/8:ℂ)*(c:ℂ)^4:=by
 let x:=radialArgument c r
 have hx:0<x:=div_pos hc hr
 have nx:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
 have nr:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
 have datum:star freeDatum*freeDatum=(8/Real.pi:ℂ):=by
  rw [mul_comm,Complex.star_def,Complex.mul_conj']
  exact_mod_cast datum_norm
 have W:=actual_free_flux hx
 change (star (freeG x)*freeV x-star (freeV x)*freeG x)/(x:ℂ)^3=2*I at W
 have WG:star (freeG x)*freeV x-star (freeV x)*freeG x=2*I*(x:ℂ)^3:=
  (div_eq_iff (pow_ne_zero 3 nx)).mp W
 unfold inwardRadialFlux mode modeSlope
 change -(r:ℂ)^5*(star (freeG x/freeDatum)*(-(x:ℂ)/(r:ℂ)*freeV x/freeDatum)-
     star (-(x:ℂ)/(r:ℂ)*freeV x/freeDatum)*(freeG x/freeDatum))/(2*I)=_
 simp only [star_div₀,star_mul',star_neg,Complex.star_def,Complex.conj_ofReal] 
 have S:conj freeDatum*freeDatum=(8/Real.pi:ℂ):=datum
 rw [show (conj (freeG x)/conj freeDatum*
        (-(x:ℂ)/(r:ℂ)*freeV x/freeDatum)-
       (-(x:ℂ)/(r:ℂ)*conj (freeV x)/conj freeDatum)*(freeG x/freeDatum))=
      -(x:ℂ)/(r:ℂ)*(conj (freeG x)*freeV x-conj (freeV x)*freeG x)/
       (conj freeDatum*freeDatum) by
    field_simp [datum_ne,show conj freeDatum≠0 by simpa using datum_ne] <;>ring]
 rw [show (conj (freeG x)*freeV x-conj (freeV x)*freeG x)=2*I*(x:ℂ)^3 from WG,S]
 dsimp [x,radialArgument]
 push_cast
 field_simp [Real.pi_ne_zero,Complex.I_ne_zero] <;>ring
#print axioms actual_pure_throat_KG
#print axioms boundary_source_one
#print axioms actual_throat_inward_flux
end AdS5CFT4.Moduli.Absorb.Throat
