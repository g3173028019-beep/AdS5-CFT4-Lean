import AdS5CFT4.Moduli.D3LocalThroatCross
/-! Actual scale and source-amplitude weights of the local incoming
channels. A global matching implication is explicitly conditional:
the channel amplitudes must approach the common incident value, and
the remaining flux divided by ω³ must vanish. -/
noncomputable section
open Complex Real Filter Set MeasureTheory Finset
open scoped Topology BigOperators
namespace AdS5CFT4.Moduli.Absorb.Throat
open AdS5CFT4.Moduli.Multi
lemma mode_rescale{e c r:ℝ}(he:0<e):
 mode (e*c) (e*r)=mode c r:=by
 have E:radialArgument (e*c) (e*r)=radialArgument c r:=by
  unfold radialArgument;rw [mul_div_mul_left _ _ he.ne']
 simp [mode,E]
lemma slope_rescale{e c r:ℝ}(he:0<e):
 modeSlope (e*c) (e*r)=modeSlope c r/(e:ℂ):=by
 have E:radialArgument (e*c) (e*r)=radialArgument c r:=by
  unfold radialArgument;rw [mul_div_mul_left _ _ he.ne']
 simp only [modeSlope,E,Complex.ofReal_mul]
 ring
theorem actual_flux_rescale{e c r:ℝ}(he:0<e)(hc:0<c)(hr:0<r):
 inwardRadialFlux (e*c) (e*r)=(e:ℂ)^4*inwardRadialFlux c r:=by
 rw [actual_throat_inward_flux (mul_pos he hc) (mul_pos he hr),actual_throat_inward_flux hc hr]
 push_cast;ring
theorem actual_channel_rescale{L e ω r:ℝ}(hL:0<L)(he:0<e)(hw:0<ω)(hr:0<r):
 channelCross L (e*ω) (e*r)=e^3*channelCross L ω r:=by
 rw [actual_channel_cross hL (mul_pos he hw) (mul_pos he hr),actual_channel_cross hL hw hr];ring
def amplitudeFlux(A:ℂ)(c r:ℝ):ℂ:=
 -(r:ℂ)^5*(star (A*mode c r)*(A*modeSlope c r)-star (A*modeSlope c r)*(A*mode c r))/(2*I)
theorem actual_amplitude_flux(A:ℂ)(c r:ℝ):
 amplitudeFlux A c r=(‖A‖^2:ℝ)*inwardRadialFlux c r:=by
 unfold amplitudeFlux inwardRadialFlux
 simp only [star_mul',Complex.ofReal_pow]
 rw [show (‖A‖:ℂ)^2=star A*A by
  rw [←Complex.ofReal_pow,mul_comm,Complex.star_def,Complex.mul_conj']
  push_cast <;> rfl]
 ring
def amplitudeChannel(A:ℂ)(L ω r:ℝ):ℝ:=
 (∫_ : FiveSphere,(amplitudeFlux A (ω*L^2) r).re ∂sphereMeasure)/ω
lemma actual_amplitude_channel(A:ℂ)(L ω r:ℝ):
 amplitudeChannel A L ω r=‖A‖^2*channelCross L ω r:=by
 unfold amplitudeChannel channelCross
 simp only [actual_amplitude_flux,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
 rw [integral_const_mul,mul_div_assoc]
def matchedLocalCross{K:ℕ}(gs α:ℝ)(m:Fin K→ℕ)(A:Fin K→ℝ→ℂ)(r:Fin K→ℝ)(ω:ℝ):ℝ:=
 ∑j:Fin K,amplitudeChannel (A j ω) (chargedRadius gs α (m j)) ω (r j)
lemma finite_limit_sum{ι:Type*}(S:Finset ι)(f:ι→ℝ→ℝ)(g:ι→ℝ)
 (h:∀i∈S,Tendsto (f i) (𝓝[>] (0:ℝ)) (𝓝 (g i))):
 Tendsto (fun ω:ℝ=>∑i∈S,f i ω) (𝓝[>] 0) (𝓝 (∑i∈S,g i)):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert i s hi ih=>
   simp only [sum_insert hi]
   exact (h i (mem_insert_self _ _)).add (ih (fun j hj=>h j (mem_insert_of_mem hj)))
theorem unit_source_matched_limit{K:ℕ}{gs α κ:ℝ}(gp:0<gs)(ap:0<α)
 (iib:2*κ^2=(2*π)^7*gs^2*α^4)(m:Fin K→ℕ)(mp:∀j,0<m j)
 (r:Fin K→ℝ)(hr:∀j,0<r j)(A:Fin K→ℝ→ℂ)
 (matchA:∀j,Tendsto (A j) (𝓝[>] (0:ℝ)) (𝓝 1)):
 Tendsto (fun ω:ℝ=>matchedLocalCross gs α m A r ω/ω^3) (𝓝[>] 0)
  (𝓝 ((rankSquares m:ℝ)*κ^2/(32*π))) :=by
 let C : Fin K→ℝ:=fun j=>(m j:ℝ)^2*κ^2/(32*π)
 have T:=finite_limit_sum univ (fun j ω=>‖A j ω‖^2*C j) C (by
  intro j _
  simpa only [norm_one,one_pow,one_mul] using (((matchA j).norm.pow 2).mul_const (C j)))
 have H:(∑j:Fin K,C j)=(rankSquares m:ℝ)*κ^2/(32*π):=by
  simp [C,rankSquares,Nat.cast_sum,sum_div,sum_mul]
 rw [H] at T
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ω hw
 have hp:0<ω:=hw
 unfold matchedLocalCross
 rw [Finset.sum_div]
 apply Finset.sum_congr rfl
 intro j _
 rw [actual_amplitude_channel,actual_charge_channel gp ap hp (hr j) iib (mp j)]
 unfold C
 field_simp [hp.ne'] <;>ring
theorem conditional_full_scattering_limit{K:ℕ}{gs α κ:ℝ}(gp:0<gs)(ap:0<α)
 (iib:2*κ^2=(2*π)^7*gs^2*α^4)(m:Fin K→ℕ)(mp:∀j,0<m j)
 (r:Fin K→ℝ)(hr:∀j,0<r j)(A:Fin K→ℝ→ℂ)(σ err:ℝ→ℝ)
 (matchA:∀j,Tendsto (A j) (𝓝[>] (0:ℝ)) (𝓝 1))
 (matchFlux:∀ᶠ ω in 𝓝[>] (0:ℝ),σ ω=matchedLocalCross gs α m A r ω+err ω)
 (small:Tendsto (fun ω=>err ω/ω^3) (𝓝[>] (0:ℝ)) (𝓝 0)):
 Tendsto (fun ω=>σ ω/ω^3) (𝓝[>] (0:ℝ)) (𝓝 ((rankSquares m:ℝ)*κ^2/(32*π))) :=by
 have H:=(unit_source_matched_limit gp ap iib m mp r hr A matchA).add small
 rw [add_zero] at H
 apply H.congr'
 filter_upwards [matchFlux] with ω hω
 rw [hω,add_div]
#print axioms actual_flux_rescale
#print axioms actual_amplitude_flux
#print axioms conditional_full_scattering_limit
end AdS5CFT4.Moduli.Absorb.Throat
