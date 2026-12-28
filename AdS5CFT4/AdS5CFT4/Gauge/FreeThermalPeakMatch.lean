import AdS5CFT4.Gauge.FreeThermalBallistic
import AdS5CFT4.Gauge.ShearSpectralPhysicalAbel
import AdS5CFT4.Moduli.D3Newton
/-! Compare the two scoped coupling regimes at the SAME temperature.
A normalized relaxation regulator assigns the independently computed
diagonal susceptibility to the zero-frequency transport peak.
This regulator only tests spectral weight; it does not derive collision
rates or identify the weak interacting QFT with exact free theory.
The strong result means the actual Euclidean high-frequency minus
static coefficient (its real-frequency Abel sum is conditional).
-/
noncomputable section
namespace AdS5CFT4.Gauge.FreeThermal
open Real Set MeasureTheory Filter Moduli.Black.Gas
open scoped Topology
def regulatedPeak (χ γ Ω:ℝ):ℝ:=χ*γ/(γ^2+Ω^2)
theorem peak_area {γ:ℝ} (h:0<γ) (χ:ℝ):
    (2/π)*(∫Ω in Ioi (0:ℝ),regulatedPeak χ γ Ω)=χ:=by
  have E:(fun Ω=>regulatedPeak χ γ Ω)=fun Ω=>χ/γ*(1+(γ⁻¹*Ω)^2)⁻¹:=by
    funext Ω;unfold regulatedPeak;field_simp [h.ne',show γ^2+Ω^2≠0 by positivity] <;>ring
  rw [E,integral_const_mul,integral_comp_mul_left_Ioi (fun x:ℝ=>(1+x^2)⁻¹) 0 (inv_pos.mpr h)]
  simp [smul_eq_mul]
  field_simp [h.ne',pi_ne_zero]
  <;>ring
theorem peak_tail {γ:ℝ} (h:0<γ) (χ a:ℝ):
    (2/π)*(∫Ω in Ioi a,regulatedPeak χ γ Ω)=2*χ/π*(π/2-arctan (a/γ)):=by
  have E:(fun Ω=>regulatedPeak χ γ Ω)=fun Ω=>χ/γ*(1+(γ⁻¹*Ω)^2)⁻¹:=by
    funext Ω;unfold regulatedPeak;field_simp [h.ne',show γ^2+Ω^2≠0 by positivity] <;>ring
  rw [E,integral_const_mul,integral_comp_mul_left_Ioi (fun x:ℝ=>(1+x^2)⁻¹) a (inv_pos.mpr h),
      integral_Ioi_inv_one_add_sq]
  simp only [inv_inv,smul_eq_mul,←div_eq_mul_inv]
  have s:γ⁻¹*a=a/γ:=by ring
  rw [s]
  field_simp [h.ne',pi_ne_zero] <;>ring
theorem peak_tail_limit {a:ℝ} (h:0<a) (χ:ℝ):
    Tendsto (fun q=>2/π*(∫Ω in Ioi a,regulatedPeak χ (1/q) Ω)) atTop (𝓝 0):=by
  have A:=((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.const_mul_atTop h))
  have E:=(A.const_sub (π/2)).const_mul (2*χ/π);simp only [sub_self,mul_zero] at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q p
  rw [peak_tail (one_div_pos.mpr p),show a/(1/q)=a*q by field_simp [p.ne']]
  simp only [Function.comp_apply,id_eq]
def weakRegulatedMoment (d T γ:ℝ):ℝ:=
  (2/π)*(∫Ω in Ioi (0:ℝ),continuumExcess d T Ω/Ω)+
  (2/π)*(∫Ω in Ioi (0:ℝ),regulatedPeak (ballisticSusceptibility d T) γ Ω)
theorem weak_regulated_weight {T γ:ℝ} (h:0<T) (g:0<γ) (d:ℝ):
    weakRegulatedMoment d T γ=3*freeEnergyDensity d T/10:=by
  unfold weakRegulatedMoment;rw [peak_area g,add_comm];exact ballistic_vs_continuum h d
theorem tree_energy_at_same_T {L H G T:ℝ} (l:0<L) (g:0<G) (N:ℕ)
    (temp:T=Moduli.Black.hawkingT L H)
    (newton:π*L^3/(8*G)=(N:ℝ)^2/4):
    Moduli.Black.energy L H G=(3/8)*π^2*(N:ℝ)^2*T^4:=by
  calc Moduli.Black.energy L H G=(3/2)*π^2*T^4*(π*L^3/(8*G)):=by
        rw [temp];unfold Moduli.Black.energy Moduli.Black.hawkingT
        field_simp [pi_ne_zero,g.ne',l.ne'] <;>ring
    _=_:=by rw [newton];ring
theorem same_temperature_weight {gs α L H G10 G5 T r γ:ℝ}
    (hg:0<gs) (ha:0<α) (hl:0<L) (hh:0<H) (h10:0<G10) (h5:0<G5) (ht:0<T) (hr:0<r) (hγ:0<γ)
    (N:ℕ)
    (quantized:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)
    (reduced:Moduli.EHZeroModeMatches L G10 G5)
    (temp:T=Moduli.Black.hawkingT L H):
    weakRegulatedMoment ((N:ℝ)^2) T γ=(2/5:ℝ)*Moduli.Black.energy L H G5 ∧
    (2/5:ℝ)*Moduli.Black.energy L H G5-weakRegulatedMoment ((N:ℝ)^2-1) T γ=3*π^2*T^4/20:=by
  have newton:=Moduli.D3_five_newton_factor hg ha hl h10 h5 hr N quantized iib reduced
  simp only [tree_energy_at_same_T hl h5 N temp newton,weak_regulated_weight ht hγ,free_density ht]
  constructor <;>ring
#print axioms peak_area
#print axioms peak_tail_limit
#print axioms same_temperature_weight
end AdS5CFT4.Gauge.FreeThermal

