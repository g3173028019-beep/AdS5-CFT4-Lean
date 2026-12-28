import AdS5CFT4.Gauge.HydroTailFullKubo
import AdS5CFT4.Gauge.HotShearViscosity
/-! Strong-coupling large-N D3 normalization of the selected
hydrodynamic loop: use independent classical horizon entropy,
viscosity, five-form flux and 5d Newton coefficient. The loop is
not the complete microscopic 1/N² correction; it fixes the
infrared nonanalytic term. Dimensionless frequency is Ω/T. -/
noncomputable section
namespace AdS5CFT4.Gauge.HydroTail
open Real Filter Set
open scoped Topology
open AdS5CFT4.Moduli.Black (horizonEntropy hawkingT)
open AdS5CFT4.Gauge.HotShear (viscosity shear_viscosity_entropy D3_viscosity)
def physicalD(L H G:ℝ):ℝ:=viscosity L H G/(horizonEntropy L H G*hawkingT L H)
theorem actual_D {L H G:ℝ}(hL:0<L)(hH:0<H)(hG:0<G):
    physicalD L H G=1/(4*π*hawkingT L H):=by
  unfold physicalD
  rw [←div_div,shear_viscosity_entropy hL hH hG]
  ring
theorem sqrt_diffusion {T:ℝ}(hT:0<T):
    sqrt (1/(4*π*T))=1/(2*sqrt π*sqrt T):=by
  rw [sqrt_div (by norm_num:0≤(1:ℝ)),sqrt_one,
      sqrt_mul (by positivity:0≤4*π),sqrt_mul (by norm_num:0≤(4:ℝ))]
  norm_num
theorem strong_relative_coefficient {T:ℝ}(hT:0<T){N:ℕ}(hn:0<N):
    (-T*(7+soundRatio)/(240*π*(1/(4*π*T))*sqrt (1/(4*π*T))))*
      sqrt T/(π*(N:ℝ)^2*T^3/8)= -4*(7+soundRatio)/(15*sqrt π*(N:ℝ)^2):=by
  have P:(N:ℝ)≠0:=by exact_mod_cast hn.ne'
  rw [sqrt_diffusion hT]
  field_simp [pi_ne_zero,hT.ne',P,sqrt_ne_zero'.mpr pi_pos,sqrt_ne_zero'.mpr hT]
  ring_nf
  rw [sq_sqrt pi_pos.le,sq_sqrt hT.le]
  ring
theorem thermal_scale {T:ℝ}(hT:0<T):
    Tendsto (fun u:ℝ=>T*u) (𝓝[>] 0) (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa using ((tendsto_id:Tendsto (fun u:ℝ=>u) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds).const_mul T,
    by filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with u hu
       exact mul_pos hT hu⟩
theorem actual_D3_relative_tail {gs α L H G10 G5 r:ℝ}
    (hg:0<gs)(ha:0<α)(hL:0<L)(hH:0<H)(h10:0<G10)(h5:0<G5)(hr:0<r)
    {N:ℕ}(hn:0<N)
    (quantized:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(reduced:Moduli.EHZeroModeMatches L G10 G5):
    Tendsto (fun u:ℝ=>fullExcess (hawkingT L H) (physicalD L H G5) (1/sqrt 3) (hawkingT L H*u)/
          (viscosity L H G5*sqrt u)) (𝓝[>] 0)
      (𝓝 (-4*(7+soundRatio)/(15*sqrt π*(N:ℝ)^2))) :=by
  let T:=hawkingT L H
  have tp:0<T:=by unfold T hawkingT;positivity
  have V:viscosity L H G5=π*(N:ℝ)^2*T^3/8:=
    D3_viscosity hg ha hL h10 h5 hH hr N quantized iib reduced
  have dn:physicalD L H G5=1/(4*π*T):=actual_D hL hH h5
  have F:=((full_nonanalytic_limit tp (by positivity:0<1/(4*π*T)) (by positivity:0<1/sqrt 3)).comp
      (thermal_scale tp)).mul_const (sqrt T/(π*(N:ℝ)^2*T^3/8))
  have H:=strong_relative_coefficient tp hn
  rw [show (-T*(7+soundRatio)/(240*π*(1/(4*π*T))*sqrt (1/(4*π*T))))*
      (sqrt T/(π*(N:ℝ)^2*T^3/8))= -4*(7+soundRatio)/(15*sqrt π*(N:ℝ)^2) by rw [←H];ring] at F
  rw [V,dn]
  apply F.congr'
  filter_upwards [self_mem_nhdsWithin] with u (hu:0<u)
  change fullExcess T (1/(4*π*T)) (1/sqrt 3) (T*u)/sqrt (T*u)*(sqrt T/(π*(N:ℝ)^2*T^3/8))=
      fullExcess T (1/(4*π*T)) (1/sqrt 3) (T*u)/((π*(N:ℝ)^2*T^3/8)*sqrt u)
  rw [sqrt_mul tp.le]
  have P:(N:ℝ)≠0:=by exact_mod_cast hn.ne'
  field_simp [pi_ne_zero,P,tp.ne',sqrt_ne_zero'.mpr tp,sqrt_ne_zero'.mpr hu] <;>ring
#print axioms actual_D
#print axioms strong_relative_coefficient
#print axioms actual_D3_relative_tail
end AdS5CFT4.Gauge.HydroTail
