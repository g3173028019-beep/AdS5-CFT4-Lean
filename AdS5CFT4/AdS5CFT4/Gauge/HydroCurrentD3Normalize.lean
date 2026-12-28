import AdS5CFT4.Gauge.HydroCurrentResponse
import AdS5CFT4.Gauge.HydroTailD3Normalize
import AdS5CFT4.Gauge.D3RTransport
import AdS5CFT4.Gauge.SoundHydrodynamics
/-! Independent D3 R-current normalization of charged hydrodynamic
fluctuation tail. χ, σDC, D_R from actual Maxwell/IIB KK; enthalpy
from actual boundary energy+pressure and quantized horizon entropy;
Dη from the independent gravitational shear Kubo coefficient.
Use thermal Ω/T scale and leading large-N transport in selected
one-loop finite-N infrared EFT. -/
noncomputable section
namespace AdS5CFT4.Gauge.HydroTail.RCurrent
open Real Set Filter
open scoped Topology
open AdS5CFT4.Moduli.Black (hawkingT horizonEntropy D3_horizon_entropy equilibrium_identities)
open AdS5CFT4.Gauge.RCurrent (chi sigmaDC)
open AdS5CFT4.Gauge.RCurrent.D3 (gSquared physical_coefficients)
open AdS5CFT4.Gauge.Sound (enthalpy)
def chargeD(L H G:ℝ):ℝ:=sigmaDC L H (gSquared L G)/chi L H (gSquared L G)
theorem measured_enthalpy {gs α L H G10 G5 r:ℝ}
    (hg:0<gs)(ha:0<α)(hL:0<L)(hH:0<H)(h10:0<G10)(h5:0<G5)(hr:0<r)(N:ℕ)
    (quantized:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(reduced:Moduli.EHZeroModeMatches L G10 G5):
    enthalpy L H G5=π^2*(N:ℝ)^2*(hawkingT L H)^4/2:=by
  unfold enthalpy
  rw [(equilibrium_identities hL hH).2,
      D3_horizon_entropy hg ha hL h10 h5 hH hr N quantized iib reduced]
  ring
theorem combined_diffusion {T:ℝ}(hT:0<T):
    1/(2*π*T)+1/(4*π*T)=3/(4*π*T):=by
  field_simp [pi_ne_zero,hT.ne'];ring
theorem sqrt_combined_diffusion {T:ℝ}(hT:0<T):
    sqrt (3/(4*π*T))=sqrt 3/(2*sqrt π*sqrt T):=by
  rw [sqrt_div (by norm_num:0≤(3:ℝ)),
      sqrt_mul (by positivity:0≤4*π),sqrt_mul (by norm_num:0≤(4:ℝ))]
  norm_num
theorem actual_current_relative_coefficient {T:ℝ}(hT:0<T){N:ℕ}(hn:0<N):
    conductivityCoeff ((N:ℝ)^2*T^2/4) (π^2*(N:ℝ)^2*T^4/2) T (1/(2*π*T)) (1/(4*π*T))*
       sqrt T/((N:ℝ)^2*T/(8*π))= -16/(9*root2*sqrt 3*sqrt π*(N:ℝ)^2):=by
  have P:(N:ℝ)≠0:=by exact_mod_cast hn.ne'
  unfold conductivityCoeff
  rw [combined_diffusion hT,sqrt_combined_diffusion hT]
  field_simp [P,hT.ne',pi_ne_zero,root2_pos.ne',sqrt_ne_zero'.mpr (by norm_num:0<(3:ℝ)),
       sqrt_ne_zero'.mpr pi_pos,sqrt_ne_zero'.mpr hT]
  ring_nf
  rw [sq_sqrt pi_pos.le,sq_sqrt hT.le] <;>ring
theorem actual_D3_current_relative {gs α L H G10 G5 r:ℝ}
    (hg:0<gs)(ha:0<α)(hL:0<L)(hH:0<H)(h10:0<G10)(h5:0<G5)(hr:0<r)
    {N:ℕ}(hn:0<N)
    (quantized:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(reduced:Moduli.EHZeroModeMatches L G10 G5):
    Tendsto (fun u:ℝ=>fullResponse (chi L H (gSquared L G5)) (enthalpy L H G5) (hawkingT L H)
      (chargeD L H G5) (physicalD L H G5) ((2/3:ℝ)*physicalD L H G5) (1/sqrt 3) (hawkingT L H*u)/
        (sigmaDC L H (gSquared L G5)*sqrt u)) (𝓝[>] 0)
      (𝓝 (-16/(9*root2*sqrt 3*sqrt π*(N:ℝ)^2))):=by
  let T:=hawkingT L H
  have tp:0<T:=by unfold T hawkingT;positivity
  obtain ⟨_,X,S,R,_⟩:=physical_coefficients hg ha hL h10 h5 hr hH hn quantized iib reduced
  have W:enthalpy L H G5=π^2*(N:ℝ)^2*T^4/2:=measured_enthalpy hg ha hL hH h10 h5 hr N quantized iib reduced
  change chi L H (gSquared L G5)=(N:ℝ)^2*T^2/4 at X
  change sigmaDC L H (gSquared L G5)=(N:ℝ)^2*T/(8*π) at S
  change chargeD L H G5=1/(2*π*T) at R
  have D:physicalD L H G5=1/(4*π*T):=actual_D hL hH h5
  have P:0<(N:ℝ):=by exact_mod_cast hn
  have Z:=actual_current_nonanalytic
      (χ:=(N:ℝ)^2*T^2/4) (w:=π^2*(N:ℝ)^2*T^4/2)
      (T:=T) (DR:=1/(2*π*T)) (D:=1/(4*π*T)) (Ds:=(2/3:ℝ)*(1/(4*π*T)))
      (c:=1/sqrt 3) (by positivity) (by positivity) tp (by positivity) (by positivity) (by positivity) (by positivity)
  have F:=(Z.comp (thermal_scale tp)).mul_const (sqrt T/((N:ℝ)^2*T/(8*π)))
  have K:=actual_current_relative_coefficient tp hn
  rw [show conductivityCoeff ((N:ℝ)^2*T^2/4) (π^2*(N:ℝ)^2*T^4/2) T
       (1/(2*π*T)) (1/(4*π*T))*(sqrt T/((N:ℝ)^2*T/(8*π)))=
       -16/(9*root2*sqrt 3*sqrt π*(N:ℝ)^2) by rw [←K];ring] at F
  rw [X,W,R,D,S]
  apply F.congr'
  filter_upwards [self_mem_nhdsWithin] with u (hu:0<u)
  let F0:=fullResponse ((N:ℝ)^2*T^2/4) (π^2*(N:ℝ)^2*T^4/2) T (1/(2*π*T))
      (1/(4*π*T)) ((2/3:ℝ)*(1/(4*π*T))) (1/sqrt 3) (T*u)
  change F0/sqrt (T*u)*(sqrt T/((N:ℝ)^2*T/(8*π)))=F0/(((N:ℝ)^2*T/(8*π))*sqrt u)
  rw [sqrt_mul tp.le]
  field_simp [pi_ne_zero,P.ne',tp.ne',sqrt_ne_zero'.mpr tp,sqrt_ne_zero'.mpr hu] <;>ring
#print axioms measured_enthalpy
#print axioms actual_current_relative_coefficient
#print axioms actual_D3_current_relative
end AdS5CFT4.Gauge.HydroTail.RCurrent
