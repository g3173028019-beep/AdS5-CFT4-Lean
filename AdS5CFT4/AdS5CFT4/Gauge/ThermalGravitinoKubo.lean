import AdS5CFT4.Gauge.ThermalGravitinoFlux
import AdS5CFT4.Moduli.D3BoundaryFluid
/-! Selected supercurrent low-frequency Kubo readout, with the
physical assumptions separated. In the convention of
Erdmenger–Steinfurt (arXiv:1302.1869v2, Eqs.(2.15)–(2.17),
(3.11),(3.17)–(3.20)), the boundary kinetic normalization is
4/(2κ₅²), κ₅²=8πG₅. Their chosen transverse/chiral source
and retarded prescription read ε D_{3/2} from the static
response coefficient multiplied by L³ times this normalization.
This external dictionary and the regular static limit's retarded
interpretation are inputs; the original bulk equations, radial
ratio, physical kinetic bilinear, and thermal energy are separate
mathematically checked endpoints. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalGravitino
open Real Complex Filter
open AdS5CFT4.Moduli.Black (hawkingT energy pressure equilibrium_identities)
open ThermalDilatino (sourceCoefficient sourceSpin exact_UV_ratio UV_ratio_limit)
open scoped Topology

def κSq(G:ℝ):ℝ:=8*Real.pi*G
def boundaryNormalization(G:ℝ):ℝ:=4/(2*κSq G)
def actualResponse(L H G:ℝ):ℝ:=
    L^3*boundaryNormalization G*((sourceCoefficient L H)⁻¹/sourceCoefficient L H)
/-- Given the published chiral transverse retarded normalization,
the original RS two-component flux with unit boundary source
has the same readout after the standard common prefactor. -/
def fluxReadout(L H G r:ℝ)(s:Fin 2):ℝ:=
    -(L^3/(2*κSq G))*(radialKinetic L H r
      (physicalMode L H r (sourceSpin s (1/(sourceCoefficient L H:ℂ))))).re
theorem true_response_limit {L H G:ℝ}(hl:0<L)(hh:0<H):
    Tendsto (fun r=>L^3*boundaryNormalization G*
      ((ThermalDilatino.minus H r/ThermalDilatino.uvWeight L r)/
        (ThermalDilatino.uvWeight L r*ThermalDilatino.plus H r))) atTop
      (𝓝 (actualResponse L H G)):=by
  have T:=(UV_ratio_limit hl hh).const_mul (L^3*boundaryNormalization G)
  rw [actualResponse,exact_UV_ratio hl hh,mul_comm (hawkingT L H) Real.pi]
  exact T
theorem flux_readout_agrees {L H G r:ℝ}(hl:0<L)(hh:0<H)(hg:0<G)(hr:H<r)(s:Fin 2):
    fluxReadout L H G r s=actualResponse L H G:=by
  unfold fluxReadout actualResponse boundaryNormalization
  rw [normalized_RS_ingress hl hh hr s 1,exact_UV_ratio hl hh,mul_comm (hawkingT L H) Real.pi]
  simp only [star_one,mul_one,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,add_zero,Complex.neg_im]
  field_simp [show κSq G≠0 by unfold κSq;positivity]
  norm_num <;>ring
theorem response_exact {L H G:ℝ}(hl:0<L)(hh:0<H)(hg:0<G):
    actualResponse L H G=(H/L)^3/(Real.sqrt 2*κSq G):=by
  have P:0<Real.sqrt (2:ℝ):=Real.sqrt_pos.mpr (by norm_num)
  unfold actualResponse boundaryNormalization
  rw [exact_UV_ratio hl hh]
  unfold hawkingT
  field_simp [show κSq G≠0 by unfold κSq;positivity,hl.ne',pi_ne_zero,P.ne']
  rw [Real.sq_sqrt (by norm_num:(0:ℝ)≤2)]
  norm_num

/-- The specified thermal supercurrent Kubo extraction of the
transverse spin-3/2 relaxation coefficient. -/
def D32(L H G:ℝ):ℝ:=actualResponse L H G/energy L H G
def Ds(L H G:ℝ):ℝ:=(2/3:ℝ)*D32 L H G
theorem transverse_Kubo_exact {L H G:ℝ}(hl:0<L)(hh:0<H)(hg:0<G):
    D32 L H G=Real.sqrt 2*L^2/(3*H):=by
  rw [D32,response_exact hl hh hg]
  unfold κSq energy
  have P:0<Real.sqrt (2:ℝ):=Real.sqrt_pos.mpr (by norm_num)
  field_simp [hl.ne',hh.ne',hg.ne',pi_ne_zero,P.ne']
  nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤2)]
theorem physical_phonino_diffusion {L H G:ℝ}(hl:0<L)(hh:0<H)(hg:0<G):
    Ds L H G=2*Real.sqrt 2/(9*Real.pi*hawkingT L H):=by
  rw [Ds,transverse_Kubo_exact hl hh hg]
  unfold hawkingT
  field_simp [hl.ne',hh.ne',pi_ne_zero] <;>ring
theorem dimensionless_phonino_diffusion {L H G:ℝ}(hl:0<L)(hh:0<H)(hg:0<G):
    2*Real.pi*hawkingT L H*Ds L H G=4*Real.sqrt 2/9:=by
  have T:0<hawkingT L H:=by unfold hawkingT;positivity
  rw [physical_phonino_diffusion hl hh hg]
  field_simp [pi_ne_zero,T.ne'] <;>ring
theorem physical_phonino_speed {L H G:ℝ}(hl:0<L)(hh:0<H)(hg:0<G):
    pressure L H G/energy L H G=1/3:=by
  have P:0<pressure L H G:=by unfold pressure;positivity
  rw [(equilibrium_identities (G:=G) hl hh).1]
  field_simp [P.ne'] <;>ring

#print axioms true_response_limit
#print axioms flux_readout_agrees
#print axioms dimensionless_phonino_diffusion
#print axioms physical_phonino_speed
end AdS5CFT4.Gauge.ThermalGravitino
