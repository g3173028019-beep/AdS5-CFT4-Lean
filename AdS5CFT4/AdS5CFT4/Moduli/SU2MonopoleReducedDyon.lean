import AdS5CFT4.Moduli.SU2MonopoleReducedFlux
/-! Julia–Zee dyon in the independently checked SU(2) radial tensor
sector, with zero axion. The field-side electric/magnetic flux and
mass satisfy the same unit-monopole (p,−1) classical string relation.
Full Cartesian field/Gauss bridge remains pending as stated in
SU2MonopolePhysical; no arbitrary magnetic-charge bound-state claim. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole
open Real Set Filter MeasureTheory
open AdS5CFT4.Moduli.D3BornInfeld (Vec)
open scoped Topology BigOperators

def baseD(v r:ℝ)(n:Vec):Fin 3→Vec:=covJet n (gaugeProfile (PSK v) r)
  (PSH v r) ((1-PSK v r^2)/r^2) r
def baseB(v r:ℝ)(n:Vec):Fin 3→Vec:=bJet n (gaugeProfile (PSK v) r)
  (gaugeSlope (PSK v r) (-PSK v r*PSH v r) r) r
def dyonD(v c r:ℝ)(n:Vec):Fin 3→Vec:=fun i a=>baseD (v*c) r n i a/c
def dyonE(v c s r:ℝ)(n:Vec):Fin 3→Vec:=fun i a=>s*dyonD v c r n i a

theorem baseD_tensor {v r:ℝ}(rp:0<r)(n:Vec)(nn:AdS5CFT4.Moduli.D3BornInfeld.sq n=1):
    baseD v r n=radialTensor n ((1-PSK v r^2)/r^2) (PSH v r*PSK v r/r):=by
  funext i a
  unfold baseD radialTensor
  rw [raw_covariant,nn]
  unfold gaugeProfile
  field_simp [rp.ne'];ring

theorem reduced_dyon_BPS {v c r:ℝ}(vp:0<v)(cp:0<c)(rp:0<r)(n:Vec)
    (nn:AdS5CFT4.Moduli.D3BornInfeld.sq n=1):
    baseB (v*c) r n=fun i a=> -c*dyonD v c r n i a:=by
  funext i a
  unfold baseB dyonD baseD
  rw [reduced_PS_bogomolny (mul_pos vp cp) rp n nn]
  field_simp [cp.ne']

theorem frob_scaled(M:Fin 3→Vec)(k:ℝ):frob (fun i a=>k*M i a)=k^2*frob M:=by
  unfold frob
  simp_rw [mul_pow,←Finset.mul_sum]

def dyonDensity(v c s r:ℝ):ℝ:=let n:=basis 0
  (frob (baseB (v*c) r n)+frob (dyonE v c s r n)+frob (dyonD v c r n))/2

theorem dyon_density_reduction {v c s r:ℝ}(vp:0<v)(cp:0<c)(rp:0<r)(unit:c^2+s^2=1):
    dyonDensity v c s r=radialDensity (v*c) r/c^2:=by
  let n:=basis 0
  have nn:AdS5CFT4.Moduli.D3BornInfeld.sq n=1:=by
    norm_num [n,basis,δ,AdS5CFT4.Moduli.D3BornInfeld.sq,AdS5CFT4.Moduli.D3BornInfeld.dot]
  have b:baseB (v*c) r n=fun i a=> -baseD (v*c) r n i a:=by
    funext i a;exact reduced_PS_bogomolny (mul_pos vp cp) rp n nn i a
  have f:frob (baseD (v*c) r n)=radialDensity (v*c) r:=by
    rw [baseD_tensor rp n nn,radial_frob nn];rfl
  have e:dyonD v c r n=fun i a=>c⁻¹*baseD (v*c) r n i a:=by funext i a;unfold dyonD;ring
  have e2:dyonE v c s r n=fun i a=>s*c⁻¹*baseD (v*c) r n i a:=by funext i a;unfold dyonE dyonD;ring
  change (frob (baseB (v*c) r n)+frob (dyonE v c s r n)+frob (dyonD v c r n))/2=_
  rw [b,e,e2]
  have neg:frob (fun i a=> -baseD (v*c) r n i a)=frob (baseD (v*c) r n):=by unfold frob;simp only [neg_sq]
  rw [neg,frob_scaled,frob_scaled,f]
  field_simp [cp.ne']
  linear_combination radialDensity (v*c) r*unit

def dyonMass(v c s g2:ℝ):ℝ:=∫r in Ioi (0:ℝ),4*π/g2*(r^2*dyonDensity v c s r)
theorem reduced_dyon_mass {v c s:ℝ}(vp:0<v)(cp:0<c)(unit:c^2+s^2=1)(g2:ℝ):
    dyonMass v c s g2=4*π*v/(g2*c):=by
  unfold dyonMass
  have e:(∫r in Ioi (0:ℝ),4*π/g2*(r^2*dyonDensity v c s r))=
      ∫r in Ioi (0:ℝ),(4*π/(g2*c^2))*(r^2*radialDensity (v*c) r):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change 4*π/g2*(r^2*dyonDensity v c s r)=_
    rw [dyon_density_reduction vp cp hr unit];ring
  rw [e,integral_const_mul,measured_total_radial_energy (mul_pos vp cp)]
  by_cases h:g2=0
  · simp [h]
  · field_simp [h,cp.ne']

def dyonElectricFlux(v c s g2 r:ℝ):ℝ:=AdS5CFT4.Moduli.D3BIon.measuredFlux r
  (projection (basis 0) (dyonE v c s r (basis 0)))/g2
theorem actual_reduced_electric_flux {v c r:ℝ}(cp:0<c)(rp:0<r)(s g2:ℝ):
    dyonElectricFlux v c s g2 r=4*π*s/(g2*c)*(1-PSK (v*c) r^2):=by
  let n:=basis 0
  have nn:AdS5CFT4.Moduli.D3BornInfeld.sq n=1:=by
    norm_num [n,basis,δ,AdS5CFT4.Moduli.D3BornInfeld.sq,AdS5CFT4.Moduli.D3BornInfeld.dot]
  have e:dyonE v c s r n=radialTensor n
      (s/c*((1-PSK (v*c) r^2)/r^2)) (s/c*(PSH (v*c) r*PSK (v*c) r/r)):=by
    funext i a
    unfold dyonE dyonD
    rw [baseD_tensor rp n nn]
    unfold radialTensor;ring
  unfold dyonElectricFlux
  change AdS5CFT4.Moduli.D3BIon.measuredFlux r (projection n (dyonE v c s r n))/g2=_
  rw [e,radial_projection_raw,nn,AdS5CFT4.Moduli.D3BIon.measuredFlux_actual]
  field_simp [rp.ne',cp.ne'];ring

theorem reduced_electric_flux {v c:ℝ}(vp:0<v)(cp:0<c)(s g2:ℝ):
    Tendsto (dyonElectricFlux v c s g2) atTop (𝓝 (4*π*s/(g2*c))):=by
  have L:Tendsto (fun r:ℝ=>4*π*s/(g2*c)*(1-PSK (v*c) r^2)) atTop (𝓝 (4*π*s/(g2*c))):=by
    simpa using (((PSK_infty (mul_pos vp cp)).pow 2).const_sub 1).const_mul (4*π*s/(g2*c))
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (actual_reduced_electric_flux cp hr s g2).symm

def cCharge(g2:ℝ)(p:ℤ):ℝ:=1/sqrt (1+(g2*(p:ℝ)/(4*π))^2)
def sCharge(g2:ℝ)(p:ℤ):ℝ:=(g2*(p:ℝ)/(4*π))*cCharge g2 p
theorem charge_circle(g2:ℝ)(p:ℤ):cCharge g2 p^2+sCharge g2 p^2=1:=by
  unfold sCharge cCharge
  have hp:0<1+(g2*(p:ℝ)/(4*π))^2:=by positivity
  let t:=g2*(p:ℝ)/(4*π)
  change (1/sqrt (1+t^2))^2+(t*(1/sqrt (1+t^2)))^2=1
  simp only [mul_pow,div_pow,one_pow,sq_sqrt hp.le]
  field_simp [hp.ne']
  exact (sq_sqrt (show 0≤1+t^2 by positivity)).symm
theorem charge_flux {g2:ℝ}(gp:0<g2)(p:ℤ):
    4*π*sCharge g2 p/(g2*cCharge g2 p)=(p:ℝ):=by
  have cp:0<cCharge g2 p:=by unfold cCharge;positivity
  unfold sCharge
  field_simp [gp.ne',cp.ne',pi_ne_zero]

theorem reduced_dyon_quantized_mass {v gs α:ℝ}(vp:0<v)(gp:0<gs)(ap:0<α)(p:ℤ):
    let g2:=4*π*gs
    dyonMass v (cCharge g2 p) (sCharge g2 p) g2=
    AdS5CFT4.Moduli.stringTension α*
      sqrt (AdS5CFT4.Moduli.stringFactorSq p (-1) 0 (1/gs))*(AdS5CFT4.Moduli.stringScale α*v):=by
  dsimp only
  have cp:0<cCharge (4*π*gs) p:=by unfold cCharge;positivity
  rw [reduced_dyon_mass vp cp (charge_circle _ _)]
  unfold cCharge
  have e:1+(4*π*gs*(p:ℝ)/(4*π))^2=1+(gs*(p:ℝ))^2:=by field_simp [pi_ne_zero]
  rw [e]
  have rad:AdS5CFT4.Moduli.stringFactorSq p (-1) 0 (1/gs)=(1+(gs*(p:ℝ))^2)/gs^2:=by
    unfold AdS5CFT4.Moduli.stringFactorSq
    field_simp [gp.ne'];ring
  rw [rad,sqrt_div' _ (sq_nonneg gs),sqrt_sq gp.le]
  unfold AdS5CFT4.Moduli.stringTension AdS5CFT4.Moduli.stringScale
  field_simp [gp.ne',ap.ne',pi_ne_zero,(sqrt_pos.mpr (by positivity : 0<1+(gs*(p:ℝ))^2)).ne']
#print axioms reduced_dyon_BPS
#print axioms reduced_dyon_mass
#print axioms reduced_electric_flux
#print axioms reduced_dyon_quantized_mass
end AdS5CFT4.Moduli.SU2Monopole
