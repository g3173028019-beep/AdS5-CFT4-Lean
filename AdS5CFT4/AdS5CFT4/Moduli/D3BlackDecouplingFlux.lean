import AdS5CFT4.Moduli.D3BlackDecouplingEF
import AdS5CFT4.Moduli.D3FullBlackVoltage
/-! The same actual RR five-form scales with α′², with one
radial leg pulled back by dr=a du. The angular part has
unchanged angular coordinates. Verify both the coordinate
coefficient limit and the invariant magnetic flux, and
identify the electric target with the actual limiting
black-brane frame determinant.
-/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Decoupling
open Real Filter Set Matrix VolumeWarp VolumeWarp.BlackDiag
open scoped BigOperators Topology
open AdS5CFT4.Moduli.IIB
def scaledPrimitive(lam uH a u:ℝ):ℝ:=
    electricPrimitive (physicalL lam a) (physicalC lam uH a) (a*u)/a^2
def scaledElectricCoefficient(lam uH u a:ℝ):ℝ:=
    4*lam*u^3/(a^2*u^4+reducedC lam uH a)^2
theorem true_scaled_electric_jet {lam u a:ℝ}(lp:0<lam)(up:0<u)(ap:0<a)(uH:ℝ):
    HasDerivAt (scaledPrimitive lam uH a) (scaledElectricCoefficient lam uH u a) u:=by
  have j:=electricPotential_jet (L:=physicalL lam a) (physicalC_pos lp ap uH) (show 0<a*u by positivity)
  apply (((j.comp u (actual_radial_pullback a u))).div_const (a^2)).congr_deriv
  unfold scaledElectricCoefficient physicalC
  rw [actual_flux_length_pow lp ap]
  field_simp [ap.ne',show a^2*u^4+reducedC lam uH a≠0 by positivity [reducedC_pos lp uH a],
    show (a*u)^4+a^2*reducedC lam uH a≠0 by positivity [reducedC_pos lp uH a]] <;>ring
theorem true_scaled_electric_coordinate {lam u a:ℝ}(lp:0<lam)(up:0<u)(ap:0<a)(uH:ℝ):
    a*(fluxAmplitude (physicalL lam a) (U (physicalL lam a) (physicalC lam uH a) (a*u))*
      exp (directWarp (physicalL lam a) (physicalC lam uH a) ((physicalH uH a)^4) (a*u) Ix.r+
      ∑i:Fin 4,directWarp (physicalL lam a) (physicalC lam uH a) ((physicalH uH a)^4) (a*u) (Ix.x i)))/a^2=
      scaledElectricCoefficient lam uH u a:=by
  rw [external_electric_potential_equiv (by unfold physicalL;positivity) (physicalC_pos lp ap uH) (show 0<a*u by positivity)]
  rw [(electricPotential_jet (L:=physicalL lam a) (physicalC_pos lp ap uH) (show 0<a*u by positivity)).deriv]
  unfold scaledElectricCoefficient physicalC
  rw [actual_flux_length_pow lp ap]
  field_simp [ap.ne',show a^2*u^4+reducedC lam uH a≠0 by positivity [reducedC_pos lp uH a],
    show (a*u)^4+a^2*reducedC lam uH a≠0 by positivity [reducedC_pos lp uH a]] <;>ring
theorem actual_electric_coefficient_limit {lam:ℝ}(lp:0<lam)(uH u:ℝ):
    Tendsto (scaledElectricCoefficient lam uH u) (𝓝[>] 0) (𝓝 (4*u^3/lam)):=by
  have D:Continuous (fun a=>a^2*u^4+reducedC lam uH a):=
    ((continuous_id.pow 2).mul continuous_const).add (reducedC_cont lp uH)
  have c:Continuous (scaledElectricCoefficient lam uH u):=
    continuous_const.div (D.pow 2) (fun a=>show (a^2*u^4+reducedC lam uH a)^2≠0 by positivity [reducedC_pos lp uH a])
  have l:=c.continuousAt (x:=(0:ℝ)) |>.continuousWithinAt (s:=Ioi 0)
  have E:scaledElectricCoefficient lam uH u 0=4*u^3/lam:=by
    unfold scaledElectricCoefficient
    simp [C0 lp uH]
    field_simp [lp.ne'] <;>ring
  change Tendsto _ _ (𝓝 (scaledElectricCoefficient lam uH u 0)) at l
  rwa [E] at l
theorem actual_normalized_flux {lam a:ℝ}(lp:0<lam)(ap:0<a)(uH u:ℝ):
    measuredFlux (physicalL lam a) (U (physicalL lam a) (physicalC lam uH a) (a*u))/a^2=4*π^3*lam:=by
  rw [fixed_measured_flux (by unfold physicalL;positivity),actual_flux_length_pow lp ap]
  field_simp [ap.ne']
theorem actual_normalized_local_magnetic {lam a:ℝ}(lp:0<lam)(ap:0<a)(y:RR.FChart):
    ((4/physicalL lam a)*magneticChartDensity (physicalL lam a) y)/a^2=
      4*lam*localAngularVolume y:=by
  have p:0<physicalL lam a:=by unfold physicalL;positivity
  unfold magneticChartDensity
  calc _=4*(physicalL lam a)^4/a^2*localAngularVolume y:=by field_simp [ap.ne',p.ne'] <;>ring
    _=_:=by rw [actual_flux_length_pow lp ap];field_simp [ap.ne']
def throatStaticGram(L u f:ℝ):Metric5:=
    diagonal (fun i:Fin 5=>if i=4 then L^2/(u^2*f) else if i=0 then -(u^2/L^2)*f else u^2/L^2)
theorem actual_throat_volume {L u f:ℝ}(lp:0<L)(up:0<u)(fp:0<f):
    sqrt |(throatStaticGram L u f).det|=u^3/L^3:=by
  unfold throatStaticGram
  rw [det_diagonal]
  norm_num [Fin.prod_univ_succ]
  simp only [abs_of_pos (show 0<u^2/L^2 by positivity),abs_of_pos fp,
    abs_of_pos (show 0<L^2/(u^2*f) by positivity)]
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  field_simp [lp.ne',up.ne',fp.ne'] <;>ring
theorem electric_limit_matches_throat {lam uH u:ℝ}(lp:0<lam)(hp:0<uH)(hu:uH<u):
    4*u^3/lam=fluxAmplitude (throatL lam) 0*
      sqrt |(throatStaticGram (throatL lam) u (blackf (uH^4) u)).det|:=by
  have Lp:0<throatL lam:=by unfold throatL;positivity
  rw [actual_throat_volume Lp (hp.trans hu) (blackf_pos (hp.trans hu) (exterior_power hp hu))]
  unfold fluxAmplitude
  simp only [mul_zero,exp_zero,mul_one]
  have e:(throatL lam)^4=lam:=by unfold throatL;rw [show sqrt (sqrt lam)^4=(sqrt (sqrt lam)^2)^2 by ring,
    sq_sqrt (sqrt_nonneg _),sq_sqrt lp.le]
  calc _=4*u^3/(throatL lam)^4:=by rw [e]
    _=_:=by field_simp [Lp.ne'] <;>ring
#print axioms true_scaled_electric_coordinate
#print axioms actual_electric_coefficient_limit
#print axioms actual_normalized_flux
#print axioms actual_normalized_local_magnetic
#print axioms electric_limit_matches_throat
end AdS5CFT4.Moduli.FullBlackD3.Decoupling
