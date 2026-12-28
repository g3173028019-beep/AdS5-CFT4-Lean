import AdS5CFT4.Moduli.D3FullBlackDirectRicci
/-! Actual coordinate electric/magnetic five-form factors
of the full black D3 metric, with the radial f term and
the time f term cancelling exactly in the true volume.
Verify closure of the exterior self-dual five-form (with
the original round angular density) in harmonic radius.
-/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real VolumeWarp VolumeWarp.BlackDiag Localized Ix Finset
open scoped BigOperators
open AdS5CFT4.Moduli.IIB
def electricDensity(L C:ℝ)(χ:RR.FChart):ℝ:=
  exp (3*log (χ 4/L)-8*U L C (χ 4))
def fullF5(L C:ℝ)(χ:RR.PChart):=
  RR.localF5 (4/L) (electricDensity L C) (magneticChartDensity L) χ
theorem actual_external_volume {L C B z:ℝ}(lp:0<L)(zp:0<z):
    exp (directWarp L C B z r+∑i:Fin 4,directWarp L C B z (x i))=
      exp (3*log (z/L)-3*U L C z):=by
  congr 1
  unfold directWarp
  norm_num [Fin.sum_univ_succ]
  rw [log_div lp.ne' zp.ne',log_div zp.ne' lp.ne']
  ring
theorem actual_electric_density {L C B z:ℝ}(lp:0<L)(zp:0<z)(χ:RR.FChart)(e:χ 4=z):
    fluxAmplitude L (U L C z)*exp (directWarp L C B z r+∑i:Fin 4,directWarp L C B z (x i))=
      (4/L)*electricDensity L C χ:=by
  rw [actual_external_volume lp zp]
  unfold fluxAmplitude electricDensity
  rw [e,mul_assoc,←exp_add]
  congr 1
  ring
theorem actual_magnetic_density {L C z:ℝ}(lp:0<L):
    fluxAmplitude L (U L C z)*(breathingRadius L (U L C z))^5=(4/L)*L^5:=
  (coordinate_flux_factors lp 0 (U L C z)).2
theorem external_electric_potential_equiv {L C B z:ℝ}(lp:0<L)(Cp:0<C)(zp:0<z):
    fluxAmplitude L (U L C z)*exp (directWarp L C B z r+∑i:Fin 4,directWarp L C B z (x i))=
      deriv (fun r=>L^4/C*(H C r)⁻¹) z:=by
  rw [actual_external_volume lp zp,(electricPotential_jet (L:=L) Cp zp).deriv]
  unfold fluxAmplitude
  rw [mul_assoc,←exp_add,show -5*U L C z+(3*log (z/L)-3*U L C z)=3*log (z/L)-8*U L C z by ring,
    exp_sub,show exp (3*log (z/L))=(z/L)^3 by rw [show (3:ℝ)=(3:ℕ) by norm_num,exp_natCast_mul,exp_log (by positivity)]]
  rw [show (z/L)^3/exp (8*U L C z)=(z/L)^3*exp (-8*U L C z) by rw [div_eq_mul_inv,←exp_neg];congr 1;ring,
    U_neg_exp lp Cp zp]
  field_simp [lp.ne',show z^4+C≠0 by positivity] <;>ring
theorem true_full_D3_Bianchi {L C:ℝ}(lp:0<L)(Cp:0<C){χ:RR.PChart}
    (zp:0<χ.1 4)(hy:ysq χ.2<1):
    extDeriv (fullF5 L C) χ=0:=by
  unfold fullF5
  apply RR.RR_bianchi
  · unfold electricDensity
    have Udiff: DifferentiableAt ℝ (U L C) (χ.1 4):=(U_jet lp Cp zp).differentiableAt
    have lg: DifferentiableAt ℝ (fun r:ℝ=>log (r/L)) (χ.1 4):=
      (((hasDerivAt_id (χ.1 4)).div_const L).log (show χ.1 4/L≠0 by positivity)).differentiableAt
    fun_prop (disch:=positivity)
  · unfold magneticChartDensity localAngularVolume
    have hp:0<1-ysq χ.2:=sub_pos.mpr hy
    unfold ysq at *
    fun_prop (disch:=first | positivity | exact hp.ne')
#print axioms actual_electric_density
#print axioms external_electric_potential_equiv
#print axioms true_full_D3_Bianchi
end AdS5CFT4.Moduli.FullBlackD3
