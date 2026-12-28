import AdS5CFT4.Gauge.IIBShearRatio
/-! # Independent fixed-temperature cross-check, and the origin of 135
Differentiate the independently integrated string free energy. Equality
of thermodynamic entropy with the Wald entropy fixes the displaced area
jet but is not a construction of a corrected metric. It leads to +135
for viscosity alone and +120 (not +135) for the normalized ratio. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open AdS5CFT4.Localization BlackStringThermal AdS5CFT4.Moduli.Black Real Filter
open scoped Topology
theorem entropy_from_free_energy {L G T:ℝ} (hl:0<L) (hg:0<G) (ht:0<T) (α:ℝ):
    HasDerivAt (fun t:ℝ=> -deltaF α L (π*L^2*t) G)
      (horizonEntropy L (π*L^2*T) G*(15*gamma α/L^6)) T:=by
  let C:=π^3*L^3/(16*G)*(15*gamma α/L^6)
  have eqs (u:ℝ) (hu:0<u): -deltaF α L (π*L^2*u) G=C*u^4:=by
    have hH:0<π*L^2*u:=by positivity
    have H:hawkingT L (π*L^2*u)=u:=by unfold hawkingT;field_simp [pi_ne_zero,hl.ne']
    rw [measured_ratio hl hH,H,classical_exact hl hu];dsimp [C];ring
  have D:=((hasDerivAt_id' T).pow 4).const_mul C
  have D0:HasDerivAt (fun u:ℝ=>C*u^4) (horizonEntropy L (π*L^2*T) G*(15*gamma α/L^6)) T:=by
    apply D.congr_deriv;rw [horizon_entropy_exact hl (show 0<π*L^2*T by positivity)]
    dsimp [C];norm_num;field_simp [hl.ne',hg.ne',pi_ne_zero] <;>ring
  exact D0.congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun t ht=>eqs t ht)
theorem compatible_fixed_T {L G T E a:ℝ} (hl:0<L) (hg:0<G) (ht:0<T) (he:E≠0) (α:ℝ) {A:ℝ→ℝ}
    (hA:HasDerivAt A a 0) (base:A 0=((π*L^2*T)/L)^3)
    (law:deriv (entropyFamily A L (π*L^2*T) G (gamma α)) 0=deriv (fun t:ℝ=> -deltaF α L (π*L^2*t) G) T):
    a= -45*((π*L^2*T)/L)^3*gamma α/L^6 ∧
    HasDerivAt (shearFamily A L (π*L^2*T) G (gamma α) E)
       (((π*L^2*T/L)^3/(16*π*G))*(135*gamma α/L^6)) 0:=by
  let H:=π*L^2*T
  have hh:0<H:=by dsimp [H];positivity
  have ds:=((hA.div_const (4*G)).add (((((hasDerivAt_id' (0:ℝ)).mul_const (gamma α)).mul_const ((H/L)^3/(4*G))).mul_const (wald L H-1))))
  have de:=((hA.div_const (16*π*G)).add (((hasDerivAt_id' (0:ℝ)).mul_const (gamma α)).mul_const (retardedFirst L H G E)))
  have K:deriv (entropyFamily A L H G (gamma α)) 0=_:=ds.deriv
  rw [(entropy_from_free_energy hl hg ht α).deriv] at law
  change deriv (entropyFamily A L H G (gamma α)) 0=horizonEntropy L H G*(15*gamma α/L^6) at law
  rw [K,wald_value hl hh,horizon_entropy_exact hl hh] at law
  have az:a= -45*(H/L)^3*gamma α/L^6:=by field_simp [hl.ne',hg.ne'] at law ⊢;linear_combination law
  refine ⟨az,?_⟩
  apply de.congr_deriv;rw [az,retarded_value hl hh hg he];change _=(H/L)^3/(16*π*G)*(135*gamma α/L^6)
  field_simp [hl.ne',hg.ne',pi_ne_zero] <;>ring
#print axioms entropy_from_free_energy
#print axioms compatible_fixed_T
end AdS5CFT4.Gauge.IIBShear
