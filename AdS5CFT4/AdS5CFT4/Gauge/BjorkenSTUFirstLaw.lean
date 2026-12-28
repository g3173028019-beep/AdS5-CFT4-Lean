import AdS5CFT4.Gauge.BjorkenSTUState
/-! The actual nonlinear STU mass function differentiated along arbitrary
real reduced entropy and three independent charge density paths. This is
the pullback of the true thermal state to smooth fluid profiles, with the
horizon normalization already derived independently. No first law is
assumed in the viscous evolution. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real AdS5CFT4.Moduli.STU
def energyLogSlope (s ds:ℝ) (j dj:Charge):ℝ:=
  ((2*s*ds+2*j 0*dj 0)/(s^2+j 0^2)+(2*s*ds+2*j 1*dj 1)/(s^2+j 1^2)+
   (2*s*ds+2*j 2*dj 2)/(s^2+j 2^2)-2*ds/s)/3
theorem energy0_path_jet {s:ℝ→ℝ} {j:ℝ→Charge} {τ ds:ℝ} {dj:Charge} (sp:0<s τ)
    (S:HasDerivAt s ds τ) (J:∀i:Fin 3,HasDerivAt (fun t=>j t i) (dj i) τ):
    HasDerivAt (fun t=>energy0 (s t) (j t))
      (energy0 (s τ) (j τ)*energyLogSlope (s τ) ds (j τ) dj) τ:=by
  have A(i:Fin 3):HasDerivAt (fun t=>Real.log ((s t)^2+(j t i)^2))
      ((2*s τ*ds+2*j τ i*dj i)/((s τ)^2+(j τ i)^2)) τ:=by
    have d:=((S.pow 2).add ((J i).pow 2)).log (show (s τ)^2+(j τ i)^2≠0 by positivity)
    apply d.congr_deriv
    simp only [Pi.add_apply,Pi.pow_apply];ring
  have B:HasDerivAt (fun t=>Real.log (s t)) (ds/s τ) τ:=S.log sp.ne'
  have V:=((((A 0).add (A 1)).add (A 2)).sub (B.const_mul 2)).div_const 3
  apply V.exp.congr_deriv
  unfold energy0 energyLogSlope
  simp only [Pi.add_apply,Pi.sub_apply]
  ring
theorem energy_path_firstLaw {L:ℝ} (lp:0<L) {s:ℝ→ℝ} {j:ℝ→Charge} {τ ds:ℝ} {dj:Charge} (sp:0<s τ)
    (S:HasDerivAt s ds τ) (J:∀i:Fin 3,HasDerivAt (fun t=>j t i) (dj i) τ):
    HasDerivAt (fun t=>stuEnergy L (s t) (j t))
      (stuTemp L (s τ) (j τ)*(4*Real.pi*ds)+
        ∑i:Fin 3,stuChem L (s τ) (j τ) i*(2*dj i/L)) τ:=by
  apply ((((energy0_path_jet sp S J).const_mul 3).div_const (L^2))).congr_deriv
  have P(i:Fin 3):(s τ)^2+(j τ i)^2≠0:=by positivity
  unfold stuTemp stuChem stuFactor energyLogSlope
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rw [show (Fin.succ (0:Fin 2):Fin 3)=1 by rfl,show (Fin.succ (Fin.succ (0:Fin 1)):Fin 3)=2 by rfl]
  field_simp [lp.ne',sp.ne',Real.pi_ne_zero,P 0,P 1,P 2] <;>ring
theorem actual_charge_path {L:ℝ} {j:ℝ→Charge} {τ:ℝ} {dj:Charge}
    (J:∀i:Fin 3,HasDerivAt (fun t=>j t i) (dj i) τ) (i:Fin 3):
    HasDerivAt (fun t=>stuCharge L (j t) i) (2*dj i/L) τ:=((J i).const_mul 2).div_const L
#print axioms energy0_path_jet
#print axioms energy_path_firstLaw
end AdS5CFT4.Gauge.Bjorken
