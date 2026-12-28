import AdS5CFT4.Moduli.GlobalRNMaxwellVariation
/-! Why a static spherical equal-charge RN horizon cannot reach the
S³ superalgebra BPS wall even when extremal. The actual three Cartan
charge normalization is the prior IIB equal-fiber A_i=A/sqrt 3;
the superconformal BPS inequality E≥sum_i |Q_R^i|/L is used only
as the independent physical wall. This says nothing about rotating
black holes or their quantum multiplets. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN
open Real Filter Set MeasureTheory Black Black.Ix
open scoped Topology BigOperators

def metricCharge(a:ℝ):ℝ:=|a|/sqrt 3

theorem metric_charge_sq(a:ℝ):metricCharge a^2=qSq a:=by
  rw [metricCharge,div_pow,sq_abs,sq_sqrt (by norm_num:0≤(3:ℝ)),qSq]

theorem metric_charge_nonneg(a:ℝ):0≤metricCharge a:=by unfold metricCharge;positivity

def cartanPotential(H a r:ℝ):ℝ:=Charge.phi H a r/sqrt 3

theorem cartan_actual_jet {r:ℝ}(rp:0<r)(H a:ℝ):
    HasDerivAt (cartanPotential H a) (Charge.fluxE a r/sqrt 3) r:=
  (Charge.electric_gauge H a rp).div_const _

def cartanChargeR(L G m H a r:ℝ)(_i:Fin 3):ℝ:=
    L*(∫ _:Global.S3,Charge.current 1 G (lapse L m a) (cartanPotential H a) r ∂Global.area3)

theorem original_each_R_charge {L G m H a r:ℝ}(Lp:0<L)(Gp:0<G)(rp:0<r)(i:Fin 3):
    cartanChargeR L G m H a r i=L*Real.pi*a/(4*G*sqrt 3):=by
  have E:Charge.current 1 G (lapse L m a) (cartanPotential H a) r=
      a/(8*Real.pi*G*sqrt 3):=by
    rw [Charge.current,Charge.fiveVol_eq (by norm_num) rp,
      show Charge.exF (cartanPotential H a) r=Charge.electric (Charge.fluxE a r/sqrt 3) from
        funext₂ (Charge.exterior_electric (cartan_actual_jet rp H a)),Charge.pure_raised]
    simp [Charge.electric,Charge.fluxE]
    field_simp [rp.ne',Gp.ne',Real.pi_ne_zero,show sqrt 3≠0 by positivity] <;>ring
  unfold cartanChargeR
  rw [E]
  simp [Global.unit3_area,smul_eq_mul]
  field_simp [Gp.ne',Real.pi_ne_zero,show sqrt 3≠0 by positivity] <;>ring

def bpsEnergyWall(L G m H a r:ℝ):ℝ:=
    (∑i:Fin 3,|cartanChargeR L G m H a r i|)/L

theorem measured_wall {L G m H a r:ℝ}(Lp:0<L)(Gp:0<G)(rp:0<r):
    bpsEnergyWall L G m H a r=3*Real.pi*metricCharge a/(4*G):=by
  unfold bpsEnergyWall
  simp only [original_each_R_charge Lp Gp rp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [abs_div,abs_mul,abs_mul,abs_of_pos Lp,abs_of_pos pi_pos,
    abs_of_pos (show 0<4*G*sqrt 3 by positivity)]
  unfold metricCharge
  field_simp [Lp.ne',Gp.ne',show sqrt 3≠0 by positivity] <;>ring

theorem positive_horizon_mass_gap {L H:ℝ}(Lp:0<L)(Hp:0<H)(a:ℝ):
    mass L H a-2*metricCharge a=(H^2-metricCharge a)^2/H^2+H^4/L^2 ∧
      0<mass L H a-2*metricCharge a:=by
  have q:=metric_charge_sq a
  have E:mass L H a-2*metricCharge a=(H^2-metricCharge a)^2/H^2+H^4/L^2:=by
    unfold mass
    rw [show a^2/(3*H^2)=qSq a/H^2 by unfold qSq;field_simp [Hp.ne'] <;>ring ]
    rw [←q]
    field_simp [Hp.ne',Lp.ne'] <;>ring
  exact ⟨E,by rw [E];positivity⟩

theorem no_regular_static_BPS {L G H r:ℝ}(Lp:0<L)(Gp:0<G)(Hp:0<H)(rp:0<r)(a:ℝ):
    excessEnergy L G H a>bpsEnergyWall L G (mass L H a) H a r:=by
  rw [relative_energy_exact Lp Gp,measured_wall Lp Gp rp]
  have h:2*metricCharge a<mass L H a:=sub_pos.mp (positive_horizon_mass_gap Lp Hp a).2
  have E:3*Real.pi*metricCharge a/(4*G)=3*Real.pi*(2*metricCharge a)/(8*G):=by ring
  rw [E]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h (by positivity)) (by positivity)

theorem true_saturated_lapse {L r:ℝ}(Lp:0<L)(rp:0<r)(a:ℝ):
    lapse L (2*metricCharge a) a r=(1-metricCharge a/r^2)^2+r^2/L^2 ∧
    0<lapse L (2*metricCharge a) a r:=by
  have E:lapse L (2*metricCharge a) a r=(1-metricCharge a/r^2)^2+r^2/L^2:=by
    unfold lapse Charge.blackF
    rw [show a^2/(3*r^4)=qSq a/r^4 by unfold qSq;field_simp [rp.ne'] <;>ring ]
    rw [←metric_charge_sq]
    field_simp [Lp.ne',rp.ne'] <;>ring
  exact ⟨E,by rw [E];positivity⟩

#print axioms original_each_R_charge
#print axioms measured_wall
#print axioms no_regular_static_BPS
#print axioms true_saturated_lapse
end AdS5CFT4.Moduli.Global.RN
