import AdS5CFT4.Moduli.SphereSTUOneCharge
/-! Thermodynamic readout of the same one-charge solution, in the
grand canonical ensemble. ADM energy above thermal AdS is a
physical input in this leaf (CEJM hep-th/9902195 eq.7, restoring
G5). Temperature, area, and electric charge are the measured
quantities from the geometric leaves. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUOne
open Real Filter Set
open scoped Topology

def normK(G:ℝ):ℝ:=Real.pi/(4*G)
def excitation(G L h q:ℝ):ℝ:=normK G*(3/2*mAt L q h+q)
def grandPotential(G L h q:ℝ):ℝ:=
  excitation G L h q-temperature L h q*entropy G h q-potential L h q*charge G L h q

theorem a_square{L h q:ℝ}(Lp:0<L)(hp:0<h)(qp:0≤q):
    aAt L q h^2=q*(h^2+q)*(1+h^2/L^2):=by
  unfold aAt
  rw [m_plus_charge Lp,sq_sqrt (by positivity)]
  ring

theorem positive_a{L h q:ℝ}(Lp:0<L)(hp:0<h)(qp:0<q):
    0<aAt L q h:=by
  unfold aAt
  rw [m_plus_charge Lp]
  positivity

theorem measured_thermal_product{L h q G:ℝ}(Lp:0<L)(hp:0<h)(qp:0≤q)(Gp:0<G):
    temperature L h q*entropy G h q=normK G*(mAt L q h+h^4/L^2):=by
  unfold temperature entropy normK
  field_simp [hp.ne',Lp.ne',Gp.ne',pi_ne_zero,(sqrt_pos.mpr (H_pos qp hp)).ne'] <;>ring

theorem measured_electric_product{L h q G:ℝ}(Lp:0<L)(hp:0<h)(qp:0≤q)(Gp:0<G):
    potential L h q*charge G L h q=normK G*q*(1+h^2/L^2):=by
  unfold potential charge normK
  calc
    _=Real.pi*aAt L q h^2/(4*G*(h^2+q)):=by
      field_simp [Gp.ne',(denom_pos qp hp).ne'] <;>ring
    _=_:=by
      rw [a_square Lp hp qp]
      field_simp [Gp.ne',(denom_pos qp hp).ne'] <;>ring

theorem grand_formula{L h q G:ℝ}(Lp:0<L)(hp:0<h)(qp:0≤q)(Gp:0<G):
    grandPotential G L h q=Real.pi/(8*G)*h^2*(1-(h^2+q)/L^2):=by
  unfold grandPotential excitation
  rw [measured_thermal_product Lp hp qp Gp,measured_electric_product Lp hp qp Gp]
  unfold normK mAt
  ring

/-- Real horizon square gives the canonical square-root entropy
without fractional metric powers. -/
theorem entropy_sqrt{h q:ℝ}(hp:0<h)(qp:0≤q):
    h*sqrt (H q h)=sqrt (h^2+q):=by
  symm
  apply (sqrt_eq_iff_eq_sq (denom_pos qp hp).le (mul_nonneg hp.le (sqrt_nonneg _))).mpr
  rw [mul_pow,sq_sqrt (H_pos qp hp).le]
  unfold H
  field_simp [hp.ne'] <;>ring

theorem temperature_sqrt{L h q:ℝ}(Lp:0<L)(hp:0<h)(qp:0≤q):
    temperature L h q=(1+(2*h^2+q)/L^2)/(2*Real.pi*sqrt (h^2+q)):=by
  rw [←entropy_sqrt hp qp]
  unfold temperature mAt
  field_simp [hp.ne',Lp.ne',pi_ne_zero,(sqrt_pos.mpr (H_pos qp hp)).ne'] <;>ring
theorem entropy_measured_sqrt{h q:ℝ}(hp:0<h)(qp:0≤q)(G:ℝ):
    entropy G h q=2*Real.pi*normK G*(h^2*sqrt (h^2+q)):=by
  rw [←entropy_sqrt hp qp]
  unfold entropy normK
  ring

theorem exact_HP{L h q G:ℝ}(Lp:0<L)(hp:0<h)(qp:0≤q)(Gp:0<G):
    grandPotential G L h q=0 ↔ h^2+q=L^2:=by
  rw [grand_formula Lp hp qp Gp,mul_eq_zero]
  have K:Real.pi/(8*G)*h^2≠0:=(by positivity:0<Real.pi/(8*G)*h^2).ne'
  simp only [K,false_or]
  rw [sub_eq_zero,eq_div_iff (pow_ne_zero 2 Lp.ne')]
  constructor <;>intro E <;>linarith

theorem HP_chemical_sq{L h q:ℝ}(Lp:0<L)(hp:0<h)(qp:0≤q)(A:h^2+q=L^2):
    potential L h q^2=1-(h^2/L^2)^2:=by
  unfold potential
  rw [div_pow,a_square Lp hp qp,A]
  have Q:q=L^2-h^2:=by linarith
  rw [Q]
  field_simp [Lp.ne'] <;>ring

theorem HP_temperature{L h q:ℝ}(Lp:0<L)(hp:0<h)(qp:0≤q)(A:h^2+q=L^2):
    L*temperature L h q=(2+sqrt (1-potential L h q^2))/(2*Real.pi):=by
  rw [HP_chemical_sq Lp hp qp A,show 1-(1-(h^2/L^2)^2)=(h^2/L^2)^2 by ring,
    sqrt_sq (by positivity),temperature_sqrt Lp hp qp,A,sqrt_sq Lp.le]
  have Q:q=L^2-h^2:=by linarith
  rw [Q]
  field_simp [Lp.ne',pi_ne_zero] <;>ring

def hpH(L χ:ℝ):ℝ:=L*sqrt (sqrt (1-χ^2))
def hpQ(L χ:ℝ):ℝ:=L^2-hpH L χ^2

theorem hp_exists{G L χ:ℝ}(Gp:0<G)(Lp:0<L)(χ0:0≤χ)(χ1:χ<1):
    0<hpH L χ ∧ 0≤hpQ L χ ∧ potential L (hpH L χ) (hpQ L χ)=χ ∧
     grandPotential G L (hpH L χ) (hpQ L χ)=0:=by
  have C:0<1-χ^2:=by nlinarith only [mul_pos (show 0<1-χ by linarith) (show 0<1+χ by linarith)]
  have P:0<hpH L χ:=by unfold hpH;positivity
  have E:hpH L χ^2=L^2*sqrt (1-χ^2):=by
    unfold hpH
    rw [mul_pow,sq_sqrt (sqrt_nonneg _)]
  have U:sqrt (1-χ^2)≤1:=by
    simpa using sqrt_le_sqrt (show 1-χ^2≤1 by nlinarith)
  have Q:0≤hpQ L χ:=by
    unfold hpQ
    rw [E]
    nlinarith only [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr U)]
  have A:hpH L χ^2+hpQ L χ=L^2:=by unfold hpQ;ring
  refine ⟨P,Q,?_,(exact_HP Lp P Q Gp).mpr A⟩
  have K:=HP_chemical_sq Lp P Q A
  rw [E,mul_div_cancel_left₀ _ (pow_ne_zero 2 Lp.ne'),sq_sqrt C.le] at K
  have V:0≤potential L (hpH L χ) (hpQ L χ):=by unfold potential aAt;positivity [denom_pos Q P]
  have E':potential L (hpH L χ) (hpQ L χ)^2=χ^2:=by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp E' with J|J
  · exact J
  · linarith

theorem hp_curve(L:ℝ):Tendsto (fun χ:ℝ=>(2+sqrt (1-χ^2))/(2*Real.pi)) (𝓝[<] (1:ℝ)) (𝓝 (1/Real.pi)):=by
  have C:Continuous (fun χ:ℝ=>(2+sqrt (1-χ^2))/(2*Real.pi)):=by fun_prop
  have T:=C.continuousAt (x:=1)
  have E:(2+sqrt (1-(1:ℝ)^2))/(2*Real.pi)=1/Real.pi:=by norm_num;ring
  rw [←E]
  exact T.tendsto.mono_left nhdsWithin_le_nhds

#print axioms grand_formula
#print axioms exact_HP
#print axioms HP_temperature
#print axioms hp_exists
end AdS5CFT4.Moduli.SphereSTUOne
