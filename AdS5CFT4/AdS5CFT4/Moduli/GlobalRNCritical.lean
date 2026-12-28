import AdS5CFT4.Moduli.GlobalRNFirstLaw
/-! Fixed-charge thermal Hessian of the true spherical RN solution.
The critical radius and charge are calculated from actual first and
second derivatives, not assigned as a phase diagram. Local
thermodynamic stability is different from dynamical stability. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN
open Real Filter Set
open scoped Topology

def thermalSlope(L H a:ℝ):ℝ:=(-1/H^2+2/L^2+5*qSq a/H^6)/(2*Real.pi)
def thermalSecond(L H a:ℝ):ℝ:=(2/H^3-30*qSq a/H^7)/(2*Real.pi)
def thermalThird(L H a:ℝ):ℝ:=(-6/H^4+210*qSq a/H^8)/(2*Real.pi)

theorem temperature_expanded {L H:ℝ}(Lp:0<L)(Hp:0<H)(a:ℝ):
    temperature L H a=(1/H+2*H/L^2-qSq a/H^5)/(2*Real.pi):=by
  unfold temperature horizonBracket
  field_simp [Hp.ne',Real.pi_ne_zero,Lp.ne'] <;>ring

private theorem invPowerJet(k:ℕ)(b:ℝ){H:ℝ}(Hp:0<H):
    HasDerivAt (fun x:ℝ=>b/x^k) (-b*((k:ℝ)*H^(k-1))/(H^k)^2) H:=by
  apply ((hasDerivAt_const H b).div ((hasDerivAt_id H).pow k) (pow_ne_zero _ Hp.ne')).congr_deriv
  simp

theorem actual_temperature_jet {L H:ℝ}(Lp:0<L)(Hp:0<H)(a:ℝ):
    HasDerivAt (fun h=>temperature L h a) (thermalSlope L H a) H:=by
  have J:=(((invPowerJet 1 1 Hp).add ((hasDerivAt_id H).const_mul 2 |>.div_const (L^2))).sub
    (invPowerJet 5 (qSq a) Hp)).div_const (2*Real.pi)
  have E:(fun h=>temperature L h a)=ᶠ[𝓝 H]
      (fun h=>(1/h+2*h/L^2-qSq a/h^5)/(2*Real.pi)):=by
    filter_upwards [eventually_gt_nhds Hp] with h hp
    exact temperature_expanded Lp hp a
  have J':HasDerivAt (fun h=>(1/h+2*h/L^2-qSq a/h^5)/(2*Real.pi)) (thermalSlope L H a) H:=by
    convert J using 1
    · funext h;simp only [pow_one,id_eq,Pi.add_apply,Pi.sub_apply]
    · unfold thermalSlope
      norm_num
      field_simp [Hp.ne',Real.pi_ne_zero,Lp.ne'] <;>ring
  exact J'.congr_of_eventuallyEq E

theorem actual_temperature_second {L H:ℝ}(Hp:0<H)(a:ℝ):
    HasDerivAt (fun h=>thermalSlope L h a) (thermalSecond L H a) H:=by
  have J:=(((invPowerJet 2 (-1) Hp).add (hasDerivAt_const H (2/L^2))).add
    (invPowerJet 6 (5*qSq a) Hp)).div_const (2*Real.pi)
  apply J.congr_deriv
  unfold thermalSecond
  norm_num
  field_simp [Hp.ne',Real.pi_ne_zero] <;>ring

theorem actual_temperature_third {L H:ℝ}(Hp:0<H)(a:ℝ):
    HasDerivAt (fun h=>thermalSecond L h a) (thermalThird L H a) H:=by
  have J:=((invPowerJet 3 2 Hp).sub (invPowerJet 7 (30*qSq a) Hp)).div_const (2*Real.pi)
  apply J.congr_deriv
  unfold thermalThird
  norm_num
  field_simp [Hp.ne',Real.pi_ne_zero] <;>ring

theorem entropy_jet {H G:ℝ}(Hp:0<H):
    HasDerivAt (Global.areaEntropy G) (3*Real.pi^2*H^2/(2*G)) H:=by
  have E:Global.areaEntropy G=ᶠ[𝓝 H] (fun h=>Real.pi^2*h^3/(2*G)):=by
    filter_upwards [eventually_gt_nhds Hp] with h hp
    exact actual_entropy hp G
  have J:=(((hasDerivAt_id H).pow 3).const_mul (Real.pi^2)).div_const (2*G)
  apply (J.congr_of_eventuallyEq E).congr_deriv
  norm_num;ring

def heatCapacity(L G H a:ℝ):ℝ:=temperature L H a*deriv (Global.areaEntropy G) H/thermalSlope L H a

theorem heat_capacity_signs {L G H a:ℝ}(Gp:0<G)(Hp:0<H)(tp:0<temperature L H a):
    (0<heatCapacity L G H a ↔ 0<thermalSlope L H a) ∧
    (heatCapacity L G H a<0 ↔ thermalSlope L H a<0):=by
  rw [heatCapacity,(entropy_jet (G:=G) Hp).deriv]
  have N:0<temperature L H a*(3*Real.pi^2*H^2/(2*G)):=by positivity
  constructor
  · rw [div_pos_iff]; simp [N,not_lt_of_ge N.le]
  · rw [div_neg_iff]; simp [N,not_lt_of_ge N.le]

theorem exact_critical_point {L H:ℝ}(Lp:0<L)(Hp:0<H)(a:ℝ):
    (thermalSlope L H a=0 ∧ thermalSecond L H a=0) ↔
      (H^2=L^2/3 ∧ qSq a=L^4/135):=by
  have e1:thermalSlope L H a=(2*H^6-L^2*H^4+5*L^2*qSq a)/(2*Real.pi*L^2*H^6):=by
    unfold thermalSlope;field_simp [Lp.ne',Hp.ne',pi_ne_zero] <;>ring
  have e2:thermalSecond L H a=(2*H^4-30*qSq a)/(2*Real.pi*H^7):=by
    unfold thermalSecond;field_simp [Hp.ne',pi_ne_zero] <;>ring
  rw [e1,e2,div_eq_zero_iff,div_eq_zero_iff]
  simp only [show 2*Real.pi*L^2*H^6≠0 by positivity,show 2*Real.pi*H^7≠0 by positivity,or_false]
  constructor
  · rintro ⟨h1,h2⟩
    have h:H^4*(3*H^2-L^2)=0:=by linear_combination (3/2)*h1+(L^2/4)*h2
    have H2:H^2=L^2/3:=by
      have q:3*H^2-L^2=0:=(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ Hp.ne')
      linarith
    refine ⟨H2,?_⟩
    have H4:H^4=L^4/9:=by rw [show H^4=(H^2)^2 by ring,H2];ring
    linarith
  · rintro ⟨h1,h2⟩
    rw [show H^6=(H^2)^3 by ring,show H^4=(H^2)^2 by ring,h1,h2]
    constructor <;>ring

theorem critical_third_positive {L H a:ℝ}(Lp:0<L)(Hp:0<H)
    (h1:H^2=L^2/3)(h2:qSq a=L^4/135):
    thermalThird L H a=4/(Real.pi*H^4) ∧ 0<thermalThird L H a:=by
  have H4:H^4=L^4/9:=by rw [show H^4=(H^2)^2 by ring,h1];ring
  have Q:qSq a=H^4/15:=by linarith
  have E:thermalThird L H a=4/(Real.pi*H^4):=by
    unfold thermalThird
    rw [Q]
    field_simp [Hp.ne',pi_ne_zero] <;>ring
  exact ⟨E,by rw [E];positivity⟩

theorem critical_temperature {L H a:ℝ}(Lp:0<L)(Hp:0<H)
    (h1:H^2=L^2/3)(h2:qSq a=L^4/135):
    temperature L H a=4*sqrt 3/(5*Real.pi*L) ∧ 0<temperature L H a:=by
  have H4:H^4=L^4/9:=by rw [show H^4=(H^2)^2 by ring,h1];ring
  have Q:qSq a=H^4/15:=by linarith
  have R:H=L/sqrt 3:=by
    calc
      H=sqrt (H^2):=(sqrt_sq Hp.le).symm
      _=sqrt (L^2/3):=congrArg sqrt h1
      _=L/sqrt 3:=by rw [sqrt_div (sq_nonneg L),sqrt_sq Lp.le]
  have E:temperature L H a=4/(5*Real.pi*H):=by
    unfold temperature horizonBracket
    rw [Q,h1]
    field_simp [Lp.ne',Hp.ne',Real.pi_ne_zero] <;>ring
  rw [E,R]
  constructor
  · field_simp [Lp.ne',pi_ne_zero,show sqrt 3≠0 by positivity] <;>ring
  · exact div_pos (by norm_num) (mul_pos (by positivity) (div_pos Lp (sqrt_pos.mpr (by norm_num))))

#print axioms actual_temperature_jet
#print axioms actual_temperature_second
#print axioms heat_capacity_signs
#print axioms exact_critical_point
#print axioms critical_third_positive
#print axioms critical_temperature
end AdS5CFT4.Moduli.Global.RN
