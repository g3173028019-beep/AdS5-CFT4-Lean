import AdS5CFT4.Moduli.GlobalRNHorizon

/-! The actual spherical equal-Cartan RN solution at a positive degenerate
horizon. The same ingoing chart solves the original five-dimensional
Einstein/Maxwell equations, including the angular round-frame terms. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN

def extreme (L H a:ℝ):Prop := horizonBracket L H a=0

theorem extreme_charge {L H a:ℝ}(Hp:0<H)(ex:extreme L H a):
    qSq a=H^4*(1+2*H^2/L^2):=by
  have E:=sub_eq_zero.mp ex
  have Q:1+2*H^2/L^2=qSq a/H^4:=E
  exact ((eq_div_iff (pow_ne_zero _ Hp.ne')).mp Q).symm.trans (mul_comm _ _)

theorem extreme_mass {L H a:ℝ}(Lp:0<L)(Hp:0<H)(ex:extreme L H a):
    mass L H a=2*H^2+3*H^4/L^2:=by
  have Q:=extreme_charge Hp ex
  unfold mass
  rw [show a^2/(3*H^2)=qSq a/H^2 by unfold qSq; ring,Q]
  field_simp [Hp.ne',Lp.ne']
  ring

theorem actual_extreme_horizon {L H a:ℝ}(Lp:0<L)(Hp:0<H)(ex:extreme L H a):
    lapse L (mass L H a) a H=0 ∧
      Charge.jetF L (mass L H a) a H=0 ∧
      Charge.jetFF L (mass L H a) a H=8/H^2+24/L^2:=by
  have F:=charged_horizon Lp Hp a
  refine ⟨F.1,?_,?_⟩
  · rw [F.2.2,show 1+2*H^2/L^2-qSq a/H^4=0 from ex,mul_zero]
  · unfold Charge.jetFF
    rw [extreme_mass Lp Hp ex,
      show 20*a^2/(3*H^6)=20*qSq a/H^6 by unfold qSq;ring,
      extreme_charge Hp ex]
    field_simp [Hp.ne',Lp.ne']
    ring

theorem extreme_second_positive {L H a:ℝ}(Lp:0<L)(Hp:0<H)(ex:extreme L H a):
    0<Charge.jetFF L (mass L H a) a H:=by
  rw [(actual_extreme_horizon Lp Hp ex).2.2]
  positivity

/-- The inverse exists at the degenerate horizon, not just in the
static exterior. It is the original ingoing block and S³ inverse. -/
theorem extreme_regular_inverse {L H a:ℝ}(Lp:0<L)(Hp:0<H)(ex:extreme L H a)
    (i j:Black.Ix):
    Black.sum5 (fun k=>Black.inverse 1 H 0 i k *
      Black.metric 1 H (lapse L (mass L H a) a H) k j)=Black.delta i j:=by
  rw [(actual_extreme_horizon Lp Hp ex).1]
  exact Black.genuine_inverse (by norm_num) Hp 0 i j

#print axioms extreme_charge
#print axioms actual_extreme_horizon
#print axioms extreme_regular_inverse
end AdS5CFT4.Moduli.Global.RN
