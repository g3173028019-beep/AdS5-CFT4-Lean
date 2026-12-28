import AdS5CFT4.Moduli.D3GlobalRicci
import AdS5CFT4.Moduli.D3ChargedSolution
/-! Concrete equal-three-Cartan electric black hole with actual round
unit quaternion S³ horizon, not the planar charged solution with a
constant term inserted into thermodynamics. The canonical field
normalization is the same R+12/L²−F²/4 used in Charge. The signed
electric parameter a has metric charge q²=a²/3. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN
open Black Black.Ix Filter Set
open scoped Topology

def lapse(L m a r:ℝ):ℝ:=1+Charge.blackF L m a r
def mass(L H a:ℝ):ℝ:=H^2+H^4/L^2+a^2/(3*H^2)
def qSq(a:ℝ):ℝ:=a^2/3

theorem actual_lapse_jet(L m a:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (lapse L m a) (Charge.jetF L m a r) r:=
  (Charge.blackF_jet L m a rp).const_add 1

theorem actual_lapse_second(L m a:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (Charge.jetF L m a) (Charge.jetFF L m a r) r:=Charge.blackF_jet2 L m a rp

/-- The frame's exterior derivative includes the genuine commutator
correction. It vanishes here because A has no angular legs. -/
def roundExterior(φ:ℝ→ℝ)(r:ℝ)(i j:Ix):ℝ:=
    Charge.exF φ r i j-sum5 (fun k=>Global.bracketCoeff k i j*Charge.avec φ r k)

theorem actual_round_electric(H a:ℝ){r:ℝ}(rp:0<r)(i j:Ix):
    roundExterior (Charge.phi H a) r i j=Charge.electric (Charge.fluxE a r) i j:=by
  rw [roundExterior,Charge.exterior_electric (Charge.electric_gauge H a rp)]
  cases i <;>cases j <;> simp [sum5,Global.bracketCoeff,Global.angular,Charge.avec]

theorem original_round_Einstein {L r:ℝ}(Lp:0<L)(rp:0<r)(m H a:ℝ)(i j:Ix):
    Global.roundRicci (lapse L m a) r i j=
      (-4/L^2)*Black.metric 1 r (lapse L m a r) i j+
        Charge.source 1 r (lapse L m a r) (roundExterior (Charge.phi H a) r) i j:=by
  rw [Global.round_Ricci_components rp (fun _ ht=>actual_lapse_jet L m a ht) (actual_lapse_second L m a rp),
    show roundExterior (Charge.phi H a) r=Charge.electric (Charge.fluxE a r) from
      funext₂ (actual_round_electric H a rp),Charge.source_components]
  cases i <;>cases j <;> simp [Black.ricciComp,Global.roundCorrection,Black.metric,Charge.sourceCoeff,
    lapse,Charge.blackF,Charge.jetF,Charge.jetFF,Charge.fluxE,mul_ite]
  all_goals try split_ifs
  all_goals field_simp [Lp.ne',rp.ne'] <;>ring

def raisedRound(L m H a r:ℝ)(i j:Ix):ℝ:=
    Charge.raised 1 r (lapse L m a r) (roundExterior (Charge.phi H a) r) i j

theorem actual_raised_round {r:ℝ}(rp:0<r)(L m H a:ℝ)(i j:Ix):
    raisedRound L m H a r i j= -Charge.electric (Charge.fluxE a r) i j:=by
  rw [raisedRound,show roundExterior (Charge.phi H a) r=Charge.electric (Charge.fluxE a r) from
    funext₂ (actual_round_electric H a rp),Charge.pure_raised]

theorem field_jet (a:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (Charge.fluxE a) (-6*a/r^4) r:=by
  have h:= (hasDerivAt_const r (2*a)).div ((hasDerivAt_id r).pow 3) (pow_ne_zero _ rp.ne')
  apply h.congr_deriv
  simp only [Pi.pow_apply,id_eq]
  field_simp [rp.ne'] <;>ring

def roundCovDiv(L m H a r:ℝ)(j:Ix):ℝ:=sum5 (fun i=>
    Black.coordPartial i (fun x=>raisedRound L m H a x i j) r+
      sum5 (fun k=>Global.roundConnection (lapse L m a) r i i k*raisedRound L m H a r k j+
        Global.roundConnection (lapse L m a) r j i k*raisedRound L m H a r i k))

theorem physical_round_Maxwell {r:ℝ}(rp:0<r)(L m H a:ℝ)(j:Ix):
    roundCovDiv L m H a r j=0:=by
  have de(i j:Ix):deriv (fun x=>raisedRound L m H a x i j) r=
      -Charge.electric (-6*a/r^4) i j:=by
    have E:(fun x=>raisedRound L m H a x i j)=ᶠ[𝓝 r]
        (fun x=> -Charge.electric (Charge.fluxE a x) i j):=by
      filter_upwards [eventually_gt_nhds rp] with x xp
      exact actual_raised_round xp L m H a i j
    rw [E.deriv_eq]
    cases i <;>cases j <;>simp [Charge.electric,←deriv.neg,(field_jet a rp).deriv]
  unfold roundCovDiv Black.coordPartial
  simp only [de,actual_raised_round rp,Global.round_components rp (actual_lapse_jet L m a rp)]
  cases j <;>simp [sum5,Black.symbols,Global.angular,Charge.electric,Charge.fluxE,mul_ite,ite_mul]
  all_goals try split_ifs
  all_goals field_simp [rp.ne'] <;>ring

theorem charged_horizon {L H:ℝ}(Lp:0<L)(Hp:0<H)(a:ℝ):
    lapse L (mass L H a) a H=0 ∧ Charge.phi H a H=0 ∧
      Charge.jetF L (mass L H a) a H= (2/H)*(1+2*H^2/L^2-qSq a/H^4):=by
  unfold lapse mass Charge.blackF Charge.phi Charge.jetF qSq
  constructor
  · field_simp [Hp.ne',Lp.ne'];ring
  · constructor
    · ring
    · field_simp [Hp.ne',Lp.ne'];ring

#print axioms original_round_Einstein
#print axioms physical_round_Maxwell
#print axioms charged_horizon
end AdS5CFT4.Moduli.Global.RN
