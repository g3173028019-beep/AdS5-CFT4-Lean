import AdS5CFT4.Gauge.STUTensorCompact
import AdS5CFT4.Gauge.MagneticWaveRadial
/-! The actual EF compact response employs the already checked generic
positive coefficient Banach operator. Here y=h/r, not magnetic proper
rho. The independent charged mass and lapse identities prove the
constitutive relation with the actual STU radial momentum. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUTensor
open Real Set Filter MeasureTheory AdS5CFT4.Moduli.STU ShearVolterra
open AdS5CFT4.Gauge.MagneticShear.Compact
open scoped Topology Interval

theorem actual_weighted_integrand {Q:Charge}{L h y:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)
    (th:0<2+s1 Q h-s3 Q h)(yp:0<y)(yl:y≤1)(s:ℂ):
    let C:=coeff Q L h lp hp qp th
    weightAt (cx C.M*solution C s) y=(area Q L (h/y):ℂ)*wf C s y:=by
  let C:=coeff Q L h lp hp qp th
  let t:Seg:=⟨y,yp.le,yl⟩
  have E:clip y=t:=projIcc_of_mem zero_le_one t.property
  change ((C.M (clip y):ℂ)*solution C s (clip y))/(y:ℂ)^3=_
  rw [E]
  change (massC Q L h y:ℂ)*solution C s t/(y:ℂ)^3=area Q L (h/y)*wf C s y
  rw [actual_mass_compact lp hp qp yp]
  unfold wf;rw [E]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr yp.ne'] <;>ring

theorem actual_charged_constitutive {Q:Charge}{L h y:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)
    (th:0<2+s1 Q h-s3 Q h)(yp:0<y)(yl:y<1){s:ℂ}(small:Near (coeff Q L h lp hp qp th) s):
    let C:=coeff Q L h lp hp qp th
    (y:ℂ)^2/h*(Pflux Q L h (h/y):ℂ)*wf C s y=s*((area Q L (h/y):ℂ)*mode C s y-mom C s y):=by
  let C:=coeff Q L h lp hp qp th
  change (y:ℂ)^2/h*(Pflux Q L h (h/y):ℂ)*wf C s y=s*((area Q L (h/y):ℂ)*mode C s y-mom C s y)
  let t:Seg:=⟨y,yp.le,yl.le⟩
  have E:clip y=t:=projIcc_of_mem zero_le_one t.property
  have Mh:C.M (1:unitInterval)=area Q L h:=by
    change massC Q L h 1=area Q L h
    simpa using actual_mass_compact (Q:=Q) lp hp qp (y:=(1:ℝ)) zero_lt_one
  have f:=congrArg (fun X:ShearVolterra.Space=>X t) (fixed small)
  change s*((C.L t:ℂ)⁻¹*((C.S t:ℂ)-kernel (cx C.M) (cinv C.M C.mp) (solution C s) t))=solution C s t at f
  have g:=kernel_frame (cx C.M) (cinv C.M C.mp) (solution C s) t yp
  change ((1-y:ℝ):ℂ)*kernel (cx C.M) (cinv C.M C.mp) (solution C s) t=
    (∫v in y..1,wf C s v)+(C.M t:ℂ)⁻¹*(y:ℂ)^3*∫v in y..1,weightAt (cx C.M*solution C s) v at g
  have lp':C.L t=lapseC Q L h y:=rfl
  have mp':C.M t=massC Q L h y:=rfl
  have sp':C.S t=sourceC Q h y:=rfl
  have A0:0<area Q L (h/y):=by unfold area;positivity [root_pos Q (h/y)]
  have A: (C.M t:ℂ)=(y:ℂ)^3*area Q L (h/y):=by rw [mp',actual_mass_compact lp hp qp yp];push_cast;rfl
  have B: ((1-y:ℝ):ℂ)*(C.L t:ℂ)=(y:ℂ)^2/h*(fEF Q (horizonM Q h) L (h/y):ℂ)/(cEF Q (h/y):ℂ):=by
    rw [lp'];exact_mod_cast actual_lapse_compact lp hp qp yp
  have S: ((1-y:ℝ):ℂ)*(C.S t:ℂ)=1-(area Q L h:ℂ)/area Q L (h/y):=by
    rw [sp'];exact_mod_cast measured_source hp lp qp yp
  have Cn:(C.L t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (C.lp t).ne'
  have Mn:(C.M t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (C.mp t).ne'
  have An:(area Q L (h/y):ℂ)≠0:=Complex.ofReal_ne_zero.mpr A0.ne'
  have pc: (y:ℂ)^2/h*(Pflux Q L h (h/y):ℂ)=(area Q L (h/y):ℂ)*(((1-y:ℝ):ℂ)*(C.L t:ℂ)):=by
    rw [B];unfold Pflux;push_cast;ring
  have FX:(C.L t:ℂ)*solution C s t=s*((C.S t:ℂ)-kernel (cx C.M) (cinv C.M C.mp) (solution C s) t):=by
    rw [←f];field_simp [Cn]
  have Rat:(area Q L (h/y):ℂ)*(C.M t:ℂ)⁻¹*(y:ℂ)^3=1:=by
    field_simp [Mn];linear_combination -A
  have WF:wf C s y=solution C s t:=by unfold wf;rw [E]
  rw [pc,mom,Mh,mode,WF]
  calc
    _=(area Q L (h/y):ℂ)*(((1-y:ℝ):ℂ)*((C.L t:ℂ)*solution C s t)):=by ring
    _=s*((area Q L (h/y):ℂ)*(((1-y:ℝ):ℂ)*(C.S t:ℂ))-
      (area Q L (h/y):ℂ)*(((1-y:ℝ):ℂ)*kernel (cx C.M) (cinv C.M C.mp) (solution C s) t)):=by rw [FX];ring
    _=_:=by rw [S,g];field_simp [An] at *;linear_combination -s*(∫v in y..1,weightAt (cx C.M*solution C s) v)*Rat

def radialField(C:MagneticShear.Compact.Coeff)(s:ℂ)(h r:ℝ):ℂ:=mode C s (h/r)
def radialMom(C:MagneticShear.Compact.Coeff)(s:ℂ)(h r:ℝ):ℂ:=s*mom C s (h/r)

theorem actual_radial_mode_jet(C:MagneticShear.Compact.Coeff)(s:ℂ)(h:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (radialField C s h) (-(h/r^2:ℝ)*wf C s (h/r)) r:=by
  have D:= (hasDerivAt_const r h).div (hasDerivAt_id' r) rp.ne'
  convert (modeD C s (h/r)).scomp r D using 1
  · rfl
  · simp;ring

theorem actual_EF_momentum {Q:Charge}{L h r:ℝ}(lp:0<L)(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (th:0<2+s1 Q h-s3 Q h){s:ℂ}(small:Near (coeff Q L h lp hp qp th) s):
    let C:=coeff Q L h lp hp qp th
    (Pflux Q L h r:ℂ)*deriv (radialField C s h) r+s*area Q L r*radialField C s h r=radialMom C s h r:=by
  intro C
  have rp:0<r:=hp.trans hr
  have yp:0<h/r:=by positivity
  have yl:h/r<1:=(div_lt_one rp).mpr hr
  have E:=actual_charged_constitutive lp hp qp th yp yl small
  have R:h/(h/r)=r:=by field_simp [hp.ne',rp.ne']
  rw [R] at E
  rw [(actual_radial_mode_jet C s h rp).deriv]
  unfold radialField radialMom
  push_cast at E ⊢
  field_simp [Complex.ofReal_ne_zero.mpr hp.ne',Complex.ofReal_ne_zero.mpr rp.ne'] at E ⊢
  linear_combination -E

theorem actual_radial_momentum_jet {Q:Charge}{L h r:ℝ}(lp:0<L)(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (th:0<2+s1 Q h-s3 Q h)(s:ℂ):
    let C:=coeff Q L h lp hp qp th
    HasDerivAt (radialMom C s h) (-s*(area Q L r:ℂ)*deriv (radialField C s h) r) r:=by
  intro C
  have rp:0<r:=hp.trans hr
  have yp:0<h/r:=by positivity
  have yl:h/r<1:=(div_lt_one rp).mpr hr
  have D:= (hasDerivAt_const r h).div (hasDerivAt_id' r) rp.ne'
  have J:=momD C s yp yl.le
  have W:=actual_weighted_integrand lp hp qp th yp yl.le s
  have R:h/(h/r)=r:=by field_simp [hp.ne',rp.ne']
  rw [R] at W
  rw [W] at J
  convert ((J.scomp r D).const_mul s) using 1
  · rfl
  · rw [(actual_radial_mode_jet C s h rp).deriv];simp;ring

#print axioms actual_EF_momentum
#print axioms actual_radial_momentum_jet

#print axioms actual_weighted_integrand
#print axioms actual_charged_constitutive
end AdS5CFT4.Gauge.STUTensor
