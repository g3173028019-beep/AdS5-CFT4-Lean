import AdS5CFT4.Gauge.STUCharged20IRAction
import AdS5CFT4.Gauge.STUCharged20RadialKinetic
/-! Genuine charged diagonal scalar static quadratic form on the
extremal asymptotically AdS5 exterior, not just its IR model.
The original SO(6) equation agrees with Gentle-Withers
arXiv:1207.3086 Eq.(20). All coefficients retain unequal charges. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCharged20
open Real Filter Set AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.STURCurrentIR
open AdS5CFT4.Gauge.STUHelicalBF (Xphys Ephys)
open scoped Topology

theorem dHat_pos {Q:Charge}{h r:ℝ}(hp:0<h)(rp:0<r)(qp:∀i,0≤Q i):
    0<dHat Q h r:=by unfold dHat totalQ;positivity [qp 0,qp 1,qp 2]

theorem exterior_Dpos {Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (ext:extremal Q h):0<D Q (horizonM Q h) r:=by
  rw [double_root hp qp ext]
  exact mul_pos (sq_pos_of_pos (sub_pos.mpr hr)) (dHat_pos hp (hp.trans hr) qp)

theorem actual_static_weights {Q:Charge}{r M:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(Dp:0<D Q M r):
    exp (U Q M 1 r+V Q M 1 r+3*W Q 1 r)=r*rootP Q r^2 ∧
    exp (-2*V Q M 1 r)=D Q M r/(r^2*rootP Q r^2)∧
    exp (-2*U Q M 1 r)=rootP Q r^4/D Q M r:=by
  have R2:exp (log (P Q r)/3)=rootP Q r^2:=by
    unfold rootP;rw [←exp_nat_mul];congr 1;norm_num;ring
  have R4:exp (2*log (P Q r)/3)=rootP Q r^4:=by
    unfold rootP;rw [←exp_nat_mul];congr 1;norm_num;ring
  unfold U V W
  constructor
  · rw [show log (D Q M r)/2-log 1-log (P Q r)/3+
      (-log (D Q M r)/2+log 1+log r+log (P Q r)/6)+3*(log (P Q r)/6-log 1)=
        log r+log (P Q r)/3-3*log 1 by ring]
    simp [exp_add,R2,exp_log rp]
  constructor
  · rw [show -2*(-log (D Q M r)/2+log 1+log r+log (P Q r)/6)=
      log (D Q M r)-(2*log r+log (P Q r)/3)-2*log 1 by ring]
    have E2:exp (2*log r)=r^2:=by
      calc _=exp (log r)^2:=by rw [←exp_nat_mul];norm_num
           _=_:=by rw [exp_log rp]
    rw [log_one,mul_zero,sub_zero,exp_sub,exp_log Dp,exp_add,E2,R2]
  · rw [show -2*(log (D Q M r)/2-log 1-log (P Q r)/3)=
      2*log (P Q r)/3-log (D Q M r)+2*log 1 by ring]
    rw [log_one,mul_zero,add_zero,exp_sub,R4,exp_log Dp]

def ADiv(Q:Charge)(h r:ℝ)(i:Fin 3):ℝ:=sqrt (horizonM Q h*Q i)*(r+h)/(B Q h i*B Q r i)
theorem actual_A_factor {Q:Charge}{h r:ℝ}(hp:0<h)(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):
    A0 Q (horizonM Q h) 1 h i r=(r-h)*ADiv Q h r i:=by
  unfold A0 w ADiv
  norm_num
  have H:(B Q h i)⁻¹-(B Q r i)⁻¹=(r-h)*(r+h)/(B Q h i*B Q r i):=by
    field_simp [(Bpos hp qp i).ne',(Bpos rp qp i).ne']
    unfold B;ring
  rw [H];ring

theorem ADiv_horizon(Q:Charge)(h:ℝ)(i:Fin 3):
    ADiv Q h h i=ED Q (horizonM Q h) 1 h i:=by
  unfold ADiv ED w
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

def exteriorRaw(Q:Charge)(h:ℝ)(i:Fin 3)(r f df:ℝ):ℝ:=
  exp (U Q (horizonM Q h) 1 r+V Q (horizonM Q h) 1 r+3*W Q 1 r)*
    (exp (-2*V Q (horizonM Q h) 1 r)*df^2+
      (mass2 (fun j=>exp (lX Q j r)) i-4*(A0 Q (horizonM Q h) 1 h i r)^2*
        exp (-2*U Q (horizonM Q h) 1 r))*f^2)

def pExt(Q:Charge)(h r:ℝ):ℝ:=dHat Q h r/r
def cExt(Q:Charge)(h r:ℝ)(i:Fin 3):ℝ:=
  r*rootP Q r^2*(mass2 (Xphys Q r) i-4*(ADiv Q h r i)^2*rootP Q r^4/dHat Q h r)

theorem exterior_actual_form {Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (ext:extremal Q h)(i:Fin 3)(f df:ℝ):
    exteriorRaw Q h i r f df=(r-h)^2*pExt Q h r*df^2+cExt Q h r i*f^2:=by
  have rp:=hp.trans hr
  obtain ⟨V,R,T⟩:=actual_static_weights rp qp (exterior_Dpos hp hr qp ext)
  have E:(fun j=>exp (lX Q j r))=Xphys Q r:=funext fun j=>(AdS5CFT4.Gauge.STUHelicalBF.actual_X_scalar rp qp j).symm
  unfold exteriorRaw
  rw [V,R,T,E,actual_A_factor hp rp qp i,double_root hp qp ext]
  unfold pExt cExt
  field_simp [rp.ne',(root_pos Q r).ne',(sub_pos.mpr hr).ne',(dHat_pos hp rp qp).ne'] <;>ring

theorem horizon_cExt {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    cExt Q h h i=pExt Q h h*effective Q h i:=by

  unfold cExt pExt effective
  rw [ADiv_horizon]
  unfold Ephys radius2 f2 cEF
  rw [show dHat Q h h=d2 Q h from rfl]
  field_simp [hp.ne',(root_pos Q h).ne',(d2_positive hp qp).ne'] <;>ring

theorem positive_pExt {Q:Charge}{h r:ℝ}(hp:0<h)(rp:0<r)(qp:∀i,0≤Q i):
    0<pExt Q h r:=div_pos (dHat_pos hp rp qp) rp

theorem pExt_continuous {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):
    ContinuousOn (pExt Q h) (Ioi (0:ℝ)):=by
  have A:Continuous (dHat Q h):=by unfold dHat;fun_prop
  exact A.continuousOn.div continuousOn_id (fun r hr=>(show 0<r from hr).ne')

theorem cExt_continuous {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    ContinuousOn (fun r=>cExt Q h r i) (Ioi (0:ℝ)):=by
  have P0:Continuous (P Q):=by unfold P B;fun_prop
  have S0:ContinuousOn (rootP Q) (Ioi (0:ℝ)):=by
    unfold rootP
    exact continuous_exp.comp_continuousOn ((P0.continuousOn.log
      (fun r hr=>(Ppos (show 0<r from hr) qp).ne')).div_const 6)
  have Bi(j:Fin 3):Continuous (fun r=>B Q r j):=by unfold B;fun_prop
  have Xi(j:Fin 3):ContinuousOn (fun r=>Xphys Q r j) (Ioi (0:ℝ)):=
    (S0.pow 2).div (Bi j).continuousOn (fun r hr=>(Bpos (show 0<r from hr) qp j).ne')
  have M:ContinuousOn (fun r=>mass2 (Xphys Q r) i) (Ioi (0:ℝ)):=by
    unfold mass2 sumX
    exact ((Xi i).const_mul 4).mul (((Xi i).const_mul 2).sub (((Xi 0).add (Xi 1)).add (Xi 2)))
  have D:Continuous (dHat Q h):=by unfold dHat;fun_prop
  have AD:ContinuousOn (fun r=>ADiv Q h r i) (Ioi (0:ℝ)):=by
    unfold ADiv
    exact (continuous_id.add continuous_const |>.const_mul _).continuousOn.div
      ((Bi i).const_mul _).continuousOn
      (fun r hr=>mul_ne_zero (Bpos hp qp i).ne' (Bpos (show 0<r from hr) qp i).ne')
  unfold cExt
  exact (continuousOn_id.mul (S0.pow 2)).mul (M.sub
    ((((AD.pow 2).const_mul 4).mul (S0.pow 4)).div D.continuousOn
      (fun r hr=>(dHat_pos hp (show 0<r from hr) qp).ne')))

#print axioms actual_static_weights
#print axioms exterior_actual_form
#print axioms horizon_cExt
#print axioms cExt_continuous
end AdS5CFT4.Gauge.STUCharged20
