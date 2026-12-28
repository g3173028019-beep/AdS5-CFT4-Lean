import AdS5CFT4.Gauge.CurrentCylinderKillingDictionary
import AdS5CFT4.Gauge.GlobalMaxwellVectorPotential
/-! Bind the selected CFT Hopf projection to the actual quaternion
body-frame Maxwell eigenform, and to the independently measured
IIB source normalization. The opposite Hopf chirality has the
same parity-even inversion contraction at the north pole. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder.Killing
open Real Complex Quaternion
open scoped Quaternion
open AdS4CFT3.OneLoop.Frame
open AdS5CFT4.Protected.GiantFluct
open AdS5CFT4.Protected.KK.RVector (inverseCoupling physical_source)
open AdS5CFT4.Protected.Witten.RCurrent (freeCJ)

def rightHopf(u v w z:ℝ):V:=![-v,u,z,-w]
def coords(q:H):V:=![q.re,q.imI,q.imJ,q.imK]
theorem actual_frame_binding(q:H):
    coords (frame 0 q)=rightHopf q.re q.imI q.imJ q.imK:=by
  unfold coords rightHopf
  funext i;fin_cases i <;>simp [frame,axis,Quaternion.re_mul,Quaternion.imI_mul,
    Quaternion.imJ_mul,Quaternion.imK_mul]

theorem opposite_chirality_contraction(r u v w z:ℝ)(H:u^2+v^2+w^2+z^2=1)
    (ne:r^2+1-2*r*u≠0):
    (∑i,∑j,e1 i*inv r u v w z i j*rightHopf u v w z j)=
      (∑i,∑j,e1 i*inv r u v w z i j*hopf u v w z j):=by
  rw [contraction _ _ _ _ _ H ne]
  unfold inv
  simp only [sep_norm r u v w z H]
  generalize hD:r^2+1-2*r*u=Q at ne ⊢
  norm_num [e1,sep,rightHopf,Fin.sum_univ_four]
  field_simp [ne] <;>ring

def unitK:VecField:=fun i _=>![1,0,0] i
theorem actual_unitK_div(q:H):bodyDiv unitK q=0:=by
  unfold bodyDiv E unitK
  simp [fderiv_const]
theorem actual_unitK_curl:bodyCurl unitK=scaleVec 2 unitK:=by
  funext i q
  have Z(j k:Fin 3):E j (unitK k) q=0:=by unfold E unitK;simp
  fin_cases i <;>simp [bodyCurl,cartCurl,scaleVec,Z,unitK]
theorem actual_unitK_Casimir:bodyCodiff (bodyExterior unitK)=scaleVec 4 unitK:=by
  have D:∀i q,DifferentiableAt ℝ (unitK i) q:=fun _ _=>differentiableAt_const _
  have C:∀i q,DifferentiableAt ℝ (bodyCurl unitK i) q:=by
    rw [actual_unitK_curl]
    intro i q
    exact (D i q).const_mul _
  rw [actual_deltaExterior_curlSquare _ C,actual_unitK_curl,actual_curl_scale _ _ D,actual_unitK_curl]
  funext i q
  unfold scaleVec
  ring

theorem normalized_Killing_equation {q:H}(hq:‖q‖=1):
    (fun i=>geoCurl (fromCart unitK) q i)=fun i=>2*unitK i q:=by
  rw [←actual_bodyCurl unitK hq (fun i=>differentiableAt_const _),actual_unitK_curl]
  rfl

theorem true_D3_Killing_dictionary {gs α L G10 G r s:ℝ}(hg:0<gs)(ha:0<α)(lp:0<L)(ht:0<G10)
    (hG:0<G)(hr:0<r)(sp:0<s)(N:ℕ)(hn:0<N)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G):
    HasSum (fun n=>AdS5CFT4.Gauge.GlobalMaxwell.Residue.poleWeight L (L/inverseCoupling L G) 1 n*Real.exp (-s)^(4+2*n))
      (project (freeCJ (N^2)) (cosh s)):=by
  have U:=physical_source hg ha lp ht hG hr N flux iib red
  have gp : 0 < inverseCoupling L G:=by rw [U.1];positivity
  have H:=true_Killing_dictionary lp (div_pos lp gp) sp
  have E:6*L/(π^2*(L/inverseCoupling L G))=freeCJ (N^2):=by
    rw [freeCJ]
    push_cast
    rw [←U.2]
    field_simp [lp.ne',gp.ne',pi_ne_zero] <;>ring
  rw [E] at H
  exact H

#print axioms actual_frame_binding
#print axioms opposite_chirality_contraction
#print axioms actual_unitK_Casimir
#print axioms normalized_Killing_equation
#print axioms true_D3_Killing_dictionary
end AdS5CFT4.Gauge.CurrentCylinder.Killing
