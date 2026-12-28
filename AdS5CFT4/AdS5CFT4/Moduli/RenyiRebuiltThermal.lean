import AdS5CFT4.Localization.ReplicaBlackHole
/-! Ordinary vacuum-ball thermodynamic functions, with physical
hyperbolic bolt radius H(q). This module does not equate a possible
hairy saddle or a supersymmetric Rényi with the uncondensed branch. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Set Filter AdS5CFT4.Localization.ReplicaBlackHole
open scoped Topology
def ratioH(h:ℝ):ℝ:=h*(h+1)*(h^2+2)/(2*(2*h+1))
def ratio(q:ℝ):ℝ:=ratioH (H q)
def pd(h:ℝ):ℝ:=(6*h^4+8*h^3+7*h^2+4*h+2)/(2*(2*h+1)^2)
theorem ratio_jet {h:ℝ}(hp:0<h):HasDerivAt ratioH (pd h) h:=by
  have x:=hasDerivAt_id h
  have a:=((x.mul (x.add_const 1)).mul ((x.pow 2).add_const 2))
  have b:=((x.const_mul 2).add_const 1).const_mul 2
  apply (a.div b (by dsimp;positivity)).congr_deriv
  simp [pd];field_simp [show 2*h+1≠0 by positivity] <;>ring
def Hd(q:ℝ):ℝ:=-(2*(H q)^2-1)/(4*q*H q-1)
theorem hor_jet {q:ℝ}(qp:0<q):HasDerivAt H (Hd q) q:=by
  have n:=sqrt_pos.mpr (show 0<1+8*q^2 by positivity)
  have z:=sq_sqrt (show 0≤1+8*q^2 by positivity)
  have x:=hasDerivAt_id q
  have d:=((((x.pow 2).const_mul 8).const_add 1).sqrt (by dsimp;positivity)).const_add 1
  apply (d.div (x.const_mul 4) (by dsimp;positivity)).congr_deriv
  unfold Hd H
  simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,one_mul]
  have e:4*q*((1+√(1+8*q^2))/(4*q))-1=√(1+8*q^2):=by field_simp [qp.ne'];ring
  rw [e];field_simp [qp.ne',n.ne']
  have Z:sqrt (1+q^2*8)^2=1+q^2*8:=sq_sqrt (by positivity)
  ring_nf <;>nlinarith only [Z]
theorem hor_denom {q:ℝ}(qp:0<q):0<4*q*H q-1:=by
  unfold H
  rw [show 4*q*((1+√(1+8*q^2))/(4*q))-1=√(1+8*q^2) by field_simp [qp.ne'] <;>ring]
  positivity
theorem ratio_derivative {q:ℝ}(qp:0<q):
    HasDerivAt ratio (pd (H q)*Hd q) q:=by
  exact (ratio_jet (hpos qp)).comp q (hor_jet qp)
theorem strict_decrease:StrictAntiOn ratio (Ioi 0):=by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · intro q hq;exact (ratio_derivative hq.out).continuousAt.continuousWithinAt
  · intro q hq
    have p:0<q:=by rw [interior_Ioi] at hq;exact hq.out
    rw [(ratio_derivative p).deriv];apply mul_neg_of_pos_of_neg
    · unfold pd;positivity [hpos p]
    · unfold Hd;exact div_neg_of_neg_of_pos (neg_neg_of_pos (nonextreme p)) (hor_denom p)
theorem ratio_action {q:ℝ}(qp:0<q)(q1:q≠1):
    ratio q=q/(q-1)*(1-((H q)^4+(H q)^2)/2):=by
  have S:=smooth_eq qp
  have hp:=hpos qp
  have neq:H q≠1:=by intro h;rw [h] at S;norm_num at S;exact q1 S
  let h:=H q
  have non:2*h^2-1≠0:=(nonextreme qp).ne'
  have E:q=h/(2*h^2-1):=(eq_div_iff non).mpr S
  have e:q-1=(1-h)*(2*h+1)/(2*h^2-1):=by
    apply (eq_div_iff non).mpr
    change (q-1)*(2*h^2-1)=(1-h)*(2*h+1)
    linear_combination S
  change ratioH h=q/(q-1)*(1-(h^4+h^2)/2)
  have n1:1-h≠0:=sub_ne_zero.mpr (Ne.symm neq)
  have n2:2*h+1≠0:=by positivity
  have a:q/(q-1)=h/((1-h)*(2*h+1)):=by rw [e,E,div_div_div_cancel_right₀ non]
  rw [a,show 1-(h^4+h^2)/2=(1-h)*(h+1)*(h^2+2)/2 by ring];unfold ratioH
  field_simp [n1,n2] <;>ring

theorem at_one:ratio 1=1 ∧ HasDerivAt ratio (-1/2) 1:=by
  constructor
  · norm_num [ratio,ratioH,one]
  · apply (ratio_derivative (by norm_num:0<(1:ℝ))).congr_deriv
    norm_num [pd,Hd,one]
#print axioms ratio_action
#print axioms strict_decrease
#print axioms at_one
end AdS5CFT4.Moduli.RenyiRebuilt
