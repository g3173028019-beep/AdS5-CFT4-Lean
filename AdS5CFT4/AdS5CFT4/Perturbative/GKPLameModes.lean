import AdS5CFT4.Perturbative.GKPJacobiAmplitude

/-! The true three Jacobi band-edge waves of the one-gap
transverse Lamé operator around the selected folded string.
Eigenvalue identities derive from actual measured derivatives,
not an assumed elliptic spectrum. Global completeness of all
Bloch bands is outside this short result. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Filter Set MeasureTheory
open scoped Topology

def potential(p:Modulus)(x:ℝ):ℝ:=2*p.k^2*sn p x^2

theorem sn_second(p:Modulus)(x:ℝ):
    HasDerivAt (deriv (sn p)) ((potential p x-(1+p.k^2))*sn p x) x:=by
  have E:deriv (sn p)=fun x=>cn p x*dn p x:=funext (fun x=>(sn_jet p x).deriv)
  rw [E]
  convert (cn_jet p x).mul (dn_jet p x) using 1
  unfold potential
  nlinarith [congrArg (fun y:ℝ=>sn p x*y) (dn_sq p x),
    congrArg (fun y:ℝ=>p.k^2*sn p x*y) (sn_cn_sq p x)]

theorem cn_second(p:Modulus)(x:ℝ):
    HasDerivAt (deriv (cn p)) ((potential p x-1)*cn p x) x:=by
  have E:deriv (cn p)=fun x=>-sn p x*dn p x:=funext (fun x=>(cn_jet p x).deriv)
  rw [E]
  convert (sn_jet p x).neg.mul (dn_jet p x) using 1
  simp only [Pi.neg_apply]
  unfold potential
  nlinarith [congrArg (fun y:ℝ=>cn p x*y) (dn_sq p x)]

theorem dn_second(p:Modulus)(x:ℝ):
    HasDerivAt (deriv (dn p)) ((potential p x-p.k^2)*dn p x) x:=by
  have E:deriv (dn p)=fun x=>-p.k^2*sn p x*cn p x:=funext (fun x=>(dn_jet p x).deriv)
  rw [E]
  convert ((sn_jet p x).const_mul (-(p.k^2))).mul (cn_jet p x) using 1
  unfold potential
  nlinarith [congrArg (fun y:ℝ=>p.k^2*dn p x*y) (sn_cn_sq p x)]

def lameOp(p:Modulus)(f:ℝ→ℝ)(x:ℝ):ℝ:=-deriv (deriv f) x+potential p x*f x

theorem lame_sn(p:Modulus)(x:ℝ):lameOp p (sn p) x=(1+p.k^2)*sn p x:=by
  unfold lameOp
  rw [(sn_second p x).deriv]
  ring
theorem lame_cn(p:Modulus)(x:ℝ):lameOp p (cn p) x=cn p x:=by
  unfold lameOp
  rw [(cn_second p x).deriv]
  ring
theorem lame_dn(p:Modulus)(x:ℝ):lameOp p (dn p) x=p.k^2*dn p x:=by
  unfold lameOp
  rw [(dn_second p x).deriv]
  ring

theorem sn_periodic_full(p:Modulus)(x:ℝ):sn p (x+2*halfPeriod p)=sn p x:=by
  rw [show x+2*halfPeriod p=(x+halfPeriod p)+halfPeriod p by ring,sn_antiperiod,sn_antiperiod,neg_neg]
theorem cn_periodic_full(p:Modulus)(x:ℝ):cn p (x+2*halfPeriod p)=cn p x:=by
  rw [show x+2*halfPeriod p=(x+halfPeriod p)+halfPeriod p by ring,cn_antiperiod,cn_antiperiod,neg_neg]
theorem dn_periodic_full(p:Modulus)(x:ℝ):dn p (x+2*halfPeriod p)=dn p x:=by
  rw [show x+2*halfPeriod p=(x+halfPeriod p)+halfPeriod p by ring,dn_period,dn_period]

theorem sn_nontrivial(p:Modulus):sn p≠fun _=>0:=by
  intro E
  have D:deriv (sn p) 0=1:=by rw [(sn_jet p 0).deriv,(jacobi_initial p).2.1,(jacobi_initial p).2.2];ring
  rw [E,deriv_const] at D
  norm_num at D

theorem cn_nontrivial(p:Modulus):cn p≠fun _=>0:=by
  intro E
  have H:=congrFun E 0
  rw [(jacobi_initial p).2.1] at H
  norm_num at H

theorem dn_nontrivial(p:Modulus):dn p≠fun _=>0:=by
  intro E
  have H:=congrFun E 0
  rw [(jacobi_initial p).2.2] at H
  norm_num at H

#print axioms lame_sn
#print axioms lame_cn
#print axioms lame_dn
end AdS5CFT4.Perturbative.GKP.Lame
