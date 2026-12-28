import AdS5CFT4.Protected.MultipletCrossMoment
import AdS5CFT4.Protected.MultipletSeedMeasure
/-! # One absolutely convergent local AdS₅ contact realizing the Ward remainder
All four signed contact profiles use a common prefactor and the same positive
real Mellin strip, with its actual crossed Jacobian. -/
noncomputable section
namespace AdS5CFT4.Protected.MultipletCross
open Real Set Filter MeasureTheory
open Witten Witten.Contact Witten.Contact.Four Witten.Contact.Four.Mellin
open MultipletWard
def localShape (S T:ℝ) (u:Pair):=
  (4*(1+S^2+T^2)-16*(S*T+S+T))/(π^2/2)*DProfile 2 u+
  2/(π^2/2)*(S*T*dProfile 2 u+S*tProfile 2 u+T*kProfile 2 u)
theorem local_witten (b:Strip) (hd:b.d=2) (S T:ℝ):
    (∫ u,weight b.s b.t u*localShape S T u ∂pairs)=localTerm b.s b.t b.k S T*gammaW b:=by
  let A:ℝ:=(4*(1+S^2+T^2)-16*(S*T+S+T))/(π^2/2)
  let B:ℝ:=2/(π^2/2)
  let w:=weight b.s b.t
  let F (p:Pair→ℝ) (u:Pair):=w u*p u
  have E (u:Pair):w u*localShape S T u=A*F (DProfile b.d) u+
    B*((S*T)*F (dProfile b.d) u+S*F (tProfile b.d) u+T*F (kProfile b.d) u):=by
    unfold A B F localShape;rw [hd];ring
  have h0:=zero_L1 b;have h1:=(d_L1 b).const_mul (S*T);have h2:=(t_L1 b).const_mul S;have h3:=(k_L1 b).const_mul T
  have hs:Integrable (fun u=>(S*T)*F (dProfile b.d) u+S*F (tProfile b.d) u+T*F (kProfile b.d) u) pairs:=(h1.add h2).add h3
  change (∫ u,w u*localShape S T u ∂pairs)=_
  have i12:=integral_add h1 h2
  have i123:=integral_add (h1.add h2) h3
  simp only [Pi.add_apply] at i12 i123
  simp_rw [E];rw [integral_add (h0.const_mul A) (hs.const_mul B),integral_const_mul,integral_const_mul,i123,
    i12,integral_const_mul,integral_const_mul,integral_const_mul]
  change A*(∫ uv,weight b.s b.t uv*DProfile b.d uv ∂pairs)+B*((S*T)*(∫ uv,weight b.s b.t uv*dProfile b.d uv ∂pairs)+
    S*(∫ uv,weight b.s b.t uv*tProfile b.d uv ∂pairs)+T*(∫ uv,weight b.s b.t uv*kProfile b.d uv ∂pairs))=_
  have Z:(∫ uv,weight b.s b.t uv*DProfile b.d uv ∂pairs)=amplitude b.d*gammaW b:=constant_contact b
  have D:(∫ uv,weight b.s b.t uv*dProfile b.d uv ∂pairs)=pairPolynomial b.d b.s*amplitude b.d*gammaW b:=derivative_mellin b
  rw [Z,D,t_moment,k_moment,hd,bf_amplitude,bf_amplitude,bf_amplitude]
  have a:amplitude 2=π^2/2:=by unfold amplitude;norm_num [Real.Gamma_two]
  rw [a];unfold A B localTerm;field_simp [pi_ne_zero] <;> ring
theorem contact_plus_exchanges (b:Strip) (hd:b.d=2) (S T:ℝ) (rs:b.s≠1) (rt:b.t≠1) (rk:b.k≠1):
    (∫ u,weight b.s b.t u*localShape S T u ∂pairs)+exchanges b.s b.t b.k S T*gammaW b=
    rationalWard b.s b.t S T*gammaW b:=by
  have st:b.s+b.t+b.k=2:=by unfold Strip.k;linear_combination hd
  rw [local_witten b hd,reduce b.s b.t b.k S T st b.hs.ne' b.ht.ne' b.hk.ne'
    (by linarith [b.hs]) (by linarith [b.ht]) (by linarith [b.hk]),
    ←exchange_plus_local b.s b.t b.k S T st rs rt rk];ring
end AdS5CFT4.Protected.MultipletCross
#print axioms AdS5CFT4.Protected.MultipletCross.local_witten
#print axioms AdS5CFT4.Protected.MultipletCross.contact_plus_exchanges
