import AdS5CFT4.Gauge.RCurrentJJJColor
/-! Genuine four-dimensional Fourier kinematics for two transverse
polarizations and the incoming longitudinal gauge parameter. All
indices of both original spatial curls are contracted. Momentum
conservation cancels the mixed polarization terms; no transverse
three-point function structure is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentJJJ
open Matrix
open scoped BigOperators
abbrev Vec:=Fin 4→ℝ
def dot(p e:Vec):ℝ:=∑μ:Fin 4,p μ*e μ
def wedge(p e:Vec)(i j:Fin 4):ℝ:=p i*e j-p j*e i
def incoming(p q:Vec):Vec:=fun μ=> -p μ-q μ
def curlPair(p e r f:Vec):ℝ:=∑μ:Fin 4,∑ν:Fin 4,wedge p e μ ν*wedge r f μ ν

theorem dot_comm(p q:Vec):dot p q=dot q p:=by
  unfold dot
  simp_rw [mul_comm]
theorem dot_incoming(p q e:Vec):dot (incoming p q) e= -dot p e-dot q e:=by
  unfold incoming dot
  simp only [sub_mul,neg_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
theorem actual_curl_pair(p e r f:Vec):
    curlPair p e r f=2*(dot p r*dot e f-dot p f*dot e r):=by
  simp [curlPair,wedge,dot,Fin.sum_univ_four]
  ring

theorem true_longitudinal_kinematics(p q e f:Vec)
    (hp:dot p e=0)(hq:dot q f=0):
    curlPair p e (incoming p q) f-curlPair q f (incoming p q) e=
      2*(dot q q-dot p p)*dot e f:=by
  rw [actual_curl_pair,actual_curl_pair]
  have L(x:Vec):dot x (incoming p q)= -dot x p-dot x q:=by
    rw [dot_comm x (incoming p q),dot_incoming,dot_comm p x,dot_comm q x]
  rw [L,L,L,L,dot_comm q p,dot_comm f e,dot_comm e p,dot_comm e q,dot_comm f q,dot_comm f p,hp,hq]
  ring

def phase(p x:Vec):ℂ:=Complex.exp ((dot p x:ℝ)*Complex.I)
def step(x:Vec)(μ:Fin 4)(t:ℝ):Vec:=fun i=>x i+(if i=μ then t else 0)
theorem actual_dot_step(p x:Vec)(μ:Fin 4)(t:ℝ):
    dot p (step x μ t)=dot p x+p μ*t:=by
  unfold dot step
  simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
theorem actual_phase_jet(p x:Vec)(μ:Fin 4):
    HasDerivAt (fun t=>phase p (step x μ t))
      ((p μ:ℂ)*Complex.I*phase p x) 0:=by
  simp_rw [phase,actual_dot_step]
  have D:=((hasDerivAt_id' (0:ℝ)).const_mul (p μ)).const_add (dot p x)
  have E:=((D.ofReal_comp.mul_const Complex.I).cexp)
  apply E.congr_deriv
  simp
  ring
theorem actual_phase_conservation(p q x:Vec):
    phase (incoming p q) x*phase p x*phase q x=1:=by
  unfold phase
  rw [←Complex.exp_add,←Complex.exp_add,dot_incoming]
  have E:(((-dot p x-dot q x:ℝ):ℂ)*Complex.I+(dot p x:ℂ)*Complex.I+
    (dot q x:ℂ)*Complex.I)=0:=by push_cast;ring
  rw [E,Complex.exp_zero]
#print axioms actual_curl_pair
#print axioms true_longitudinal_kinematics
#print axioms actual_phase_jet
#print axioms actual_phase_conservation
end AdS5CFT4.Gauge.RCurrentJJJ
