import AdS5CFT4.Gauge.STUOpticalAllIngoing
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology BigOperators
set_option maxHeartbeats 400000

def optPairWork{Q:Charge}{h:ℝ}{s:ℂ}(m n:Canonical Q h s)(u:ℝ):ℂ:=
  ∑i:Fin 3,(m.U u i*n.J u i-m.J u i*n.U u i)

theorem opt_pair_work_jet{Q:Charge}{h:ℝ}{s:ℂ}(m n:Canonical Q h s){u:ℝ}(hu:u∈exterior):HasDerivAt (optPairWork m n) 0 u:=by
  have D (i:Fin 3):= ((m.uJet u hu i).mul (n.jJet u hu i)).sub ((m.jJet u hu i).mul (n.uJet u hu i))
  have E:=((D 0).add (D 1)).add (D 2)
  unfold optPairWork
  simp only [Fin.sum_univ_three] at E ⊢
  apply E.congr_deriv
  unfold overlapC
  simp only [Fin.sum_univ_three]
  ring

theorem opt_pair_work_const{Q:Charge}{h:ℝ}{s:ℂ}(m n:Canonical Q h s){u v:ℝ}(hu:u∈exterior)(hv:v∈exterior):optPairWork m n u=optPairWork m n v:=by
  have D (x:ℝ)(hx:x∈exterior):HasDerivAt (optPairWork m n) 0 x:=opt_pair_work_jet m n hx
  exact isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun x hx=>(D x hx).differentiableAt.differentiableWithinAt) (differentiableOn_const (c:=optPairWork m n v))
    (fun x hx=>by rw [(D x hx).deriv,deriv_const]) hv rfl hu

def optEFPair{Q:Charge}{h:ℝ}{s:ℂ}(m n:EFMode Q h s)(u:ℝ):ℂ:=
  ∑i:Fin 3,(m.a u i*efMomentum Q h s n.a n.da u i-efMomentum Q h s m.a m.da u i*n.a u i)

theorem opt_pair_work_factor{Q:Charge}{h:ℝ}{s:ℂ}(m n:EFMode Q h s)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(u:ℝ):
    optPairWork (canonical m hp qp temp) (canonical n hp qp temp) u=(multiplier Q h s u)^2*optEFPair m n u:=by
  unfold optPairWork optEFPair
  simp only [Fin.sum_univ_three, canonical]
  ring

theorem opt_ingoing_pair_zero{Q:Charge}{h:ℝ}{s:ℂ}{c d:CVec}(U:Ingoing Q h s c)(V:Ingoing Q h s d)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hs:0<s.re){u:ℝ}(hu:u∈exterior):
    optEFPair (ingoingEF U hp qp temp) (ingoingEF V hp qp temp) u=0:=by
  let m:=ingoingEF U hp qp temp
  let n:=ingoingEF V hp qp temp
  let M:=canonical m hp qp temp
  let N:=canonical n hp qp temp
  have C (i:Fin 3):Tendsto (fun u=>m.a u i*efMomentum Q h s n.a n.da u i-efMomentum Q h s m.a m.da u i*n.a u i)
      (𝓝[<] (1:ℝ)) (𝓝 (c i*(-s*(α Q h 1 i:ℂ)*d i)-(-s*(α Q h 1 i:ℂ)*c i)*d i)):=
    ((ingoing_horizon_a U hp qp temp i).mul (ingoing_horizon_momentum V hp qp temp i)).sub
      ((ingoing_horizon_momentum U hp qp temp i).mul (ingoing_horizon_a V hp qp temp i))
  have T:Tendsto (optEFPair m n) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have E:=((C 0).add (C 1)).add (C 2)
    convert E using 1
    · unfold optEFPair;funext y;simp [Fin.sum_univ_three] <;>ring
    · congr 1;ring
  have L:=((multiplier_decay hp qp temp hs).pow 2).mul T
  simp only [zero_pow (by norm_num:2≠0),zero_mul] at L
  have W:Tendsto (optPairWork M N) (𝓝[<] (1:ℝ)) (𝓝 0):=L.congr (fun y=>(opt_pair_work_factor m n hp qp temp y).symm)
  have H:Tendsto (optPairWork M N) (𝓝[<] (1:ℝ)) (𝓝 (optPairWork M N u)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with y hy
    change optPairWork M N u=optPairWork M N y
    exact @opt_pair_work_const Q h s M N u y hu hy
  have Z:=tendsto_nhds_unique H W
  change optPairWork (canonical m hp qp temp) (canonical n hp qp temp) u=0 at Z
  rw [opt_pair_work_factor m n hp qp temp u] at Z
  exact (mul_eq_zero.mp Z).resolve_left (pow_ne_zero _ (multiplier_nonzero Q h s u))
#print axioms opt_pair_work_const
#print axioms opt_ingoing_pair_zero
end AdS5CFT4.Gauge.STUOpticalAll
