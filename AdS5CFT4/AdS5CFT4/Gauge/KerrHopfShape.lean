import AdS5CFT4.Gauge.KerrHopfAttractor
/-! Selected physical squashing Hessian at fixed volume and fixed
electric charge. In χ=V−U and p=2U+V the actual kinetic coefficient
is −2Φ/3 for χ; the isolated homogeneous χ mass is therefore
−3Wχχ/(4Φ). Full dynamical dilaton/backreaction and all KK towers
are separate. Comparison: arXiv:2106.00649 eqs. (3.4),(3.26). -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrHopf
open Real
def shapePotential(L Q U V t:ℝ):ℝ:=pot L Q (U-t/3) (V+2*t/3)
def shapeExpanded(L Q U V t:ℝ):ℝ:=
  8*exp V*exp ((2/3)*t)-2*exp (-2*U+3*V)*exp ((8/3)*t)+12/L^2*exp (2*U+V)-
    Q^2/2*exp (-2*U-3*V)*exp ((-4/3)*t)
theorem actual_shape_expansion(L Q U V t:ℝ):shapePotential L Q U V t=shapeExpanded L Q U V t:=by
  unfold shapePotential pot shapeExpanded
  have A:exp (V+2*t/3)=exp V*exp ((2/3)*t):=by rw [←exp_add];congr 1;ring
  have B:exp (-2*(U-t/3)+3*(V+2*t/3))=exp (-2*U+3*V)*exp ((8/3)*t):=by rw [←exp_add];congr 1;ring
  have C:2*(U-t/3)+(V+2*t/3)=2*U+V:=by ring
  have D:exp (-2*(U-t/3)-3*(V+2*t/3))=exp (-2*U-3*V)*exp ((-4/3)*t):=by rw [←exp_add];congr 1;ring
  rw [A,B,C,D]
  ring
def shapeFirst(Q U V t:ℝ):ℝ:=
  16/3*exp V*exp ((2/3)*t)-16/3*exp (-2*U+3*V)*exp ((8/3)*t)+
    2/3*Q^2*exp (-2*U-3*V)*exp ((-4/3)*t)
def shapeSecond(Q U V t:ℝ):ℝ:=
  32/9*exp V*exp ((2/3)*t)-128/9*exp (-2*U+3*V)*exp ((8/3)*t)-
    8/9*Q^2*exp (-2*U-3*V)*exp ((-4/3)*t)
private theorem exp_linear(a t:ℝ):HasDerivAt (fun t=>exp (a*t)) (exp (a*t)*a) t:=by simpa using ((hasDerivAt_id' t).const_mul a).exp
theorem shape_jet(L Q U V t:ℝ):HasDerivAt (shapePotential L Q U V) (shapeFirst Q U V t) t:=by
  rw [show shapePotential L Q U V=shapeExpanded L Q U V from funext (actual_shape_expansion L Q U V)]
  unfold shapeExpanded
  have A:=((exp_linear (2/3) t).const_mul (8*exp V))
  have B:=((exp_linear (8/3) t).const_mul (2*exp (-2*U+3*V)))
  have D:=((exp_linear (-4/3) t).const_mul (Q^2/2*exp (-2*U-3*V)))
  have E:=(((A.sub B).add_const (12/L^2*exp (2*U+V))).sub D)
  convert E using 1
  unfold shapeFirst
  ring
theorem shape_second_jet(Q U V t:ℝ):HasDerivAt (shapeFirst Q U V) (shapeSecond Q U V t) t:=by
  unfold shapeFirst
  have A:=((exp_linear (2/3) t).const_mul (16/3*exp V))
  have B:=((exp_linear (8/3) t).const_mul (16/3*exp (-2*U+3*V)))
  have D:=((exp_linear (-4/3) t).const_mul (2/3*Q^2*exp (-2*U-3*V)))
  convert ((A.sub B).add D) using 1
  unfold shapeSecond
  ring
theorem actual_hessian(L Q U V:ℝ):
    deriv (deriv (shapePotential L Q U V)) 0=shapeSecond Q U V 0:=by
  have E:deriv (shapePotential L Q U V)=shapeFirst Q U V:=by
    funext t;exact (shape_jet L Q U V t).deriv
  rw [E,(shape_second_jet Q U V 0).deriv]
def shapeMass(Q2 x y:ℝ):ℝ:= -8/(3*x)+32*y/(3*x^2)+2*Q2/(3*x^2*y^2)
theorem shape_mass_normalized(L Q U V:ℝ):
    -3*deriv (deriv (shapePotential L Q U V)) 0/(4*dilaton U V)=
      shapeMass (Q^2) (exp (2*U)) (exp (2*V)):=by
  rw [actual_hessian]
  unfold shapeSecond shapeMass dilaton
  simp only [mul_zero,exp_zero,mul_one]
  have H:exp (2*U+V)=exp (2*U)*exp V:=exp_add _ _
  have E:exp (-2*U+3*V)=exp V*exp (2*V)/exp (2*U):=by rw [←exp_add,←exp_sub];congr 1;ring
  have D:exp (-2*U-3*V)=1/(exp (2*U)*exp V*(exp (2*V))):=by
    rw [←exp_add,←exp_add,one_div,←exp_neg];congr 1;ring
  have V2:exp (2*V)=(exp V)^2:=by rw [←Real.exp_natCast_mul];norm_num
  rw [H,E,D,V2]
  field_simp [(exp_pos (2*U)).ne',(exp_pos (2*V)).ne',(exp_pos V).ne'] <;>ring
theorem physical_shape_mass {L u w:ℝ}(hl:0<L)(hu:0<u)(he:AdS5CFT4.Moduli.EqualSpin.nonext u w=0):
    throatR2Sq L u*shapeMass ((throatQ L u w)^2) (throatX L u) (throatY L u)=
      (8*u+6)/(3*u+1):=by
  rw [throatQsq hl hu he]
  unfold throatR2Sq shapeMass throatX throatY KerrExtreme.fiberSq KerrExtreme.radiusSq KerrExtreme.jSq
  field_simp [hl.ne',hu.ne',show u+1≠0 by positivity,show 3*u+1≠0 by positivity] <;>ring
def paperQ(L u:ℝ):ℝ:=(throatY L u/throatX L u-2)/8
theorem paperQ_map {L u:ℝ}(hl:0<L)(hu:0<u):paperQ L u=u/4:=by
  unfold paperQ throatY throatX KerrExtreme.fiberSq
  field_simp [hl.ne',hu.ne'] <;>ring
theorem published_mass_match {L u w:ℝ}(hl:0<L)(hu:0<u)(he:AdS5CFT4.Moduli.EqualSpin.nonext u w=0):
    throatR2Sq L u*shapeMass ((throatQ L u w)^2) (throatX L u) (throatY L u)=
      (6+32*paperQ L u)/(1+12*paperQ L u):=by
  rw [physical_shape_mass hl hu he,paperQ_map hl hu]
  ring_nf
theorem physical_hessian_readout {L u w:ℝ}(hl:0<L)(hu:0<u)(he:AdS5CFT4.Moduli.EqualSpin.nonext u w=0):
    let U:=log (throatX L u)/2
    let V:=log (throatY L u)/2
    throatR2Sq L u*(-3*deriv (deriv (shapePotential L (throatQ L u w) U V)) 0/(4*dilaton U V))=
      (6+32*paperQ L u)/(1+12*paperQ L u):=by
  dsimp
  rw [shape_mass_normalized]
  have X:0<throatX L u:=by unfold throatX;positivity
  have Y:0<throatY L u:=by unfold throatY KerrExtreme.fiberSq;positivity
  rw [show 2*(log (throatX L u)/2)=log (throatX L u) by ring, exp_log X,
      show 2*(log (throatY L u)/2)=log (throatY L u) by ring, exp_log Y]
  exact published_mass_match hl hu he
#print axioms actual_hessian
#print axioms shape_mass_normalized
#print axioms published_mass_match
#print axioms physical_hessian_readout
end AdS5CFT4.Gauge.KerrHopf
