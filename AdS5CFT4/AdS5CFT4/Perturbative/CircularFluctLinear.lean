import AdS5CFT4.Perturbative.CircularFluctGeometry

/-! # The linear equations are derivatives of the actual sigma model

The exact angular Euler residuals use the velocity momenta of CircularFluctGeometry.
Fix global time t=κτ (a legitimate restricted perturbation ansatz). Perturb
ψ=π/4+εr, α=ωτ+εa, β=mσ+εb, keeping all first derivatives and wave operators
from actual variations. Their derivatives and both linear Virasoro constraints
are computed at ε=0, not obtained by prescribing a presumed quadratic spectrum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CircularFluct
open Real
structure Jet where
  q : ℝ
  dt : ℝ
  ds : ℝ
  box : ℝ

def radialE (p a b : Jet) :=
  p.box+2*sin (2*p.q)*(a.dt*b.dt-a.ds*b.ds)
def alphaE (p a b : Jet) :=
  a.box+cos (2*p.q)*b.box-2*sin (2*p.q)*(p.dt*b.dt-p.ds*b.ds)
def betaE (p a b : Jet) :=
  b.box+cos (2*p.q)*a.box-2*sin (2*p.q)*(p.dt*a.dt-p.ds*a.ds)

/-- The angular residuals are really ∂τPτ+∂σPσ−∂L/∂q on arbitrary
coordinate jets (with the appropriate actual t/s first derivatives). -/
theorem actual_EL (p a b : Jet) (rt2 rs2 at2 as2 bt2 bs2 : ℝ)
    (R : p.box=rt2-rs2) (A : a.box=at2-as2) (B : b.box=bt2-bs2) :
    radialE p a b=rt2-rs2-deriv (fun q=>lag q p.dt a.dt b.dt p.ds a.ds b.ds) p.q ∧
    alphaE p a b=
      deriv (fun e=>a.dt+e*at2+cos (2*(p.q+e*p.dt))*(b.dt+e*bt2)) 0 -
      deriv (fun e=>a.ds+e*as2+cos (2*(p.q+e*p.ds))*(b.ds+e*bs2)) 0 ∧
    betaE p a b=
      deriv (fun e=>b.dt+e*bt2+cos (2*(p.q+e*p.dt))*(a.dt+e*at2)) 0 -
      deriv (fun e=>b.ds+e*bs2+cos (2*(p.q+e*p.ds))*(a.ds+e*as2)) 0 := by
  have D (v w : ℝ) : HasDerivAt (fun e:ℝ=>v+e*w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const w).const_add v
  have d (d a b a2 b2 : ℝ) :
      deriv (fun e:ℝ=>a+e*a2+cos (2*(p.q+e*d))*(b+e*b2)) 0 =
        a2-2*sin (2*p.q)*d*b+cos (2*p.q)*b2 := by
    simpa using (momentum_derivative (D p.q d) (D a a2) (D b b2)).deriv
  rw [(lag_p_deriv _ _ _ _ _ _ _).deriv]
  simp only [d,radialE,alphaE,betaE,R,A,B]
  constructor
  · ring
  · constructor <;> ring

def perturb (base v : Jet) (e : ℝ) : Jet :=
  ⟨base.q+e*v.q,base.dt+e*v.dt,base.ds+e*v.ds,base.box+e*v.box⟩
def p0 : Jet := ⟨π/4,0,0,0⟩
def a0 (ω t:ℝ) : Jet := ⟨ω*t,ω,0,0⟩
def b0 (m s:ℝ) : Jet := ⟨m*s,0,m,0⟩

theorem affineD (v w : ℝ) : HasDerivAt (fun e:ℝ=>v+e*w) w 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const w).const_add v

theorem cosD (r:ℝ) : HasDerivAt (fun e:ℝ=>cos (2*(π/4+e*r))) (-2*r) 0 := by
  have D:=((affineD (π/4) r).const_mul 2).cos
  have h : (2:ℝ)*(π/4+0*r)=π/2 := by ring
  convert D using 1 <;> try rfl
  simp only [zero_mul,add_zero,show (2:ℝ)*(π/4)=π/2 by ring,sin_pi_div_two]
  ring

theorem sinD (r:ℝ) : HasDerivAt (fun e:ℝ=>sin (2*(π/4+e*r))) 0 0 := by
  have D:=((affineD (π/4) r).const_mul 2).sin
  have h : (2:ℝ)*(π/4+0*r)=π/2 := by ring
  convert D using 1 <;> try rfl
  simp only [zero_mul,add_zero,show (2:ℝ)*(π/4)=π/2 by ring,cos_pi_div_two]

theorem linear_radial (ω m t s:ℝ) (r a b:Jet) :
    HasDerivAt (fun e=>radialE (perturb p0 r e) (perturb (a0 ω t) a e) (perturb (b0 m s) b e))
      (r.box+2*(ω*b.dt-m*a.ds)) 0 := by
  have D:= (affineD 0 r.box).add (((sinD r.q).const_mul 2).mul
      (((affineD ω a.dt).mul (affineD 0 b.dt)).sub ((affineD 0 a.ds).mul (affineD m b.ds))))
  convert D using 1
  · rfl
  · simp only [zero_mul,add_zero,zero_add,sub_zero]
    rw [show (2:ℝ)*(π/4)=π/2 by ring,sin_pi_div_two]
    ring

theorem linear_alpha (ω m t s:ℝ) (r a b:Jet) :
    HasDerivAt (fun e=>alphaE (perturb p0 r e) (perturb (a0 ω t) a e) (perturb (b0 m s) b e))
      (a.box+2*m*r.ds) 0 := by
  have D:= ((affineD 0 a.box).add ((cosD r.q).mul (affineD 0 b.box))).sub
    (((sinD r.q).const_mul 2).mul
      (((affineD 0 r.dt).mul (affineD 0 b.dt)).sub ((affineD 0 r.ds).mul (affineD m b.ds))))
  convert D using 1
  · rfl
  · simp only [zero_mul,add_zero,zero_add,sub_zero]
    rw [show (2:ℝ)*(π/4)=π/2 by ring,cos_pi_div_two,sin_pi_div_two]
    ring

theorem linear_beta (ω m t s:ℝ) (r a b:Jet) :
    HasDerivAt (fun e=>betaE (perturb p0 r e) (perturb (a0 ω t) a e) (perturb (b0 m s) b e))
      (b.box-2*ω*r.dt) 0 := by
  have D:= ((affineD 0 b.box).add ((cosD r.q).mul (affineD 0 a.box))).sub
    (((sinD r.q).const_mul 2).mul
      (((affineD 0 r.dt).mul (affineD ω a.dt)).sub ((affineD 0 r.ds).mul (affineD 0 a.ds))))
  convert D using 1
  · rfl
  · simp only [zero_mul,add_zero,zero_add,sub_zero]
    rw [show (2:ℝ)*(π/4)=π/2 by ring,cos_pi_div_two,sin_pi_div_two]
    ring

def mixed (p a b:Jet) := metric p.q p.dt a.dt b.dt p.ds a.ds b.ds
def diagonal (κ:ℝ) (p a b:Jet) :=
  metric p.q p.dt a.dt b.dt p.dt a.dt b.dt +
    metric p.q p.ds a.ds b.ds p.ds a.ds b.ds-κ^2

theorem linear_mixed (ω m t s:ℝ) (r a b:Jet) :
    HasDerivAt (fun e=>mixed (perturb p0 r e) (perturb (a0 ω t) a e) (perturb (b0 m s) b e))
      (ω*a.ds+m*b.dt-2*ω*m*r.q) 0 := by
  have D:= (((affineD 0 r.dt).mul (affineD 0 r.ds)).add
    ((affineD ω a.dt).mul (affineD 0 a.ds))).add ((affineD 0 b.dt).mul (affineD m b.ds))
  have F:=(cosD r.q).mul (((affineD ω a.dt).mul (affineD m b.ds)).add
    ((affineD 0 b.dt).mul (affineD 0 a.ds)))
  convert D.add F using 1
  · rfl
  · simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,zero_mul,mul_zero,add_zero,zero_add]
    rw [show (2:ℝ)*(π/4)=π/2 by ring,cos_pi_div_two]
    ring

theorem linear_diagonal (κ ω m t s:ℝ) (r a b:Jet) :
    HasDerivAt (fun e=>diagonal κ (perturb p0 r e) (perturb (a0 ω t) a e) (perturb (b0 m s) b e))
      (2*(ω*a.dt+m*b.ds)) 0 := by
  have D (p a b p' a' b' : ℝ) :=
    ((((affineD p p').mul (affineD p p')).add ((affineD a a').mul (affineD a a'))).add
      ((affineD b b').mul (affineD b b'))).add ((cosD r.q).mul
        (((affineD a a').mul (affineD b b')).add ((affineD b b').mul (affineD a a'))))
  convert ((D 0 ω 0 r.dt a.dt b.dt).add (D 0 0 m r.ds a.ds b.ds)).sub_const (κ^2) using 1
  · rfl
  · simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,zero_mul,mul_zero,add_zero,zero_add]
    rw [show (2:ℝ)*(π/4)=π/2 by ring,cos_pi_div_two]
    ring

end AdS5CFT4.Perturbative.CircularFluct
#print axioms AdS5CFT4.Perturbative.CircularFluct.actual_EL
#print axioms AdS5CFT4.Perturbative.CircularFluct.linear_radial
#print axioms AdS5CFT4.Perturbative.CircularFluct.linear_alpha
#print axioms AdS5CFT4.Perturbative.CircularFluct.linear_beta
#print axioms AdS5CFT4.Perturbative.CircularFluct.linear_mixed
#print axioms AdS5CFT4.Perturbative.CircularFluct.linear_diagonal
