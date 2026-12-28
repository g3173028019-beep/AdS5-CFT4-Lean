import AdS5CFT4.Gauge.TwistedMagneticAnomaly
/-! Positive hyperbolic triangle branch of the twisted compactification:
∑a_i=1, 0<a_i<1/2. Two flavor mixing parameters and three independent
fluxes. The shared algebraic identities will be used independently in
c-extremization and the actual STU BPS equations. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.Triangle
open Real
open AdS5CFT4.Protected.Cartan
open scoped BigOperators
structure Positive (a:ThreeR):Prop where
  sum : a 0+a 1+a 2=1
  pos : ∀i,0<a i
  half : ∀i,a i<1/2
def b(a:ThreeR)(i:Fin 3):ℝ:=1-2*a i
def A(a:ThreeR)(i:Fin 3):ℝ:=a i*b a i
def D(a:ThreeR):ℝ:=A a 0+A a 1+A a 2
def P(a:ThreeR):ℝ:=b a 0*b a 1*b a 2
def J(a:ThreeR):ℝ:=A a 0*A a 1*A a 2
def prod(a:ThreeR):ℝ:=a 0*a 1*a 2
theorem bpos {a:ThreeR}(ha:Positive a)(i:Fin 3):0<b a i:=by unfold b;linarith [ha.half i]
theorem Apos {a:ThreeR}(ha:Positive a)(i:Fin 3):0<A a i:=mul_pos (ha.pos i) (bpos ha i)
theorem Dpos {a:ThreeR}(ha:Positive a):0<D a:=add_pos (add_pos (Apos ha 0) (Apos ha 1)) (Apos ha 2)
theorem Ppos {a:ThreeR}(ha:Positive a):0<P a:=mul_pos (mul_pos (bpos ha 0) (bpos ha 1)) (bpos ha 2)
theorem Jpos {a:ThreeR}(ha:Positive a):0<J a:=mul_pos (mul_pos (Apos ha 0) (Apos ha 1)) (Apos ha 2)
theorem prodpos {a:ThreeR}(ha:Positive a):0<prod a:=mul_pos (mul_pos (ha.pos 0) (ha.pos 1)) (ha.pos 2)
theorem J_factor (a:ThreeR):J a=prod a*P a:=by unfold J prod P A;ring
theorem D_trace {a:ThreeR}(ha:Positive a):
    D a=1-2*((a 0)^2+(a 1)^2+(a 2)^2):=by
  unfold D A b;linear_combination (norm:=ring_nf) ha.sum
theorem D_product {a:ThreeR}(ha:Positive a):
    D a=b a 0*b a 1+b a 0*b a 2+b a 1*b a 2:=by
  unfold D A b
  have E:a 2=1-a 0-a 1:=by linarith [ha.sum]
  rw [E];ring
theorem actual_individual {a:ThreeR}(ha:Positive a)(i:Fin 3):
    A a i*(D a-2*A a i)=a i*P a:=by
  have E:a 2=1-a 0-a 1:=by linarith [ha.sum]
  fin_cases i
  · change A a 0*(D a-2*A a 0)=a 0*P a
    unfold D A P b;rw [E];ring
  · change A a 1*(D a-2*A a 1)=a 1*P a
    unfold D A P b;rw [E];ring
  · change A a 2*(D a-2*A a 2)=a 2*P a
    unfold D A P b;rw [E];ring

theorem actual_discriminant {a:ThreeR}(ha:Positive a):0<4*a 0*a 1-(b a 2)^2:=by
  have E:4*a 0*a 1-(b a 2)^2=D a:=by
    unfold D A b
    have H:a 2=1-a 0-a 1:=by linarith [ha.sum]
    rw [H];ring
  rw [E];exact Dpos ha

def opt(a:ThreeR)(i:Fin 3):ℝ:=2*A a i/D a
theorem opt_sum {a:ThreeR}(ha:Positive a):opt a 0+opt a 1+opt a 2=2:=by
  unfold opt
  field_simp [(Dpos ha).ne']
  unfold D;ring
theorem true_opt_trial {a:ThreeR}(ha:Positive a):Anomaly.trial (opt a 0) (opt a 1)=opt a:=by
  funext i;fin_cases i <;>simp [Anomaly.trial] <;>linarith [opt_sum ha]

theorem actual_cTrial (η:ℝ)(d:ℕ)(a:ThreeR)(x y:ℝ):
    Anomaly.cTrial η d a x y=3*η*d*(a 0*y*(2-x-y)+a 1*x*(2-x-y)+a 2*x*y):=by
  rw [Anomaly.cTrial,Anomaly.integrated_mixed_trace]
  simp [mixed,Anomaly.trial];ring
theorem stationary_weights {a:ThreeR}(ha:Positive a):
    a 1*opt a 2+a 2*opt a 1=4*prod a/D a ∧
    a 0*opt a 2+a 2*opt a 0=4*prod a/D a ∧
    a 0*opt a 1+a 1*opt a 0=4*prod a/D a:=by
  have E:a 2=1-a 0-a 1:=by linarith [ha.sum]
  unfold opt prod A b
  refine ⟨?_,?_,?_⟩ <;>field_simp [(Dpos ha).ne'] <;>rw [E] <;>ring

theorem actual_optimum {a:ThreeR}(ha:Positive a)(η:ℝ)(d:ℕ):
    Anomaly.cTrial η d a (opt a 0) (opt a 1)=12*η*d*prod a/D a:=by
  rw [Anomaly.cTrial,Anomaly.integrated_mixed_trace,true_opt_trial ha]
  have S:=opt_sum ha
  obtain ⟨p,q,r⟩:=stationary_weights ha
  unfold mixed
  linear_combination (norm:=ring_nf)
    3*η*d/2*(opt a 0*p+opt a 1*q+opt a 2*r+4*prod a/D a*S)

theorem optimum_gap {a:ThreeR}(ha:Positive a)(η:ℝ)(d:ℕ)(x y:ℝ):
    let X:=x-opt a 0
    let Y:=y-opt a 1
    Anomaly.cTrial η d a (opt a 0) (opt a 1)-Anomaly.cTrial η d a x y=
      3*η*d*(a 1*X^2+a 0*Y^2+b a 2*X*Y):=by
  dsimp
  rw [actual_cTrial,actual_cTrial]
  have S:=opt_sum ha
  obtain ⟨p,q,r⟩:=stationary_weights ha
  have E0:a 1*opt a 2+a 2*opt a 1-(a 0*opt a 1+a 1*opt a 0)=0:=by rw [p,r];ring
  have E1:a 0*opt a 2+a 2*opt a 0-(a 0*opt a 1+a 1*opt a 0)=0:=by rw [q,r];ring
  have E2:opt a 2=2-opt a 0-opt a 1:=by linarith
  rw [E2] at E0 E1
  unfold b
  linear_combination (norm:=ring_nf)
    3*η*d*((opt a 0-x)*E0+(opt a 1-y)*E1+
      (x-opt a 0)*(y-opt a 1)*ha.sum)

theorem exact_global_max {a:ThreeR}(ha:Positive a){η:ℝ}{d:ℕ}(hη:0<η)(hd:0<d)
    (x y:ℝ):
    Anomaly.cTrial η d a x y≤12*η*d*prod a/D a ∧
    (Anomaly.cTrial η d a x y=12*η*d*prod a/D a ↔ x=opt a 0 ∧ y=opt a 1):=by
  have AP:=ha.pos 1
  have Disc:=actual_discriminant ha
  have P:0<3*η*(d:ℝ):=by positivity
  let X:=x-opt a 0
  let Y:=y-opt a 1
  have E:=optimum_gap ha η d x y
  rw [actual_optimum ha] at E
  change 12*η*d*prod a/D a-Anomaly.cTrial η d a x y =
    3*η*d*(a 1*X^2+a 0*Y^2+b a 2*X*Y) at E
  have Q:a 1*X^2+a 0*Y^2+b a 2*X*Y=
      a 1*(X+b a 2*Y/(2*a 1))^2+(4*a 0*a 1-(b a 2)^2)/(4*a 1)*Y^2:=by
    field_simp [AP.ne'];ring
  rw [Q] at E
  have hp:0<(4*a 0*a 1-(b a 2)^2)/(4*a 1):=div_pos Disc (by positivity)
  have q0:0≤a 1*(X+b a 2*Y/(2*a 1))^2:=by positivity
  have q1:0≤(4*a 0*a 1-(b a 2)^2)/(4*a 1)*Y^2:=by positivity
  constructor
  · linarith [mul_nonneg P.le (add_nonneg q0 q1)]
  · constructor
    · intro h
      rw [h,sub_self] at E
      have Z: a 1*(X+b a 2*Y/(2*a 1))^2+(4*a 0*a 1-(b a 2)^2)/(4*a 1)*Y^2=0:=
        (mul_eq_zero.mp E.symm).resolve_left P.ne'
      have Y0:Y=0:=by
        have T:(4*a 0*a 1-(b a 2)^2)/(4*a 1)*Y^2=0:=by linarith
        exact mul_self_eq_zero.mp (by simpa [pow_two] using (mul_eq_zero.mp T).resolve_left hp.ne')
      have X0:X=0:=by
        rw [Y0] at Z
        simp only [mul_zero,zero_div,add_zero,zero_pow (by decide : 2≠0)] at Z
        exact mul_self_eq_zero.mp (by simpa [pow_two] using (mul_eq_zero.mp Z).resolve_left AP.ne')
      exact ⟨sub_eq_zero.mp X0,sub_eq_zero.mp Y0⟩
    · rintro ⟨rfl,rfl⟩;exact actual_optimum ha η d

#print axioms actual_individual
#print axioms actual_discriminant
#print axioms stationary_weights
#print axioms actual_optimum
#print axioms exact_global_max
end AdS5CFT4.Gauge.TwistedMagnetic.Triangle
