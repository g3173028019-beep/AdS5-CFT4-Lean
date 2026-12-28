import AdS5CFT4.Gauge.SKShearWeights
import AdS5CFT4.Gauge.SKShearStatic
/-! Actual two-exterior mode canonical momenta, with inherited canonical
action normalization and opposing normal orientations. The HH/real-time
prescription supplies the on-shell source action, not an identification of
all real-time path integrals. -/
noncomputable section
namespace AdS5CFT4.Gauge.SKShear
open AdS5CFT4.Gauge.HotShear AdS5CFT4.Gauge.ShearVolterra
open AdS5CFT4.Moduli.Black Complex
open scoped ComplexConjugate

def Rmode (L H ω b q:ℝ)(JR JL:ℂ)(r:ℝ):ℂ:=
  rightMode q JR JL (inProfile L H ω b r) (outProfile L H ω b r)
def Lmode (L H ω b q:ℝ)(JR JL:ℂ)(r:ℝ):ℂ:=
  leftMode q JR JL (inProfile L H ω b r) (outProfile L H ω b r)

theorem exterior_sources {L H ω b q:ℝ}(q0:0<q)(q1:q<1)(nz:staticProfile L H ω b≠0)
    (JR JL:ℂ):Rmode L H ω b q JR JL b=JR ∧ Lmode L H ω b q JR JL b=JL:=by
  obtain ⟨A,B⟩:=normalized_inputs nz
  simpa [Rmode,Lmode,rightMode,leftMode,A,B] using actual_sources q0 q1 JR JL

theorem canonical_linear (L H G r:ℝ)(f g:ℝ→ℂ)(dF:DifferentiableAt ℝ f r)
    (dG:DifferentiableAt ℝ g r)(A B:ℂ):
    canonical L H G r (fun s=>A*f s+B*g s)=A*canonical L H G r f+B*canonical L H G r g:=by
  unfold canonical
  have D:HasDerivAt (fun s=>A*f s+B*g s) (A*deriv f r+B*deriv g r) r:=
    (dF.hasDerivAt.const_mul A).fun_add (dG.hasDerivAt.const_mul B)
  rw [D.deriv]
  ring

theorem right_canonical {L H G ω b r q:ℝ}(Lp:0<L)(Hp:0<H)(hr:H<r)(JR JL:ℂ):
    canonical L H G r (Rmode L H ω b q JR JL)=rightMode q JR JL
      (canonical L H G r (inProfile L H ω b)) (canonical L H G r (outProfile L H ω b)):=by
  obtain ⟨dF,dA⟩:=normalized_differentiable (ω:=ω) (b:=b) Lp Hp hr
  exact canonical_linear L H G r _ _ dF dA _ _

theorem left_canonical {L H G ω b r q:ℝ}(Lp:0<L)(Hp:0<H)(hr:H<r)(JR JL:ℂ):
    canonical L H G r (Lmode L H ω b q JR JL)=leftMode q JR JL
      (canonical L H G r (inProfile L H ω b)) (canonical L H G r (outProfile L H ω b)):=by
  obtain ⟨dF,dA⟩:=normalized_differentiable (ω:=ω) (b:=b) Lp Hp hr
  exact canonical_linear L H G r _ _ dF dA _ _

/-- The literal coefficient of the right/right source bilinear. -/
def M11(q:ℝ)(GR GA:ℂ):ℂ:=(1+(n q:ℂ))*GR-(n q:ℂ)*GA
def M12(q:ℝ)(GR GA:ℂ):ℂ:=(c q:ℂ)*(GA-GR)
def M22(q:ℝ)(GR GA:ℂ):ℂ:=-((1+(n q:ℂ))*GA-(n q:ℂ)*GR)

theorem oriented_momenta {L H G ω x q:ℝ}(Lp:0<L)(Hp:0<H)(hx:0<x)(h1:x<1)
    (small:‖freq L H ω‖<1/4)(q0:0<q)(q1:q<1)(JR JL:ℂ):
    let b:=H/x
    let GR:=responseAt L H G ω x
    let GA:=conj GR
    canonical L H G b (Rmode L H ω b q JR JL)=M11 q GR GA*JR+M12 q GR GA*JL ∧
    -canonical L H G b (Lmode L H ω b q JR JL)=M12 q GR GA*JR+M22 q GR GA*JL:=by
  simp only
  have hr:H<H/x:=(lt_div_iff₀ hx).mpr (by nlinarith [mul_pos Hp (sub_pos.mpr h1)])
  rw [right_canonical Lp Hp hr,left_canonical Lp Hp hr,canonical_out Lp Hp hr,
    canonical_in Lp Hp hx h1 small,right_matrix q0 q1,left_matrix q0 q1]
  exact ⟨rfl,by unfold M12 M22;ring⟩

/-- The quadratic, regulated double-exterior boundary action of the
selected HH analytic mode, with right minus left canonical momentum. The
overall −1/2 is the adopted Lorentzian real-time action prescription.
Further real local contact terms are allowed and do not affect noise. -/
def actionAt(L H G ω x q:ℝ)(JR JL:ℂ):ℂ:= -(1/2:ℂ)*(
  conj JR*canonical L H G (H/x) (Rmode L H ω (H/x) q JR JL)-
  conj JL*canonical L H G (H/x) (Lmode L H ω (H/x) q JR JL))
theorem actual_action {L H G ω x q:ℝ}(Lp:0<L)(Hp:0<H)(hx:0<x)(h1:x<1)
    (small:‖freq L H ω‖<1/4)(q0:0<q)(q1:q<1)(JR JL:ℂ):
    let GR:=responseAt L H G ω x
    let GA:=conj GR
    actionAt L H G ω x q JR JL= -(1/2:ℂ)*(
      conj JR*(M11 q GR GA*JR+M12 q GR GA*JL)+
      conj JL*(M12 q GR GA*JR+M22 q GR GA*JL)):=by
  simp only
  obtain ⟨R,S⟩:=oriented_momenta (G:=G) Lp Hp hx h1 small q0 q1 JR JL
  unfold actionAt;rw [R,sub_eq_add_neg,←mul_neg,S]

#print axioms oriented_momenta
#print axioms actual_action
end AdS5CFT4.Gauge.SKShear
