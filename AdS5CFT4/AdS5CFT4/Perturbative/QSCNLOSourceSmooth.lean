import AdS5CFT4.Perturbative.QSCNLOActualBoundarySmooth

/-! Smoothness of the *literal* inhomogeneous P-gluing source
−μ¹χP⁰ at all positive finite coupling, from the verified
Γ′ physical two-bank solution and actual Bessel leading P.
Each of the four continuously differentiable amplitudes is
a concrete finite bilinear combination, not an assumed input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Real
open AdS5CFT4.Perturbative.QSC (Mu)
open AdS5CFT4.Perturbative.QSC.SmallSpin
  (rhsP rhsP_rows actualP source_Ps besselA oddMinus oddPlus oddPlus_entire)
open AdS5CFT4.Perturbative.QSC.Curvature (circle mode)
set_option backward.isDefEq.respectTransparency false

theorem circle_periodic:Function.Periodic circle (2*π):=by
  intro θ
  unfold circle mode
  push_cast
  rw [show ((1:ℂ)*(θ+2*(π:ℂ))*I)=(1:ℂ)*θ*I+2*(π:ℂ)*I by ring,
    Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem actualP_angle_smooth(c:ℝ)(C:0<c)(ε:ℂ)(i:Fin 4):
    ContDiff ℝ 2 (fun θ=>actualP c 1 ε (circle θ) i):=by
  have O:ContDiff ℝ 2 (fun θ=>oddMinus c (circle θ)):=
    entire_smooth_along (oddPlus c) (fun θ:ℝ=>(circle θ)⁻¹) (oddPlus_entire c C) circle_inv_smooth
  have E:(fun θ=>actualP c 1 ε (circle θ) i)=
      (fun θ=>![ε*(circle θ)⁻¹,ε*(besselA c-circle θ*oddMinus c (circle θ)),
        ε*((circle θ)⁻¹-circle θ),ε*((circle θ-(circle θ)⁻¹)*oddMinus c (circle θ)-2*besselA c)] i):=by
    funext θ
    rw [source_Ps c ε (circle θ) C (circle_nonzero θ)]
  rw [E]
  fin_cases i
  · exact contDiff_const.mul circle_inv_smooth
  · exact contDiff_const.mul (contDiff_const.sub (circle_smooth.mul O))
  · exact contDiff_const.mul (circle_inv_smooth.sub circle_smooth)
  · exact contDiff_const.mul (((circle_smooth.sub circle_inv_smooth).mul O).sub contDiff_const)

def physicalR(g:ℝ)(G:0<g)(ε:ℂ)(i:Fin 4)(θ:ℝ):ℂ:=
  rhsP (boundaryMu g G ε (circle θ)) (actualP (2*π*g) 1 ε (circle θ)) i

theorem physicalR_periodic(g:ℝ)(G:0<g)(ε:ℂ)(i:Fin 4):
    Function.Periodic (physicalR g G ε i) (2*π):=by
  intro θ
  unfold physicalR
  rw [circle_periodic θ]

theorem physicalR_smooth(g:ℝ)(G:0<g)(ε:ℂ)(i:Fin 4):
    ContDiff ℝ 2 (physicalR g G ε i):=by
  let p:=fun (j:Fin 4) (θ:ℝ)=>actualP (2*π*g) 1 ε (circle θ) j
  have H:∀j:Fin 4,ContDiff ℝ 2 (p j):=fun j=>actualP_angle_smooth _ (by positivity) ε j
  have E:(physicalR g G ε i)=fun θ=>
      ![-gb14 g G ε (circle θ)*p 0 θ+gb13 g ε (circle θ)*p 1 θ-gb12 g G ε (circle θ)*p 2 θ,
        -gb24 g G ε (circle θ)*p 0 θ+gb14 g G ε (circle θ)*p 1 θ-gb12 g G ε (circle θ)*p 3 θ,
        -gb34 g G ε (circle θ)*p 0 θ+gb14 g G ε (circle θ)*p 2 θ-gb13 g ε (circle θ)*p 3 θ,
        -gb34 g G ε (circle θ)*p 1 θ+gb24 g G ε (circle θ)*p 2 θ-gb14 g G ε (circle θ)*p 3 θ] i:=by
    funext θ
    unfold physicalR
    rw [rhsP_rows]
    rfl
  rw [E]
  have A:=gb12_smooth g G ε
  have B:=gb13_smooth g ε
  have C:=gb14_smooth g G ε
  have D:=gb24_smooth g G ε
  have L:=gb34_smooth g G ε
  fin_cases i
  · exact ((C.neg.mul (H 0)).add (B.mul (H 1))).sub (A.mul (H 2))
  · exact ((D.neg.mul (H 0)).add (C.mul (H 1))).sub (A.mul (H 3))
  · exact ((L.neg.mul (H 0)).add (C.mul (H 2))).sub (B.mul (H 3))
  · exact ((L.neg.mul (H 1)).add (D.mul (H 2))).sub (C.mul (H 3))

#print axioms actualP_angle_smooth
#print axioms physicalR_smooth
end AdS5CFT4.Perturbative.QSC.NLOLaurent
