import AdS5CFT4.Perturbative.QSCComplexLineTransport

/-! True derivative of the original finite-g mixed
transport along an arbitrary actual analytic Laurent
source direction. In particular the term δP⊗R+P⊗δR
is the literal variation of the physical rank-one
factor; the response satisfies the inhomogeneous
physical transfer equation, with derivative selected
by the locally uniform finite-height limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
set_option backward.isDefEq.respectTransparency false

theorem LaurentLine.P_affine(T:LaurentLine)(u z:ℂ)(a:Fin 4):
    T.P u z a=laurentP T.g T.f0 z a+u*laurentP T.g T.f1 z a:=by
  unfold LaurentLine.P laurentP LaurentLine.f
  ring

theorem LaurentLine.R_affine(T:LaurentLine)(u z:ℂ)(a:Fin 4):
    T.R u z a=chiAction (laurentP T.g T.f0 z) a+u*chiAction (laurentP T.g T.f1 z) a:=by
  unfold LaurentLine.R
  fin_cases a
  · change -T.P u z 3= -laurentP T.g T.f0 z 3+u*(-laurentP T.g T.f1 z 3)
    rw [T.P_affine];ring
  · exact T.P_affine u z 2
  · change -T.P u z 1= -laurentP T.g T.f0 z 1+u*(-laurentP T.g T.f1 z 1)
    rw [T.P_affine];ring
  · exact T.P_affine u z 0

theorem LaurentLine.P_hasDeriv(T:LaurentLine)(u z:ℂ)(a:Fin 4):
    HasDerivAt (fun v=>T.P v z a) (laurentP T.g T.f1 z a) u:=by
  simp_rw [T.P_affine]
  simpa using ((hasDerivAt_id' (x:=u)).mul_const (laurentP T.g T.f1 z a)).const_add (laurentP T.g T.f0 z a)

theorem LaurentLine.R_hasDeriv(T:LaurentLine)(u z:ℂ)(a:Fin 4):
    HasDerivAt (fun v=>T.R v z a) (chiAction (laurentP T.g T.f1 z) a) u:=by
  simp_rw [T.R_affine]
  simpa using ((hasDerivAt_id' (x:=u)).mul_const (chiAction (laurentP T.g T.f1 z) a)).const_add (chiAction (laurentP T.g T.f0 z) a)

def LaurentLine.transferVariation(T:LaurentLine)(z u:ℂ):Mat4:=
  let w:=z+I/2
  vecMulVec (laurentP T.g T.f1 w) (T.R u w)+
    vecMulVec (T.P u w) (chiAction (laurentP T.g T.f1 w))

theorem LaurentLine.transfer_hasDeriv(T:LaurentLine)(z u:ℂ)(a j:Fin 4):
    HasDerivAt (fun v=>zTransfer (T.P v) (T.R v) z a j) (T.transferVariation z u a j) u:=by
  change HasDerivAt
    (fun v=>(1:Mat4) a j+T.P v (z+I/2) a*T.R v (z+I/2) j)
    (laurentP T.g T.f1 (z+I/2) a*T.R u (z+I/2) j+
      T.P u (z+I/2) a*chiAction (laurentP T.g T.f1 (z+I/2)) j) u
  exact ((T.P_hasDeriv u (z+I/2) a).mul (T.R_hasDeriv u (z+I/2) j)).const_add _

def ComplexLineSeeds.response {T:LaurentLine}(S:ComplexLineSeeds T 16)(z u:ℂ):Mat4:=
  fun a j=>deriv (fun v=>ComplexLineSeeds.limit S z v a j) u

theorem ComplexLineSeeds.responseTransport {T:LaurentLine}(S:ComplexLineSeeds T 16)(z:ℂ)(Z:0<z.im)(u:ℂ):
    ComplexLineSeeds.response S z u=
      T.transferVariation z u*ComplexLineSeeds.limit S (z+I) u+
      zTransfer (T.P u) (T.R u) z*ComplexLineSeeds.response S (z+I) u:=by
  have Z1:0<(z+I).im:=by simp [Complex.add_im];linarith
  ext a j
  have H(b:Fin 4):HasDerivAt (fun v=>zTransfer (T.P v) (T.R v) z a b*ComplexLineSeeds.limit S (z+I) v b j)
      (T.transferVariation z u a b*ComplexLineSeeds.limit S (z+I) u b j+
        zTransfer (T.P u) (T.R u) z a b*ComplexLineSeeds.response S (z+I) u b j) u:=
    (T.transfer_hasDeriv z u a b).mul ((ComplexLineSeeds.limitDiff S (z+I) Z1 b j).differentiableAt.hasDerivAt)
  have E:HasDerivAt (fun v=>ComplexLineSeeds.limit S z v a j)
      (∑b:Fin 4,(T.transferVariation z u a b*ComplexLineSeeds.limit S (z+I) u b j+
        zTransfer (T.P u) (T.R u) z a b*ComplexLineSeeds.response S (z+I) u b j)) u:=by
    have L:(fun v=>ComplexLineSeeds.limit S z v a j)=
        (fun v=>∑b:Fin 4,zTransfer (T.P v) (T.R v) z a b*ComplexLineSeeds.limit S (z+I) v b j):=by
      funext v
      rw [ComplexLineSeeds.limitTransport S z Z v,Matrix.mul_apply]
    rw [L]
    exact HasDerivAt.fun_sum (fun b (_:b∈Finset.univ)=>H b)
  change deriv (fun v=>ComplexLineSeeds.limit S z v a j) u=_
  rw [E.deriv]
  simp only [Matrix.add_apply,Matrix.mul_apply,Finset.sum_add_distrib]

#print axioms LaurentLine.transfer_hasDeriv
#print axioms ComplexLineSeeds.responseTransport
end AdS5CFT4.Perturbative.QSC.MixedQ
