import AdS5CFT4.Perturbative.QSCComplexLineResponse
import AdS5CFT4.Perturbative.QSCAnalyticRootQ

/-! The actual corrected same-bank nonlinear Konishi
gluing residual is entire along every fixed-charge
complex Laurent source direction (and affine alpha
direction). Its derivative includes both changes in
the true mixed-Q solution and in actual root-bank
P^a. This is a real source linearization, not a
linearization of the obsolete opposite-bank objective. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
open AdS5CFT4.Perturbative.QSC.ShortCut
set_option backward.isDefEq.respectTransparency false

theorem LaurentLine.bank_affine(T:LaurentLine)(u:ℂ)(t:ℝ)(b:Bool)(a:Fin 4):
    analyticBankP T.g (T.f u) b t a=
      analyticBankP T.g T.f0 b t a+u*analyticBankP T.g T.f1 b t a:=by
  unfold analyticBankP laurentAtRoot LaurentLine.f
  ring

theorem LaurentLine.bankR_hasDeriv(T:LaurentLine)(u:ℂ)(t:ℝ)(b:Bool)(a:Fin 4):
    HasDerivAt (fun v=>chiAction (analyticBankP T.g (T.f v) b t) a)
      (chiAction (analyticBankP T.g T.f1 b t) a) u:=by
  have H(c:Fin 4):HasDerivAt (fun v=>analyticBankP T.g (T.f v) b t c)
      (analyticBankP T.g T.f1 b t c) u:=by
    simp_rw [T.bank_affine]
    simpa using ((hasDerivAt_id' (x:=u)).mul_const (analyticBankP T.g T.f1 b t c)).const_add
      (analyticBankP T.g T.f0 b t c)
  fin_cases a
  · exact (H 3).neg
  · exact H 2
  · exact (H 1).neg
  · exact H 0

def ComplexLineSeeds.cut {T:LaurentLine}(S:ComplexLineSeeds T 16)(u:ℂ)(b:Bool)(t:ℝ):Vec4:=
  analyticCutQRaw T.g (T.f u) (fun z=>ComplexLineSeeds.limit S z u) b t

def ComplexLineSeeds.cutResponse {T:LaurentLine}(S:ComplexLineSeeds T 16)(u:ℂ)(b:Bool)(t:ℝ):Vec4:=
  let z:ℂ:=(t:ℂ)+I/2
  let R:=chiAction (analyticBankP T.g (T.f u) b t)
  let δR:=chiAction (analyticBankP T.g T.f1 b t)
  downQ δR (ComplexLineSeeds.limit S z u)+downQ R (ComplexLineSeeds.response S z u)

theorem ComplexLineSeeds.cut_hasDeriv {T:LaurentLine}(S:ComplexLineSeeds T 16)(u:ℂ)(b:Bool)(t:ℝ)(i:Fin 4):
    HasDerivAt (fun v=>ComplexLineSeeds.cut S v b t i) (ComplexLineSeeds.cutResponse S u b t i) u:=by
  let z:ℂ:=(t:ℂ)+I/2
  let R(v:ℂ):Vec4:=chiAction (analyticBankP T.g (T.f v) b t)
  let δR:=chiAction (analyticBankP T.g T.f1 b t)
  have Z:0<z.im:=by simp [z,Complex.add_im]
  have H(a:Fin 4):HasDerivAt (fun v=>R v a*ComplexLineSeeds.limit S z v a i)
      (δR a*ComplexLineSeeds.limit S z u a i+R u a*ComplexLineSeeds.response S z u a i) u:=
    (T.bankR_hasDeriv u t b a).mul ((ComplexLineSeeds.limitDiff S z Z a i).differentiableAt.hasDerivAt)
  have J:HasDerivAt (fun v=>∑a:Fin 4,R v a*ComplexLineSeeds.limit S z v a i)
      (∑a:Fin 4,(δR a*ComplexLineSeeds.limit S z u a i+R u a*ComplexLineSeeds.response S z u a i)) u:=
    HasDerivAt.fun_sum (fun a (_:a∈Finset.univ)=>H a)
  have L:HasDerivAt (fun v=> -(∑a:Fin 4,R v a*ComplexLineSeeds.limit S z v a i))
      (-(∑a:Fin 4,(δR a*ComplexLineSeeds.limit S z u a i+R u a*ComplexLineSeeds.response S z u a i))) u:=J.neg
  unfold ComplexLineSeeds.cut ComplexLineSeeds.cutResponse analyticCutQRaw downQ
  simpa only [Matrix.vecMul,dotProduct,Pi.neg_apply,Pi.add_apply,Finset.sum_add_distrib,neg_add,z,R,δR] using L

def ComplexLineSeeds.gluing {T:LaurentLine}(S:ComplexLineSeeds T 16)(α0 α1 u:ℂ)(b:Bool)(t:ℝ):ℂ:=
  ComplexLineSeeds.cut S u b t 0-(α0+u*α1)*ComplexLineSeeds.cut S u b (-t) 2

theorem ComplexLineSeeds.gluing_hasDeriv {T:LaurentLine}(S:ComplexLineSeeds T 16)(α0 α1 u:ℂ)(b:Bool)(t:ℝ):
    HasDerivAt (fun v=>ComplexLineSeeds.gluing S α0 α1 v b t)
      (ComplexLineSeeds.cutResponse S u b t 0-
        (α1*ComplexLineSeeds.cut S u b (-t) 2+
          (α0+u*α1)*ComplexLineSeeds.cutResponse S u b (-t) 2)) u:=by
  have A:HasDerivAt (fun v=>α0+v*α1) α1 u:=by
    simpa using ((hasDerivAt_id' (x:=u)).mul_const α1).const_add α0
  exact (ComplexLineSeeds.cut_hasDeriv S u b t 0).sub (A.mul (ComplexLineSeeds.cut_hasDeriv S u b (-t) 2))

theorem ComplexLineSeeds.gluing_entire {T:LaurentLine}(S:ComplexLineSeeds T 16)(α0 α1:ℂ)(b:Bool)(t:ℝ):
    Differentiable ℂ (fun u=>ComplexLineSeeds.gluing S α0 α1 u b t):=
  fun u=>(ComplexLineSeeds.gluing_hasDeriv S α0 α1 u b t).differentiableAt

#print axioms ComplexLineSeeds.cut_hasDeriv
#print axioms ComplexLineSeeds.gluing_hasDeriv
end AdS5CFT4.Perturbative.QSC.MixedQ
