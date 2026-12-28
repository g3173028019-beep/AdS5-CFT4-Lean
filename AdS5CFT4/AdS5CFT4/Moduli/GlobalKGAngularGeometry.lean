import AdS5CFT4.Moduli.GlobalKGAngularRank
import AdS5CFT4.Protected.S5SpectralCurveDeriv
/-! Real S3 geodesic Hessian of scalar solid harmonics. The
mathematical chain rule checked for six Cartesian coordinates can
be restricted to a four-plane: extend by two zero coordinates
and rename the polynomial. No S5 physical spectrum is imported
as the S3 angular equation. The four-dimensional angular trace
uses three true tangent directions, not five. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG.Angular
open MvPolynomial Real Finset
open AdS4CFT3.AngularCasimir (flatLaplacian)
open scoped BigOperators
abbrev V:=Axis→ℝ
def dot(x y:V):ℝ:=∑i:Axis,x i*y i
def castV(x:V):Axis→ℂ:=fun i=>x i
def evalReal(p:P)(x:V):ℂ:=eval (castV x) p
def extend(x:V):Fin 6→ℝ:=fun i=>if h:i.val<4 then x ⟨i.val,h⟩ else 0
private def emb(i:Axis):Fin 6:=⟨i.val,by omega⟩
private lemma emb_inj:Function.Injective emb:=by
  intro i j h
  exact Fin.ext (congrArg (fun i:Fin 6=>i.val) h)
private lemma extend_emb(x:V)(i:Axis):extend x (emb i)=x i:=by simp [extend,emb]
private lemma extend_large(x:V)(i:Fin 6)(h:4 ≤ i.val):extend x i=0:=by simp [extend,not_lt.mpr h]
private lemma rename_eval (p:P)(x:V):
    AdS5CFT4.Protected.S5Spectral.evalReal (rename emb p) (extend x)=evalReal p x:=by
  unfold AdS5CFT4.Protected.S5Spectral.evalReal evalReal
  rw [eval_rename]
  have E:AdS5CFT4.Protected.ShapeTensor.castV (extend x) ∘ emb=castV x:=by
    funext i
    change (extend x (emb i):ℂ)=(x i:ℂ)
    rw [extend_emb]
  rw [E]
def circle(x e:V)(t:ℝ):V:=fun i=>cos t*x i+sin t*e i
def circleEval(p:P)(x e:V):ℝ→ℂ:=fun t=>evalReal p (circle x e t)
private lemma extend_circle(x e:V)(t:ℝ):
    AdS5CFT4.Protected.ShapeTensor.curve (extend x) (extend e) t=extend (circle x e t):=by
  funext i
  unfold AdS5CFT4.Protected.ShapeTensor.curve extend circle
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split_ifs <;>ring
private lemma sum_extend_zero (f:Fin 6→ℂ)(h:∀i,4 ≤ i.val→f i=0):
    (∑i:Fin 6,f i)=∑i:Axis,f (emb i):=by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  rw [h (Fin.last 5) (by decide),h ((Fin.last 4).castSucc) (by decide)]
  simp only [add_zero]
  rfl

theorem actual_s3_geodesic_hess(p:P)(x e:V):
    deriv (deriv (circleEval p x e)) 0=
      (∑i:Axis,∑j:Axis,evalReal (pderiv j (pderiv i p)) x*(e j:ℂ)*(e i:ℂ))-
        ∑i:Axis,evalReal (pderiv i p) x*(x i:ℂ):=by
  have eq:circleEval p x e=AdS5CFT4.Protected.S5Spectral.curveEval
        (rename emb p) (extend x) (extend e):=by
    funext t
    unfold circleEval AdS5CFT4.Protected.S5Spectral.curveEval
    rw [extend_circle,rename_eval]
  rw [eq,AdS5CFT4.Protected.S5Spectral.actual_geodesic_Hess]
  have H1:=sum_extend_zero (fun i=>∑j:Fin 6,
    AdS5CFT4.Protected.S5Spectral.evalReal (pderiv j (pderiv i (rename emb p))) (extend x)*
      (extend e j:ℂ)*(extend e i:ℂ))
    (by intro i hi;simp [extend_large e i hi])
  have H2:=sum_extend_zero (fun i=>
    AdS5CFT4.Protected.S5Spectral.evalReal (pderiv i (rename emb p)) (extend x)*(extend x i:ℂ))
    (by intro i hi;simp [extend_large x i hi])
  rw [H1,H2]
  apply congrArg₂ (fun a b:ℂ=>a-b)
  · apply sum_congr rfl
    intro i hi
    have E:=sum_extend_zero (fun j=>
      AdS5CFT4.Protected.S5Spectral.evalReal (pderiv j (pderiv (emb i) (rename emb p))) (extend x)
        *(extend e j:ℂ)*(extend e (emb i):ℂ)) (by intro j hj;simp [extend_large e j hj])
    rw [E]
    apply sum_congr rfl
    intro j hj
    rw [pderiv_rename emb_inj,pderiv_rename emb_inj,rename_eval,extend_emb,extend_emb]
  · apply sum_congr rfl
    intro i hi
    rw [pderiv_rename emb_inj,rename_eval,extend_emb]

/-- Quaternion right rotations give a global orthonormal tangent frame
on the actual real S3 in R4. -/
def qFrame(x:V):Fin 3→V:= ![
  ![-x 1,x 0,-x 3,x 2],
  ![-x 2,x 3,x 0,-x 1],
  ![-x 3,-x 2,x 1,x 0]]
theorem frame_tangent(x:V)(a:Fin 3):dot x (qFrame x a)=0:=by
  fin_cases a <;>simp [dot,qFrame,Fin.sum_univ_succ] <;>ring
theorem frame_ortho(x:V)(hx:dot x x=1)(a b:Fin 3):
    dot (qFrame x a) (qFrame x b)=if a=b then 1 else 0:=by
  unfold dot at hx
  simp [Fin.sum_univ_succ] at hx
  fin_cases a <;>fin_cases b <;>simp [dot,qFrame,Fin.sum_univ_succ] <;>nlinarith
theorem frame_complete(x:V)(hx:dot x x=1)(i j:Axis):
    (∑a:Fin 3,qFrame x a j*qFrame x a i)=(if j=i then 1 else 0)-x j*x i:=by
  unfold dot at hx
  simp [Fin.sum_univ_succ] at hx
  fin_cases i <;>fin_cases j <;>simp [qFrame,Fin.sum_univ_succ] <;>nlinarith
theorem circle_on_sphere(x:V)(hx:dot x x=1)(a:Fin 3)(t:ℝ):
    dot (circle x (qFrame x a) t) (circle x (qFrame x a) t)=1:=by
  have h:=frame_tangent x a
  have h' :=frame_ortho x hx a a
  unfold dot at h h' hx ⊢
  simp [Fin.sum_univ_succ,circle] at h h' hx ⊢
  have f:=sin_sq_add_cos_sq t
  linear_combination cos t^2*hx+sin t^2*h'+(2*cos t*sin t)*h+f
def angularLB(p:P)(x:V):ℂ:=∑a:Fin 3,deriv (deriv (circleEval p x (qFrame x a))) 0

def eulerAt(p:P)(x:V):ℂ:=∑i:Axis,evalReal (pderiv i p) x*(x i:ℂ)
def radialHess(p:P)(x:V):ℂ:=∑i:Axis,∑j:Axis,
    evalReal (pderiv j (pderiv i p)) x*(x j:ℂ)*(x i:ℂ)
lemma actual_euler(p:P)(x:V)(l:ℕ)(hp:p.IsHomogeneous l):
    eulerAt p x=(l:ℂ)*evalReal p x:=by
  have E:=congrArg (eval (castV x)) hp.sum_X_mul_pderiv
  unfold eulerAt evalReal
  simp only [map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,map_natCast] at E
  simpa [castV,mul_comm] using E
lemma radial_hessian(p:P)(x:V)(l:ℕ)(hp:p.IsHomogeneous l):
    radialHess p x=((l:ℂ)-1)*l*evalReal p x:=by
  unfold radialHess
  have step(i:Axis):(∑j:Axis,evalReal (pderiv j (pderiv i p)) x*(x j:ℂ)*(x i:ℂ))=
      ((l-1:ℕ):ℂ)*evalReal (pderiv i p) x*(x i:ℂ):=by
    rw [←sum_mul]
    have e:=actual_euler (pderiv i p) x (l-1) (hp.pderiv (i:=i))
    unfold eulerAt at e
    rw [e]
  simp_rw [step,mul_assoc,←mul_sum]
  rw [show (∑i:Axis,evalReal (pderiv i p) x*(x i:ℂ))=eulerAt p x from rfl,actual_euler p x l hp]
  cases l <;>simp <;>push_cast <;>ring
lemma cast_complete(x:V)(hx:dot x x=1)(i j:Axis):
    (∑a:Fin 3,(qFrame x a j:ℂ)*(qFrame x a i:ℂ))=
      (if j=i then 1 else 0)-(x j:ℂ)*(x i:ℂ):=by
  have h:=congrArg Complex.ofReal (frame_complete x hx i j)
  by_cases z:j=i <;> simp [z,Complex.ofReal_sum] at h ⊢ <;> exact h
lemma actual_tangent_Hess(p:P)(x:V)(hx:dot x x=1):
    (∑a:Fin 3,∑i:Axis,∑j:Axis,evalReal (pderiv j (pderiv i p)) x*(qFrame x a j:ℂ)*(qFrame x a i:ℂ))=
      evalReal (flatLaplacian p) x-radialHess p x:=by
  have e(i j:Axis):(∑a:Fin 3,evalReal (pderiv j (pderiv i p)) x*(qFrame x a j:ℂ)*(qFrame x a i:ℂ))=
      evalReal (pderiv j (pderiv i p)) x*((if j=i then 1 else 0)-(x j:ℂ)*(x i:ℂ)):=by
    simp_rw [mul_assoc,←mul_sum,cast_complete x hx]
  have s:(∑a:Fin 3,∑i:Axis,∑j:Axis,evalReal (pderiv j (pderiv i p)) x*(qFrame x a j:ℂ)*(qFrame x a i:ℂ))=
      ∑i:Axis,∑j:Axis,∑a:Fin 3,evalReal (pderiv j (pderiv i p)) x*(qFrame x a j:ℂ)*(qFrame x a i:ℂ):=by
    rw [sum_comm];apply sum_congr rfl;intro i _;rw [sum_comm]
  rw [s];simp_rw [e,mul_sub,sum_sub_distrib]
  have j(i:Axis):(∑a:Axis,evalReal (pderiv a (pderiv i p)) x*(if a=i then 1 else 0))=
      evalReal (pderiv i (pderiv i p)) x:=by simp [mul_ite]
  simp_rw [j]
  unfold flatLaplacian radialHess evalReal
  rw [map_sum]
  simp_rw [mul_assoc]
theorem actual_angular_LB(p:P)(x:V)(hx:dot x x=1)(l:ℕ)(hp:p.IsHomogeneous l):
    angularLB p x=evalReal (flatLaplacian p) x-(l:ℂ)*((l:ℂ)+2)*evalReal p x:=by
  unfold angularLB
  simp_rw [actual_s3_geodesic_hess,sum_sub_distrib,actual_tangent_Hess p x hx,radial_hessian p x l hp]
  have A:(∑_:Fin 3,∑i:Axis,evalReal (pderiv i p) x*(x i:ℂ))=3*(l:ℂ)*evalReal p x:=by
    rw [show (∑i:Axis,evalReal (pderiv i p) x*(x i:ℂ))=eulerAt p x from rfl,actual_euler p x l hp]
    norm_num [Finset.sum_const];ring
  rw [A];ring
theorem physical_angular_eigen(l:ℕ)(p:Harmonic l)(x:V)(hx:dot x x=1):
    angularLB p.val.val x= -(l:ℂ)*((l:ℂ)+2)*evalReal p.val.val x:=by
  rw [actual_angular_LB _ _ hx l p.val.property]
  have h:flatLaplacian p.val.val=0:=p.property
  rw [h]
  simp only [evalReal,map_zero,zero_sub]
  ring

#print axioms actual_angular_LB
#print axioms physical_angular_eigen
#print axioms actual_s3_geodesic_hess
#print axioms frame_ortho
#print axioms frame_complete
#print axioms circle_on_sphere
end AdS5CFT4.Moduli.GlobalKG.Angular
