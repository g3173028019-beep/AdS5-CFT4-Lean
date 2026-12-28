import AdS5CFT4.Perturbative.FourCuspTdual

/-! # Original-coordinate Euler–Lagrange and conformal equations of the disk

For the original saddle X=iχ the induced conformal metric is
(dz²−η(dχ,dχ))/z². In particular its radial variation has the opposite
χ sign to a *real* Euclidean embedding. The following equations use true
first and second derivatives, including the nontrivial boost, not a
hypothesis that T-duality preserves a classical solution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Tdual
open Real Penrose AdS5CFT4.Moduli
set_option linter.unusedSimpArgs false

def Du (b u v : ℝ) :=cosh v*sinh u+b*sinh v*cosh u
def Dv (b u v : ℝ) :=cosh u*sinh v+b*sinh u*cosh v

theorem z_jet (a b u v : ℝ) :
    deriv (fun t=>z a b t v) u=Du b u v/a ∧ deriv (fun t=>z a b u t) v=Dv b u v/a :=by
  have U:=(hcjet (cosh v) (b*sinh v) u).div_const a
  have V:=(hcjet (cosh u) (b*sinh u) v).div_const a
  constructor
  · simpa only [duform,z,Du] using U.deriv
  · simpa only [dvform,z,Dv] using V.deriv

theorem z_second (a b u v : ℝ) :
    deriv (deriv (fun t=>z a b t v)) u+deriv (deriv (fun t=>z a b u t)) v=2*D b u v/a:=by
  have E {C S t : ℝ} : HasDerivAt (fun x=>C*sinh x+S*cosh x) (hc C S t) t:=
    ((hasDerivAt_sinh t).const_mul _).add ((hasDerivAt_cosh t).const_mul _)
  have U : deriv (fun t=>z a b t v)=(fun t=>Du b t v/a):=funext fun t=>(z_jet _ _ t v).1
  have V : deriv (fun t=>z a b u t)=(fun t=>Dv b u t/a):=funext fun t=>(z_jet _ _ u t).2
  rw [U,V,show deriv (fun t=>Du b t v/a) u=hc (cosh v) (b*sinh v) u/a from (E.div_const a).deriv,
    show deriv (fun t=>Dv b u t/a) v=hc (cosh u) (b*sinh u) v/a from (E.div_const a).deriv,duform,dvform];ring

theorem first_integrals (b u v : ℝ) :
    D b u v^2-Du b u v^2=cosh v^2-b^2*sinh v^2 ∧
    D b u v^2-Dv b u v^2=cosh u^2-b^2*sinh u^2 :=by
  have K (c s t : ℝ) : hc c s t^2-(c*sinh t+s*cosh t)^2=c^2-s^2:=by
    unfold hc;linear_combination (c^2-s^2)*(cosh_sq_sub_sinh_sq t)
  constructor
  · rw [←duform];simpa only [Du,mul_pow] using K (cosh v) (b*sinh v) u
  · rw [←dvform];simpa only [Dv,mul_pow] using K (cosh u) (b*sinh u) v

theorem W_gram (b u v : ℝ) :
    minkowski4 (WV b u) (WV b u)=cosh u^2-b^2*sinh u^2 ∧
    minkowski4 (WU b v) (WU b v)=cosh v^2-b^2*sinh v^2 ∧
    minkowski4 (WV b u) (WU b v)= -Du b u v*Dv b u v:=by
  have sq (x y t : ℝ) : -(sqrt (1+b^2)*x*y)^2+(-b*x^2)^2+(y^2)^2=y^2-b^2*x^2↔
       (y^2-b^2*x^2)*(y^2-x^2-1)=0:=by simp only [mul_pow,sq_sqrt (by positivity : 0≤1+b^2)];constructor <;>intro h <;> linarith only [h]
  have K (t : ℝ) := (sq (sinh t) (cosh t) t).2 (by rw [cosh_sq_sub_sinh_sq];ring)
  have M (x y : Four) : minkowski4 x y= -x 0*y 0+x 1*y 1+x 2*y 2+x 3*y 3:=by simp [minkowski4,Fin.sum_univ_four]
  simp [M,WV,WU,vec]
  constructor
  · convert K u using 1 <;>ring
  constructor
  · convert K v using 1 <;>ring
  · unfold Du Dv
    linear_combination -(sinh u*cosh u*sinh v*cosh v)*(sq_sqrt (by positivity : 0≤1+b^2))

def chU (a b u v : ℝ) (i : Fin 4) :=deriv (fun s=>chi a b s v i) u
def chV (a b u v : ℝ) (i : Fin 4) :=deriv (fun s=>chi a b u s i) v
theorem actual_gram (a b u v : ℝ) :
    minkowski4 (chU a b u v) (chU a b u v)=(cosh u^2-b^2*sinh u^2)/a^2 ∧
    minkowski4 (chV a b u v) (chV a b u v)=(cosh v^2-b^2*sinh v^2)/a^2 ∧
    minkowski4 (chU a b u v) (chV a b u v)=(Du b u v*Dv b u v)/a^2 :=by
  have U : chU a b u v=(fun i=>WV b u i/a):=funext fun i=>(chiu _ _ _ _ i).deriv
  have V : chV a b u v=(fun i=> -WU b v i/a):=funext fun i=>(chiv _ _ _ _ i).deriv
  have K (x y : Four) (c d : ℝ) : minkowski4 (fun i=>c*x i/a) (fun i=>d*y i/a)=c*d*minkowski4 x y/a^2:=by
    simp only [minkowski4,Fin.sum_univ_four];ring
  obtain ⟨u0,v0,w⟩:=W_gram b u v
  rw [U,V,show (fun i=>WV b u i/a)=(fun i=>1*WV b u i/a) by simp,
    show (fun i=> -WU b v i/a)=(fun i=>(-1)*WU b v i/a) by simp,K,K,K,u0,v0,w];refine ⟨?_,?_,?_⟩ <;>ring

theorem complex_saddle_equations (a b u v : ℝ) :
    let dzU:=deriv (fun s=>z a b s v) u;let dzV:=deriv (fun s=>z a b u s) v;
    let lap:=deriv (deriv (fun s=>z a b s v)) u+deriv (deriv (fun s=>z a b u s)) v;
    let A:=minkowski4 (chU a b u v) (chU a b u v);let B:=minkowski4 (chV a b u v) (chV a b u v);
    z a b u v*lap-dzU^2-dzV^2-A-B=0 ∧
    dzU^2-A=dzV^2-B ∧ dzU*dzV-minkowski4 (chU a b u v) (chV a b u v)=0:=by
  obtain ⟨W,U,V⟩:=actual_gram a b u v
  obtain ⟨F,G⟩:=first_integrals b u v
  dsimp only;rw [W,U,V,(z_jet _ _ _ _).1,(z_jet _ _ _ _).2,z_second,z,←F,←G]
  refine ⟨?_,?_,?_⟩ <;>ring

end AdS5CFT4.Perturbative.FourCusp.Tdual
#print axioms AdS5CFT4.Perturbative.FourCusp.Tdual.complex_saddle_equations
