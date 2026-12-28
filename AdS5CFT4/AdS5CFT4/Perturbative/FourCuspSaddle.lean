import AdS5CFT4.Perturbative.GKPCuspWick

/-! # The four-gluon minimal surface is another actual chart of the cusp

The Euclidean worldsheet is the same analytically continued AdS₃ embedding
as the null cusp. A true ambient boost and dilation give the non-square
family of Poincaré four-cusp contours. We verify the metric, Virasoro
constraints and ambient sigma-model equation, not an extremal-area ansatz. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp
open Real Penrose NullCusp AdS5CFT4.Moduli CircularString
set_option linter.unusedSimpArgs false

def eta (v w : Four) := -v 0*w 0-v 1*w 1+v 2*w 2+v 3*w 3
def vec (t x y : ℝ) : Four := ![t,x,y,0]
def boost (a b : ℝ) (v : Four) : Amb :=
  ⟨(v 0+b*v 1)/a,a*(v 0-b*v 1),vec (sqrt (1+b^2)*v 1) (v 3) (v 2)⟩
def point (a b u v : ℝ) := boost a b (continued u v)
def du (v : Four) : Four := ![v 3,v 2,v 1,v 0]
def dv (v : Four) : Four := ![v 2,v 3,v 0,v 1]
theorem isometry {a : ℝ} (A : a≠0) (b : ℝ) (v w : Four) :
    amb (boost a b v) (boost a b w)=eta v w :=by
  simp [boost,amb,vec,minkowski4,Fin.sum_univ_four,eta]
  field_simp
  linear_combination (norm:=ring) -2*(v 1*w 1)*(Real.sq_sqrt (by positivity : 0≤1+b^2))

theorem base_norm (u v : ℝ) : eta (continued u v) (continued u v)= -1 :=by
  change -(cosh u*cosh v)*(cosh u*cosh v)-(sinh u*sinh v)*(sinh u*sinh v)+
    (cosh u*sinh v)*(cosh u*sinh v)+(sinh u*cosh v)*(sinh u*cosh v)= -1
  linear_combination (norm:=ring) -(cosh v^2-sinh v^2)*(cosh_sq_sub_sinh_sq u) - cosh_sq_sub_sinh_sq v

theorem frame (p : Four) (R : p 0*p 1=p 2*p 3) :
    eta (du p) (du p)= -eta p p ∧ eta (dv p) (dv p)= -eta p p ∧
    eta (du p) (dv p)=0 :=by
  simp only [du,dv,eta,Matrix.cons_val_zero,Matrix.cons_val_one] at *
  refine ⟨?_,?_,?_⟩ <;> simp <;> ring_nf <;> linear_combination 2*R

theorem induced {a : ℝ} (A : a≠0) (b u v : ℝ) :
    let P:=continued u v
    amb (point a b u v) (point a b u v)= -1 ∧
    amb (boost a b (du P)) (boost a b (du P))=1 ∧
    amb (boost a b (dv P)) (boost a b (dv P))=1 ∧
    amb (boost a b (du P)) (boost a b (dv P))=0 :=by
  simp only [point,isometry A];have F:=frame (continued u v) (by simp [continued];ring)
  simp only [base_norm,neg_neg] at F ⊢;exact ⟨trivial,F⟩

theorem du_coord (u v : ℝ) (i : Fin 4) :
    HasDerivAt (fun t=>continued t v i) (du (continued u v) i) u :=by
  fin_cases i <;>simp [du,continued] <;> first
    | exact (hasDerivAt_cosh u).mul_const _
    | exact (hasDerivAt_sinh u).mul_const _
theorem dv_coord (u v : ℝ) (i : Fin 4) :
    HasDerivAt (fun t=>continued u t i) (dv (continued u v) i) v :=by
  fin_cases i <;>simp [dv,continued] <;> first
    | exact (hasDerivAt_cosh v).const_mul _
    | exact (hasDerivAt_sinh v).const_mul _

def read (p x : Four) := p 0*x 0+p 1*x 1+p 2*x 2+p 3*x 3
theorem read_jet {f : ℝ→Four} {x : Four} {s : ℝ}
    (D : ∀i,HasDerivAt (fun t=>f t i) (x i) s) (p : Four) :
    HasDerivAt (fun t=>read p (f t)) (read p x) s :=
  ((((D 0).const_mul _).add ((D 1).const_mul _)).add ((D 2).const_mul _)).add ((D 3).const_mul _)

/-- The flat worldsheet Laplacian is 2X in every ambient linear observation.
Its projection to the target hyperboloid is zero; the pair of first jets
is the unit orthogonal frame from `induced`. All boosts are linear. -/
theorem ambient_equations (u v : ℝ) (p : Four) :
    HasDerivAt (fun t=>read p (continued t v)) (read p (du (continued u v))) u ∧
    HasDerivAt (fun t=>read p (continued u t)) (read p (dv (continued u v))) v ∧
    HasDerivAt (fun t=>read p (du (continued t v))) (read p (continued u v)) u ∧
    HasDerivAt (fun t=>read p (dv (continued u t))) (read p (continued u v)) v :=by
  refine ⟨read_jet (du_coord u v) p,read_jet (dv_coord u v) p,read_jet ?_ p,read_jet ?_ p⟩
  · intro i;fin_cases i <;>first|exact du_coord u v 3|exact du_coord u v 2|exact du_coord u v 1|exact du_coord u v 0
  · intro i;fin_cases i <;>first|exact dv_coord u v 2|exact dv_coord u v 3|exact dv_coord u v 0|exact dv_coord u v 1

end AdS5CFT4.Perturbative.FourCusp
#print axioms AdS5CFT4.Perturbative.FourCusp.induced
#print axioms AdS5CFT4.Perturbative.FourCusp.ambient_equations
