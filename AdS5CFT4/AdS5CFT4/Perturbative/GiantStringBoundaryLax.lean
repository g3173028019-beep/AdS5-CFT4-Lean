import AdS5CFT4.Perturbative.StringLaxPhysicalPair

/-! Actual round S5 bosonic source for a maximal giant boundary:
the brane is the S3 in Z=0 with ambient normal coordinates 2,3.
Fixed endpoint on the brane and the stationarity boundary term
v·w=0 for every allowed tangent variation are the physical boundary
conditions. Neumann tangential derivatives follow from that actual
geometry and the ambient quadric constraint. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StringLax.GiantBoundary
open Matrix Complex AdS5CFT4.Moduli.IIB
open scoped Matrix.Norms.Operator

def normal(i:Fin 6):Prop:=i=2∨i=3
instance (i:Fin 6):Decidable (normal i):=by unfold normal;infer_instance
def signs(i:Fin 6):ℂ:=if normal i then -1 else 1
def involution:CM 6:=diagonal signs

def boundary(X:Sheet 6)(s:ℝ):Prop:=
  (∀t i,normal i→X.x t s i=0) ∧
  ∀t(w:V 6),(∀i,normal i→w i=0)→g (fun _=>1) (X.x t s) w=0→g (fun _=>1) (X.v t s) w=0

theorem boundary_time_normal(X:Sheet 6)(s:ℝ)(B:boundary X s)(t:ℝ)(i:Fin 6)(I:normal i):
    X.u t s i=0:=by
  have A:=hasDerivAt_pi.mp (X.dt t s) i
  rw [show (fun t=>X.x t s i)=fun _=>0 from funext (fun t=>B.1 t i I)] at A
  simpa using A.deriv.symm

theorem boundary_space_tangent(X:Sheet 6)(O:onQuadric (fun _=>1) 1 X)(s:ℝ)
    (B:boundary X s)(t:ℝ)(i:Fin 6)(I:¬normal i):X.v t s i=0:=by
  let x:=X.x t s
  let w:V 6:=fun j=>if j=i then 1 else 0
  let a:=w-x i • x
  have W:∀j,normal j→a j=0:=by
    intro j J
    have K:j≠i:=by intro E;exact I (E ▸ J)
    simp [a,w,x,K,B.1 t j J]
  have H:g (fun _=>1) x x=1:=O t s
  have Q(y:V 6):g (fun _=>1) y w=y i:=by simp [g,w,mul_ite]
  have A:g (fun _=>1) x a=0:=by rw [g_sub,g_smul,H,Q,mul_one,sub_self]
  have V:=B.2 t a W A
  have T:g (fun _=>1) (X.v t s) x=0:=(g_symm _ _ _).trans (tangent _ X O t s).2
  rw [g_sub,g_smul,T,Q,mul_zero,sub_zero] at V
  exact V

theorem reflection_involutive:involution*involution=1:=by
  ext i j
  simp only [involution,Matrix.diagonal_mul]
  by_cases H:i=j
  · subst j;by_cases N:normal i <;> simp [signs,N]
  · simp [H]

theorem time_current_even(X:Sheet 6)(s:ℝ)(B:boundary X s)(t:ℝ):
    involution*cx (Jt (fun _=>1) 1 X t s)=cx (Jt (fun _=>1) 1 X t s)*involution:=by
  ext i j
  simp only [involution,Matrix.diagonal_mul,Matrix.mul_diagonal,cx,Matrix.map_apply,Jt,current_entries]
  by_cases I:normal i <;> by_cases J:normal j <;> simp [signs,I,J,
    B.1 t i,B.1 t j,boundary_time_normal X s B t i,boundary_time_normal X s B t j] <;> ring

theorem space_current_odd(X:Sheet 6)(O:onQuadric (fun _=>1) 1 X)(s:ℝ)
    (B:boundary X s)(t:ℝ):
    involution*cx (Js (fun _=>1) 1 X t s)= -(cx (Js (fun _=>1) 1 X t s)*involution):=by
  ext i j
  simp only [involution,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.neg_apply,cx,Matrix.map_apply,Js,current_entries]
  by_cases I:normal i <;> by_cases J:normal j <;> simp [signs,I,J,
    B.1 t i,B.1 t j,boundary_space_tangent X O s B t i,boundary_space_tangent X O s B t j] <;> ring

theorem time_Lax_reflection(X:Sheet 6)(O:onQuadric (fun _=>1) 1 X)(s:ℝ)
    (B:boundary X s)(t:ℝ)(z:ℂ):
    involution*Ltime (fun _=>1) 1 X (-z) t s=Ltime (fun _=>1) 1 X z t s*involution:=by
  unfold Ltime mixL
  simp only [neg_sq,Matrix.mul_neg,Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc,
    time_current_even X s B,space_current_odd X O s B,smul_neg,neg_smul,neg_neg]

#print axioms boundary_space_tangent
#print axioms time_Lax_reflection
end AdS5CFT4.Perturbative.StringLax.GiantBoundary
