import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! Physical polar angular metric on S³. Start with the actual
embedding (cos θ,sin θ·y), where y is any unit S² point and the
remaining directions are its genuine tangent jets. The determinant
in a unit S² orthonormal coframe is sin⁴ θ, giving sin² θ dθ dΩ₂.
The usual round polar volume chart (up to its two null poles) is the
geometric coordinate integration convention used in the norm leaf. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCylinder
open Real Finset Matrix
open scoped BigOperators
abbrev V:=Fin 3→ℝ

def dot(y v:V):ℝ:=∑i,y i*v i
def polar(θ:ℝ)(y:V):ℝ×V:=(cos θ,fun i=>sin θ*y i)
def tangent(θ u:ℝ)(y v:V):ℝ×V:=(-sin θ*u,fun i=>cos θ*u*y i+sin θ*v i)
def ambientDot(P Q:ℝ×V):ℝ:=P.1*Q.1+dot P.2 Q.2

theorem real_polar_point(θ:ℝ)(y:V)(hy:dot y y=1):
 ambientDot (polar θ y) (polar θ y)=1:=by
 unfold ambientDot polar dot
 simp only
 have E:∑i:Fin 3,sin θ*y i*(sin θ*y i)=sin θ^2*dot y y:=by
   rw [dot,mul_sum];apply sum_congr rfl;intro i _;ring
 rw [E,hy,mul_one]
 nlinarith [sin_sq_add_cos_sq θ]

theorem real_polar_jets(θ u:ℝ)(y v:V)(γ:ℝ→ℝ)(p:ℝ→V)(t:ℝ)
 (hγ:γ t=θ)(hp:p t=y)(hD:HasDerivAt γ u t)(hY:∀i,HasDerivAt (fun s=>p s i) (v i) t):
 HasDerivAt (fun s=>(polar (γ s) (p s)).1) (tangent θ u y v).1 t ∧
 ∀i,HasDerivAt (fun s=>(polar (γ s) (p s)).2 i) ((tangent θ u y v).2 i) t:=by
 constructor
 · simpa [polar,tangent,hγ,mul_comm] using hD.cos
 · intro i
   have E:HasDerivAt (fun s=>sin (γ s)*p s i) (cos (γ t)*u*p t i+sin (γ t)*v i) t:=hD.sin.mul (hY i)
   simpa only [polar,tangent,hγ,hp] using E

theorem actual_tangent_pair(θ u w:ℝ)(y v z:V)(hy:dot y y=1)(hv:dot y v=0)(hz:dot y z=0):
 ambientDot (tangent θ u y v) (tangent θ w y z)=u*w+sin θ^2*dot v z:=by
 unfold ambientDot tangent
 simp only
 have E:dot v y=0:=by
   unfold dot at hv⊢
   simpa only [mul_comm] using hv
 have P:dot (fun i=>cos θ*u*y i+sin θ*v i) (fun i=>cos θ*w*y i+sin θ*z i)=
   cos θ^2*u*w*dot y y+cos θ*u*sin θ*dot y z+sin θ*cos θ*w*dot v y+sin θ^2*dot v z:=by
   unfold dot
   simp_rw [mul_sum,←sum_add_distrib]
   apply sum_congr rfl;intro i _;ring
 rw [P,hy,hz,E]
 have H:=sin_sq_add_cos_sq θ
 linear_combination u*w*H

def diagPolar(θ:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=diagonal ![1,sin θ^2,sin θ^2]

theorem true_volume_factor(θ:ℝ):sqrt (diagPolar θ).det=sin θ^2:=by
 rw [diagPolar,det_diagonal]
 norm_num [Fin.prod_univ_succ]
 rw [←pow_two,sqrt_sq (sq_nonneg _)]

#print axioms actual_tangent_pair
#print axioms real_polar_jets
#print axioms true_volume_factor
end AdS5CFT4.Protected.GlobalCylinder
