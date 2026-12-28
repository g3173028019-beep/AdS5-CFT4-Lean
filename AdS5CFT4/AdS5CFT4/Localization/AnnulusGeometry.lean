import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! # Actual rotational annulus pullback for concentric boundary circles
Use log-radius y and polar angle θ in the Euclidean AdS₃ plane
(z,r)=(e^y sinθ,e^y cosθ), plus the azimuth φ. The original
Poincaré metric z⁻²(dz²+dx₁²+dx₂²) is pulled back using actual
Cartesian tangent derivatives (common L² factor restored in NG).
No pure gauge reparametrization of the annulus area is assumed.
Cf. hep-th/9904149 and hep-th/0101235.
-/
open Real Matrix
noncomputable section
namespace AdS5CFT4.Localization.AnnulusGeometry
def z(y θ:ℝ):ℝ:=exp y*sin θ
def r(y θ:ℝ):ℝ:=exp y*cos θ
def zvel(y θ dy dθ:ℝ):ℝ:=exp y*(dy*sin θ+dθ*cos θ)
def rvel(y θ dy dθ:ℝ):ℝ:=exp y*(dy*cos θ-dθ*sin θ)
theorem z_D {Y Θ:ℝ→ℝ}{t v w:ℝ}(D:HasDerivAt Y v t)(E:HasDerivAt Θ w t):
    HasDerivAt (fun t ↦z (Y t) (Θ t)) (zvel (Y t) (Θ t) v w) t:=by
  apply ((D.exp).mul E.sin).congr_deriv
  unfold zvel;ring
theorem r_D {Y Θ:ℝ→ℝ}{t v w:ℝ}(D:HasDerivAt Y v t)(E:HasDerivAt Θ w t):
    HasDerivAt (fun t ↦r (Y t) (Θ t)) (rvel (Y t) (Θ t) v w) t:=by
  apply ((D.exp).mul E.cos).congr_deriv
  unfold rvel;ring
def cartesian(y θ φ:ℝ):Fin 3→ℝ:=![z y θ,r y θ*cos φ,r y θ*sin φ]
def tangent(y θ φ dy dθ:ℝ):Fin 3→ℝ:=
  ![zvel y θ dy dθ,rvel y θ dy dθ*cos φ,rvel y θ dy dθ*sin φ]
def angular(y θ φ:ℝ):Fin 3→ℝ:=![0,-r y θ*sin φ,r y θ*cos φ]
theorem actual_tangent {Y Θ:ℝ→ℝ}{t v w:ℝ}(D:HasDerivAt Y v t)(E:HasDerivAt Θ w t)(φ:ℝ):
    HasDerivAt (fun t ↦cartesian (Y t) (Θ t) φ) (tangent (Y t) (Θ t) φ v w) t:=by
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · exact z_D D E
  · exact (r_D D E).mul_const _
  · exact (r_D D E).mul_const _
theorem actual_angular (y θ φ:ℝ):
    HasDerivAt (fun φ ↦cartesian y θ φ) (angular y θ φ) φ:=by
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · exact hasDerivAt_const φ _
  · apply (((hasDerivAt_id' φ).cos).const_mul (r y θ)).congr_deriv;simp [angular] <;> ring
  · apply (((hasDerivAt_id' φ).sin).const_mul (r y θ)).congr_deriv;simp [angular] <;> ring
def dot(a b:Fin 3→ℝ):ℝ:=∑i,a i*b i
theorem tangent_sq(y θ φ dy dθ:ℝ):
    dot (tangent y θ φ dy dθ) (tangent y θ φ dy dθ)=(exp y)^2*(dy^2+dθ^2):=by
  simp [dot,tangent,Fin.sum_univ_succ]
  have C:=sin_sq_add_cos_sq φ
  have T:=sin_sq_add_cos_sq θ
  calc _=(zvel y θ dy dθ)^2+(rvel y θ dy dθ)^2*((sin φ)^2+(cos φ)^2):=by ring
       _=_:=by rw [C,mul_one];unfold zvel rvel;linear_combination (exp y)^2*(dy^2+dθ^2)*T
theorem angular_sq(y θ φ:ℝ):dot (angular y θ φ) (angular y θ φ)=(r y θ)^2:=by
  simp [dot,angular,Fin.sum_univ_succ]
  linear_combination (r y θ)^2*(sin_sq_add_cos_sq φ)
theorem orth(y θ φ dy dθ:ℝ):dot (tangent y θ φ dy dθ) (angular y θ φ)=0:=by
  simp [dot,tangent,angular,Fin.sum_univ_succ];ring
theorem dot_symm(a b:Fin 3→ℝ):dot a b=dot b a:=by unfold dot;simp [mul_comm]
def induced(y θ φ dy dθ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  Matrix.of fun i j ↦
    dot ((![tangent y θ φ dy dθ,angular y θ φ]:Fin 2→Fin 3→ℝ) i)
        ((![tangent y θ φ dy dθ,angular y θ φ]:Fin 2→Fin 3→ℝ) j)/(z y θ)^2
theorem metric {y θ φ dy dθ:ℝ}(T:0 < θ)(U:θ < π/2):
    induced y θ φ dy dθ=!![(dy^2+dθ^2)/(sin θ)^2,0;0,(cos θ)^2/(sin θ)^2]:=by
  have S:sin θ≠0:=(sin_pos_of_pos_of_lt_pi T (by linarith [pi_pos])).ne'
  ext i j;fin_cases i <;>fin_cases j
  · change dot (tangent y θ φ dy dθ) (tangent y θ φ dy dθ)/(z y θ)^2=(dy^2+dθ^2)/(sin θ)^2
    rw [tangent_sq];unfold z
    field_simp [(exp_pos y).ne',S] <;>ring
  · change dot (tangent y θ φ dy dθ) (angular y θ φ)/(z y θ)^2=0
    rw [orth,zero_div]
  · change dot (angular y θ φ) (tangent y θ φ dy dθ)/(z y θ)^2=0
    rw [dot_symm,orth,zero_div]
  · change dot (angular y θ φ) (angular y θ φ)/(z y θ)^2=(cos θ)^2/(sin θ)^2
    rw [angular_sq];unfold r z
    field_simp [(exp_pos y).ne',S] <;>ring
def f(θ:ℝ):ℝ:=cos θ/(sin θ)^2
theorem density {y θ φ dy dθ:ℝ}(T:0 < θ)(U:θ < π/2):
    sqrt (induced y θ φ dy dθ).det=f θ*sqrt (dy^2+dθ^2):=by
  have S:0 < sin θ:=sin_pos_of_pos_of_lt_pi T (by linarith [pi_pos])
  have C:0 < cos θ:=cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],U⟩
  rw [metric T U,Matrix.det_fin_two]
  change sqrt ((dy^2+dθ^2)/(sin θ)^2*((cos θ)^2/(sin θ)^2)-0*0)=_
  rw [mul_zero,sub_zero]
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by unfold f;positivity)).mp
  rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
  unfold f;field_simp [S.ne'] <;>ring
#print axioms actual_tangent
#print axioms actual_angular
#print axioms density
end AdS5CFT4.Localization.AnnulusGeometry
