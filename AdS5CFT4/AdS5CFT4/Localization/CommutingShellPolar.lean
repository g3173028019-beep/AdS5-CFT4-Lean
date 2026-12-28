import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! # Actual round-S⁵ polar metric and the measured angular mass
The continuum eigenvalue shell is a candidate of the effective
six-coordinate model, not coordinates assumed from the dual.
Parameterize an ordinary round S⁵ by an angle to a fixed axis
and a unit S⁴ point. Direct tangents give the exact sin⁴θ volume
factor. The four spectator coordinates then cancel in the
normalized zonal angular average.
-/
open Real Matrix Finset MeasureTheory Set
noncomputable section
namespace AdS5CFT4.Localization.CommutingShellPolar
abbrev Five:=Fin 5→ℝ
abbrev Six:=Fin 6→ℝ
def dot{n:ℕ}(a b:Fin n→ℝ):ℝ:=∑i,a i*b i
def sphere(t:ℝ)(y:Five):Six:=Fin.cons (cos t) (fun j ↦sin t*y j)
def polarTan(t:ℝ)(y:Five):Six:=Fin.cons (-sin t) (fun j ↦cos t*y j)
def angularTan(t:ℝ)(v:Five):Six:=Fin.cons 0 (fun j ↦sin t*v j)
theorem dot_cons(a b:ℝ)(v w:Five):dot (Fin.cons a v) (Fin.cons b w)=a*b+dot v w:=by
  unfold dot;rw [Fin.sum_univ_succ] <;>rfl
theorem dot_smul(a b:ℝ)(v w:Five):dot (fun j ↦a*v j) (fun j ↦b*w j)=a*b*dot v w:=by
  unfold dot;rw [mul_sum];apply sum_congr rfl;intro j _;ring
theorem actual_polar_jet(t:ℝ)(y:Five)(i:Fin 6):
    HasDerivAt (fun x ↦sphere x y i) (polarTan t y i) t:=by
  refine Fin.cases ?_ (fun i ↦?_) i
  · simp [sphere,polarTan];exact hasDerivAt_cos t
  · simp [sphere,polarTan];exact (hasDerivAt_sin t).mul_const (y i)
theorem actual_angular_jet(t:ℝ)(y v:Five)(i:Fin 6):
    HasDerivAt (fun x:ℝ ↦sphere t (fun j ↦y j+x*v j) i) (angularTan t v i) 0:=by
  refine Fin.cases ?_ (fun i ↦?_) i
  · simp [sphere,angularTan];exact hasDerivAt_const _ _
  · simp [sphere,angularTan]
    simpa only [id_eq,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (y i)).const_mul (sin t)
theorem sphere_unit(t:ℝ)(y:Five)(Y:dot y y=1):dot (sphere t y) (sphere t y)=1:=by
  unfold sphere
  rw [dot_cons,dot_smul,Y];nlinarith [sin_sq_add_cos_sq t]
theorem polar_norm(t:ℝ)(y:Five)(Y:dot y y=1):dot (polarTan t y) (polarTan t y)=1:=by
  unfold polarTan;rw [dot_cons,dot_smul,Y];nlinarith [sin_sq_add_cos_sq t]
theorem polar_perp(t:ℝ)(y v:Five)(H:dot y v=0):dot (polarTan t y) (angularTan t v)=0:=by
  unfold polarTan angularTan;rw [dot_cons,dot_smul,H];ring
theorem dot_sym{n:ℕ}(a b:Fin n→ℝ):dot a b=dot b a:=by
  unfold dot;apply sum_congr rfl;intro i _;ring
theorem angular_dot(t:ℝ)(v w:Five):dot (angularTan t v) (angularTan t w)=(sin t)^2*dot v w:=by
  unfold angularTan;rw [dot_cons,dot_smul];ring

theorem polar_chart(x:Six)(X:dot x x=1)(B:|x 0|<1):
    ∃t:ℝ,∃y:Five,0<t ∧ t<π ∧dot y y=1 ∧sphere t y=x:=by
  obtain ⟨N,P⟩:=abs_lt.mp B
  let t:=arccos (x 0)
  let y:Five:=fun i ↦x i.succ/sin t
  have T:0<t:=arccos_pos.mpr P
  have U:t<π:=arccos_lt_pi.mpr N
  have C:cos t=x 0:=cos_arccos N.le P.le
  have S:0<sin t:=sin_pos_of_pos_of_lt_pi T U
  have H:(∑i:Fin 5,(x i.succ)^2)=sin t^2:=by
    unfold dot at X
    rw [Fin.sum_univ_succ] at X
    have E:(∑i:Fin 5,x i.succ*x i.succ)=(∑i:Fin 5,(x i.succ)^2):=by
      apply sum_congr rfl;intro i _;ring
    rw [E] at X
    rw [←C] at X
    nlinarith only [X,sin_sq_add_cos_sq t]
  refine ⟨t,y,T,U,?_,?_⟩
  · unfold dot y
    simp_rw [←pow_two,div_pow]
    rw [←sum_div,H]
    exact div_self (sq_pos_of_pos S).ne'
  · funext i
    refine Fin.cases ?_ (fun i ↦?_) i
    · exact C
    · simp [sphere,y];field_simp [S.ne']
def tangents(t:ℝ)(y:Five)(v:Fin 4→Five)(i:Fin 5):Six:=
  Fin.cases (polarTan t y) (fun j ↦angularTan t (v j)) i
def gram(t:ℝ)(y:Five)(v:Fin 4→Five):Matrix (Fin 5) (Fin 5) ℝ:=
  fun i j ↦dot (tangents t y v i) (tangents t y v j)
theorem actual_gram(t:ℝ)(y:Five)(v:Fin 4→Five)(Y:dot y y=1)
    (P:∀i,dot y (v i)=0)(O:∀i j,dot (v i) (v j)=if i=j then 1 else 0):
    gram t y v=diagonal (Fin.cons 1 (fun _ ↦sin t^2)):=by
  ext i j
  refine Fin.cases ?_ (fun i ↦?_) i
  · refine Fin.cases ?_ (fun j ↦?_) j
    · simp [gram,tangents,polar_norm t y Y]
    · simp [gram,tangents,polar_perp t y (v j) (P j),Matrix.diagonal_apply,Ne.symm (Fin.succ_ne_zero j)]
  · refine Fin.cases ?_ (fun j ↦?_) j
    · simp [gram,tangents,dot_sym (angularTan t (v i)),polar_perp t y (v i) (P i),Matrix.diagonal_apply]
    · simp [gram,tangents,angular_dot,O]
      by_cases H:i=j <;>simp [H]
theorem measured_density(t:ℝ)(y:Five)(v:Fin 4→Five)(Y:dot y y=1)
    (P:∀i,dot y (v i)=0)(O:∀i j,dot (v i) (v j)=if i=j then 1 else 0):
    sqrt (gram t y v).det=sin t^4:=by
  rw [actual_gram t y v Y P O,det_diagonal,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,one_mul,Finset.prod_const,card_univ,Fintype.card_fin]
  rw [show (sin t^2)^4=(sin t^4)^2 by ring,sqrt_sq (by positivity)]

def weight(t:ℝ):ℝ:=sin t^4
def mass:ℝ:=∫t in (0:ℝ)..π,weight t

theorem cosInt(n:ℕ):(∫t in (0:ℝ)..π,cos ((n:ℝ)*t))=if n=0 then π else 0:=by
  by_cases N:n=0
  · simp [N]
  · have H:(n:ℝ)≠0:=by exact_mod_cast N
    have D(t:ℝ):HasDerivAt (fun x ↦sin ((n:ℝ)*x)/(n:ℝ)) (cos ((n:ℝ)*t)) t:=by
      apply ((((hasDerivAt_id t).const_mul (n:ℝ)).sin).div_const (n:ℝ)).congr_deriv
      simp;field_simp [H]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦D t) (by apply Continuous.intervalIntegrable;fun_prop),
      sin_nat_mul_pi,if_neg N];simp [H]
theorem cos4(t:ℝ):cos t^4=(3+4*cos (2*t)+cos (4*t))/8:=by
  rw [show 4*t=2*(2*t) by ring,cos_two_mul (2*t),cos_two_mul t]
  ring
theorem sin4(t:ℝ):weight t=(3-4*cos (2*t)+cos (4*t))/8:=by
  unfold weight
  rw [show 4*t=2*(2*t) by ring,cos_two_mul (2*t),cos_two_mul t]
  have H:sin t^2=1-cos t^2:=by nlinarith [sin_sq_add_cos_sq t]
  rw [show sin t^4=(sin t^2)^2 by ring,H];ring

theorem mass_value:mass=3*π/8:=by
  unfold mass
  simp_rw [sin4,div_eq_mul_inv,intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,show (∫t in (0:ℝ)..π,cos (2*t))=0 by simpa using cosInt 2,
    show (∫t in (0:ℝ)..π,cos (4*t))=0 by simpa using cosInt 4]
  ring
theorem mass_pos:0<mass:=by rw [mass_value];positivity
theorem cos2_moment:(∫t in (0:ℝ)..π,cos t^2)=π/2:=by
  rw [integral_cos_sq];simp <;>ring
theorem cos3_moment:(∫t in (0:ℝ)..π,cos t^3)=0:=by
  rw [integral_cos_pow_three];simp
theorem cos4_moment:(∫t in (0:ℝ)..π,cos t^4)=3*π/8:=by
  simp_rw [cos4,div_eq_mul_inv,intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    show (∫t in (0:ℝ)..π,cos (2*t))=0 by simpa using cosInt 2,
    show (∫t in (0:ℝ)..π,cos (4*t))=0 by simpa using cosInt 4]
  ring
#print axioms actual_gram
#print axioms measured_density
#print axioms mass_value
end AdS5CFT4.Localization.CommutingShellPolar
