import AdS5CFT4.SUSY.CylinderBPSDiagonal

/-! Actual Hamiltonian flow in the reduced diagonal phase plane.
With our canonical convention ω=dθ, the equation is
ι_V ω=−dE. The measured diagonal E=J and the exact two-form
determine the unit-speed rotation, which the smooth explicit
trigonometric curve actually solves. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.CylinderBPS
open Moduli

def diagH {N:ℕ}(x y:Coord N):ℝ:=∑i,(x i^2+y i^2)
def diagDH {N:ℕ}(x y u v:Coord N):ℝ:=2*∑i,(x i*u i+y i*v i)
theorem true_diag_energy {N:ℕ}{g:ℝ}(hg:g≠0)(x y:Coord N):
 energy g (plane (diag x) (diag y)) (plane (-diag y) (diag x))=diagH x y:=by
 rw [all_diagonal_bps hg,diag_charge,diagH]

lemma diagH_affine {N:ℕ}(x y u v:Coord N)(t:ℝ):
 diagH (x+t • u) (y+t • v)=diagH x y+t*diagDH x y u v+t^2*diagH u v:=by
 unfold diagH diagDH
 simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 ring
theorem diagH_deriv {N:ℕ}(x y u v:Coord N):
 HasDerivAt (fun t:ℝ=>diagH (x+t • u) (y+t • v)) (diagDH x y u v) 0:=by
 simp_rw [diagH_affine]
 have D:=((hasDerivAt_const (0:ℝ) (diagH x y)).add ((hasDerivAt_id (0:ℝ)).mul_const (diagDH x y u v))).add
   ((hasDerivAt_pow 2 (0:ℝ)).mul_const (diagH u v))
 convert D using 1 <;> simp <;> (funext t;rfl)

theorem actual_rotation_field {N:ℕ}(x y u v:Coord N):
 omega (diag (-y)) (diag x) (diag u) (diag v)= -diagDH x y u v:=by
 rw [diag_omega,diagDH]
 simp only [Pi.neg_apply,neg_mul,sub_eq_add_neg,←neg_add,Finset.sum_neg_distrib,←mul_neg]
 congr 1
 rw [←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 ring
lemma omega_difference {N:ℕ}(a b c d u v:Coord N):
 omega (diag (a-c)) (diag (b-d)) (diag u) (diag v)=
 omega (diag a) (diag b) (diag u) (diag v)-omega (diag c) (diag d) (diag u) (diag v):=by
 rw [diag_omega,diag_omega,diag_omega]
 simp only [Pi.sub_apply,Finset.mul_sum,←Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 ring
theorem unique_rotation_field {N:ℕ}(x y a b:Coord N)
 (h:∀u v:Coord N,omega (diag a) (diag b) (diag u) (diag v)= -diagDH x y u v):
 a= -y∧b=x:=by
 have E:∀u v:Coord N,omega (diag (a- -y)) (diag (b-x)) (diag u) (diag v)=0:=by
  intro u v
  rw [omega_difference,h,actual_rotation_field,sub_self]
 obtain ⟨A,B⟩:=diag_form_non_degenerate _ _ E
 exact ⟨sub_eq_zero.mp A,sub_eq_zero.mp B⟩
def curveX {N:ℕ}(x y:Coord N)(t:ℝ):Coord N:=fun i=>Real.cos t*x i-Real.sin t*y i
def curveY {N:ℕ}(x y:Coord N)(t:ℝ):Coord N:=fun i=>Real.sin t*x i+Real.cos t*y i
theorem actual_curve {N:ℕ}(x y:Coord N)(t:ℝ)(i:Fin N):
 HasDerivAt (fun s=>curveX x y s i) (-curveY x y t i) t∧
 HasDerivAt (fun s=>curveY x y s i) (curveX x y t i) t:=by
 constructor
 · unfold curveX curveY
   have D:=((Real.hasDerivAt_cos t).mul_const (x i)).sub ((Real.hasDerivAt_sin t).mul_const (y i))
   convert D using 1 <;> simp <;> ring
 · unfold curveX curveY
   have D:=((Real.hasDerivAt_sin t).mul_const (x i)).add ((Real.hasDerivAt_cos t).mul_const (y i))
   convert D using 1 <;> simp <;> ring
theorem curve_conserves {N:ℕ}(x y:Coord N)(t:ℝ):diagH (curveX x y t) (curveY x y t)=diagH x y:=by
 unfold diagH curveX curveY
 apply Finset.sum_congr rfl
 intro i hi
 calc
  _=(Real.sin t^2+Real.cos t^2)*(x i^2+y i^2):=by ring
  _=_:=by rw [Real.sin_sq_add_cos_sq,one_mul]
#print axioms true_diag_energy
#print axioms diagH_deriv
#print axioms unique_rotation_field
#print axioms actual_curve
#print axioms curve_conserves
end AdS5CFT4.SUSY.CylinderBPS
