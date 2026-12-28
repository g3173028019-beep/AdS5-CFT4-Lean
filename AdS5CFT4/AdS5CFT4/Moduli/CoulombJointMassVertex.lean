import AdS5CFT4.Moduli.CoulombDistanceHomometric
import AdS5CFT4.Moduli.CoulombCubicPotential
import Mathlib.Data.Matrix.Basis
/-! A three-root joint-mass statistic selected by a literal
matrix Lie-algebra cubic trace. This reads the possible
three-leg color channels, not the full momentum/spin vertex or
a cumulant of the interacting quantum theory. -/
noncomputable section
namespace AdS5CFT4.Moduli.DistanceGeometry
open AdS5CFT4.Moduli.StaticForce Matrix Finset
open scoped BigOperators

variable {N:ℕ}

def rootUnit(a b:Fin N):Color N:=Matrix.single a b 1

def cubicTrace(a b c:Fin N):ℂ:=
  Matrix.trace (rootUnit c a*bracket (rootUnit a b) (rootUnit b c))

theorem root_color_triangle (a b c:Fin N)(h:a≠c):
    cubicTrace a b c=1:=by
  unfold cubicTrace rootUnit bracket
  rw [Matrix.single_mul_single_same,one_mul,
    Matrix.single_mul_single_of_ne (1:ℂ) b c a h.symm 1,sub_zero,Matrix.single_mul_single_same,one_mul,
    Matrix.trace_single_eq_same]

theorem cubic_selector (a b c:Fin N)(h:a≠c):
    Complex.normSq (cubicTrace a b c)=1:=by rw [root_color_triangle a b c h];simp

def jointWeight(g:ℝ)(x:Positions N)(a b c:Fin N):ℝ:=
  Complex.normSq (cubicTrace a b c)*
    (physicalMass g x a b)^2*(physicalMass g x b c)^2*(physicalMass g x c a)^2

def jointRead(g:ℝ)(x:Positions N):ℝ:=∑a,∑b,∑c,jointWeight g x a b c

theorem actual_joint_weight {g:ℝ}(gp:0<g)(x:Positions N)(a b c:Fin N):
    jointWeight g x a b c=
      (physicalMass g x a b)^2*(physicalMass g x b c)^2*(physicalMass g x c a)^2:=by
  unfold jointWeight
  by_cases h:a=c
  · subst c
    rw [norm_point_mass gp x a a]
    simp
  · rw [cubic_selector a b c h,one_mul]

theorem actual_joint_read {g:ℝ}(gp:0<g)(x:Positions N):
    jointRead g x=∑a,∑b,∑c,
      (physicalMass g x a b)^2*(physicalMass g x b c)^2*(physicalMass g x c a)^2:=by
  unfold jointRead
  simp_rw [actual_joint_weight gp]

theorem joint_read_matrix_trace {g:ℝ}(gp:0<g)(x:Positions N):
    jointRead g x=(let D:Matrix (Fin N) (Fin N) ℝ:=fun a b=>physicalMass g x a b^2;
      Matrix.trace ((D*D)*D)):=by
  rw [actual_joint_read gp]
  dsimp [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  simp only [sum_mul]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]

theorem true_line_joint(p:Fin 6→ℝ):
    jointRead 1 (lineVac p)=∑a:Fin 6,∑b:Fin 6,∑c:Fin 6,
      (p b-p a)^2*(p c-p b)^2*(p a-p c)^2:=by
  rw [actual_joint_read (by norm_num)]
  simp_rw [physical_line_mass,sq_abs]

#print axioms root_color_triangle
#print axioms actual_joint_read
#print axioms joint_read_matrix_trace
#print axioms true_line_joint
end AdS5CFT4.Moduli.DistanceGeometry
