import AdS5CFT4.Moduli.CoulombJointMassVertex
/-! The nonzero root selector is also realized in the actual
compact real algebra, not only in a complex matrix-unit basis. -/
noncomputable section
namespace AdS5CFT4.Moduli.DistanceGeometry
open Matrix
open scoped Matrix
variable {N:ℕ}

def antiUnit(a b:Fin N):Color N:=rootUnit a b-rootUnit b a

theorem compact_triangle (a b:Fin N):(antiUnit a b)ᴴ= -antiUnit a b:=by
  ext i j
  simp [antiUnit,rootUnit,Matrix.conjTranspose_apply,Matrix.single,ite_and,and_comm]

theorem tracefree_triangle(a b:Fin N):(antiUnit a b).trace=0:=by
  by_cases h:a=b
  · subst b;simp [antiUnit]
  · simp [antiUnit,rootUnit,trace_sub,h,Ne.symm h]

theorem actual_anti_bracket(a b c:Fin N)(ab:a≠b)(bc:b≠c)(ac:a≠c):
    bracket (antiUnit a b) (antiUnit b c)=antiUnit a c:=by
  simp only [bracket,antiUnit,rootUnit,sub_mul,mul_sub]
  rw [Matrix.single_mul_single_same,one_mul,
    Matrix.single_mul_single_of_ne (1:ℂ) a b c bc 1,
    Matrix.single_mul_single_of_ne (1:ℂ) b a b ab 1,
    Matrix.single_mul_single_of_ne (1:ℂ) b a c ac 1,
    Matrix.single_mul_single_of_ne (1:ℂ) b c a ac.symm 1,
    Matrix.single_mul_single_of_ne (1:ℂ) b c b bc.symm 1,
    Matrix.single_mul_single_of_ne (1:ℂ) c b a ab.symm 1,
    Matrix.single_mul_single_same,one_mul]
  abel

theorem compact_cubic_trace(a b c:Fin N)(ab:a≠b)(bc:b≠c)(ac:a≠c):
    (antiUnit c a*bracket (antiUnit a b) (antiUnit b c)).trace=2:=by
  rw [actual_anti_bracket a b c ab bc ac]
  simp only [antiUnit,rootUnit,sub_mul,mul_sub]
  rw [Matrix.single_mul_single_same,one_mul,
    Matrix.single_mul_single_of_ne (1:ℂ) c a c ac 1,
    Matrix.single_mul_single_of_ne (1:ℂ) a c a ac.symm 1,
    Matrix.single_mul_single_same,one_mul]
  norm_num [Matrix.trace_sub]

#print axioms compact_triangle
#print axioms tracefree_triangle
#print axioms compact_cubic_trace
end AdS5CFT4.Moduli.DistanceGeometry
