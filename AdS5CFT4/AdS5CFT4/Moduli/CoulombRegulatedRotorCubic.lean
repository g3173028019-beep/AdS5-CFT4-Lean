import AdS5CFT4.Moduli.CoulombRegulatedRotorLie
/-! The genuine ordered cubic trace follows from the common actual
Lie bracket, absence of symmetric cubic invariants in these two
representations, and the already derived ratio of quadratic indices. -/
noncomputable section
open Matrix BigOperators AdS5CFT4.SUSY.IIBSpin
namespace AdS5CFT4.Moduli.RegulatedW
theorem true_ordered_rotor_cubic(i j k l m n:I10):
 (jF i j*jF k l*jF m n).trace=2*(jV i j*jV k l*jV m n).trace:=by
 have F:=fermion_symmetric_three i j k l m n
 have V:=vector_symmetric_three i j k l m n
 have E:(jF i j*mcomm (jF k l) (jF m n)).trace=
     2*(jV i j*mcomm (jV k l) (jV m n)).trace:=by
  rw [fermion_lie,vector_lie]
  simp only [mul_add,mul_sub,mul_smul_comm,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,
    smul_eq_mul,rotor_trace_two]
  ring
 unfold mcomm at E
 simp only [mul_sub,Matrix.trace_sub,←mul_assoc] at E
 linear_combination E/2+F/2-V
#print axioms true_ordered_rotor_cubic
end AdS5CFT4.Moduli.RegulatedW
