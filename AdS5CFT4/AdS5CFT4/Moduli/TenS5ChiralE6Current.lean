import AdS5CFT4.Moduli.TenS5ChiralE6Transport
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset Real ChiralTTGeometry
open scoped Matrix BigOperators
def current(s:Vec)(χ b:ℝ):M27:=transport s χ+strainMat s-b•X
lemma actual_sum_square_trace(A B C:M27)(b:ℝ):((A+B-b•C)*(A+B-b•C)).trace=(A*A).trace+(B*B).trace+b^2*(C*C).trace+2*(A*B).trace-2*b*(A*C).trace-2*b*(B*C).trace:=by
 simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
 rw [Matrix.trace_mul_comm B A,Matrix.trace_mul_comm C A,Matrix.trace_mul_comm C B];ring
/-- Exact one-generator current density for any χ, true neutral SL6
strain, arbitrary χ′=b. No assumed cancellation of higher powers. -/
theorem actual_current_trace(s:Vec)(χ b:ℝ)(hs:∑i:Axis,s i=0):((current s χ b)*(current s χ b)).trace=24*(∑i:Axis,(s i)^2)+12*(b^2+(s 0+s 1+s 2)^2*(sinh χ)^2):=by
 unfold current
 rw [actual_sum_square_trace,actual_transport_square,actual_transport_trace,actual_transport_Xtrace,actual_strain_Xtrace,actual_Xnorm,actual_strain_norm,hs]
 have C:(commM X (strainMat s)*commM X (strainMat s)).trace= -12*(s 0+s 1+s 2)^2 := by linarith [actual_comm_norm s hs]
 rw [C];ring
/-- BHS Eq4.15 inverse-current convention, −Tr J²/24. In particular
χ is physically canonical at χ=0 and the radial strain correction
is exactly −1/2 ω²sinh²χ, not deduced from the 10d mode. -/
theorem actual_current_density(s:Vec)(χ b:ℝ)(hs:∑i:Axis,s i=0): -(1/24:ℝ)*((current s χ b)*(current s χ b)).trace= -(∑i:Axis,(s i)^2)-(b^2+(s 0+s 1+s 2)^2*(sinh χ)^2)/2:=by
 rw [actual_current_trace s χ b hs];ring
#print axioms actual_sum_square_trace
#print axioms actual_current_trace
#print axioms actual_current_density
end AdS5CFT4.Moduli.ChiralE6
