import AdS5CFT4.SUSY.N4ScalarHeatHessian
/-! Attach the gauge-fixed quadratic Hessian to the actual quartic
matrix potential, not a postulated Hessian. Exact degree-four
Taylor identity in arbitrary scalar amplitude t. -/
noncomputable section
namespace AdS5CFT4.SUSY.ScalarHeat
open Matrix BigOperators AdS5CFT4.Gauge
variable {N:ℕ}{ι:Type*}[Fintype ι]
def scalarPotential(B:ι→CMat N):ℂ:=(-1/4:ℂ)*∑i:ι,∑j:ι,Matrix.trace (curvB B i j*curvB B i j)
def potentialLinear(B A:ι→CMat N):ℂ:=(-1/2:ℂ)*∑i:ι,∑j:ι,Matrix.trace (curvB B i j*linearF B A i j)
def potentialCubic(B A:ι→CMat N):ℂ:=(-1/2:ℂ)*∑i:ι,∑j:ι,Matrix.trace (linearF B A i j*quadraticF A i j)

lemma actual_curvature_Taylor(B A:ι→CMat N)(t:ℂ)(i j:ι):
 curvB (fun k=>B k+t • A k) i j=curvB B i j+t • linearF B A i j+t^2 • quadraticF A i j:=by
 unfold curvB linearF dB quadraticF bracket
 simp only [mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub,pow_two]
 abel

lemma trace_square_Taylor(X Y Z:CMat N)(t:ℂ):
 Matrix.trace ((X+t • Y+t^2 • Z)*(X+t • Y+t^2 • Z))=
 Matrix.trace (X*X)+2*t*Matrix.trace (X*Y)+
 t^2*(Matrix.trace (Y*Y)+2*Matrix.trace (X*Z))+
 2*t^3*Matrix.trace (Y*Z)+t^4*Matrix.trace (Z*Z):=by
 simp only [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
 rw [Matrix.trace_mul_comm Y X,Matrix.trace_mul_comm Z X,Matrix.trace_mul_comm Z Y]
 ring
theorem actual_potential_Taylor(B A:ι→CMat N)(t:ℂ):
 scalarPotential (fun k=>B k+t • A k)=scalarPotential B+t*potentialLinear B A+
   t^2*bareHess B A+t^3*potentialCubic B A+t^4*scalarPotential A:=by
 unfold scalarPotential potentialLinear bareHess potentialCubic
 simp_rw [actual_curvature_Taylor,trace_square_Taylor,Finset.sum_add_distrib,←Finset.mul_sum]
 change _=_ 
 -- Q(A) is the actual curvature of A, so the quartic term is the original potential.
 unfold quadraticF curvB
 simp only [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]
 ring
#print axioms actual_curvature_Taylor
#print axioms actual_potential_Taylor
end AdS5CFT4.SUSY.ScalarHeat
