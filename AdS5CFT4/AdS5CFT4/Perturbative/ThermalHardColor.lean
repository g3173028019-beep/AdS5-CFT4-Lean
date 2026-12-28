import AdS5CFT4.Perturbative.WilsonWebColor

/-! Exact adjoint color factor in the thermal vacuum graphs.
The same normalized SU(N) trace basis as the finite-color
Wilson web fixes f^{abc}=−2i Tr(T^a[T^b,T^c]) and not a
postulated large-N contraction. The only basis assumption is
the standard spanning and trace normalization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalHard
open Matrix Finset
open AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.AdjointBox
open AdS5CFT4.Perturbative.WilsonWeb
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def bracket(A B:M N):M N:=A*B-B*A
def structConst(B:TraceBasis N ι)(a b c:ι):ℂ:=
  -(2*Complex.I)*(B.T a*bracket (B.T b) (B.T c)).trace

theorem anti_bc(B:TraceBasis N ι)(a b c:ι):
    structConst B a c b= -structConst B a b c:=by
  have E:bracket (B.T c) (B.T b)= -bracket (B.T b) (B.T c):=by
    unfold bracket;abel
  rw [structConst,E,mul_neg,Matrix.trace_neg]
  unfold structConst;ring

theorem diagonal_bc(B:TraceBasis N ι)(a b:ι):structConst B a b b=0:=by
  simp [structConst,bracket]

theorem trace_bracket(A B:M N):(bracket A B).trace=0:=by
  unfold bracket;rw [Matrix.trace_sub,Matrix.trace_mul_comm A B,sub_self]

theorem pair_trace(h:0<N)(B:TraceBasis N ι)(X:M N)(H:X.trace=0):
    ∑a:ι,(B.T a*X).trace^2=(X*X).trace/2:=by
  have J:project X=X:=by simp [project,H]
  have E:(X*X).trace=∑a:ι,(2*(B.T a*X).trace)*(B.T a*X).trace:=by
    calc
      _=(project X*X).trace:=by rw [J]
      _=_:=by
        rw [basis_resolution h B,Matrix.sum_mul,Matrix.trace_sum]
        simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  rw [show (∑a:ι,(2*(B.T a*X).trace)*(B.T a*X).trace)=2*(∑a:ι,(B.T a*X).trace^2) by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro a _;ring] at E
  linear_combination -E/2

theorem struct_square_pair(h:0<N)(B:TraceBasis N ι)(b c:ι):
    ∑a:ι,(structConst B a b c)^2=
      -2*(bracket (B.T b) (B.T c)*bracket (B.T b) (B.T c)).trace:=by
  have E(a:ι):(structConst B a b c)^2=(-4:ℂ)*(B.T a*bracket (B.T b) (B.T c)).trace^2:=by
    unfold structConst
    rw [mul_pow,neg_sq,mul_pow,Complex.I_sq]
    ring
  simp_rw [E]
  rw [←Finset.mul_sum,pair_trace h B _ (trace_bracket _ _)]
  ring

theorem bracket_trace_square(A B:M N):
    (bracket A B*bracket A B).trace=2*(A*B*A*B).trace-2*(A*B*B*A).trace:=by
  unfold bracket
  rw [mul_sub,sub_mul,sub_mul,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub]
  have E:(B*A*(A*B)).trace=(A*B*(B*A)).trace:=by
    rw [Matrix.trace_mul_comm (B*A) (A*B)]
  have F:(B*A*(B*A)).trace=(A*B*(A*B)).trace:=by
    rw [show B*A*(B*A)=B*(A*B*A) by simp only [mul_assoc],
      Matrix.trace_mul_comm B (A*B*A)]
    simp only [mul_assoc]
  rw [E,F]
  simp only [mul_assoc]
  ring

theorem measured_color_factor(h:0<N)(B:TraceBasis N ι):
    (∑b:ι,∑c:ι,∑a:ι,(structConst B a b c)^2)=(N:ℂ)*((N:ℂ)^2-1):=by
  simp_rw [struct_square_pair h B,bracket_trace_square]
  have H:(∑b:ι,∑c:ι,-2*(2*(B.T b*B.T c*B.T b*B.T c).trace-2*(B.T b*B.T c*B.T c*B.T b).trace))=
      -4*((∑b:ι,∑c:ι,(B.T b*B.T c*B.T b*B.T c).trace)-
        (∑b:ι,∑c:ι,(B.T b*B.T c*B.T c*B.T b).trace)):=by
    simp only [←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro b _
    apply Finset.sum_congr rfl;intro c _;ring
  rw [H]
  have P:((N:ℂ))≠0:=by exact_mod_cast h.ne'
  have C:=(div_eq_iff P).mp (crossed_color h B)
  have D:=(div_eq_iff P).mp (noncross_color h B)
  rw [C,D]
  unfold CF CA
  field_simp [P]
  <;>ring

#print axioms measured_color_factor
end AdS5CFT4.Perturbative.ThermalHard
