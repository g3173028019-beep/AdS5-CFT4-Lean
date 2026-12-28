import AdS5CFT4.Perturbative.AdjointBoxColor
import AdS5CFT4.Gauge.SmoothSpacetime
/-! Actual finite-rank adjoint trace on full matrix algebra; the central
line is annihilated. For traceless SU(N) curvature this gives precisely
2N times the fundamental trace bilinear, without a guessed color factor. -/
noncomputable section
namespace AdS5CFT4.Gauge.Background
open Matrix AdS5CFT4.Perturbative.AdjointBox
variable {N:ℕ}
theorem lr_left_add(A B C:M N):lr (A+B) C=lr A C+lr B C:=by
  unfold lr;rw [Matrix.add_kronecker]
theorem lr_right_add(A B C:M N):lr A (B+C)=lr A B+lr A C:=by
  unfold lr;rw [Matrix.transpose_add,Matrix.kronecker_add]
theorem insertion_neg(A:M N):insertion (-A)= -insertion A:=by
  ext i j
  simp [insertion,lr,Matrix.kronecker_apply,Matrix.transpose_apply,Matrix.sub_apply]
  ring

theorem adjoint_bilinear(A B:M N):trace (insertion A*insertion B)=
    2*(N:ℂ)*trace (A*B)-2*trace A*trace B:=by
  simp only [insertion,sub_mul,mul_sub,lr_mul,Matrix.trace_sub,lr_trace,mul_one,one_mul,Matrix.trace_one,
    Fintype.card_fin,Matrix.trace_mul_comm B A]
  ring

theorem tracefree_bilinear(A B:M N)(hA:trace A=0):trace (insertion A*insertion B)=
    2*(N:ℂ)*trace (A*B):=by rw [adjoint_bilinear,hA];ring

def realOmega(B:Connection N Smooth)(x:Point)(i j:Space):K N:=insertion (evColour x (curv continuum B i j))
theorem genuine_curv_skew(B:Connection N Smooth)(x:Point)(i j:Space):
    realOmega B x j i= -realOmega B x i j:=by
  simp only [realOmega,curv_skew continuum B i j,map_neg,insertion_neg]
#print axioms adjoint_bilinear
#print axioms genuine_curv_skew
end AdS5CFT4.Gauge.Background
