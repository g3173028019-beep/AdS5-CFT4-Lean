import AdS5CFT4.SUSY.StressMarginalWeyl
import AdS5CFT4.Protected.TauFieldCovariance
/-! A specified ordinary Euclidean self-dual spin frame links the
literal symmetric Weyl F_{00},F_{01},F_{11} bilinear reached by Q⁴
to the six increasing two-form slots in the independently checked
tau source. This computes the conversion coefficient, not an
assumption about the interacting superspace normalization. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset Matrix Complex
open AdS5CFT4.Protected.Tau (Fslot complement dualSign)
abbrev CM(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
def selfdual{N:ℕ}(X:Fslot→CM N)(i:Fslot):CM N:=
 (1/2:ℂ) • (X i+(dualSign i:ℂ) • X (complement i))
def frame00{N:ℕ}(X:Fslot→CM N):CM N:=selfdual X 0+Complex.I • selfdual X 1
def frame01{N:ℕ}(X:Fslot→CM N):CM N:=selfdual X 2
def frame11{N:ℕ}(X:Fslot→CM N):CM N:= -(selfdual X 0-Complex.I • selfdual X 1)
def marginalFrameRead{N:ℕ}(X:Fslot→CM N):ℂ:=
 2*(frame01 X*frame01 X).trace-(frame11 X*frame00 X).trace-(frame00 X*frame11 X).trace
def selfdualDensity{N:ℕ}(X:Fslot→CM N):ℂ:=∑i:Fslot,(selfdual X i*selfdual X i).trace
def rawEven{N:ℕ}(X:Fslot→CM N):ℂ:=∑i:Fslot,(X i*X i).trace
def rawOdd{N:ℕ}(X:Fslot→CM N):ℂ:=∑i:Fslot,(dualSign i:ℂ)*(X i*X (complement i)).trace
lemma actual_frame_trace{N:ℕ}(A B C:CM N):
 2*(C*C).trace-((-(A-Complex.I • B))*(A+Complex.I • B)).trace-
   ((A+Complex.I • B)*(-(A-Complex.I • B))).trace=2*((A*A).trace+(B*B).trace+(C*C).trace) := by
 simp only [neg_mul,mul_neg,Matrix.trace_neg,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
  smul_mul_assoc,mul_smul_comm,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,
  Complex.I_mul_I]
 ring_nf
 rw [Complex.I_sq]
 ring
lemma selfdual_pair{N:ℕ}(X:Fslot→CM N):
 selfdual X 3=selfdual X 0 ∧ selfdual X 4= -selfdual X 1 ∧ selfdual X 5=selfdual X 2:=by
 norm_num [selfdual,complement,dualSign]
 exact ⟨add_comm _ _,add_comm _ _⟩
theorem frame_to_selfdual{N:ℕ}(X:Fslot→CM N):marginalFrameRead X=selfdualDensity X:=by
 rw [marginalFrameRead,frame00,frame01,frame11,actual_frame_trace]
 obtain ⟨A,B,C⟩:=selfdual_pair X
 simp [selfdualDensity,Fin.sum_univ_succ,A,B,C,neg_mul,Matrix.trace_neg]
 ring
theorem actual_selfdual_sources{N:ℕ}(X:Fslot→CM N):
 selfdualDensity X=(rawEven X+rawOdd X)/2:=by
 unfold selfdualDensity rawEven rawOdd selfdual
 simp only [Fin.sum_univ_succ,complement,dualSign]
 norm_num [Matrix.add_mul,Matrix.mul_add,smul_mul_assoc,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
 ring
theorem actual_top_tau_frame{N:ℕ}(X:Fslot→CM N):
 marginalFrameRead X=(rawEven X+rawOdd X)/2:=by rw [frame_to_selfdual,actual_selfdual_sources]
#print axioms actual_frame_trace
#print axioms frame_to_selfdual
#print axioms actual_top_tau_frame
end AdS5CFT4.SUSY.Singleton.Stress
