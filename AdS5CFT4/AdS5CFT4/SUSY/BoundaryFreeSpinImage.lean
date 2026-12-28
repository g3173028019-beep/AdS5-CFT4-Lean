import AdS5CFT4.SUSY.BoundaryFreeFundamental
import AdS5CFT4.SUSY.NSBoundaryPolynomial
import AdS5CFT4.SUSY.DInstantonEuclideanSlash
/-! Euclidean continuation of the original N=4 spinor on the
ordinary NS5-like half-space. Complex chiral fields are used
after Wick rotation; Lorentz MW reality is not imposed anew.
Source Herzog--Huang--Jensen 1709.07431 Eq.(30)--(31).
Actual inherited B₂ is its own adjoint for the C-pairing and
commutes with boundary gammas, anticommutes with normal. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.BoundaryFree
open IIBSpin EuInstanton ClassicalSYM NSBoundary
def euGamma(i:Fin 4):M32:=EΓ (extIndex i)
lemma euGamma_sq(i:Fin 4):euGamma i*euGamma i=1:=EΓ_sq _
lemma euGamma_cliff(i j:Fin 4):euGamma i*euGamma j+euGamma j*euGamma i=if i=j then (2:ℂ) • (1:M32) else 0:=by
 unfold euGamma
 rw [EΓ_cliff]
 simp
def euSlash(q:Fin 4→ℝ):M32:=∑i:Fin 4,(q i:ℂ) • euGamma i
def pad4(q:Fin 4→ℝ):I10→ℝ:=Sum.elim (Fin.lastCases 0 q) (fun _=>0)
lemma euSlash_pad(q:Fin 4→ℝ):euSlash q=EuInstanton.slash (pad4 q):=by
 unfold euSlash EuInstanton.slash
 rw [Fintype.sum_sum_type]
 simp only [pad4,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero,add_zero]
 conv_rhs=>rw [Fin.sum_univ_castSucc]
 simp only [euGamma,Fin.lastCases_castSucc,Fin.lastCases_last,Complex.ofReal_zero,zero_smul,add_zero]
 rfl
theorem physical_slash_sq(q:Fin 4→ℝ):euSlash q*euSlash q=(norm4 q:ℂ) • (1:M32):=by
 rw [euSlash_pad,slash_square]
 have H:EuInstanton.euNorm (pad4 q)=norm4 q:=by
  unfold EuInstanton.euNorm pad4 norm4
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,zero_pow (by decide:2≠0),Finset.sum_const_zero,add_zero]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,zero_pow (by decide:2≠0),add_zero]
 rw [H]
def mirror(q:Fin 4→ℝ):Fin 4→ℝ:=fun i=>if i=3 then -q i else q i
lemma mirror_norm(q:Fin 4→ℝ):norm4 (mirror q)=norm4 q:=by
 unfold norm4
 apply Finset.sum_congr rfl
 intro i _
 by_cases h:i=3 <;>simp [mirror,h]
lemma gate_gamma_eu(i:Fin 4):
 Janus.B2*euGamma i=spaceSign i • (euGamma i*Janus.B2):=by
 unfold euGamma EΓ
 rw [mul_smul_comm,actual_B2_move]
 have H:reflection (extIndex i)=spaceSign i:=physical_boundary_slots.1 i
 rw [H,smul_smul,smul_mul_assoc,smul_smul,mul_comm]
lemma euSlash_mirror(q:Fin 4→ℝ):
 Janus.B2*euSlash q*Janus.B2=euSlash (mirror q):=by
 unfold euSlash
 simp only [Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,smul_mul_assoc,gate_gamma_eu,smul_smul,mul_assoc,Janus.B2sq,mul_one]
 apply Finset.sum_congr rfl
 intro i _
 congr 1
 by_cases h:i=3 <;>simp [mirror,spaceSign,h] <;>ring
def spinKernel(q:Fin 4→ℝ):M32:=((2*c4/(norm4 q)^2:ℝ):ℂ) • euSlash q
lemma kernel_mirror(q:Fin 4→ℝ):
 Janus.B2*spinKernel q*Janus.B2=spinKernel (mirror q):=by
 unfold spinKernel
 rw [mul_smul_comm,smul_mul_assoc,euSlash_mirror,mirror_norm]
def spinImage(x y:Fin 4→ℝ):M32:=spinKernel (x-y)+Janus.B2*spinKernel (mirror x-y)
lemma boundary_mirror(q:Fin 4→ℝ)(h:q 3=0):mirror q=q:=by
 funext i
 by_cases hi:i=3 <;>simp [mirror,hi,h]
theorem actual_left_boundary(x y:Fin 4→ℝ)(hx:x 3=0):
 Janus.B2*spinImage x y=spinImage x y:=by
 rw [spinImage,boundary_mirror x hx,mul_add,←mul_assoc,Janus.B2sq,one_mul,add_comm]
theorem actual_right_boundary(x y:Fin 4→ℝ)(hy:y 3=0):
 spinImage x y*Janus.B2=spinImage x y:=by
 have E:mirror x-y=mirror (x-y):=by
  funext i
  by_cases hi:i=3
  · simp [mirror,hi,hy,Pi.sub_apply]
  · simp [mirror,hi,Pi.sub_apply]
 have R:Janus.B2*spinKernel (mirror x-y)=spinKernel (x-y)*Janus.B2:=by
  rw [E,←kernel_mirror,←mul_assoc,←mul_assoc,Janus.B2sq,one_mul]
 rw [spinImage,R,add_mul,mul_assoc,Janus.B2sq,mul_one,add_comm]
theorem actual_boundary_spin(x y:Fin 4→ℝ)(hx:x 3=0):
 spinImage x y=(1+Janus.B2)*spinKernel (x-y):=by
 rw [spinImage,boundary_mirror x hx,add_mul,one_mul]
theorem actual_spin_normalization:2*c4=1/(2*π^2):=by unfold c4;ring
#print axioms physical_slash_sq
#print axioms gate_gamma_eu
#print axioms euSlash_mirror
#print axioms actual_left_boundary
#print axioms actual_right_boundary
#print axioms actual_boundary_spin
#print axioms actual_spin_normalization
end AdS5CFT4.SUSY.BoundaryFree
