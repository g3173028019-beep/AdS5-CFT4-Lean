import AdS5CFT4.SUSY.SL2FiniteFock
/-! The true matrix-unit color tensor of the original
normal-ordered interaction is real and symmetric under
interchanging BOTH input/output coefficient packets, not
merely the planar spin density. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SL2Finite
set_option backward.isDefEq.respectTransparency false
def color{N:ℕ}(r s p q:Ix N):ℂ:=
 trace (br (E r:Mat N ℂ) (E (d p))*br (E s) (E (d q)))
lemma E_trans{N:ℕ}(p:Ix N):(E p:Mat N ℂ).transpose=E (d p):=by
 rcases p with ⟨i,j⟩;ext k l
 simp [E,d,Matrix.single,Matrix.transpose_apply,eq_comm,and_comm]
lemma d_d{N:ℕ}(p:Ix N):d (d p)=p:=by cases p;rfl
lemma br_trans{N:ℕ}(r p:Ix N):
 (br (E r:Mat N ℂ) (E (d p))).transpose=br (E p) (E (d r)):=by
 unfold br
 rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul,E_trans,E_trans,d_d]
theorem color_sym{N:ℕ}(r s p q:Ix N):color r s p q=color p q r s:=by
 unfold color
 rw [←Matrix.trace_transpose (br (E r:Mat N ℂ) (E (d p))*br (E s) (E (d q))),
   Matrix.transpose_mul,br_trans,br_trans,Matrix.trace_mul_comm]
lemma E_conj{N:ℕ}(p:Ix N): (E p:Mat N ℂ).map (starRingEnd ℂ)=E p:=by
 ext i j
 by_cases T:p.1=i∧p.2=j <;>simp [E,Matrix.single,T]
theorem color_real{N:ℕ}(r s p q:Ix N):
 (starRingEnd ℂ) (color r s p q)=color r s p q:=by
 unfold color br
 rw [AddMonoidHom.map_trace,Matrix.map_mul,Matrix.map_sub,Matrix.map_sub,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul]
 simp only [E_conj]
 all_goals first | exact map_add (starRingEnd ℂ) | exact map_sub (starRingEnd ℂ) | exact map_mul (starRingEnd ℂ) | exact map_zero (starRingEnd ℂ)
theorem spin_sym{K:ℕ}(a b c d:Fin K):VH a b c d=VH c d a b:=by
 unfold VH
 by_cases H:a.val+b.val=c.val+d.val
 · rw [if_pos H,if_pos H.symm,←H,AdS5CFT4.Perturbative.SL2.h_symm]
 · simp [H,Ne.symm H]
theorem spin_real{K:ℕ}(a b c d:Fin K):
 (starRingEnd ℂ) (VH a b c d)=VH a b c d:=by
 unfold VH
 split<;>simp
#print axioms color_sym
#print axioms color_real
#print axioms spin_sym
end AdS5CFT4.SUSY.SL2Finite
