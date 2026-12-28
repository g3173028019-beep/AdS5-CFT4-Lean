import AdS5CFT4.Protected.SPORadialGram
/-! Bessel inequality proved in the actual positive Gaussian
polynomial Gram. It can be applied to any finite orthonormal group
of physical radial levels; no completeness or full interacting
state basis is silently inserted. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge.RadialTower
open MvPolynomial Finset Complex
open AdS5CFT4.Protected.OneBridge
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR inner_scalarL)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj inner_sum_left inner_sum_right inner_sub_right inner_sub_left)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def orthProject{I:Type*}[DecidableEq I](s:Finset I)(U:I→P N)(H:P N):P N:=
 ∑i∈s,C (Gaussian.inner (U i) H)*U i

lemma actual_project_read{I:Type*}[DecidableEq I](s:Finset I)(U:I→P N)(H:P N)
 (orth:∀i∈s,∀j∈s,Gaussian.inner (U i) (U j)=if i=j then 1 else 0)
 (i:I)(hi:i∈s):Gaussian.inner (U i) (orthProject s U H)=Gaussian.inner (U i) H:=by
 unfold orthProject
 rw [inner_sum_right]
 simp_rw [inner_scalarR]
 rw [sum_eq_single i]
 · rw [orth i hi i hi,if_pos rfl,mul_one]
 · intro j hj jne
   rw [orth i hi j hj,if_neg jne.symm,mul_zero]
 · intro h
   exact False.elim (h hi)

lemma measured_sq_nonneg(F:P N):0≤(Gaussian.inner F F).re:=by
 by_cases h:F=0
 · subst F;simp [Gaussian.inner_coeff]
 · exact (Gaussian.self_pos _ h).le

lemma measured_sq_real(F:P N):((Gaussian.inner F F).re:ℂ)=Gaussian.inner F F:=by
 have H:=congrArg Complex.im (inner_conj F F)
 simp only [Complex.conj_im] at H
 apply Complex.ext
 · simp
 · simp;linarith

lemma norm_project{I:Type*}[DecidableEq I](s:Finset I)(U:I→P N)(H:P N)
 (orth:∀i∈s,∀j∈s,Gaussian.inner (U i) (U j)=if i=j then 1 else 0):
 Gaussian.inner (orthProject s U H) (orthProject s U H)=
 (∑i∈s,‖Gaussian.inner (U i) H‖^2:ℝ):=by
 unfold orthProject at *
 rw [inner_sum_left]
 change (∑i∈s,Gaussian.inner (C (Gaussian.inner (U i) H)*U i) (orthProject s U H))=_
 simp_rw [inner_scalarL]
 push_cast <;> try rfl
 apply sum_congr rfl
 intro i hi
 rw [actual_project_read s U H orth i hi,mul_comm (conj _),Complex.mul_conj,←Complex.sq_norm]
 push_cast <;> try rfl

lemma cross_project{I:Type*}[DecidableEq I](s:Finset I)(U:I→P N)(H:P N):
 Gaussian.inner (orthProject s U H) H=(∑i∈s,‖Gaussian.inner (U i) H‖^2:ℝ):=by
 rw [orthProject,inner_sum_left]
 simp_rw [inner_scalarL]
 push_cast <;> try rfl
 apply sum_congr rfl
 intro i hi
 rw [mul_comm (conj _),Complex.mul_conj,←Complex.sq_norm]
 push_cast <;> try rfl

theorem measured_Bessel{I:Type*}[DecidableEq I](s:Finset I)(U:I→P N)(H:P N)
 (orth:∀i∈s,∀j∈s,Gaussian.inner (U i) (U j)=if i=j then 1 else 0):
 (∑i∈s,‖Gaussian.inner (U i) H‖^2)≤(Gaussian.inner H H).re:=by
 have P:=measured_sq_nonneg (H-orthProject s U H)
 rw [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,cross_project,norm_project s U H orth,
  ←inner_conj (orthProject s U H) H,cross_project,Complex.conj_ofReal] at P
 simp only [Complex.sub_re,Complex.ofReal_re] at P
 linarith

#print axioms measured_Bessel
end AdS5CFT4.Protected.OneBridge.RadialTower
