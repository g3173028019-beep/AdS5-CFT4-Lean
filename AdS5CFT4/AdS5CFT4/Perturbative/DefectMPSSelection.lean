import AdS5CFT4.Perturbative.DefectFunnelMPS

/-! The physical finite-dimensional su(2) block has an
actual color-basis reversal, exchanging the raising and
lowering matrices. Consequently its trace coefficients
vanish for odd impurity number. This is independent of any
Bethe-state completeness, or determinant formula. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectMPS
open Matrix AdS5CFT4.Localization.RankJumpNahm

def flipColor(k:ℕ):M k ≃+* M k:=Matrix.reindexRingEquiv ℂ Fin.revPerm

theorem flip_entry(k:ℕ)(A:M k)(i j:Fin k):
    flipColor k A i j=A i.rev j.rev:=rfl

theorem flip_smul(k:ℕ)(a:ℂ)(A:M k):flipColor k (a • A)=a • flipColor k A:=by
  apply Matrix.ext;intro i j; rfl

theorem flip_E(k:ℕ):flipColor k (E k)=F k:=by
  apply Matrix.ext;intro i j
  rw [flip_entry]
  simp only [E,F,Matrix.transpose_apply,Matrix.of_apply]
  have C : j.rev.val=i.rev.val+1 ↔ i.val=j.val+1 := by
    simp only [Fin.val_rev]; omega
  simp only [C]
  split_ifs with H
  · congr 2
    have T:(j.rev.val:ℕ)+j.val+1=k:=by simp only [Fin.val_rev];omega
    have R:(i.val:ℝ)=(j.val:ℝ)+1:=by exact_mod_cast H
    have S:(j.rev.val:ℝ)+(j.val:ℝ)+1=(k:ℝ):=by exact_mod_cast T
    push_cast
    nlinarith
  · rfl

theorem flip_F(k:ℕ):flipColor k (F k)=E k:=by
  apply Matrix.ext;intro i j
  have H:=congrArg (fun A:M k=>A j i) (flip_E k)
  simpa only [flip_entry,F,Matrix.transpose_apply] using H

theorem flip_generator(k:ℕ)(f:Bool):
    flipColor k (generator k f)=((-1:ℂ)^(if f then 1 else 0:ℕ)) • generator k f:=by
  cases f
  · change flipColor k (X k)=(-1:ℂ)^0 • X k
    rw [pow_zero,one_smul]
    unfold X;rw [flip_smul,map_add,flip_E,flip_F,add_comm]
  · change flipColor k (Y k)=(-1:ℂ)^1 • Y k
    unfold Y; rw [flip_smul,map_sub,flip_E,flip_F,pow_one]
    module

theorem flip_trace(k:ℕ)(A:M k):(flipColor k A).trace=A.trace:=by
  unfold Matrix.trace Matrix.diag
  simp only [flip_entry]
  exact Equiv.sum_comp (Fin.revPerm : Fin k ≃ Fin k) (fun i=>A i i)

theorem flip_chain(k:ℕ)(w:AdS5CFT4.Perturbative.Word):
    flipColor k (chainProduct k w)=(-1:ℂ)^(w.count true) • chainProduct k w:=by
  induction w with
  | nil=>simp [chainProduct]
  | cons f w ih=>
    change flipColor k (generator k f * chainProduct k w)=
      (-1:ℂ)^((f::w).count true) • (generator k f * chainProduct k w)
    rw [map_mul,flip_generator,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    cases f <;>simp [List.count_cons,pow_succ,mul_comm]

theorem odd_impurity_zero(k:ℕ)(w:AdS5CFT4.Perturbative.Word)(h:Odd (w.count true)):
    mps k w=0:=by
  have H:=congrArg Matrix.trace (flip_chain k w)
  rw [flip_trace,Matrix.trace_smul,h.neg_one_pow,neg_one_smul] at H
  unfold mps
  linear_combination (1/2:ℂ)*H

#print axioms odd_impurity_zero
end AdS5CFT4.Perturbative.DefectMPS
