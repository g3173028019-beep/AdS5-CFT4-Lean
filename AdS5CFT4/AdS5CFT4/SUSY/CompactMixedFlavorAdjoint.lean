import AdS5CFT4.SUSY.CompactMixedFlavorSUSY

/-! The positive measured mixed Fock Gram gives the
actual adjoint odd flavor generator Q to S, with
original normal-ordered H self-adjoint. Thus Q also
commutes exactly with H. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed

def Q(N:ℕ):Op N:=∑p:Color N,FC p*BA p

lemma actual_Q_adj(N:ℕ):Adj (S N) (Q N):=by
  intro u v
  unfold S Q
  simp only [LinearMap.sum_apply,gram_sum_left,gram_sum_right]
  apply Finset.sum_congr rfl
  intro p _
  exact Adj_mul (BC_adjoint p) (FC_adjoint p) u v

lemma Adj_real_smul {N:ℕ}{A B:Op N}(h:Adj A B)(r:ℝ):
    Adj ((r:ℂ) • A) ((r:ℂ) • B):=by
  intro u v
  simp only [LinearMap.smul_apply,gram_smul_left,gram_smul_right]
  rw [h u v]
  simp

lemma Hmixed_selfadjoint(N:ℕ):Adj (Hmixed N) (Hmixed N):=by
  unfold Hmixed
  apply Adj_sum
  intro i _
  apply Adj_sum
  intro j _
  exact Adj_mul (mixed_F_adjoint i j) (Adj_symm (mixed_F_adjoint i j))

lemma Hfermion_selfadjoint(N:ℕ):Adj (Hfermion N) (Hfermion N):=by
  unfold Hfermion
  apply Adj_sum
  intro i _
  apply Adj_sum
  intro j _
  exact Adj_mul (fermion_F_adjoint i j) (Adj_symm (fermion_F_adjoint i j))

theorem actual_H_selfadjoint(N:ℕ):Adj (H N) (H N):=by
  unfold H
  have h:=Adj_add (Hmixed_selfadjoint N) (Adj_real_smul (Hfermion_selfadjoint N) 2)
  have J : (1/(N:ℂ))=((1/(N:ℝ)):ℂ):= by norm_cast
  rw [J]
  exact Adj_real_smul h (1/(N:ℝ))

theorem actual_Q_H(N:ℕ):Q N*H N=H N*Q N:=by
  have h:=Adj_mul (actual_Q_adj N) (actual_H_selfadjoint N)
  have k:=Adj_mul (actual_H_selfadjoint N) (actual_Q_adj N)
  rw [exact_S_H N] at h
  exact (Adj_unique h k).symm

#print axioms actual_Q_adj
#print axioms actual_H_selfadjoint
#print axioms actual_Q_H
end AdS5CFT4.SUSY.CompactMixed
