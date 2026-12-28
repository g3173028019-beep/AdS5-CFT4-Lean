import AdS5CFT4.SUSY.SL2FiniteHermitianVertex
/-! Exact Hermitian one-loop Hamiltonian in the genuine positive
Bargmann polynomial measure, for arbitrary finite color and
finite derivative-mode cutoff. All normal-order coefficients
lift the physical divided-derivative h and the original color
trace; self-adjointness is not asserted from a numerical trace
label matrix. A nonzero actual eigenpolynomial cannot have
complex eigenvalue, regardless of trace redundancies. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Protected.Gaussian (inner self_pos)
open AdS5CFT4.Perturbative.BargmannTransport
set_option backward.isDefEq.respectTransparency false
lemma H_block{K N:ℕ}(P:Poly K N):H P=
 (-(1/(2*(N:ℂ)))) •
 ∑a:Fin K×Fin K,∑c:Fin K×Fin K,VH a.1 a.2 c.1 c.2 • V a.1 a.2 c.1 c.2 P:=by
 rw [sum2_read]
 simp_rw [sum2_read (ι:=Fin K)]
 rfl
theorem physical_Hermitian{K N:ℕ}(P Q:Poly K N):
 inner (H P) Q=inner P (H Q):=by
 rw [H_block,H_block,bra_smul,ket_smul]
 have C:(starRingEnd ℂ) (-(1/(2*(N:ℂ))))= -(1/(2*(N:ℂ))):=by simp [map_ofNat]
 rw [C]
 congr 1
 simp_rw [inner_sum_left,inner_sum_right,bra_smul,ket_smul,spin_real,V_Hermitian]
 rw [Finset.sum_comm]
 simp only [spin_sym]
theorem physical_eigen_real{K N:ℕ}{x:ℂ}{P:Poly K N}(hP:P≠0)
 (E:H P=x • P):x.im=0:=by
 have G:=physical_Hermitian P P
 rw [E,bra_smul,ket_smul] at G
 have p:inner P P≠0:=by
  intro Z
  have M:=self_pos P hP
  rw [Z] at M
  norm_num at M
 have S:(starRingEnd ℂ) x=x:=mul_right_cancel₀ p G
 have I:=congrArg Complex.im S
 change -x.im=x.im at I
 linarith
#print axioms physical_Hermitian
#print axioms physical_eigen_real
end AdS5CFT4.SUSY.SL2Finite
