import AdS5CFT4.SUSY.DerivativeFermionLowHamiltonian
import AdS5CFT4.SUSY.FermionDilatationDictionary
/-! Actual nonzero finite-color selected dynamic pair:
W=Tr Ψ₀³ and V=N Tr Ψ₁Ψ₀−Tr Ψ₁ Tr Ψ₀.
The latter is the real traceless projection, not an
independent spin-bit basis assumption. Map the genuine
zero-mode exterior vector to the earlier independently
measured compact finite-color Fock space to certify W≠0. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.DerivativeFermion
def collapseVec {K N:ℕ}(h:0<K):Vec K N→ₗ[ℂ]Protected.Gaugino.V (N*N) where
 toFun v:=∑i:Fin N,∑j:Fin N,v (⟨0,h⟩,i,j) • Protected.Gaugino.basis (Protected.FermionTrace.colorMode (i,j))
 map_add' u v:=by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
 map_smul' r v:=by simp [Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]
lemma collapse_basis {K N:ℕ}(h:0<K)(a b:Fin N):
 collapseVec h (basis (⟨0,h⟩,a,b))=Protected.Gaugino.basis (Protected.FermionTrace.colorMode (a,b)):=by
 unfold collapseVec basis
 simp [Pi.single_apply,Prod.mk.injEq,ite_and,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq']
def collapse {K N:ℕ}(h:0<K):Fock K N→ₐ[ℂ]Protected.FermionTrace.Fock N:=
 ExteriorAlgebra.map (collapseVec h)
lemma collapse_X {K N:ℕ}(h:0<K)(i j:Fin N):
 collapse h (X K N i j)=Protected.FermionTrace.gen (i,j):=by
 rw [X_read h]
 unfold χ collapse Protected.FermionTrace.gen
 have E:=LinearMap.congr_fun (ExteriorAlgebra.map_comp_ι (collapseVec (N:=N) h)) (basis (⟨0,h⟩,i,j))
 rw [←show collapseVec h (basis (⟨0,h⟩,i,j))=Protected.Gaugino.basis (Protected.FermionTrace.colorMode (i,j)) from collapse_basis h i j]
 exact E
theorem collapse_cubic {K N:ℕ}(h:0<K):
 collapse h (W K N)=Protected.FermionTrace.traceWord N 3:=by
 rw [W_expand,Protected.FermionTrace.true_trace_cube]
 simp only [map_sum,map_mul,collapse_X h]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 apply Finset.sum_congr rfl;intro k _
 simp [Protected.FermionTrace.triple,Protected.FermionTrace.gen,Protected.Gaugino.create,
  Protected.Gaugino.pair]
theorem W_nonzero{K N:ℕ}(h:0<K)(hN:1<N):W K N≠0:=by
 intro E
 have H:=collapse_cubic (K:=K) (N:=N) h
 rw [E,map_zero] at H
 exact AdS5CFT4.SUSY.FermionD2.cubic_nonzero hN H.symm
theorem V_nonzero{K N:ℕ}(h:1<K)(hN:1<N):V K N≠0:=by
 intro E
 have H:=Q_V (K:=K) (N:=N) h
 rw [E,map_zero] at H
 have A:(N:ℂ)≠0:=by exact_mod_cast (show 0<N by omega).ne'
 exact smul_ne_zero (div_ne_zero A (by norm_num)) (W_nonzero (show 0<K by omega) hN) H.symm
def centerMat{K N:ℕ}(T:Mat K N):Mat K N:=Matrix.diagonal (fun _=>(N:ℂ)⁻¹ • Matrix.trace T)
def suMat{K N:ℕ}(T:Mat K N):Mat K N:=T-centerMat T
lemma su_traceless{K N:ℕ}(hN:0<N)(T:Mat K N):Matrix.trace (suMat T)=0:=by
 unfold suMat centerMat
 rw [Matrix.trace_sub,Matrix.trace_diagonal,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
  ←Nat.cast_smul_eq_nsmul ℂ,smul_smul,mul_inv_cancel₀ (by exact_mod_cast hN.ne'),one_smul,sub_self]
theorem actual_SU_partner{K N:ℕ}(hN:0<N):
 (N:ℂ) • Matrix.trace (suMat (Y K N)*suMat (X K N))=V K N:=by
 unfold V suMat
 rw [sub_mul,mul_sub,mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub]
 have F:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have A:Matrix.trace (Y K N*centerMat (X K N))=
  (N:ℂ)⁻¹ • (Matrix.trace (Y K N)*Matrix.trace (X K N)):=by
  simp [centerMat,Matrix.trace,Matrix.diag,Matrix.mul_diagonal,mul_smul_comm,←Finset.sum_mul,←Finset.smul_sum]
 have B:Matrix.trace (centerMat (Y K N)*X K N)=
  (N:ℂ)⁻¹ • (Matrix.trace (Y K N)*Matrix.trace (X K N)):=by
  simp [centerMat,Matrix.trace,Matrix.diag,Matrix.diagonal_mul,smul_mul_assoc,←Finset.mul_sum,←Finset.smul_sum]
 have D:Matrix.trace (centerMat (Y K N)*centerMat (X K N))=
  (N:ℂ)⁻¹ • (Matrix.trace (Y K N)*Matrix.trace (X K N)):=by
  unfold centerMat
  rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ,
   smul_mul_assoc,mul_smul_comm,smul_smul]
  match_scalars <;>field_simp [F] <;>ring
 rw [A,B,D]
 match_scalars <;>field_simp [F] <;>ring
#print axioms W_nonzero
#print axioms V_nonzero
#print axioms actual_SU_partner
end AdS5CFT4.SUSY.DerivativeFermion
