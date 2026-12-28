import AdS5CFT4.SUSY.DoubleQColorCasimir
/-! Actual SU(N) adjoint inverse trace tensor, excluding the center.
The projection X↦X−Tr(X)I/N commutes with every matrix conjugation.
An off-diagonal pair detects a nonzero invariant for every N≥2. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Matrix Finset
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
def adjProject{N:ℕ}(hN:0<N):ColorMat N→ₗ[ℂ] (adjointColor N) where
 toFun X:=⟨X-(Matrix.trace X/(N:ℂ)) • (1:ColorMat N),by
   change Matrix.trace (X-(Matrix.trace X/(N:ℂ)) • (1:ColorMat N))=0
   rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one]
   simp only [Fintype.card_fin,smul_eq_mul]
   have hn:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
   rw [div_mul_cancel₀ _ hn,sub_self]⟩
 map_add' X Y:=by
  apply Subtype.ext
  change X+Y-(_ :ℂ) • (1:ColorMat N)=X-(_ :ℂ) • (1:ColorMat N)+(Y-(_ :ℂ) • (1:ColorMat N))
  rw [Matrix.trace_add,add_div,add_smul]
  abel
 map_smul' c X:=by
  apply Subtype.ext
  change c • X-(_ :ℂ) • (1:ColorMat N)=c • (X-(_ :ℂ) • (1:ColorMat N))
  rw [Matrix.trace_smul,smul_eq_mul,mul_div_assoc,smul_sub,smul_smul]
theorem adjProject_read{N:ℕ}(hN:0<N)(X:ColorMat N):
 (adjProject hN X:ColorMat N)=X-(Matrix.trace X/(N:ℂ)) • (1:ColorMat N):=rfl
theorem adjProject_offdiag{N:ℕ}(hN:0<N)(X:ColorMat N)(a b:Fin N)(h:a≠b):
 (adjProject hN X:ColorMat N) a b=X a b:=by
 simp [adjProject_read,Matrix.one_apply,h]
theorem adjProject_conj{N:ℕ}(hN:0<N)(g:Units (ColorMat N))(X:ColorMat N):
 colorConj g (adjProject hN X)=adjProject hN (conjMat g X):=by
 apply Subtype.ext
 change conjMat g (X-(Matrix.trace X/(N:ℂ)) • (1:ColorMat N))=
   conjMat g X-(Matrix.trace (conjMat g X)/(N:ℂ)) • (1:ColorMat N)
 have H:conjMat g (1:ColorMat N)=1:=by
  change (g:ColorMat N)*1*((g⁻¹:Units (ColorMat N)):ColorMat N)=1
  simp
 rw [map_sub,map_smul,H,conj_trace]
def adjCasimir{N:ℕ}(hN:0<N):ColorPair N:=
 TensorProduct.map (adjProject hN) (adjProject hN) (fullCasimir N)
theorem adjCasimir_conj{N:ℕ}(hN:0<N)(g:Units (ColorMat N)):
 conjugatePair g (adjCasimir hN)=adjCasimir hN:=by
 have H:(conjugatePair g).comp (TensorProduct.map (adjProject hN) (adjProject hN))=
   (TensorProduct.map (adjProject hN) (adjProject hN)).comp (TensorProduct.map (conjMat g) (conjMat g)):=by
  apply TensorProduct.ext'
  intro X Y
  simp only [conjugatePair,LinearMap.comp_apply,TensorProduct.map_tmul,adjProject_conj]
 rw [adjCasimir,←LinearMap.comp_apply,H,LinearMap.comp_apply,fullCasimir_conj]
theorem adjCasimir_swap{N:ℕ}(hN:0<N):colorSwap N (adjCasimir hN)=adjCasimir hN:=by
 have H:(colorSwap N).comp (TensorProduct.map (adjProject hN) (adjProject hN))=
   (TensorProduct.map (adjProject hN) (adjProject hN)).comp
     (TensorProduct.comm ℂ (ColorMat N) (ColorMat N)).toLinearMap:=by
  apply TensorProduct.ext'
  intro X Y
  simp [colorSwap]
 rw [adjCasimir,←LinearMap.comp_apply,H,LinearMap.comp_apply]
 change TensorProduct.map (adjProject hN) (adjProject hN)
  ((TensorProduct.comm ℂ (ColorMat N) (ColorMat N)) (fullCasimir N))=_
 rw [fullCasimir_swap]
def adjPairRead(N:ℕ):ColorPair N→ₗ[ℂ] Matrix (Fin N×Fin N) (Fin N×Fin N) ℂ:=
 (matrixPairRead N).toLinearMap.comp
   (TensorProduct.map (adjointColor N).subtype (adjointColor N).subtype)
lemma adjPairRead_tmul{N:ℕ}(X Y:adjointColor N)(a b c d:Fin N):
 adjPairRead N (X ⊗ₜ[ℂ] Y) (a,c) (b,d)=(X:ColorMat N) a b*(Y:ColorMat N) c d:=by
 simp only [adjPairRead,LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.map_tmul,Submodule.subtype_apply,pair_entry]
theorem adjCasimir_read{N:ℕ}(hN:0<N)(a b:Fin N)(h:a≠b):
 adjPairRead N (adjCasimir hN) (a,b) (b,a)=1:=by
 simp only [adjCasimir,fullCasimir,map_sum,TensorProduct.map_tmul,Matrix.sum_apply,adjPairRead_tmul,
   adjProject_offdiag hN _ a b h,adjProject_offdiag hN _ b a h.symm]
 have H:=fullCasimir_read a b b a
 simp only [fullCasimir,map_sum,Matrix.sum_apply,pair_entry,if_true,mul_one] at H
 exact H
theorem adjCasimir_nonzero{N:ℕ}(hN:0<N)(a b:Fin N)(h:a≠b):adjCasimir hN≠0:=by
 intro E
 have H:=adjCasimir_read hN a b h
 rw [E,map_zero] at H
 simp at H
#print axioms adjProject_read
#print axioms adjProject_conj
#print axioms adjCasimir_conj
#print axioms adjCasimir_swap
#print axioms adjCasimir_nonzero
end AdS5CFT4.SUSY.Singleton.IndexDifferential
