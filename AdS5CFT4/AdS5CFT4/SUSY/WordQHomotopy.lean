import AdS5CFT4.SUSY.WordQAlgebra
/-! True finite-support homotopy for any number of singleton
letters. The positive Hamiltonian has integer sum-of-site
gap on its actual PiTensorProduct basis. Its finite-support
inverse is only on nonzero gap; all zero-gap letters are
independently annihilated by the original Q and S. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open scoped TensorProduct
open Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

def wordCoord{n:ℕ}(p:WordOcc n):WordFock n→ₗ[ℂ]ℂ:=
 (Finsupp.lapply p).comp (wordBasis n).repr.toLinearMap
lemma wordCoord_basis{n:ℕ}(p q:WordOcc n):
 wordCoord p (wordBasis n q)=if q=p then 1 else 0:=(wordBasis n).repr_self_apply q p
def wordDiag(n:ℕ)(f:ℕ→ℂ):WOp n:=(wordBasis n).constr ℂ (fun p=>f (wordGap p) • wordBasis n p)
lemma wordDiag_read(n:ℕ)(f:ℕ→ℂ)(p:WordOcc n):
 wordDiag n f (wordBasis n p)=f (wordGap p) • wordBasis n p:=by simp [wordDiag]
lemma wordDiag_coord{n:ℕ}(f:ℕ→ℂ)(p:WordOcc n)(v:WordFock n):
 wordCoord p (wordDiag n f v)=f (wordGap p)*wordCoord p v:=by
 have E:(wordCoord p).comp (wordDiag n f)=f (wordGap p) • wordCoord p:=by
  apply (wordBasis n).ext;intro q
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,wordDiag_read,map_smul,wordCoord_basis,smul_eq_mul]
  by_cases h:q=p <;>simp [h]
 exact LinearMap.congr_fun E v
lemma wordH_coord{n:ℕ}(p:WordOcc n)(v:WordFock n):
 wordCoord p (wordH n v)=(wordGap p:ℂ)*wordCoord p v:=by
 have E:wordH n=wordDiag n (fun x=>(x:ℂ)):=by
  apply (wordBasis n).ext;intro q;rw [actual_wordH_basis,wordDiag_read]
 rw [E,wordDiag_coord]
lemma wordDiag_eigen{n:ℕ}(f:ℕ→ℂ)(v:WordFock n)(gap:ℕ)(h:wordH n v=(gap:ℂ) • v):
 wordDiag n f v=f gap • v:=by
 apply (wordBasis n).repr.injective
 ext p
 change wordCoord p (wordDiag n f v)=wordCoord p (f gap • v)
 rw [wordDiag_coord,map_smul,smul_eq_mul]
 by_cases E:wordGap p=gap
 · rw [E]
 · have C:=congrArg (wordCoord p) h
   rw [wordH_coord,map_smul,smul_eq_mul] at C
   have N:(wordGap p:ℂ)-(gap:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast E)
   have Z:((wordGap p:ℂ)-(gap:ℂ))*wordCoord p v=0:=by linear_combination C
   rw [(mul_eq_zero.mp Z).resolve_left N,mul_zero,mul_zero]
theorem wordDiag_comm{n:ℕ}(f:ℕ→ℂ)(A:WOp n)(h:A*wordH n=wordH n*A):
 A*wordDiag n f=wordDiag n f*A:=by
 apply (wordBasis n).ext;intro p
 rw [Module.End.mul_apply,Module.End.mul_apply,wordDiag_read,map_smul]
 symm
 apply wordDiag_eigen
 rw [←Module.End.mul_apply,←h,Module.End.mul_apply,actual_wordH_basis,map_smul]

def wordInv(n:ℕ):WOp n:=wordDiag n (fun k=>(k:ℂ)⁻¹)
def wordProj(n:ℕ):WOp n:=wordDiag n (fun k=>if k=0 then 1 else 0)
theorem word_inv_identity{n:ℕ}(v:WordFock n):
 wordH n (wordInv n v)=v-wordProj n v:=by
 apply (wordBasis n).repr.injective
 ext p
 change wordCoord p (wordH n (wordInv n v))=wordCoord p (v-wordProj n v)
 rw [wordH_coord,wordInv,wordDiag_coord,map_sub,wordProj,wordDiag_coord]
 by_cases H:wordGap p=0
 · simp [H]
 · have N:(wordGap p:ℂ)≠0:=by exact_mod_cast H
   rw [←mul_assoc,mul_inv_cancel₀ N,one_mul]
   simp [H]
theorem wordProj_h_zero{n:ℕ}(v:WordFock n):wordH n (wordProj n v)=0:=by
 have E:wordH n*wordProj n=0:=by
  apply (wordBasis n).ext;intro p
  rw [Module.End.mul_apply,wordProj,wordDiag_read,map_smul,actual_wordH_basis,smul_smul]
  by_cases H:wordGap p=0 <;>simp [H]
 exact LinearMap.congr_fun E v
theorem wordProj_harmonic{n:ℕ}(v:WordFock n)(h:wordH n v=0):wordProj n v=v:=by
 have E:wordH n v=((0:ℕ):ℂ) • v:=by simp [h]
 simpa [wordProj] using wordDiag_eigen (fun k=>if k=0 then 1 else 0) v 0 E

lemma word_odd_basis_zero{n:ℕ}(A:Op)(p:WordOcc n)(h:wordGap p=0)
 (zeroSite:∀t:Occupation,hEig t=0→A (basis t)=0):
 wordOdd n A (wordBasis n p)=0:=by
 unfold wordOdd
 rw [LinearMap.sum_apply]
 apply Finset.sum_eq_zero;intro j _
 rw [wordBasis_read,oddSite,PiTensorProduct.map_tprod]
 apply (PiTensorProduct.tprod ℂ).map_coord_zero j
 rw [oddFamily_here]
 exact zeroSite _ ((wordGap_zero p).mp h j)
lemma wordQ_basis_zero{n:ℕ}(p:WordOcc n)(h:wordGap p=0):wordQ n (wordBasis n p)=0:=by
 unfold wordQ
 apply word_odd_basis_zero _ p h
 intro t ht
 have E:hOp (basis t)=0:=by rw [h_read,ht,Nat.cast_zero,zero_smul]
 exact ((harmonic_iff _).mp E).1
lemma wordS_basis_zero{n:ℕ}(p:WordOcc n)(h:wordGap p=0):wordS n (wordBasis n p)=0:=by
 unfold wordS
 apply word_odd_basis_zero _ p h
 intro t ht
 have E:hOp (basis t)=0:=by rw [h_read,ht,Nat.cast_zero,zero_smul]
 exact ((harmonic_iff _).mp E).2
theorem wordProj_q_zero{n:ℕ}(v:WordFock n):wordQ n (wordProj n v)=0:=by
 have E:wordQ n*wordProj n=0:=by
  apply (wordBasis n).ext;intro p
  rw [Module.End.mul_apply,wordProj,wordDiag_read,map_smul]
  by_cases H:wordGap p=0
  · simp [H,wordQ_basis_zero p H]
  · simp [H]
 exact LinearMap.congr_fun E v
theorem wordProj_s_zero{n:ℕ}(v:WordFock n):wordS n (wordProj n v)=0:=by
 have E:wordS n*wordProj n=0:=by
  apply (wordBasis n).ext;intro p
  rw [Module.End.mul_apply,wordProj,wordDiag_read,map_smul]
  by_cases H:wordGap p=0
  · simp [H,wordS_basis_zero p H]
  · simp [H]
 exact LinearMap.congr_fun E v
theorem wordProj_zero_exact{n:ℕ}(v:WordFock n):wordProj n (wordQ n v)=0:=by
 have H:wordQ n*wordProj n=wordProj n*wordQ n:=wordDiag_comm (fun k=>if k=0 then 1 else 0) (wordQ n) (wordQ_h n)
 change (wordProj n*wordQ n) v=0
 rw [←H]
 exact wordProj_q_zero v
theorem word_harmonic_iff{n:ℕ}(v:WordFock n):
 wordH n v=0↔wordQ n v=0∧wordS n v=0:=by
 constructor
 · intro h
   have E:=wordProj_harmonic v h
   exact ⟨by rw [←E,wordProj_q_zero],by rw [←E,wordProj_s_zero]⟩
 · rintro ⟨hq,hs⟩
   rw [←actual_word_anticomm,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,hq,hs,map_zero,map_zero,add_zero]

theorem word_closed_decomposition{n:ℕ}(v:WordFock n)(h:wordQ n v=0):
 v=wordProj n v+wordQ n (wordS n (wordInv n v)):=by
 have H:wordQ n*wordInv n=wordInv n*wordQ n:=wordDiag_comm (fun k=>(k:ℂ)⁻¹) (wordQ n) (wordQ_h n)
 have C:wordQ n (wordInv n v)=0:=by
  change (wordQ n*wordInv n) v=0
  rw [H,Module.End.mul_apply,h,map_zero]
 have E:=LinearMap.congr_fun (actual_word_anticomm n) (wordInv n v)
 change wordQ n (wordS n (wordInv n v))+wordS n (wordQ n (wordInv n v))=wordH n (wordInv n v) at E
 rw [C,map_zero,add_zero,word_inv_identity] at E
 rw [E];abel
theorem word_harmonic_unique{n:ℕ}(v w:WordFock n)(hv:wordH n v=0)(hw:wordH n w=0)
 (h:∃u:WordFock n,wordQ n u=v-w):v=w:=by
 obtain ⟨u,E⟩:=h
 have H:=congrArg (wordProj n) E
 rw [wordProj_zero_exact,map_sub,wordProj_harmonic v hv,wordProj_harmonic w hw] at H
 exact sub_eq_zero.mp H.symm
#print axioms wordDiag_comm
#print axioms word_harmonic_iff
#print axioms word_closed_decomposition
#print axioms word_harmonic_unique
end AdS5CFT4.SUSY.Singleton.IndexDifferential
