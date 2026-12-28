import AdS5CFT4.SUSY.FullMixedOddQuinticGram
import AdS5CFT4.SUSY.FullMixedSUGauss
import AdS5CFT4.Protected.FermionAdjointTraceRing
/-! Bind the original selected spin-polarized exterior matrix of
the independent pure-fermion route to the actual normalized
single-odd-letter FullMixed Fock, including literal SU centers.
No equality of two abstract character bases is assumed. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FullMixed
open Protected.FermionTrace
set_option backward.isDefEq.respectTransparency false

def pureVecRead(N:ℕ):Protected.Gaugino.V (N*N)→ₗ[ℂ]DerivativeFermion.Vec 1 N where
  toFun u p:=u (colorMode p.2)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

lemma pureVec_basis{N:ℕ}(i j:Fin N):
    pureVecRead N (Protected.Gaugino.basis (colorMode (i,j)))=DerivativeFermion.basis (0,i,j):=by
  funext p
  rcases p with ⟨k,a,b⟩
  have H:k=0:=Fin.ext (by have E:=k.isLt;omega)
  subst k
  simp [pureVecRead,Protected.Gaugino.basis,Protected.Gaugino.kr,mode_eq,DerivativeFermion.basis,
    Pi.single_apply,Prod.mk.injEq,eq_comm]

def purePush(N:ℕ):Fock N→ₗ[ℂ]Mix 0 1 N:=
  (Finsupp.lsingle 0).comp (ExteriorAlgebra.map (pureVecRead N)).toLinearMap

lemma purePush_one(N:ℕ):purePush N 1=vacuum 0 1 N:=by
  simp [purePush,vacuum,LinearMap.comp_apply]

lemma pure_map_gen{N:ℕ}(i j:Fin N):
    ExteriorAlgebra.map (pureVecRead N) (Protected.FermionTrace.gen (i,j))=DerivativeFermion.χ (0,i,j):=by
  simp [Protected.FermionTrace.gen,DerivativeFermion.χ,pureVec_basis]

lemma selected_fscale{N:ℕ}(i j:Fin N):fscale ((0,i,j):Odd 1 N)=1:=by
  simp [fscale,DerivativeFermion.mjWeight,DerivativeFermion.radialWeight]

theorem actual_purePush_create{N:ℕ}(i j:Fin N)(w:Fock N):
    purePush N (Protected.FermionTrace.gen (i,j)*w)=create (singleOddLabel,i,j) (purePush N w):=by
  unfold purePush
  simp only [LinearMap.comp_apply,Finsupp.lsingle_apply]
  change Finsupp.single 0 (ExteriorAlgebra.map (pureVecRead N) (Protected.FermionTrace.gen (i,j)*w))=
    FC (K:=0) (0,i,j) (Finsupp.single 0 (ExteriorAlgebra.map (pureVecRead N) w))
  rw [map_mul,pure_map_gen,FC,selected_fscale,inv_one,one_smul,FCraw_single]
  rfl

lemma purePush_center{N:ℕ}(w:Fock N):
    purePush N (center N*w)=((N:ℂ)⁻¹) • centerCreator (N:=N) singleOddLabel (purePush N w):=by
  unfold center centerCreator
  simp only [Matrix.trace,Matrix.diag,smul_mul_assoc,map_smul,Finset.sum_mul,map_sum,
    mat,actual_purePush_create,LinearMap.sum_apply]

theorem actual_purePush_centered_create{N:ℕ}(i j:Fin N)(w:Fock N):
    purePush N (centered N i j*w)=suCreator singleOddLabel (i,j) (purePush N w):=by
  rw [suCreator_read_eval]
  unfold centered
  simp only [Matrix.sub_apply,central,sub_mul,map_sub,mat,actual_purePush_create]
  by_cases E:i=j
  · subst j
    rw [Matrix.diagonal_apply_eq,purePush_center,if_pos rfl,one_div]
  · rw [Matrix.diagonal_apply_ne _ E,zero_mul,map_zero,if_neg E]

#print axioms pureVec_basis
#print axioms actual_purePush_create
#print axioms actual_purePush_centered_create
end AdS5CFT4.SUSY.FullMixed
