import AdS5CFT4.SUSY.CompactMixedLowEigen
import AdS5CFT4.SUSY.CompactMixedFlavorSUSY
/-! Bind the actual pure cubic from the independent all-fermion
color proof to the full mixed normal-ordered H and its genuine
flavor generator. This also supplies a zero-scalar seed for
radial excitations without assuming an eigenvalue transfer. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false
def W(N:ℕ):F N:=DerivativeFermion.W 1 N
lemma actual_W_trace(N:ℕ):W N=Matrix.trace (X N^3):=rfl
lemma A_W{N:ℕ}(i j:Fin N):DerivativeFermion.A (mode (i,j)) (W N)=(3:ℂ) • (X N^2) j i:=by
 have E:=DerivativeFermion.AΦ_W (K:=1) (N:=N) (by decide) 1 i j
 simpa [DerivativeFermion.AΦ,DerivativeFermion.radialWeight,mode,X,W] using E
lemma AA_W{N:ℕ}(i j k:Fin N):
 DerivativeFermion.A (mode (k,j)) (DerivativeFermion.A (mode (i,k)) (W N))=
 (3:ℂ) • (X N j i-(if j=i then X N k k else 0)):=by
 have E:=DerivativeFermion.two_weighted_cubic (K:=1) (N:=N) (by decide) 1 1 i j k
 simpa [DerivativeFermion.AΦ,DerivativeFermion.radialWeight,mode,X,W] using E
lemma BA_noZ{N:ℕ}(p:Color N)(a:F N):BA p (noZ a)=0:=by simp [noZ,BA_single]
theorem Fminus_W{N:ℕ}(i j:Fin N):
 Fminus i j (noZ (W N))=(3:ℂ) • ((N:ℂ) • noZ (X N j i)-
  (if i=j then noZ (TrΨ N) else 0)):=by
 simp only [Fminus,LinearMap.sum_apply,Module.End.mul_apply,FA_noZ,AA_W,map_smul,map_sub]
 rw [←Finset.smul_sum,Finset.sum_sub_distrib]
 have A:(∑k:Fin N,noZ (X N j i))=(N:ℂ) • noZ (X N j i):=by
  simp [Finset.sum_const,←Nat.cast_smul_eq_nsmul ℂ]
 have B:(∑k:Fin N,noZ (if j=i then X N k k else 0))=(if i=j then noZ (TrΨ N) else 0):=by
  by_cases E:i=j
  · subst j;simp [TrΨ,Matrix.trace,Matrix.diag,map_sum]
  · simp [E,Ne.symm E]
 rw [A,B]
lemma Fplus_noZ{N:ℕ}(i j:Fin N)(a:F N):Fplus i j (noZ a)=noZ ((X N^2) i j*a):=by
 simp only [Fplus,LinearMap.sum_apply,Module.End.mul_apply,FC_noZ,pow_two,Matrix.mul_apply,
  Finset.sum_mul,map_sum,mul_assoc,X_read]
lemma cubic_reassemble{N:ℕ}:(∑i:Fin N,∑j:Fin N,Fplus i j (noZ (X N j i)))=noZ (W N):=by
 simp only [Fplus_noZ,←map_sum]
 congr 1
lemma pure_center_reassemble{N:ℕ}:(∑i:Fin N,Fplus i i (noZ (TrΨ N)))=0:=by
 simp only [Fplus_noZ,←map_sum,←Finset.sum_mul]
 change noZ (Matrix.trace (X N^2)*TrΨ N)=0
 rw [X_square_trace,zero_mul,map_zero]
theorem pure_Hfermion{N:ℕ}:Hfermion N (noZ (W N))=(3*(N:ℂ)) • noZ (W N):=by
 simp only [Hfermion,LinearMap.sum_apply,Module.End.mul_apply,Fminus_W,map_smul,map_sub,map_cond,
  ←Finset.smul_sum,Finset.sum_sub_distrib]
 have E:(∑i:Fin N,∑j:Fin N,if i=j then Fplus i j (noZ (TrΨ N)) else 0)=0:=by
  simpa [Finset.sum_ite_eq'] using (pure_center_reassemble (N:=N))
 rw [cubic_reassemble,E,sub_zero,smul_smul]
lemma Bminus_pure{N:ℕ}(i j:Fin N)(a:F N):Bminus i j (noZ a)=0:=by
 simp only [Bminus,LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,BA_noZ,FA_noZ,map_zero,
   sub_self,Finset.sum_const_zero]
theorem pure_H_cubic{N:ℕ}(hN:0<N):H N (noZ (W N))=(6:ℂ) • noZ (W N):=by
 unfold H
 have E:Hmixed N (noZ (W N))=0:=by
  simp [Hmixed,LinearMap.sum_apply,Module.End.mul_apply,Bminus_pure]
 rw [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,pure_Hfermion,E,zero_add,smul_smul,smul_smul]
 match_scalars <;>field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring
theorem pure_S_cubic(N:ℕ):S N (noZ (W N))=(3:ℂ) • V N:=by
 unfold S V
 simp only [LinearMap.sum_apply,Module.End.mul_apply,FA_noZ,A_W,map_smul,←Finset.smul_sum,Fintype.sum_prod_type,
  BC_noZ]
#print axioms pure_H_cubic
#print axioms pure_S_cubic
end AdS5CFT4.SUSY.CompactMixed
