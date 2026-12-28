import AdS5CFT4.Protected.GiantLightPairLadder
/-! Exact measured heavy-heavy-light-light quadratic trace pair
on every unit-normalized single-column giant, including the
vacuum and charge-one exceptions. The original heavy state is
U(N); no replacement by an SU(N) projected determinant. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.LightPair
open Finset MvPolynomial Exterior
open AdS5CFT4.Protected.TraceSplit (tr lap)
open AdS5CFT4.Protected.GiantHHL.Color
open scoped Classical ComplexConjugate

lemma fNorm_second(N k:ℕ):fNorm N (k+2)=(cutCoeff N k:ℂ)*fNorm N k:=by
 rw [fNorm_step N (k+1),fNorm_step N k,cutCoeff,Nat.cast_mul]
 ring

lemma cut_norm(N k:ℕ):
 Gaussian.inner (lap (column N (k+2))) (lap (column N (k+2)))=
 (cutCoeff N k:ℂ)*fNorm N (k+2):=by
 rw [double_cut_column]
 have E:-(cutCoeff N k • column N k)=C (-(cutCoeff N k:ℂ))*column N k:=by
   simp [nsmul_eq_mul,map_neg,map_natCast]
 rw [E,inner_scale_left,inner_scale_right,column_norm,fNorm_second]
 simp [fNorm]

lemma small_hom_lower{N J:ℕ}(F:Polys N)(h:F.IsHomogeneous J)(hJ:J≤1):lap F=0:=by
 rcases J with _|J
 · rw [←totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at h
   rw [h,lap];simp
 · have E:J=0:=by omega
   subst J
   unfold lap
   apply sum_eq_zero;intro i _
   apply sum_eq_zero;intro j _
   have B:(pderiv (i,j) F).IsHomogeneous 0:=by simpa using h.pderiv (i:=(i,j))
   rw [←totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at B
   rw [B,pderiv_C]

def lightPairCount(N J:ℕ):ℂ:=2*(N:ℂ)^2+4*(J:ℂ)+
 if 2≤J then ((N-J+1:ℕ):ℂ)*((N-J+2:ℕ):ℂ) else 0

theorem all_column_HHLL{N J:ℕ}(hJ:J≤N):
 Gaussian.inner (tr N 2*column N J) (tr N 2*column N J)=lightPairCount N J*fNorm N J:=by
 rw [measured_pair _ (column_degree N J),column_norm]
 change (2*(N:ℂ)^2+4*J)*fNorm N J+_ = _
 unfold lightPairCount
 by_cases h2:2≤J
 · obtain ⟨k,rfl⟩:∃k,J=k+2:=⟨J-2,by omega⟩
   rw [cut_norm,if_pos (by omega)]
   have A:N-(k+1)=N-(k+2)+1:=by omega
   have B:N-k=N-(k+2)+2:=by omega
   rw [cutCoeff,A,B,Nat.cast_mul]
   ring
 · rw [small_hom_lower _ (column_degree N J) (by omega),if_neg h2]
   simp [Gaussian.inner_coeff]

lemma heavy_norm_nonzero{N J:ℕ}(hJ:J≤N):fNorm N J≠0:=by
 unfold fNorm
 exact_mod_cast (Nat.mul_ne_zero (Nat.choose_pos hJ).ne' (Nat.factorial_ne_zero _))

theorem unit_heavy_HHLL{N J:ℕ}(hJ:J≤N):
 Gaussian.inner (tr N 2*column N J) (tr N 2*column N J)/fNorm N J=lightPairCount N J:=by
 rw [all_column_HHLL hJ]
 exact mul_div_cancel_right₀ _ (heavy_norm_nonzero hJ)

theorem maximal_heavy_HHLL{N:ℕ}(hN:2≤N):
 Gaussian.inner (tr N 2*column N N) (tr N 2*column N N)/fNorm N N=
 2*((N:ℂ)+1)^2:=by
 rw [unit_heavy_HHLL (le_refl N),lightPairCount,if_pos hN,Nat.sub_self]
 norm_num
 ring

theorem rank_one_HHLL:
 Gaussian.inner (tr 1 2*column 1 1) (tr 1 2*column 1 1)/fNorm 1 1=6:=by
 rw [unit_heavy_HHLL (le_refl 1)]
 norm_num [lightPairCount]

#print axioms all_column_HHLL
#print axioms maximal_heavy_HHLL
#print axioms rank_one_HHLL
end AdS5CFT4.Protected.GiantHHL.LightPair
