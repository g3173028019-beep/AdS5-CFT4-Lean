import AdS5CFT4.SUSY.CompactMixedGradedPartition
import AdS5CFT4.SUSY.CompactMixedParityGram
/-! The measured signed thermal trace is absolutely controlled
mode by mode in the previously proved fixed-rank coupling
half-plane. The auxiliary grouping by length causes no conditional
summation issue there. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency true

lemma spectral_gram_coord{N l:ℕ}(s:LengthSpectrum N l)(i:Fin (physicalDim N l))(v:physicalCut N l):
    gram (s.basis i:Mix N) (v:Mix N)=s.basis.repr v i:=by
  have E:=congrArg (fun w:physicalCut N l=>gram (s.basis i:Mix N) (w:Mix N)) (s.basis.sum_repr v)
  simp only [Submodule.coe_sum,Submodule.coe_smul,gram_sum_right,gram_smul_right,s.measured,mul_ite,mul_one,mul_zero] at E
  simpa using E.symm

lemma parity_diagonal_bound{N l:ℕ}(s:LengthSpectrum N l)(i:Fin (physicalDim N l)):
    ‖physMatrix s (physicalParity N l) i i‖≤1:=by
  rw [physMatrix,LinearMap.toMatrixAlgEquiv_apply,←spectral_gram_coord]
  let v:=s.basis i
  let w:=physicalParity N l v
  have E:gram (v:Mix N) (v:Mix N)=1:=by simp [v,s.measured]
  have F:gram (w:Mix N) (w:Mix N)=1:=by
    change gram (mixedParity N (v:Mix N)) (mixedParity N (v:Mix N))=1
    rw [actual_parity_gram,E]
  letI : InnerProductSpace.Core ℂ (physicalCut N l):=compactPhysicalCore N l
  letI : NormedAddCommGroup (physicalCut N l):=InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℂ)
  letI : InnerProductSpace ℂ (physicalCut N l):=InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (physicalCut N l))
  have hv:‖v‖=1:=by
    rw [@norm_eq_sqrt_re_inner ℂ]
    change Real.sqrt (gram (v:Mix N) (v:Mix N)).re=1
    simp [E]
  have hw:‖w‖=1:=by
    rw [@norm_eq_sqrt_re_inner ℂ]
    change Real.sqrt (gram (w:Mix N) (w:Mix N)).re=1
    simp [F]
  have K:=norm_inner_le_norm (𝕜:=ℂ) v w
  rw [hv,hw,one_mul] at K
  exact K

lemma physMatrix_spectralEnd{N l:ℕ}(s:LengthSpectrum N l)(f:ℝ→ℂ):
    physMatrix s (spectralEnd s f)=Matrix.diagonal (fun i=>f (s.energy i)):=by
  ext i j
  rw [physMatrix,LinearMap.toMatrixAlgEquiv_apply,spectralEnd_basis]
  simp only [map_smul,Finsupp.smul_apply,Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul,Matrix.diagonal_apply]
  by_cases E:i=j
  · subst j;simp only [ite_true,mul_one]
  · simp only [if_neg E,if_neg (Ne.symm E),mul_zero]
def gradedCell(N l:ℕ)(β:ℝ)(z:ℂ)(i:Fin (physicalDim N l)):ℂ:=
  physMatrix (actualLengthSpectrum N l) (physicalParity N l) i i *
    Complex.exp (-((β*(l:ℝ):ℝ):ℂ)-z*((actualLengthSpectrum N l).energy i:ℂ))
theorem actual_graded_layer_cells(N l:ℕ)(β:ℝ)(z:ℂ):
    gradedLengthLayer N l β z=∑i,gradedCell N l β z i:=by
  unfold gradedLengthLayer gradedCell
  rw [physMatrix_spectralEnd]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_diagonal]

theorem actual_graded_absolute_layer{N:ℕ}(hN:0<N)(β η:ℝ)(hη:η≤β)(l:ℕ)(z:ℂ)
    (hz:z∈couplingHalfplane N β η):∑i:Fin (physicalDim N l),‖gradedCell N l β z i‖≤lengthThermalMajor N η l:=by
  calc
    _≤∑i:Fin (physicalDim N l),Real.exp (-η*(l:ℝ)):=by
      apply Finset.sum_le_sum
      intro i _
      unfold gradedCell
      rw [norm_mul]
      exact (mul_le_mul (parity_diagonal_bound _ _) (layer_cell_bound hN β η hη l z hz i) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    _=(physicalDim N l:ℝ)*Real.exp (-η*(l:ℝ)):=by simp [Finset.sum_const,nsmul_eq_mul]
    _≤_:=by
      unfold lengthThermalMajor
      have E:(physicalDim N l:ℝ)≤(2:ℝ)^(N^2)*((l:ℝ)+1)^(N^2):=by exact_mod_cast actual_physical_dim_bound N l
      exact mul_le_mul_of_nonneg_right E (Real.exp_pos _).le

theorem actual_graded_absolute_series{N:ℕ}(hN:0<N)(β η:ℝ)(hη:0<η)(hηβ:η≤β)(z:ℂ)
    (hz:z∈couplingHalfplane N β η):
    Summable (fun l:ℕ=>∑i:Fin (physicalDim N l),‖gradedCell N l β z i‖):=
  Summable.of_nonneg_of_le (fun _=>Finset.sum_nonneg fun _ _=>norm_nonneg _)
    (fun l=>actual_graded_absolute_layer hN β η hηβ l z hz) (actual_length_major_summable N η hη)

#print axioms actual_graded_layer_cells
#print axioms actual_graded_absolute_series
end AdS5CFT4.SUSY.CompactMixed
