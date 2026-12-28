import AdS5CFT4.SUSY.CompactMixedMatrixSupertrace
import AdS5CFT4.SUSY.CompactMixedKernelSpectralCount
import AdS5CFT4.SUSY.CompactMixedLengthThermalMajor
/-! Actual graded finite-color length-temperature trace, using
the true measured eigenbasis. Every function of its energy
commutes with T, including the exact Boltzmann weight. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency true

def spectralEnd{N l:ℕ}(s:LengthSpectrum N l)(f:ℝ→ℂ):Module.End ℂ (physicalCut N l):=
  s.basis.constr ℂ fun i=>f (s.energy i) • s.basis i
lemma spectralEnd_basis{N l:ℕ}(s:LengthSpectrum N l)(f:ℝ→ℂ)(i:Fin (physicalDim N l)):
    spectralEnd s f (s.basis i)=f (s.energy i) • s.basis i:=by simp [spectralEnd]
lemma spectralEnd_repr{N l:ℕ}(s:LengthSpectrum N l)(f:ℝ→ℂ)(v:physicalCut N l)(i:Fin (physicalDim N l)):
    s.basis.repr (spectralEnd s f v) i=f (s.energy i)*s.basis.repr v i:=by
  have E:spectralEnd s f v=∑j,s.basis.repr v j • (f (s.energy j) • s.basis j):=by
    conv_lhs=>rw [←s.basis.sum_repr v]
    simp only [map_sum,map_smul,spectralEnd_basis]
  rw [E]
  change (Finsupp.lapply i : (Fin (physicalDim N l)→₀ℂ)→ₗ[ℂ]ℂ) (s.basis.repr _) = _
  simp only [map_sum,map_smul,Finsupp.lapply_apply,Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ h;simp [Ne.symm h]
  · simp
lemma spectralEnd_T{N l:ℕ}(s:LengthSpectrum N l)(f:ℝ→ℂ):
    Commute (physicalT N l) (spectralEnd s f):=by
  apply s.basis.ext
  intro i
  change physicalT N l (spectralEnd s f (s.basis i))=spectralEnd s f (physicalT N l (s.basis i))
  rw [spectralEnd_basis,map_smul]
  apply s.basis.repr.injective
  ext j
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,spectralEnd_repr]
  by_cases h:s.energy i=s.energy j
  · rw [h]
  · have E:=LinearMap.congr_fun (physical_T_H N l).eq (s.basis i)
    change physicalT N l (physicalH N l (s.basis i))=physicalH N l (physicalT N l (s.basis i)) at E
    rw [s.eigen,map_smul] at E
    have K:=congrArg (fun v:physicalCut N l=>s.basis.repr v j) E
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,spectral_repr_H] at K
    have J:(((s.energy i:ℂ)-(s.energy j:ℂ))*s.basis.repr (physicalT N l (s.basis i)) j)=0:=by
      rw [sub_mul,K,sub_self]
    have H:((s.energy i:ℂ)-(s.energy j:ℂ))≠0:=sub_ne_zero.mpr (by exact_mod_cast h)
    rw [(mul_eq_zero.mp J).resolve_left H,mul_zero,mul_zero]

def gradedLengthLayer(N l:ℕ)(β:ℝ)(z:ℂ):ℂ:=
  Matrix.trace (physMatrix (actualLengthSpectrum N l) (physicalParity N l)*
    physMatrix (actualLengthSpectrum N l) (spectralEnd (actualLengthSpectrum N l)
      (fun e=>Complex.exp (-((β*(l:ℝ):ℝ):ℂ)-z*(e:ℂ)))))
theorem actual_graded_layer_zero(N l:ℕ)(hl:0<l)(β:ℝ)(z:ℂ):
    gradedLengthLayer N l β z=0:=
  actual_length_matrix_supertrace hl (actualLengthSpectrum N l) _ (spectralEnd_T (actualLengthSpectrum N l) _)

#print axioms spectralEnd_T
#print axioms actual_graded_layer_zero
end AdS5CFT4.SUSY.CompactMixed
