import AdS5CFT4.Perturbative.SL2PhysicalDescendantGram
/-! Distinct physical collinear descendant towers are orthogonal
in the measured tensor singleton Bargmann metric. Extend the
previous independently checked diagonal norm to the two-state
Gram using the actual tensor occupation support. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2
open Finset Matrix AdS5CFT4.SUSY.Singleton

theorem real_degree_gram(s t:Finset (Fin 4))(n:ℕ)
    (u v:Fin (n+1)→ℝ):
    (doubleGram (dividedState s t n u) (dividedState s t n v)).re=
      u ⬝ᵥ v:=by
  let U (i:Fin (n+1)):ℂ:=(u i:ℂ)/(i.val.factorial*(n-i.val).factorial:ℂ)
  let V (i:Fin (n+1)):ℂ:=(v i:ℂ)/(i.val.factorial*(n-i.val).factorial:ℂ)
  change (doubleGram (degreeVec s t n U) (degreeVec s t n V)).re=_
  unfold doubleGram
  rw [sum_subset (degree_support s t n U),sum_image (fun k _ k' _ h=>degreeOcc_inj s t n h),Complex.re_sum]
  · unfold dotProduct
    apply sum_congr rfl;intro i _
    change ((doubleWeight (degreeOcc s t n i):ℂ)*
      star (doubleCoord (degreeOcc s t n i) (degreeVec s t n U))*
      doubleCoord (degreeOcc s t n i) (degreeVec s t n V)).re=u i*v i
    rw [degree_coord,degree_coord,degree_weight]
    unfold U V
    have A:(i.val.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero i.val
    have B:((n-i.val).factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (n-i.val)
    simp only [←Complex.ofReal_natCast,←Complex.ofReal_mul,←Complex.ofReal_div,Complex.star_def,
      Complex.conj_ofReal,←Complex.ofReal_pow,Complex.ofReal_re]
    field_simp [A,B] <;> ring
  · intro p hp hn
    rw [Finsupp.notMem_support_iff.mp hn]
    simp

theorem modes_orthogonal(n:ℕ)(i j:Fin (n+1))(N:i≠j):
    spectrumMode n i ⬝ᵥ spectrumMode n j=0:=by
  have H:=(occupation_symm n).dotProduct_mulVec_comm (x:=spectrumMode n i) (y:=spectrumMode n j)
  have E_i:=physicalDesc_eigen n i.val (by omega)
  have E_j:=physicalDesc_eigen n j.val (by omega)
  change (occupation n *ᵥ spectrumMode n i)=spectrumEnergy n i • spectrumMode n i at E_i
  change (occupation n *ᵥ spectrumMode n j)=spectrumEnergy n j • spectrumMode n j at E_j
  rw [E_i,E_j,dotProduct_smul,dotProduct_smul,dotProduct_comm (spectrumMode n j) (spectrumMode n i)] at H
  simp only [smul_eq_mul] at H
  have A:spectrumEnergy n j-spectrumEnergy n i≠0:=sub_ne_zero.mpr
    (fun E=>N ((spectrumEnergy_injective n E).symm))
  have B:(spectrumEnergy n j-spectrumEnergy n i)*(spectrumMode n i ⬝ᵥ spectrumMode n j)=0:=by
    linarith only [H]
  exact (mul_eq_zero.mp B).resolve_left A

theorem physical_modes_orthogonal(s t:Finset (Fin 4))(n:ℕ)(i j:Fin (n+1))(N:i≠j):
    (doubleGram (dividedState s t n (spectrumMode n i))
      (dividedState s t n (spectrumMode n j))).re=0:=by
  rw [real_degree_gram,modes_orthogonal n i j N]

#print axioms real_degree_gram
#print axioms physical_modes_orthogonal
end AdS5CFT4.Perturbative.SL2
