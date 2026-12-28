import AdS5CFT4.Perturbative.QSCKonishiIntegerResonance

/-! Explicit discrete readout of the actual physical
resonance classification, separating simultaneous
even-dimension and successive odd-dimension steps. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex

theorem even_dim_gt_four(k:ℕ)(K:2<k):4<2*(k:ℝ):=by
  have A:(2:ℝ)<(k:ℝ):=by exact_mod_cast K
  linarith
theorem odd_dim_gt_four(k:ℕ)(K:2≤k):4<2*(k:ℝ)+1:=by
  have A:(2:ℝ)≤(k:ℝ):=by exact_mod_cast K
  linarith

theorem even_dim_resonance(k:ℕ)(K:2<k)(n:ℕ)(N:0<n)(i j:Fin 4):
    kinH (2*(k:ℝ)) i-2*(n:ℂ)=kinH (2*(k:ℝ)) j ↔
      n=k ∧ ((i=0∧j=2)∨(i=1∧j=3)):=by
  rw [actual_even_resonances _ (even_dim_gt_four k K) n N i j]
  constructor
  · rintro (⟨I,J,A⟩|⟨I,J,A⟩|⟨I,J,A⟩|⟨I,J,A⟩)
    · have H:k=n:=by exact_mod_cast (show (k:ℝ)=(n:ℝ) by linarith)
      exact ⟨H.symm,Or.inl ⟨I,J⟩⟩
    · have H:k=n:=by exact_mod_cast (show (k:ℝ)=(n:ℝ) by linarith)
      exact ⟨H.symm,Or.inr ⟨I,J⟩⟩
    · have B:(2*(k:ℤ))=2*(n:ℤ)+1:=by exact_mod_cast A
      omega
    · have B:(2*(k:ℤ))=2*(n:ℤ)-1:=by exact_mod_cast A
      omega
  · rintro ⟨rfl,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ <;> simp

theorem odd_dim_resonance(k:ℕ)(K:2≤k)(n:ℕ)(N:0<n)(i j:Fin 4):
    kinH (2*(k:ℝ)+1) i-2*(n:ℂ)=kinH (2*(k:ℝ)+1) j ↔
      (n=k ∧ i=0 ∧ j=3)∨(n=k+1 ∧ i=1 ∧ j=2):=by
  rw [actual_even_resonances _ (odd_dim_gt_four k K) n N i j]
  constructor
  · rintro (⟨I,J,A⟩|⟨I,J,A⟩|⟨I,J,A⟩|⟨I,J,A⟩)
    · have B:(2*(k:ℤ)+1)=2*(n:ℤ):=by exact_mod_cast A
      omega
    · have B:(2*(k:ℤ)+1)=2*(n:ℤ):=by exact_mod_cast A
      omega
    · have H:k=n:=by exact_mod_cast (show (k:ℝ)=(n:ℝ) by linarith)
      exact Or.inl ⟨H.symm,I,J⟩
    · have H:n=k+1:=by exact_mod_cast (show (n:ℝ)=(k:ℝ)+1 by linarith)
      exact Or.inr ⟨H,I,J⟩
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · simp
    · right;right;right;refine ⟨rfl,rfl,?_⟩;push_cast;ring

#print axioms even_dim_resonance
#print axioms odd_dim_resonance
end AdS5CFT4.Perturbative.QSC.MixedQ
