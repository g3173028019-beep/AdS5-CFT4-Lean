import AdS5CFT4.SUSY.FiniteSchurPhysicalRead
/-! Uniform actual entrywise matrix perturbation bound on a
normalized physical finite packet. No operator continuity of
eigenvectors is assumed. A coarse finite dimension constant
suffices to transfer exact isolated spectral tracking. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

lemma normalized_entry_bound(v:Option I→ℂ)(hv:normVecSq v=1)(i:Option I):‖v i‖≤1:=by
  have H:Complex.normSq (v i)≤normVecSq v:=Finset.single_le_sum
    (fun j _=>Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
  rw [hv,Complex.normSq_eq_norm_sq] at H
  nlinarith [norm_nonneg (v i)]

theorem actual_entry_perturbation_bound(A:HMat I)(v:Option I→ℂ)(hv:normVecSq v=1)
    (δ:ℝ)(hδ:0≤δ)(hA:∀i j,‖A i j‖≤δ):
    normVecSq (A *ᵥ v)≤(Fintype.card (Option I):ℝ)*((Fintype.card (Option I):ℝ)*δ)^2:=by
  have H(i:Option I):‖(A *ᵥ v) i‖≤(Fintype.card (Option I):ℝ)*δ:=by
    unfold Matrix.mulVec dotProduct
    calc
      _≤∑j,‖A i j*v j‖:=norm_sum_le _ _
      _≤∑j:Option I,δ:=by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact (mul_le_mul (hA i j) (normalized_entry_bound v hv j) (norm_nonneg _) hδ).trans (by rw [mul_one])
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul]
  unfold normVecSq
  calc
    _≤∑i:Option I,((Fintype.card (Option I):ℝ)*δ)^2:=by
      apply Finset.sum_le_sum
      intro i _
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (H i) _
    _=_:=by simp [Finset.sum_const,nsmul_eq_mul]

theorem actual_entry_small_residual(A B:HMat I)(v:Option I→ℂ)(hv:normVecSq v=1)
    (x ε:ℝ)(hε:0<ε)(he:B *ᵥ v=(x:ℂ) • v)
    (hb:∀i j,‖A i j-B i j‖≤ε/(2*(Fintype.card (Option I):ℝ)^2)):
    normVecSq (A *ᵥ v-(x:ℂ) • v)<ε^2:=by
  let n:ℝ:=Fintype.card (Option I)
  have hn:1≤n:=by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨none⟩ :0<Fintype.card (Option I))
  have hn0:0<n:=by linarith
  let δ:=ε/(2*n^2)
  have hδ:0≤δ:=by dsimp [δ];positivity
  have H:=actual_entry_perturbation_bound (A-B) v hv δ hδ hb
  change normVecSq ((A-B) *ᵥ v)≤n*(n*δ)^2 at H
  rw [Matrix.sub_mulVec,he] at H
  apply lt_of_le_of_lt H
  have J:n*(n*δ)^2=ε^2/(4*n):=by
    dsimp [δ]
    field_simp [hn0.ne'];ring
  rw [J,div_lt_iff₀ (by positivity :0<4*n)]
  nlinarith [sq_pos_of_pos hε, mul_nonneg (sq_nonneg ε) (show 0≤n-1 by linarith)]

#print axioms actual_entry_perturbation_bound
#print axioms actual_entry_small_residual
end AdS5CFT4.SUSY.FiniteSchur
