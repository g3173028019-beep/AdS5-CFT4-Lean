import AdS5CFT4.Moduli.D3FiniteMomentInverse

/-! A fixed laboratory of 4N+1 complex null polarizations suffices.
For each rank k<2N the restricted chiral trace is a polynomial of
degree at most 2k in t. No source-dependent direction has to be
known to choose the probes. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Tomography
open Finset Polynomial
open scoped Polynomial BigOperators
variable {N:ℕ}
def spectrumPoly(x:Positions N)(k:ℕ):ℂ[X]:=∑a,(code (x a))^k
theorem code_degree (x:RealSix):(code x).natDegree≤2 :=by
  unfold code
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · simp
    · simpa only [pow_one] using (natDegree_C_mul_X_pow_le (block x 2 3) 1).trans (by decide : 1≤2)
  · exact natDegree_C_mul_X_pow_le _ _
theorem spectrum_degree (x:Positions N)(k:ℕ):(spectrumPoly x k).natDegree≤k*2 :=
  natDegree_sum_le_of_forall_le _ _ fun a _↦natDegree_pow_le.trans (Nat.mul_le_mul_left k (code_degree (x a)))
theorem spectrum_eval (x:Positions N)(k:ℕ)(t:ℂ):(spectrumPoly x k).eval t=∑a,polarRoot (curve t) (x a)^k :=by
  simp [spectrumPoly,Polynomial.eval_finsetSum,Polynomial.eval_pow,evaluates]
theorem probeGrid (p:ℂ[X]) (D:ℕ) (deg:p.natDegree≤D) (eqs:∀t:ℕ,t≤D→p.eval (t:ℂ)=0):p=0 :=by
  classical
  by_contra ne
  let S:Finset ℂ:=(range (D+1)).image Nat.cast
  have sub:S⊆p.roots.toFinset :=by
    rintro z hz; obtain ⟨t,ht,rfl⟩:=mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ne).mpr (eqs t (by have := mem_range.mp ht; omega)))
  have card:S.card=D+1 :=by
    simp [S,Finset.card_image_of_injective _ (Nat.cast_injective (R:=ℂ))]
  have bound :=(Finset.card_le_card sub).trans (p.roots.toFinset_card_le.trans (Polynomial.card_roots' p))
  omega

theorem grid_separates (x y:Positions N)
    (obs:∀t:ℕ,t≤4*N→∀k<2*N,∑a,polarRoot (curve t) (x a)^k=∑a,polarRoot (curve t) (y a)^k):
    ∃σ:Equiv.Perm (Fin N),∀a,x (σ a)=y a :=by
  apply positions_from_curve; intro t k hk
  have sp := probeGrid (spectrumPoly x k-spectrumPoly y k) (4*N)
    ((natDegree_sub_le _ _).trans ((max_le (spectrum_degree x k) (spectrum_degree y k)).trans (by omega)))
    (fun u hu↦by simp [Polynomial.eval_sub,spectrum_eval,obs u hu k hk])
  have e:=sub_eq_zero.mp sp
  simpa [spectrum_eval] using congrArg (Polynomial.eval (t:ℂ)) e

#print axioms grid_separates
end AdS5CFT4.Moduli.Multipoles.Tomography
