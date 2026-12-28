import AdS5CFT4.SUSY.CompactMixedPhysicalParity
/-! Genuine factorial/exterior Gram is invariant under the measured
fermion parity. This binds the signed trace to the actual radial
inner product rather than arbitrary coordinate signs. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma extParity_adj(N:ℕ):DerivativeFermion.Adj (extParity N).toLinearMap (extParity N).toLinearMap:=by
  apply DerivativeFermion.adjoint_extend
  intro s t
  change DerivativeFermion.gram (extParity N (DerivativeFermion.ebasis 1 N s)) (DerivativeFermion.ebasis 1 N t)=
    DerivativeFermion.gram (DerivativeFermion.ebasis 1 N s) (extParity N (DerivativeFermion.ebasis 1 N t))
  rw [extParity_basis,extParity_basis,DerivativeFermion.gram_smul_left,DerivativeFermion.gram_smul_right,
    DerivativeFermion.gram_basis]
  by_cases E:s=t
  · subst t;simp
  · simp [E]
lemma extParity_gram{N:ℕ}(u v:F N):
    DerivativeFermion.gram (extParity N u) (extParity N v)=DerivativeFermion.gram u v:=by
  have E:=extParity_adj N u (extParity N v)
  change DerivativeFermion.gram (extParity N u) (extParity N v)=DerivativeFermion.gram u (extParity N (extParity N v)) at E
  simpa only [extParity,CliffordAlgebra.involute_involute] using E
lemma mixedParity_coeff{N:ℕ}(v:Mix N)(t:Occ N):
    mixedParity N v t=extParity N (v t):=by
  have E:(Finsupp.lapply t).comp (mixedParity N)=(extParity N).toLinearMap.comp (Finsupp.lapply t):=by
    apply Finsupp.lhom_ext
    intro s w
    change mixedParity N (Finsupp.single s w) t=extParity N ((Finsupp.single s w) t)
    rw [mixedParity_single]
    by_cases H:s=t <;>simp [Finsupp.single_apply,H]
  exact LinearMap.congr_fun E v
lemma mixedParity_support{N:ℕ}(v:Mix N):(mixedParity N v).support=v.support:=by
  ext t
  rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,mixedParity_coeff]
  constructor
  · intro H E;exact H (by rw [E,map_zero])
  · intro H E
    apply H
    have J:=congrArg (extParity N) E
    simpa only [extParity,map_zero,CliffordAlgebra.involute_involute] using J

theorem actual_parity_gram{N:ℕ}(u v:Mix N):gram (mixedParity N u) (mixedParity N v)=gram u v:=by
  unfold gram
  rw [mixedParity_support]
  simp only [mixedParity_coeff,extParity_gram]

#print axioms actual_parity_gram
end AdS5CFT4.SUSY.CompactMixed
