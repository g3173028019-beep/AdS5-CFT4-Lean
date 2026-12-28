import AdS5CFT4.SUSY.CompactFlavorPairDynamics
/-! True mixed one-loop F-term relation subspace: all actual
[Z,Ψ] and Ψ² creation packets applied to arbitrary literal states.
This is a linear quotient, not a postulated interacting chiral ring. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def relationGenerators(N:ℕ):Set (Mix N):=
  {v|∃i j:Fin N,∃w:Mix N,v=Bplus i j w∨v=Fplus i j w}
def relationSpan(N:ℕ):Submodule ℂ (Mix N):=Submodule.span ℂ (relationGenerators N)

lemma Bplus_relation{N:ℕ}(i j:Fin N)(w:Mix N):Bplus i j w∈relationSpan N:=
  Submodule.subset_span ⟨i,j,w,Or.inl rfl⟩
lemma Fplus_relation{N:ℕ}(i j:Fin N)(w:Mix N):Fplus i j w∈relationSpan N:=
  Submodule.subset_span ⟨i,j,w,Or.inr rfl⟩

theorem actual_H_range_relation{N:ℕ}(v:Mix N):H N v∈relationSpan N:=by
  unfold H Hmixed Hfermion
  simp only [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sum_apply,Module.End.mul_apply]
  apply (relationSpan N).smul_mem
  apply (relationSpan N).add_mem
  · apply Submodule.sum_mem
    intro i hi
    apply Submodule.sum_mem
    intro j hj
    exact Bplus_relation i j _
  · apply (relationSpan N).smul_mem
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.sum_mem
    intro j hj
    exact Fplus_relation i j _

theorem actual_mixed_relation_orthogonal {N:ℕ}(hN:0<N)(v:Mix N):
    H N v=0↔∀w∈relationSpan N,gram w v=0:=by
  constructor
  · intro h w hw
    obtain ⟨hB,hF⟩:=(actual_kernel hN v).mp h
    induction hw using Submodule.span_induction with
    | mem x hx=>
      rcases hx with ⟨i,j,u,hx|hx⟩
      · subst x;rw [mixed_F_adjoint i j u v,hB,gram_zero_right]
      · subst x;rw [fermion_F_adjoint i j u v,hF,gram_zero_right]
    | zero=>exact gram_zero_left _
    | add x y hx hy ih jh=>rw [gram_add_left,ih,jh,add_zero]
    | smul z x hx ih=>rw [gram_smul_left,ih,mul_zero]
  · intro h
    apply (actual_kernel hN v).mpr
    constructor
    · intro i j
      by_contra hn
      have K:=h (Bplus i j (Bminus i j v)) (Bplus_relation i j _)
      rw [mixed_F_adjoint i j] at K
      have P:=gram_positive _ hn
      rw [K] at P
      norm_num at P
    · intro i j
      by_contra hn
      have K:=h (Fplus i j (Fminus i j v)) (Fplus_relation i j _)
      rw [fermion_F_adjoint i j] at K
      have P:=gram_positive _ hn
      rw [K] at P
      norm_num at P

theorem actual_relation_no_harmonic{N:ℕ}(hN:0<N){v:Mix N}
    (h:H N v=0)(hr:v∈relationSpan N):v=0:=by
  have K:gram v v=0:=(actual_mixed_relation_orthogonal hN v).mp h v hr
  by_contra hn
  have P:=gram_positive _ hn
  rw [K] at P
  norm_num at P

#print axioms actual_H_range_relation
#print axioms actual_mixed_relation_orthogonal
#print axioms actual_relation_no_harmonic
end AdS5CFT4.SUSY.CompactMixed
