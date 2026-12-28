import AdS5CFT4.Protected.FiniteColorPlanarSpectralEnclosure
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset
open AdS5CFT4.SUSY.FullMixed (Label LPair Mix H spinHerm scalarPairDensity scalarCoeffAct actual_scalar_packet_H gram gram_hermitian gram_nonneg gram_positive gram_add_left gram_smul_left actual_H_adjoint)
open scoped Classical BigOperators
variable {K N m:ℕ}
def scalarFockMap(N:ℕ)(a:Fin (m+2)→Label K 0):(P (m+2)→ℂ)→ₗ[ℂ]Mix K 0 N where
 toFun:=scalarFockPacket N a
 map_add':=scalar_fock_add a
 map_smul' z v:=scalar_fock_smul a v z
abbrev ScalarPhysicalSpan(N:ℕ)(a:Fin (m+2)→Label K 0):= (scalarFockMap N a).range
instance scalarSpan_finite(N:ℕ)(a:Fin (m+2)→Label K 0):FiniteDimensional ℂ (ScalarPhysicalSpan N a):=inferInstance
theorem actual_scalar_span_invariant(hN:0<N)(a:Fin (m+2)→Label K 0)(x:Mix K 0 N)(hx:x∈ScalarPhysicalSpan N a):H (scalarPairDensity K) x∈ScalarPhysicalSpan N a:=by
 obtain ⟨v,rfl⟩:=hx
 refine ⟨scalarCoeffAct true v+(N:ℂ)⁻¹•scalarCoeffAct false v,?_⟩
 change scalarFockPacket N a (scalarCoeffAct true v+(N:ℂ)⁻¹•scalarCoeffAct false v)=H (scalarPairDensity K) (scalarFockPacket N a v)
 rw [scalar_fock_add,scalar_fock_smul,←actual_scalar_packet_H hN]
def fixedScalarH(hN:0<N)(a:Fin (m+2)→Label K 0):Module.End ℂ (ScalarPhysicalSpan N a):=
 (H (N:=N) (scalarPairDensity K)).restrict (fun x hx=>actual_scalar_span_invariant hN a x hx)
lemma actual_fixed_H_read(hN:0<N)(a:Fin (m+2)→Label K 0)(x:ScalarPhysicalSpan N a):((fixedScalarH hN a x):Mix K 0 N)=H (scalarPairDensity K) x.val:=rfl
theorem actual_scalar_spinHerm(K:ℕ):spinHerm (scalarPairDensity K):=by
 intro u v
 have R:star (scalarPairDensity K u v)=scalarPairDensity K u v:=by
   unfold scalarPairDensity
   change (starRingEnd ℂ) (_-_)=_
   split_ifs <;> simp only [map_sub,map_zero,map_ofNat]
 rw [R]
 unfold scalarPairDensity
 have J:u=(v.2,v.1)↔v=(u.2,u.1):=by constructor <;> intro E <;> first | subst u;rfl | subst v;rfl
 by_cases A:u=v
 · by_cases B:u=(v.2,v.1)
   · simp only [if_pos A,if_pos A.symm,if_pos B,if_pos (J.mp B)]
   · simp only [if_pos A,if_pos A.symm,if_neg B,if_neg (fun Z=>B (J.mpr Z))]
 · by_cases B:u=(v.2,v.1)
   · simp only [if_neg A,if_neg (fun Z : v=u => A Z.symm),if_pos B,if_pos (J.mp B)]
   · simp only [if_neg A,if_neg (fun Z : v=u => A Z.symm),if_neg B,if_neg (fun Z=>B (J.mpr Z))]
@[instance_reducible] def scalarSpanMeasuredCore(N:ℕ)(a:Fin (m+2)→Label K 0):InnerProductSpace.Core ℂ (ScalarPhysicalSpan N a) where
 inner x y:=gram x.val y.val
 conj_inner_symm x y:=gram_hermitian _ _
 re_inner_nonneg x:=gram_nonneg _
 add_left x y z:=gram_add_left _ _ _
 smul_left x y r:=gram_smul_left _ _ _
 definite x hx:=by
   by_contra J
   have E:(x:Mix K 0 N)≠0:=by intro Z;apply J;exact Subtype.ext Z
   have G:=gram_positive x.val E
   change gram x.val x.val=0 at hx
   rw [hx,Complex.zero_re] at G
   exact (lt_irrefl 0) G
theorem actual_fixed_scalar_eigenbasis(hN:0<N)(a:Fin (m+2)→Label K 0):
 ∃B:Module.Basis (Fin (Module.finrank ℂ (ScalarPhysicalSpan N a))) ℂ (ScalarPhysicalSpan N a),
 ∃e:Fin (Module.finrank ℂ (ScalarPhysicalSpan N a))→ℝ,
 (∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)∧(∀i,H (scalarPairDensity K) (B i).val=(e i:ℂ)•(B i).val)∧Antitone e:=by
 let V:=ScalarPhysicalSpan N a
 letI:InnerProductSpace.Core ℂ V:=scalarSpanMeasuredCore N a
 letI:NormedAddCommGroup V:=InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℂ)
 letI:InnerProductSpace ℂ V:=InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
 have A:(fixedScalarH hN a:Module.End ℂ V).IsSymmetric:=by
   intro x y
   change gram (H (scalarPairDensity K) x.val) y.val=gram x.val (H (scalarPairDensity K) y.val)
   exact actual_H_adjoint (scalarPairDensity K) (actual_scalar_spinHerm K) _ _
 let b:=A.eigenvectorBasis rfl
 refine ⟨b.toBasis,A.eigenvalues rfl,?_,?_,A.eigenvalues_antitone rfl⟩
 · intro i j;exact orthonormal_iff_ite.mp b.orthonormal i j
 · intro i;exact congrArg (fun u:V=>(u:Mix K 0 N)) (A.apply_eigenvectorBasis rfl i)
#print axioms actual_scalar_span_invariant
#print axioms actual_scalar_spinHerm
#print axioms scalarSpanMeasuredCore
#print axioms actual_fixed_scalar_eigenbasis
end AdS5CFT4.Protected.MultiFlavorJM
