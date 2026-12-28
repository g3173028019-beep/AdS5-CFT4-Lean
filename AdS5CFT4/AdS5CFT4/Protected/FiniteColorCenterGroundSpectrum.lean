import AdS5CFT4.Protected.FiniteColorCenterEnergyMultiplicity
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open AdS5CFT4.SUSY.FullMixed (Label H scalarPairDensity)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj inner_add_left)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL)
open scoped Classical BigOperators
variable {K N m:ℕ}
theorem actual_Hhol_literal_span(hN:0<N)(f:Fin (m+2)→Fin K)(x:ScalarPoly K N)(X:x∈literalTraceSpan N f):
 AdS5CFT4.Perturbative.HolomorphicFterm.H x∈literalTraceSpan N f:=by
 obtain ⟨v,V⟩:=X;change literalPacket N f v=x at V
 let a:Fin (m+2)→Label K 0:=fun i=>Sum.inl (f i)
 have A:scalarFlavor∘a=f:=by funext i;rfl
 have R:scalarBargmannRead K N (scalarFockPacket N a v)=x:=by rw [actual_scalar_bargmann_packet,A,V]
 obtain ⟨w,W⟩:=actual_scalar_span_invariant hN a (scalarFockPacket N a v) ⟨v,rfl⟩
 change scalarFockPacket N a w=H (scalarPairDensity K) (scalarFockPacket N a v) at W
 rw [←R,actual_Hhol_read hN,←W,actual_scalar_bargmann_packet,A]
 exact (literalTraceSpan N f).smul_mem _ ⟨w,rfl⟩
def literalGroundSpace(N:ℕ)(f:Fin (m+2)→Fin K)(A:Finset (Fin K)):Submodule ℂ (ScalarPoly K N):=literalTraceSpan N f ⊓ LinearMap.ker (centerLowFamily N A)
lemma literal_ground_mem(f:Fin (m+2)→Fin K)(A:Finset (Fin K))(x:ScalarPoly K N):
 x∈literalGroundSpace N f A↔x∈literalTraceSpan N f∧∀g∈A,HoloTrace.cLow g x=0:=by simp only [literalGroundSpace,Submodule.mem_inf,LinearMap.mem_ker,center_family_zero]
instance literalGround_finite(N:ℕ)(f:Fin (m+2)→Fin K)(A:Finset (Fin K)):FiniteDimensional ℂ (literalGroundSpace N f A):=by
 let h:literalGroundSpace N f A≤literalTraceSpan N f:=inf_le_left
 exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)
theorem actual_Hhol_ground_invariant(hN:0<N)(f:Fin (m+2)→Fin K)(A:Finset (Fin K))(x:ScalarPoly K N)(X:x∈literalGroundSpace N f A):
 AdS5CFT4.Perturbative.HolomorphicFterm.H x∈literalGroundSpace N f A:=by
 obtain ⟨V,Z⟩:=(literal_ground_mem f A x).mp X
 apply (literal_ground_mem f A _).mpr
 refine ⟨actual_Hhol_literal_span hN f x V,?_⟩
 intro g hg
 rw [←actual_Hhol_center_lower,Z g hg]
 exact (AdS5CFT4.Perturbative.HolomorphicFterm.Hmap : ScalarPoly K N→ₗ[ℂ]ScalarPoly K N).map_zero
def literalGroundH(hN:0<N)(f:Fin (m+2)→Fin K)(A:Finset (Fin K)):Module.End ℂ (literalGroundSpace N f A):=
 (AdS5CFT4.Perturbative.HolomorphicFterm.Hmap:ScalarPoly K N→ₗ[ℂ]ScalarPoly K N).restrict (fun x hx=>actual_Hhol_ground_invariant hN f A x hx)
@[instance_reducible] def literalGroundCore(N:ℕ)(f:Fin (m+2)→Fin K)(A:Finset (Fin K)):InnerProductSpace.Core ℂ (literalGroundSpace N f A) where
 inner x y:=Gaussian.inner x.val y.val
 conj_inner_symm x y:=inner_conj _ _
 re_inner_nonneg x:=AdS5CFT4.Perturbative.HolomorphicFterm.gaussian_nonneg _
 add_left x y z:=inner_add_left _ _ _
 smul_left x y r:=by change Gaussian.inner (r•x.val) y.val=star r*Gaussian.inner x.val y.val;rw [MvPolynomial.smul_eq_C_mul,inner_scalarL] <;> rfl
 definite x hx:=Subtype.ext ((Gaussian.inner_self_zero_iff _).mp hx)
theorem actual_literal_ground_spectrum(hN:0<N)(f:Fin (m+2)→Fin K)(A:Finset (Fin K)):
 ∃B:Module.Basis (Fin (Module.finrank ℂ (literalGroundSpace N f A))) ℂ (literalGroundSpace N f A),
 ∃e:Fin (Module.finrank ℂ (literalGroundSpace N f A))→ℝ,
 (∀i j,Gaussian.inner (B i).val (B j).val=if i=j then 1 else 0)∧(∀i,AdS5CFT4.Perturbative.HolomorphicFterm.H (B i).val=(e i:ℂ)•(B i).val)∧Antitone e:=by
 let V:=literalGroundSpace N f A
 letI:InnerProductSpace.Core ℂ V:=literalGroundCore N f A
 letI:NormedAddCommGroup V:=InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℂ)
 letI:InnerProductSpace ℂ V:=InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
 have J:(literalGroundH hN f A:Module.End ℂ V).IsSymmetric:=by
   intro x y
   change Gaussian.inner (AdS5CFT4.Perturbative.HolomorphicFterm.H x.val) y.val=Gaussian.inner x.val (AdS5CFT4.Perturbative.HolomorphicFterm.H y.val)
   exact AdS5CFT4.Perturbative.HolomorphicFterm.actual_hermitian _ _
 let b:=J.eigenvectorBasis rfl
 refine ⟨b.toBasis,J.eigenvalues rfl,?_,?_,J.eigenvalues_antitone rfl⟩
 · intro i j;exact orthonormal_iff_ite.mp b.orthonormal i j
 · intro i;exact congrArg (fun u:V=>(u:ScalarPoly K N)) (J.apply_eigenvectorBasis rfl i)
#print axioms actual_Hhol_literal_span
#print axioms actual_Hhol_ground_invariant
#print axioms actual_literal_ground_spectrum
end AdS5CFT4.Protected.MultiFlavorJM
