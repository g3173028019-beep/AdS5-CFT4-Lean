import AdS5CFT4.Protected.FiniteColorCenterEnergyMaps
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset Module
open AdS5CFT4.Perturbative.HolomorphicFterm (H)
open scoped Classical BigOperators
variable {F:Type*}[Fintype F][LinearOrder F]{N n:ℕ}
lemma literal_energy_ground_insert_mem(f:Fin n→F)(e:ℝ)(A:Finset F)(g:F)(x:PolyF F N):
 x∈literalEnergyGround N f e (insert g A)↔x∈literalEnergyGround N f e A∧HoloTrace.cLow g x=0:=by
 rw [literal_energy_ground_mem,literal_energy_ground_mem]
 constructor
 · rintro ⟨V,E,L⟩
   exact ⟨⟨V,E,fun h hh=>L h (mem_insert_of_mem hh)⟩,L g (mem_insert_self _ _)⟩
 · rintro ⟨⟨V,E,L⟩,J⟩
   refine ⟨V,E,?_⟩;intro h hh
   rcases mem_insert.mp hh with H|H
   · subst h;exact J
   · exact L h H
def centerEnergyKerEquiv(hN:0<N)(g:F)(f:Fin n→F)(e:ℝ)(A:Finset F):
 LinearMap.ker (centerEnergyLower hN g f e A)≃ₗ[ℂ]literalEnergyGround N (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) e (insert g A) where
 toFun x:=⟨x.val.val,(literal_energy_ground_insert_mem (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) e A g x.val.val).mpr ⟨x.val.property,by
   have J:centerEnergyLower hN g f e A x.val=0:=x.property
   exact congrArg Subtype.val J⟩⟩
 invFun y:=by
   have J:=(literal_energy_ground_insert_mem (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) e A g y.val).mp y.property
   refine ⟨⟨y.val,J.1⟩,?_⟩
   change centerEnergyLower hN g f e A ⟨y.val,J.1⟩=0
   apply Subtype.ext;exact J.2
 left_inv:=by intro x;apply Subtype.ext;apply Subtype.ext;rfl
 right_inv:=by intro y;apply Subtype.ext;rfl
 map_add' x y:=by apply Subtype.ext;rfl
 map_smul' c x:=by apply Subtype.ext;rfl
theorem actual_center_energy_multiplicity(hN:0<N)(g:F)(f:Fin n→F)(e:ℝ)(A:Finset F)(hg:g∉A):
 finrank ℂ (literalEnergyGround N (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) e A)=finrank ℂ (literalEnergyGround N f e A)+finrank ℂ (literalEnergyGround N (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) e (insert g A)):=by
 have J:=(centerEnergyLower hN g f e A).finrank_range_add_finrank_ker
 rw [LinearMap.range_eq_top.mpr (actual_center_energy_lower_surj hN g f e A hg),finrank_top,(centerEnergyKerEquiv hN g f e A).finrank_eq] at J
 exact J.symm
lemma actual_U_energy_ground_mem(f:Fin n→F)(e:ℝ)(x:PolyF F N):
 x∈literalEnergyGround N f e ∅↔x∈literalTraceSpan N f∧H x=(e:ℂ)•x:=by simp [literal_energy_ground_mem]
lemma actual_SU_energy_ground_mem(hN:0<N)(f:Fin n→F)(e:ℝ)(x:PolyF F N):
 x∈literalEnergyGround N f e univ↔x∈literalTraceSpan N f∧H x=(e:ℂ)•x∧HoloTrace.center N x=x:=by
 rw [literal_energy_ground_mem,actual_all_center_ground_iff hN]
 simp
lemma literal_trace_span_relabel_le(N:ℕ)(f:Fin n→F)(τ:P n):literalTraceSpan N (f∘τ)≤literalTraceSpan N f:=by
 intro x X;obtain ⟨v,V⟩:=X;change literalPacket N (f∘τ) v=x at V
 rw [←V];unfold literalPacket;apply Submodule.sum_mem;intro s _
 rw [←MvPolynomial.smul_eq_C_mul]
 exact (literalTraceSpan N f).smul_mem _ (actual_literal_relabel_mem N f (f∘τ) s τ rfl)
theorem actual_literal_span_relabel(N:ℕ)(f:Fin n→F)(τ:P n):literalTraceSpan N (f∘τ)=literalTraceSpan N f:=by
 apply le_antisymm (literal_trace_span_relabel_le N f τ)
 have R:=literal_trace_span_relabel_le N (f∘τ) τ⁻¹
 have E:(f∘τ)∘(τ⁻¹:P n)=f:=by funext i;simp [Function.comp_def]
 rwa [E] at R
lemma actual_energy_ground_relabel(N:ℕ)(f:Fin n→F)(e:ℝ)(A:Finset F)(τ:P n):
 literalEnergyGround N (f∘τ) e A=literalEnergyGround N f e A:=by unfold literalEnergyGround;rw [actual_literal_span_relabel]
#print axioms centerEnergyKerEquiv
#print axioms actual_center_energy_multiplicity
#print axioms actual_SU_energy_ground_mem
#print axioms actual_literal_span_relabel
end AdS5CFT4.Protected.MultiFlavorJM
