import AdS5CFT4.Protected.FiniteColorCenterEnergyGround
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open AdS5CFT4.Perturbative.HolomorphicFterm (H)
open scoped Classical BigOperators
variable {F:Type*}[Fintype F][LinearOrder F]{N n:ℕ}
lemma actual_energy_raise_mem(g:F)(f:Fin n→F)(e:ℝ)(A:Finset F)(hg:g∉A)(x:PolyF F N)(X:x∈literalEnergyGround N f e A):
 (HoloTrace.obs [g]:PolyF F N)*x∈literalEnergyGround N (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) e A:=by
 obtain ⟨V,E,Z⟩:=(literal_energy_ground_mem f e A x).mp X
 apply (literal_energy_ground_mem (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) e A _).mpr
 refine ⟨actual_center_raise_space g f x V,?_,?_⟩
 · calc H ((HoloTrace.obs [g]:PolyF F N)*x)=H (x*HoloTrace.obs [g]):=congrArg H (mul_comm _ _)
        _=HoloTrace.obs [g]*H x:=HoloTrace.actual_trace_factor x g
        _=_:=by rw [E,mul_smul_comm]
 · intro h hh
   have J:g≠h:=by intro E;subst h;exact hg hh
   rw [HoloTrace.cLow_mul,HoloTrace.cLow_trace,if_neg J,Z h hh,zero_mul,mul_zero,add_zero]
lemma actual_energy_lower_mem(hN:0<N)(g:F)(f:Fin n→F)(e:ℝ)(A:Finset F)(x:PolyF F N)(X:x∈literalEnergyGround N (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) e A):
 HoloTrace.cLow g x∈literalEnergyGround N f e A:=by
 obtain ⟨V,E,Z⟩:=(literal_energy_ground_mem (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) e A x).mp X
 apply (literal_energy_ground_mem f e A _).mpr
 refine ⟨actual_center_lower_space hN g f x V,?_,?_⟩
 · rw [actual_Hhol_center_lower,E]
   simp [MvPolynomial.smul_eq_C_mul,HoloTrace.cLow_mul,HoloTrace.cLow_C]
 · intro h hh;rw [actual_cLow_comm,Z h hh];simp [HoloTrace.cLow]
def centerEnergyRaise(N:ℕ)(g:F)(f:Fin n→F)(e:ℝ)(A:Finset F)(hg:g∉A):literalEnergyGround N f e A→ₗ[ℂ]literalEnergyGround N (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) e A where
 toFun x:=⟨HoloTrace.obs [g]*x.val,actual_energy_raise_mem g f e A hg x.val x.property⟩
 map_add' x y:=by apply Subtype.ext;change HoloTrace.obs [g]*(x.val+y.val)=_;rw [mul_add] <;> rfl
 map_smul' c x:=by apply Subtype.ext;change HoloTrace.obs [g]*(c•x.val)=c•(HoloTrace.obs [g]*x.val);rw [mul_smul_comm]
def centerEnergyLower(hN:0<N)(g:F)(f:Fin n→F)(e:ℝ)(A:Finset F):literalEnergyGround N (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) e A→ₗ[ℂ]literalEnergyGround N f e A where
 toFun x:=⟨HoloTrace.cLow g x.val,actual_energy_lower_mem hN g f e A x.val x.property⟩
 map_add' x y:=by apply Subtype.ext;exact HoloTrace.cLow_add g x.val y.val
 map_smul' c x:=by apply Subtype.ext;exact (centerLowLinear N g).map_smul c x.val
lemma actual_center_energy_raise_injective(hN:0<N)(g:F)(f:Fin n→F)(e:ℝ)(A:Finset F)(hg:g∉A):Function.Injective (centerEnergyRaise N g f e A hg):=by
 intro x y J;apply Subtype.ext
 have E:(HoloTrace.obs [g]:PolyF F N)*x.val=(HoloTrace.obs [g]:PolyF F N)*y.val:=congrArg Subtype.val J
 have nz:(HoloTrace.obs [g]:PolyF F N)≠0:=by rw [HoloTrace.single_obs];exact center_diagonal_nonzero hN g
 exact mul_left_cancel₀ nz E
theorem actual_center_energy_lower_surj(hN:0<N)(g:F)(f:Fin n→F)(e:ℝ)(A:Finset F)(hg:g∉A):Function.Surjective (centerEnergyLower hN g f e A):=by
 let R:=centerEnergyRaise N g f e A hg
 let L:=centerEnergyLower hN g f e A
 have J:Function.Injective (L.comp R):=by
   apply (injective_iff_map_eq_zero (L.comp R)).mpr
   intro x X
   have T:HoloTrace.cLow g (HoloTrace.obs [g]*x.val)=0:=congrArg Subtype.val X
   have Z:Gaussian.inner (HoloTrace.obs [g]*x.val) (HoloTrace.obs [g]*x.val)=0:=by
     rw [HoloTrace.actual_trace_adjoint g,T];simp [Gaussian.inner_coeff]
   have W:R x=0:=Subtype.ext ((Gaussian.inner_self_zero_iff _).mp Z)
   exact actual_center_energy_raise_injective hN g f e A hg (W.trans (map_zero R).symm)
 have S:Function.Surjective (L.comp R):=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.comp R) rfl).mp J
 intro y;obtain ⟨x,E⟩:=S y;exact ⟨R x,E⟩
#print axioms actual_energy_raise_mem
#print axioms actual_energy_lower_mem
#print axioms actual_center_energy_lower_surj
end AdS5CFT4.Protected.MultiFlavorJM
