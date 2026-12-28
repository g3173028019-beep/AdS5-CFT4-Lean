import AdS5CFT4.Perturbative.SL2FiniteDirectLogJacobian

/-! Exact injectivity of the actual root-coordinate derivative, by the
positive drive and reciprocal noncompact scattering weights. This is
not the assumed general all-loop Gaudin norm. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Finite
open Real Finset

theorem rootJac_apply {n L:ℕ}(r v:RootVector n)(i:Fin n):
    physicalRootJac L r v i=2*(L:ℝ)*v i/(1+(2*r i)^2)+∑j,(v i-v j)/(1+(r i-r j)^2):=by
  simp [physicalRootJac,fullWeakJac,weakRow,rootCoordinate,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  <;>ring

theorem rootJac_kernel {n L:ℕ}(HL:2≤L)(r v:RootVector n)(V:physicalRootJac L r v=0):v=0:=by
  by_contra N
  have H:∃i:Fin n,v i≠0:=by by_contra! H;exact N (funext H)
  obtain ⟨j,J⟩:=H
  obtain ⟨i,I,M⟩:=exists_max_image (univ:Finset (Fin n)) (fun a=>|v a|) ⟨j,mem_univ _⟩
  have A:0 < |v i| :=(abs_pos.mpr J).trans_le (M j (mem_univ _))
  have I0:v i≠0:=abs_pos.mp A
  have D:∀j:Fin n,0≤v i*(v i-v j):=by
    intro j
    have E:v i*v j≤ |v i*v j| :=le_abs_self _
    rw [abs_mul] at E
    have W:=mul_le_mul_of_nonneg_left (M j (mem_univ _)) (abs_nonneg (v i))
    nlinarith only [E,W,sq_abs (v i)]
  have F:0<(L:ℝ):=by exact_mod_cast (show 0<L by omega)
  have B:0<2*(L:ℝ)*(v i)^2/(1+(2*r i)^2):=by positivity [(sq_pos_of_ne_zero I0)]
  have Y:0≤∑j:Fin n,v i*(v i-v j)/(1+(r i-r j)^2):=
    sum_nonneg fun j _=>div_nonneg (D j) (by positivity)
  have Z:=congrArg (fun a:RootVector n=>v i*a i) V
  change v i*(physicalRootJac L r v i)=v i*0 at Z
  rw [rootJac_apply] at Z
  simp only [Pi.zero_apply,mul_zero,mul_add,mul_sum,←mul_div_assoc] at Z
  have E:v i*(2*(L:ℝ)*v i)=2*(L:ℝ)*(v i)^2:=by ring
  rw [E] at Z
  linarith

theorem rootJac_injective {n L:ℕ}(HL:2≤L)(r:RootVector n):Function.Injective (physicalRootJac L r):=by
  intro v w E
  apply sub_eq_zero.mp
  exact rootJac_kernel HL r (v-w) (by rw [map_sub,E,sub_self])

theorem rootJac_invertible {n L:ℕ}(HL:2≤L)(r:RootVector n):(physicalRootJac L r).IsInvertible:=by
  let A:=physicalRootJac L r
  have I:Function.Injective A:=rootJac_injective HL r
  have B:Function.Bijective A:=⟨I,LinearMap.injective_iff_surjective.mp I⟩
  let E:RootVector n ≃L[ℝ] RootVector n:=(LinearEquiv.ofBijective A.toLinearMap B).toContinuousLinearEquiv
  exact ⟨E,by apply ContinuousLinearMap.ext;intro x;rfl⟩

#print axioms rootJac_invertible
end AdS5CFT4.Perturbative.SL2.Finite
