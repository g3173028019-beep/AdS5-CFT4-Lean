import AdS5CFT4.SUSY.CoulombSupervertexComponent
/-! Actual little group on λ, λ̃ and on the same exterior leg
generators. The q-vector itself is invariant once the Grassmann
coordinates have the inverse weights; the complete local
supervertex has physical helicity-superfield weight t_i^{-2}.
No external scattering normalization inferred. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.Coulomb
open BigOperators
def scaleWeyl(t:Fin 4→ℂ)(u:Spinors):Spinors:=fun i α=>t i*u i α
def scaleEta(t:Fin 4→ℂ):LegVector 4→ₗ[ℂ] LegVector 4 where
 toFun w:=fun ia=>(t ia.1)⁻¹*w ia
 map_add' x y:=by funext ia;exact mul_add _ _ _
 map_smul' c x:=by funext ia;change (t ia.1)⁻¹*(c*x ia)=c*((t ia.1)⁻¹*x ia);ring
lemma actual_scale_q(t:Fin 4→ℂ)(ht:∀i,t i≠0)(u:Spinors)(α:Fin 2)(a:Fin 4):
 scaleEta t (qVector (scaleWeyl t u) α a)=qVector u α a:=by
 funext ia
 change (t ia.1)⁻¹*(if ia.2=a then t ia.1*u ia.1 α else 0)=_
 unfold qVector
 by_cases h:ia.2=a
 · simp [h,←mul_assoc,ht]
 · simp [h]
theorem actual_little_group_delta(t:Fin 4→ℂ)(ht:∀i,t i≠0)(u:Spinors):
 ExteriorAlgebra.map (scaleEta t) (delta8 (scaleWeyl t u))=delta8 u:=by
 unfold delta8
 rw [ExteriorAlgebra.map_apply_ιMulti]
 congr 1
 funext i;exact actual_scale_q t ht u _ _
lemma scale_bracket(t:Fin 4→ℂ)(u:Spinors)(r s:Fin 4):
 bracket (scaleWeyl t u) r s=t r*t s*bracket u r s:=by unfold bracket scaleWeyl;ring
theorem scale_F4_dressing(t:Fin 4→ℂ)(ht:∀i,t i≠0)(u v:Spinors)(ha:bracket u 0 1≠0):
 F4Dressing (scaleWeyl t u) (scaleWeyl (fun i=>(t i)⁻¹) v)=
  (∏i:Fin 4,(t i)⁻¹^2)*F4Dressing u v:=by
 unfold F4Dressing
 rw [scale_bracket,scale_bracket,Fin.prod_univ_four]
 field_simp [ht,ha] <;> ring

theorem actual_F4_little_group(t:Fin 4→ℂ)(ht:∀i,t i≠0)(u v:Spinors)(ha:bracket u 0 1≠0):
 ExteriorAlgebra.map (scaleEta t)
   (F4Supervertex (scaleWeyl t u) (scaleWeyl (fun i=>(t i)⁻¹) v))=
 (∏i:Fin 4,(t i)⁻¹^2) • F4Supervertex u v:=by
 unfold F4Supervertex
 rw [map_smul,actual_little_group_delta t ht,scale_F4_dressing t ht u v ha,smul_smul]
#print axioms actual_little_group_delta
#print axioms actual_F4_little_group
end AdS5CFT4.SUSY.Ward.Coulomb
