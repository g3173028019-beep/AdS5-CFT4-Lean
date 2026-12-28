import AdS5CFT4.SUSY.EuclideanD3FluxKappa
import AdS5CFT4.Moduli.TorusD3DBI
/-! The actual 8-complex-dimensional common selected seed graph.
The same finite ten-dimensional chiral-spinor involution was
already independently split by an invertible even exchange in
LatitudeCount, so reuse its exact eigenspace dimension. No double
count by treating Euclidean IIB as two Lorentz-real MW spinors.
The original torus D3 action independently supplies the DBI
determinant used by the local two-block flux kappa formula.
No global topology or new bound-state existence is inferred. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.EuD3
open Latitude

def pairedSeed:LatHalf→ₗ[ℂ] Pair where
 toFun v:=(v.val,rot v.val)
 map_add':=by
  intro u v;apply Prod.ext
  · rfl
  · change rot (u.val+v.val)=rot u.val+rot v.val
    unfold rot;rw [smul_add]
 map_smul':=by intro z u;apply Prod.ext;rfl;exact rot_scale z u.val
lemma pairedSeed_inj:Function.Injective pairedSeed:=by
 intro u v E
 apply Subtype.ext
 exact congrArg Prod.fst E
def Common:Submodule ℂ Pair:=LinearMap.range pairedSeed
theorem exact_seed_graph (u v:V16):(u,v)∈Common↔pureH u=u ∧ v=rot u:=by
 constructor
 · rintro ⟨a,h⟩
   have U:a.val=u:=congrArg Prod.fst h
   have V:rot a.val=v:=congrArg Prod.snd h
   exact ⟨by rw [←U,LatHalf_H],by rw [←U,V]⟩
 · rintro ⟨h,rfl⟩
   exact ⟨⟨u,h⟩,rfl⟩
theorem common_complex_count:Module.finrank ℂ Common=8:=by
 have E:=LinearEquiv.finrank_eq (LinearEquiv.ofInjective pairedSeed pairedSeed_inj)
 exact E.symm.trans latitude_complex_dim
theorem selected_D3_Dm1(f:ℝ)(ε:Pair):
 (instanton ε=ε ∧ fluxKappa f ε=ε)↔ε∈Common:=by
 obtain ⟨u,v⟩:=ε
 rw [actual_common_point,exact_seed_graph]
theorem selected_linear_D3{f:ℝ}(hn:f≠0)(ε:Pair):
 (bare ε=ε ∧ fluxKappa f ε=ε)↔ε∈Common:=by
 obtain ⟨u,v⟩:=ε
 rw [actual_common_bare hn,exact_seed_graph]

open AdS5CFT4.Moduli.TorusD3 in
theorem actual_DBI_normalization(α m:ℝ):
 ((Real.sqrt (euclideanDBI α m m).det:ℝ):ℂ)=nrm (scaledFlux α m):=by
 rw [actual_DBI_det,←pow_two,Real.sqrt_sq (by positivity)]
 unfold nrm
 push_cast <;>rfl
#print axioms common_complex_count
#print axioms selected_D3_Dm1
#print axioms selected_linear_D3
#print axioms actual_DBI_normalization
end AdS5CFT4.SUSY.IIBSpin.EuD3
