import AdS5CFT4.SUSY.SingletonIndexCohomology
import Mathlib.LinearAlgebra.Isomorphisms
/-! Actual quotient ker Q / im Q of the physical algebraic
singleton, and linear isomorphism with the measured zero eigenspace. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
set_option backward.isDefEq.respectTransparency false
def exactInside:Submodule ℂ closedSpace:=exactSpace.comap closedSpace.subtype
def projectClosed:closedSpace→ₗ[ℂ]harmonicSpace where
 toFun v:=⟨hProj v,diag_preserves _ v v.property.1,proj_harmonic v⟩
 map_add' v w:=by apply Subtype.ext;exact map_add hProj _ _
 map_smul' a v:=by apply Subtype.ext;exact map_smul hProj _ _
theorem project_ker:LinearMap.ker projectClosed=exactInside:=by
 ext v
 change projectClosed v=0 ↔ (v:Fock)∈exactSpace
 constructor
 · intro H
   have E:hProj v=0:=congrArg Subtype.val H
   exact Submodule.mem_map.mpr ((closed_exact_iff v v.property.1 v.property.2).1 E)
 · intro H
   have E:= (closed_exact_iff v v.property.1 v.property.2).2 (Submodule.mem_map.mp H)
   exact Subtype.ext E
theorem project_surj:Function.Surjective projectClosed:=by
 intro v
 refine ⟨⟨v,harmonic_le_closed v.property⟩,?_⟩
 exact Subtype.ext (h_zero_proj _ v.property.2)
/-- Its domain is closedSpace modulo ker projectClosed, which
is literally exactInside by project_ker. -/
def cohomologyEquiv:=LinearMap.quotKerEquivOfSurjective (R:=ℂ) (M:=↥closedSpace) (M₂:=↥harmonicSpace) projectClosed project_surj
#print axioms project_ker
#print axioms project_surj
#print axioms cohomologyEquiv
end AdS5CFT4.SUSY.Singleton.IndexDifferential
