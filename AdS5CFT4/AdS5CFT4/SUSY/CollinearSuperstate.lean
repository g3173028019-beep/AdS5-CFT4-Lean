import AdS5CFT4.SUSY.CollinearSpinorResidue
import AdS5CFT4.SUSY.CollinearTimelikeMoments
/-! # Exact eight-supercharge exterior sewing
The supercharge delta is the ordered exterior product of the 2×4
odd components; a linear collinear substitution on any physical
Grassmann one-particle space maps the entire eight-form, including
arbitrary spectator components. The actual daughter-state probability
sums used after this sewing are those of Timelike.occupied/all_channels.
The tree colour-ordered superamplitude is the external dynamics.
-/
noncomputable section
namespace AdS5CFT4.SUSY.Collinear
variable {V W:Type*}[AddCommGroup V][Module ℂ V][AddCommGroup W][Module ℂ W]
def delta8 (Q:Fin 8→V):ExteriorAlgebra ℂ V:=ExteriorAlgebra.ιMulti ℂ 8 Q
theorem sew8 (f:V→ₗ[ℂ]W)(Q:Fin 8→V):
    ExteriorAlgebra.map f (delta8 Q)=delta8 (fun i↦f (Q i)):=by
  unfold delta8;exact ExteriorAlgebra.map_apply_ιMulti f Q
theorem spectator8 (f:V→ₗ[ℂ]W)(Q P S:Fin 8→V)(c d:ℂ):
    ExteriorAlgebra.map f (delta8 (fun i↦c • Q i+d • P i+S i))=
      delta8 (fun i↦c • f (Q i)+d • f (P i)+f (S i)):=by
  rw [sew8];congr 1;funext i;simp
#print axioms sew8
#print axioms spectator8
end AdS5CFT4.SUSY.Collinear
