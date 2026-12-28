import AdS5CFT4.Perturbative.CuspLadderVariational
import AdS5CFT4.Perturbative.EuclideanCuspPrimitive
import AdS5CFT4.Perturbative.MirrorDrivingBounds

/-! The actual integrated attractive scalar-ladder potential for
0<φ<π from the independently verified original ray primitive,
using the previously kernel-checked genuine real-period bridge. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real Filter Set MeasureTheory
open scoped Topology

def shapeMass(φ:ℝ):ℝ:=∫x:ℝ,shape φ x

theorem shape_density(φ x:ℝ):shape φ x=EuclideanCusp.density φ x/4:=by
  simp only [shape,kernel,EuclideanCusp.density,Prod.fst,Prod.snd,sub_zero]
  rw [div_div]
  congr 1
  ring

theorem shape_L1_mass{φ:ℝ}(P:0<φ)(Q:φ<π):
    Integrable (shape φ) ∧ shapeMass φ=φ/(4*sin φ):=by
  have R:=Konishi.byPrimitive (EuclideanCusp.density_cont φ P Q)
    (fun x=>EuclideanCusp.primitive_jet φ x P Q)
    (EuclideanCusp.primitive_atBot φ P Q) (EuclideanCusp.primitive_atTop φ P Q)
  have I:=MagnonRep.Mirror.positive_period R (fun x=>(EuclideanCusp.density_pos φ x P Q).le)
  have V:(∫x:ℝ,EuclideanCusp.density φ x)=φ/sin φ:=by
    have E:2*π≠0:=by positivity
    apply (div_left_inj' E).mp
    rw [I.2]
    ring
  have F:shape φ=(fun x=>EuclideanCusp.density φ x/4):=funext (shape_density φ)
  rw [F]
  refine ⟨I.1.div_const 4,?_⟩
  unfold shapeMass
  rw [F,integral_div,V]
  ring

theorem shapeMass_pos{φ:ℝ}(P:0<φ)(Q:φ<π):0<shapeMass φ:=by
  rw [(shape_L1_mass P Q).2]
  exact div_pos P (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi P Q))

#print axioms shape_L1_mass
end AdS5CFT4.Perturbative.CuspLadder
