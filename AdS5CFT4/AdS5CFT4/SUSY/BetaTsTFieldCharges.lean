import AdS5CFT4.SUSY.TwistSpatialWeights
import AdS5CFT4.Localization.BetaSuperpotential

/-! Independent finite-color β superpotential charge comparison
with the actual Spin(6) Cartan. The surviving N=1 gaugino weight
is normalized to R=1; the three complex scalar charges are 2/3,
and their triplet Weyl partners carry −1/3. The actual finite
matrix superpotential has R=2 and is neutral under both relative
torus shifts, for all q (not an assertion of exact marginality
or the full interacting nonperturbative field theory). -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.BetaSUSY
open SpatialTwist
open AdS5CFT4.Localization.BetaSuperpotential

def scalarPhase(a:ℝ):ℂ:=Complex.exp (Complex.I*(a:ℂ))
lemma phase_mul(a b:ℝ):scalarPhase a*scalarPhase b=scalarPhase (a+b):=by
 unfold scalarPhase
 rw [←Complex.exp_add,Complex.ofReal_add,mul_add]
lemma phase_zero:scalarPhase 0=1:=by simp [scalarPhase]
variable {ι:Type*}[Fintype ι][DecidableEq ι]
theorem W_phase(c x y z:ℂ)(X Y Z:M ι):
 W c (x • X) (y • Y) (z • Z)=(x*y*z)*W c X Y Z:=by
 unfold W
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,trace_sub,trace_smul,smul_eq_mul]
 ring
theorem relative_flavor_W(q:ℂ)(u v:ℝ)(X Y Z:M ι):
 W q (scalarPhase (-u) • X) (scalarPhase (u+v) • Y) (scalarPhase (-v) • Z)=W q X Y Z:=by
 rw [W_phase,phase_mul,phase_mul,show -u+(u+v)+(-v)=0 by ring,phase_zero,one_mul]
theorem R_W(q:ℂ)(a:ℝ)(X Y Z:M ι):
 W q (scalarPhase (2*a/3) • X) (scalarPhase (2*a/3) • Y) (scalarPhase (2*a/3) • Z)=scalarPhase (2*a)*W q X Y Z:=by
 rw [W_phase,phase_mul,phase_mul]
 congr 2
 ring
theorem R_spin_weight(s t:Bool):
 (2/3:ℂ)*SpatialTwist.q s t=if s=true ∧ t=true then 1 else -1/3:=by
 rw [charges]
 split_ifs<;>ring
#print axioms relative_flavor_W
#print axioms R_W
#print axioms R_spin_weight
end AdS5CFT4.SUSY.BetaSUSY
