import AdS5CFT4.SUSY.CoulombMassiveScalarComponent
import AdS5CFT4.SUSY.CoulombMassiveRootBinding
/-! A nonempty open family of real physical center-of-
momentum scattering kinematics. Alternating ordered
massive W, Wbar roots of a broken SU(2)-like sector,
common mass m>0. Incoming legs are negative-energy
outgoing labels. Orthogonal 3-momenta of magnitude k>0
avoid both source tree poles. This proves the selected
actual Grassmann Ward solution is physically nonzero,
not a vacuous conserved-momentum statement. -/
noncomputable section
open Matrix Real BigOperators
namespace AdS5CFT4.SUSY.CoulombHelicity
open AdS5CFT4.SUSY.TensorSpin

def energies(m k:ℝ):ℝ:=Real.sqrt (m^2+k^2)
def alternating:Fin 4→Fin 2:=![0,1,0,1]
def oneAxis(m:ℝ):Fin 2→ℝ:=![m/2,-m/2]
def example4(m k:ℝ):Fin 4→FourMomentum:=
 ![⟨-energies m k,-k,0,0⟩,⟨-energies m k,k,0,0⟩,
   ⟨energies m k,0,k,0⟩,⟨energies m k,0,-k,0⟩]
def example6(m k:ℝ):Fin 4→Momentum6:=rootMomentum (oneAxis m) alternating (example4 m k)
lemma actual_energy_sq(m k:ℝ):energies m k^2=m^2+k^2:=Real.sq_sqrt (by positivity)
theorem actual_example_mass_shell(m k:ℝ)(i:Fin 4):sq6 (example6 m k i)=0:=by
 fin_cases i <;>simp [example6,example4,rootMomentum,rootCharge,alternating,oneAxis,sq6,FourMomentum.square] <;>
 ring_nf <;>rw [actual_energy_sq] <;>ring
theorem actual_example_conserved(m k:ℝ):conserved4 (example4 m k):=by
 simp [conserved4,example4,Fin.sum_univ_four]
theorem actual_example_charged{m:ℝ}(M:0<m)(i:Fin 4):rootCharge (oneAxis m) alternating i≠0:=by
 fin_cases i <;>simp [rootCharge,oneAxis,alternating] <;>intro E <;>linarith
theorem actual_example_invariants(m k:ℝ):
 sInv (example6 m k)= -4*(m^2+k^2)∧tInv (example6 m k)=2*k^2:=by
 constructor <;>simp [sInv,tInv,example6,example4,rootMomentum,rootCharge,alternating,oneAxis,
   sq6,add6,FourMomentum.square] <;>ring_nf <;>try rw [actual_energy_sq] <;>ring
theorem actual_regular_nonzero_family{m k:ℝ}(M:0<m)(K:0<k):
 ∃L:Frames 4,framesPhysical L (example6 m k)∧
  (∀s a,Q L s a (sourceTree L (example6 m k))=0∧D L s a (sourceTree L (example6 m k))=0)∧
  scalarRead 0 1 (treeGrade L (example6 m k))=
    Complex.I*(((2*(m^2+k^2)/k^2:ℝ)):ℂ):=by
 obtain ⟨L,H,W⟩:=actual_collinear_W_Ward (oneAxis m) alternating (example4 m k)
  (actual_example_charged M) (actual_example_mass_shell m k) (actual_example_conserved m k)
 have ⟨S,T⟩:=actual_example_invariants m k
 have S0:sInv (example6 m k)≠0:=by rw [S];positivity
 have T0:tInv (example6 m k)≠0:=by rw [T];positivity
 refine ⟨L,H,W,?_⟩
 rw [actual_ordered_scalar_tree L (example6 m k) H S0 T0,S,T]
 push_cast
 field_simp [show (k:ℂ)≠0 by exact_mod_cast K.ne'] <;>ring
#print axioms actual_example_mass_shell
#print axioms actual_regular_nonzero_family
end AdS5CFT4.SUSY.CoulombHelicity
