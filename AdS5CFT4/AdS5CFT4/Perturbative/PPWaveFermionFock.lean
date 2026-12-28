import AdS5CFT4.Perturbative.PPWaveFermionAction
import AdS5CFT4.Perturbative.FermionicBMNChain
import AdS5CFT4.Perturbative.HarmonicCutSupercharge
/-! # Two physical traveling fermionic GS modes in actual exterior Fock space
The independent quadratic light-cone modes already possess positive
frequency sqrt(1+p²). For a fixed positive-chirality polarization and
nonzero mode m, impose the free canonical fermionic quantization, realized
by exterior insertion and contraction (not boson occupation variables).
The normal-ordered mode Hamiltonian and level constraint are diagonal
only after this real algebra is evaluated. No interacting GS quantization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PPWaveFermion.Quantum
open Complex
abbrev V:=Bool→ℂ
abbrev F:=ExteriorAlgebra ℂ V
def basis (i:Bool):V:=fun j=>if i=j then 1 else 0
def create (i:Bool) (w:F):F:=ExteriorAlgebra.ι ℂ (basis i)*w
def remove (i:Bool):F→ₗ[ℂ]F:=CliffordAlgebra.contractLeft (LinearMap.proj (R:=ℂ) (φ:=fun _ :Bool=>ℂ) i)
theorem car (i j:Bool) (w:F):
    remove i (create j w)+create j (remove i w)=if i=j then w else 0:=by
  unfold remove create
  rw [CliffordAlgebra.contractLeft_ι_mul]
  by_cases H:i=j <;>simp [basis,H,eq_comm]
theorem two_create (i j:Bool) (w:F):create i (create j w)+create j (create i w)=0:=by
  unfold create;rw [←mul_assoc,←mul_assoc,←add_mul,ExteriorAlgebra.ι_add_mul_swap,zero_mul]
def pair:F:=create false (create true 1)
def number (i:Bool) (w:F):F:=create i (remove i w)
theorem remove_false:remove false pair=create true 1:=by unfold pair remove create;rw [CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι_mul];simp [basis]
theorem remove_true:remove true pair= -create false 1:=by unfold pair remove create;rw [CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι_mul];simp [basis]
theorem pair_nonzero:pair≠0:=by
  intro H
  have E:remove true (remove false pair)=1:=by
    rw [remove_false];unfold remove create;rw [CliffordAlgebra.contractLeft_ι_mul];simp [basis]
  rw [H,map_zero,map_zero] at E
  exact zero_ne_one E
theorem occupations:number false pair=pair ∧ number true pair=pair:=by
  constructor
  · unfold number;rw [remove_false];rfl
  · unfold number;rw [remove_true]
    unfold create pair at *
    calc _= -(ExteriorAlgebra.ι ℂ (basis true)*(ExteriorAlgebra.ι ℂ (basis false)*1)):=by rw [mul_neg]
         _=_:=by
           have H:=two_create false true 1
           exact (eq_neg_of_add_eq_zero_left H).symm
def H (ω:ℝ) (w:F):F:=(ω:ℂ) • number false w+(ω:ℂ) • number true w
def P (m:ℕ) (w:F):F:=(m:ℂ) • (number false w-number true w)
theorem actual_fermion_pair (m:ℕ) (g:ℝ) (G:0≤g) :
    pair≠0 ∧ P m pair=0 ∧ H (freq (Real.sqrt g*m)) pair=(BMN.stringPair m g:ℂ) • pair:=by
  refine ⟨pair_nonzero,?_,?_⟩
  · simp [P,occupations]
  · have W:freq (Real.sqrt g*(m:ℝ))=Real.sqrt (1+g*(m:ℝ)^2):=by
      unfold freq;congr 1;rw [mul_pow,Real.sq_sqrt G]
    rw [H,occupations.1,occupations.2,W,←add_smul,BMN.stringPair]
    push_cast;ring_nf
end AdS5CFT4.Perturbative.PPWaveFermion.Quantum
#print axioms AdS5CFT4.Perturbative.PPWaveFermion.Quantum.car
#print axioms AdS5CFT4.Perturbative.PPWaveFermion.Quantum.actual_fermion_pair
