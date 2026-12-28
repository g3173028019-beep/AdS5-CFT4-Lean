import AdS5CFT4.SUSY.IndexBPSLetters
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Chiral circular-polarization charge antenna with an actual finite-rank anomaly
The Weyl current creates two opposite-charge massless particles. In the
rest frame the circular source polarization is (1,i,0)/√2 and the
direction is (sin χ,0,cos χ); the helicity amplitudes are the two
spin-one rotation matrix elements (1∓cos χ)/2. Their squared difference
is an odd dipole, whereas the energy couples to their sum. The scalar
transverse amplitude has complementary shape. The three internal
rotation charges are those of the actual exterior-six/fundamental-four
computed in IndexBPSLetters; only this free cut and anomaly polynomial,
not all-coupling charge correlators, are asserted. -/
open Finset Real
noncomputable section
namespace AdS5CFT4.SUSY.ChiralCharge
open IndexQ
def qR(q:Fin 3→ℝ)(i:Fin 4):ℝ:=(∑k,q k*(spinW i k:ℝ))/2
def scalar(c:ℝ):ℝ:=(1-c^2)/2
def plus(c:ℝ):ℝ:=((1-c)/2)^2
def minus(c:ℝ):ℝ:=((1+c)/2)^2
def energy(c:ℝ):=scalar c+plus c+minus c
def signed(c:ℝ):=plus c-minus c
theorem angular(c:ℝ):energy c=1 ∧ signed c= -c:=by constructor <;>simp [energy,signed,scalar,plus,minus] <;>ring
theorem physical_nonneg {c:ℝ}(h:|c|≤1):0≤scalar c ∧ 0≤plus c ∧ 0≤minus c:=by
  obtain ⟨l,r⟩:=abs_le.mp h
  constructor
  · unfold scalar;nlinarith
  exact ⟨sq_nonneg _,sq_nonneg _⟩
theorem trace_square(q:Fin 3→ℝ):∑i,qR q i^2=∑k,q k^2:=by
  simp [qR,Fin.sum_univ_four,Fin.sum_univ_three,spinW];ring
def mixed(q p r:Fin 3→ℝ):ℝ:=∑i,qR q i*qR p i*qR r i
theorem anomaly(q p r:Fin 3→ℝ):mixed q p r=
    (q 0*(p 1*r 2+p 2*r 1)+q 1*(p 0*r 2+p 2*r 0)+q 2*(p 0*r 1+p 1*r 0))/2:=by
  simp [mixed,qR,Fin.sum_univ_four,Fin.sum_univ_three,spinW];ring
theorem energy_cut(q:Fin 3→ℝ)(c:ℝ):
    (∑i:Fin 3,q i^2)*scalar c+(∑i:Fin 4,qR q i^2)*(plus c+minus c)=∑i:Fin 3,q i^2:=by
  rw [trace_square];simp [scalar,plus,minus];ring
def chargeCut(q r:Fin 3→ℝ)(d:ℕ)(c:ℝ):ℝ:=
  (d:ℝ)*mixed q q r*signed c
theorem dipole(q r:Fin 3→ℝ)(d:ℕ)(c:ℝ):chargeCut q r d c= -(d:ℝ)*mixed q q r*c:=by rw [chargeCut,(angular c).2];ring
theorem neutrality(q r:Fin 3→ℝ)(d:ℕ):(∫c in (-1:ℝ)..1,chargeCut q r d c)=0:=by
  simp_rw [dipole];rw [intervalIntegral.integral_const_mul];norm_num [integral_id]
/-- The actual finite SU(N) adjoint colour multiplicity and the classical
IIB N² value differ by exactly one Weyl anomaly unit. The descent unit
is kept explicit because it depends on normalization/orientation. -/
theorem one_weyl {N:ℕ}(h:0<N)(q p r:Fin 3→ℝ):
    (N:ℝ)^2*mixed q p r-((N^2-1:ℕ):ℝ)*mixed q p r=mixed q p r:=by
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (Nat.ne_of_gt h)) : 1≤N^2),Nat.cast_pow,Nat.cast_one];ring
#print axioms anomaly
#print axioms energy_cut
#print axioms dipole
#print axioms one_weyl
end AdS5CFT4.SUSY.ChiralCharge
