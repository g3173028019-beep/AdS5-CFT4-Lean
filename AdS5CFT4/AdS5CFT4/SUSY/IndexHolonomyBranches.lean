import AdS5CFT4.SUSY.IndexHolonomyRoot
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! Actual compact odd-root holonomy distinguishes fermion
boundary choice. In graded trace form (-1)^F is explicit;
chemical insertion must commute with Q to pair opposite
parities. Without the explicit grading, the insertion
itself must anticommute with Q. For an ordinary thermal
spin structure this is the compensating odd branch. The
boundary spin-statistics choice is physical input; no
specific bulk smooth filling or black-hole counting implied.
Compare Cabo-Bizet–Cassani–Martelli–Murthy, JHEP 10 (2019) 062.
-/
noncomputable section
namespace AdS5CFT4.SUSY.IndexHolonomy
open IndexEntropy IndexQ Complex
def evenBranch(d:Chem):Prop:=∃n:ℤ,sheet d=(4*Real.pi*Complex.I)*n
def oddBranch(d:Chem):Prop:=∃n:ℤ,sheet d=(2*Real.pi*Complex.I)*(2*n+1)
theorem actual_periodic_condition(d:Chem):
 H d*IndexQ.Q*Hinv d=IndexQ.Q↔evenBranch d:=by
 suffices E:H d*IndexQ.Q*Hinv d=(1:ℂ) • IndexQ.Q↔evenBranch d by simpa only [one_smul] using E
 rw [actual_phase_iff,Complex.exp_eq_one_iff]
 unfold evenBranch
 constructor
 · rintro ⟨n,h⟩
   exact ⟨n,by linear_combination 2*h⟩
 · rintro ⟨n,h⟩
   exact ⟨n,by linear_combination h/2⟩
theorem actual_antiperiodic_compensation(d:Chem):
 H d*IndexQ.Q*Hinv d= -IndexQ.Q↔oddBranch d:=by
 suffices E:H d*IndexQ.Q*Hinv d=(-1:ℂ) • IndexQ.Q↔oddBranch d by simpa only [neg_one_smul] using E
 rw [actual_phase_iff,←Complex.exp_pi_mul_I,
  Complex.exp_eq_exp_iff_exists_int]
 unfold oddBranch
 constructor
 · rintro ⟨n,h⟩
   exact ⟨n,by linear_combination 2*h⟩
 · rintro ⟨n,h⟩
   exact ⟨n,by linear_combination h/2⟩
def shiftR(d:Chem):Chem:={d with x:=d.x+2*Real.pi*Complex.I}
theorem sheet_shift(d:Chem):sheet (shiftR d)=sheet d+2*Real.pi*Complex.I:=by
 unfold sheet shiftR
 simp
 ring
theorem phase_shift(d:Chem):Complex.exp (sheet (shiftR d)/2)= -Complex.exp (sheet d/2):=by
 rw [sheet_shift,show (sheet d+2*Real.pi*Complex.I)/2=sheet d/2+Real.pi*Complex.I by ring,
   Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]
theorem actual_branch_shift(d:Chem):
 H d*IndexQ.Q*Hinv d=IndexQ.Q↔H (shiftR d)*IndexQ.Q*Hinv (shiftR d)= -IndexQ.Q:=by
 suffices E:(H d*IndexQ.Q*Hinv d=(1:ℂ) • IndexQ.Q)↔
   H (shiftR d)*IndexQ.Q*Hinv (shiftR d)=(-1:ℂ) • IndexQ.Q by simpa only [one_smul,neg_one_smul] using E
 rw [actual_phase_iff,actual_phase_iff,phase_shift]
 simp
theorem true_letter_parity(j:Letter):
 Complex.exp (-(Real.pi*Complex.I)*(↑((quantum j).r 0):ℂ))=
 if fermion j then -1 else 1:=by
 rw [mul_comm,Complex.exp_intCast_mul,Complex.exp_neg_pi_mul_I,spin_sheet]
/-- The shift is a true equality of individual letter weights,
not an assumption about branches of a multivalued free energy. -/
def letterPotential(d:Chem)(j:Letter):ℂ:=
 -(d.x*((quantum j).r 0:ℂ)+d.y*((quantum j).r 1:ℂ)+
   d.z*((quantum j).r 2:ℂ)+
   d.u*((((quantum j).left+(quantum j).right):ℤ):ℂ)+
   d.v*((((quantum j).left-(quantum j).right):ℤ):ℂ))/2
def letterWeight(d:Chem)(j:Letter):ℂ:=Complex.exp (letterPotential d j)
lemma actual_potential_shift(d:Chem)(j:Letter):letterPotential (shiftR d) j=
 -(Real.pi*Complex.I)*((quantum j).r 0:ℂ)+letterPotential d j:=by
 unfold letterPotential shiftR
 dsimp
 ring
theorem letter_shift(d:Chem)(j:Letter):
 letterWeight (shiftR d) j=(if fermion j then -1 else 1)*letterWeight d j:=by
 rw [letterWeight,actual_potential_shift,Complex.exp_add,true_letter_parity,letterWeight]

#print axioms actual_periodic_condition
#print axioms actual_antiperiodic_compensation
#print axioms actual_branch_shift
#print axioms true_letter_parity
#print axioms letter_shift
end AdS5CFT4.SUSY.IndexHolonomy
