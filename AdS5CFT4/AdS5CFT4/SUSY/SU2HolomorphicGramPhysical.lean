import AdS5CFT4.SUSY.SU2HolomorphicGramHighest
import AdS5CFT4.SUSY.SU2HolomorphicHighestPhysical
import AdS5CFT4.SUSY.SU2HolomorphicDetPhysical

/-! Explicit gauge-invariant original trace highest
states at SU(2), with all principal-minor and determinant
powers. The entire family is read in the genuine physical
matrix chart and has its actual normal-ordered one-loop
energy. These are not merely postulated highest weights;
they come from the true traceful Fock polynomials and the
traceless projector. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open AdS5CFT4.Perturbative MvPolynomial Finset Matrix
open scoped BigOperators

def pairTrace(i j:Fin 3):Ambient (Fin 3):=
  (HolomorphicFterm.letter (ι:=Fin 2) i*HolomorphicFterm.letter j).trace

lemma actual_pair_trace(i j:Fin 3):
    pauliRead (pairTrace i j)=C (2:ℂ)*gramEntry i j:=by
  unfold pairTrace Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,HolomorphicFterm.letter,map_sum,map_mul,read_X]
  norm_num [pauli,gramEntry,Fin.sum_univ_two,Fin.sum_univ_three,map_mul,map_neg,map_ofNat]
  ring_nf
  rw [←map_pow,Complex.I_sq,map_neg,map_one]
  ring

def rawGramOne:Ambient (Fin 3):=C (1/2:ℂ)*pairTrace 0 0
def rawGramTwo:Ambient (Fin 3):=
  C (1/4:ℂ)*(pairTrace 0 0*pairTrace 1 1-pairTrace 0 1^2)
def rawDet:Ambient (Fin 3):=C ((4*Complex.I)⁻¹)*cubicTrace

lemma read_rawGramOne:pauliRead rawGramOne=gramOne:=by
  unfold rawGramOne gramOne
  rw [map_mul,actual_pair_trace]
  rw [show pauliRead (C (1/2:ℂ):Ambient (Fin 3))=C (1/2:ℂ) by simp [pauliRead,substitute]]
  change C (1/2:ℂ)*(C (2:ℂ)*gramEntry 0 0)=_
  rw [←mul_assoc,←map_mul]
  norm_num

lemma read_rawGramTwo:pauliRead rawGramTwo=gramTwo:=by
  unfold rawGramTwo gramTwo
  simp only [map_mul,map_sub,map_pow,actual_pair_trace]
  rw [show pauliRead (C (1/4:ℂ):Ambient (Fin 3))=C (1/4:ℂ) by simp [pauliRead,substitute]]
  change C (1/4:ℂ)*(C (2:ℂ)*gramEntry 0 0*(C (2:ℂ)*gramEntry 1 1)-
    (C (2:ℂ)*gramEntry 0 1)^2)=_
  have H:C (1/4:ℂ)*(C (2:ℂ):Three)^2=1:=by
    rw [←map_pow,←map_mul]
    norm_num
  calc
    _=C (1/4:ℂ)*(C (2:ℂ))^2*(gramEntry 0 0*gramEntry 1 1-gramEntry 0 1^2):=by ring
    _=_:=by rw [H,one_mul]

lemma read_rawDet:pauliRead rawDet=determinantState:=by
  unfold rawDet
  rw [map_mul,actual_cubic_trace_read]
  rw [show pauliRead (C ((4*Complex.I)⁻¹):Ambient (Fin 3))=C ((4*Complex.I)⁻¹) by simp [pauliRead,substitute]]
  change C ((4*Complex.I)⁻¹)*(C (4*Complex.I)*determinantState)=_
  rw [←mul_assoc,←map_mul,inv_mul_cancel₀ (by simp),map_one,one_mul]

def rawHighest(a b c:ℕ):Ambient (Fin 3):=rawGramOne^a*rawGramTwo^b*rawDet^c

theorem actual_raw_highest_project(a b c:ℕ):
    HolomorphicTraceless.P (rawHighest a b c)=pauliEmbed (highestState a b c):=by
  rw [←actual_embed_read_projection]
  simp [rawHighest,highestState,read_rawGramOne,read_rawGramTwo,read_rawDet]

def towerEnergy(a b c:ℕ):ℕ:=4*b*(2*a+2*b+4*c+1)+2*c*(4*a+3*c+3)

lemma true_highest_energy(a b c:ℕ):
    highestEnergy (trueWeight a b c)=(towerEnergy a b c:ℂ):=by
  unfold highestEnergy totalWeight casimirWeight trueWeight towerEnergy
  norm_num
  push_cast
  ring

theorem physical_gram_det_tower(a b c:ℕ):
    HolomorphicFterm.H (HolomorphicTraceless.P (rawHighest a b c))=
      C (towerEnergy a b c:ℂ)*HolomorphicTraceless.P (rawHighest a b c):=by
  rw [actual_raw_highest_project,actual_highest_physical _ _ (true_highest a b c),
    true_highest_energy]

theorem physical_gram_det_nonzero(a b c:ℕ):
    HolomorphicTraceless.P (rawHighest a b c)≠0:=by
  rw [actual_raw_highest_project]
  exact actual_highest_nonzero _ (true_highest_nonzero a b c)

theorem physical_energy_zero_iff(a b c:ℕ):
    towerEnergy a b c=0↔b=0∧c=0:=by
  unfold towerEnergy
  constructor
  · intro H
    have Hb:4*b*(2*a+2*b+4*c+1)=0:=by omega
    have Hc:2*c*(4*a+3*c+3)=0:=by omega
    exact ⟨by have Q:=mul_eq_zero.mp Hb;omega,by have Q:=mul_eq_zero.mp Hc;omega⟩
  · rintro ⟨rfl,rfl⟩
    simp

#print axioms actual_pair_trace
#print axioms actual_raw_highest_project
#print axioms physical_gram_det_tower
#print axioms physical_gram_det_nonzero
#print axioms physical_energy_zero_iff
end AdS5CFT4.SUSY.SU2Holomorphic
