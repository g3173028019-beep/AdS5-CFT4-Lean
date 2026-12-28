import AdS5CFT4.SUSY.ClassicalSYMFermionPair
import AdS5CFT4.SUSY.ClassicalSYMReduction

/-! Classical gaugino bilinear density, including the adjoint Yukawa
term under the same four-plus-six label reduction. The odd fields
have ordinary degree-one exterior entries; no replacement by
commuting components occurs. The exact first variation with an
ordinary even scalar t leaves the actual Dirac-Euler pairing
plus a boundary jet, without claiming full Fierz/quantum SUSY. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin
variable {R:Type*}[CommRing R][Algebra ℂ R]{V:Type*}[AddCommGroup V][Module R V]{N:ℕ}
abbrev FermionJet(N:ℕ)(V:Type*):=I10→OddSpin N V

def covJet(B:AdS5CFT4.Gauge.Bosons N R)(ψ:OddSpin N V)(d:FermionJet N V)(i:I10):OddSpin N V:=
 d i+adjointOdd (B (labelEquiv i)) ψ
def half(R:Type*)[CommRing R][Algebra ℂ R]:R:=algebraMap ℂ R (1/2:ℂ)
lemma half_twice:half R+half R=1:=by
 unfold half
 rw [←map_add]
 norm_num

lemma kinetic_left_add(i:I10)(X Y Z:OddSpin N V):
 kineticPair (R:=R) i (X+Y) Z=kineticPair (R:=R) i X Z+kineticPair (R:=R) i Y Z:=spinPair_add_left _ _ _ _
lemma kinetic_right_add(i:I10)(X Y Z:OddSpin N V):
 kineticPair (R:=R) i X (Y+Z)=kineticPair (R:=R) i X Y+kineticPair (R:=R) i X Z:=spinPair_add_right _ _ _ _
lemma kinetic_left_smul(c:R)(i:I10)(X Y:OddSpin N V):
 kineticPair (R:=R) i (c • X) Y=c • kineticPair (R:=R) i X Y:=spinPair_smul_left c (kineticCoeff R i) X Y
lemma kinetic_right_smul(c:R)(i:I10)(X Y:OddSpin N V):
 kineticPair (R:=R) i X (c • Y)=c • kineticPair (R:=R) i X Y:=spinPair_smul_right c (kineticCoeff R i) X Y

def density(B:AdS5CFT4.Gauge.Bosons N R)(ψ:OddSpin N V)(d:FermionJet N V):Grass R V:=
 half R • ∑i:I10,kineticPair (R:=R) i ψ (covJet B ψ d i)

def boundaryJet(ψ χ:OddSpin N V)(d h:FermionJet N V):Grass R V:=
 ∑i:I10,(kineticPair (R:=R) i (d i) χ+kineticPair (R:=R) i ψ (h i))
def eulerPair(B:AdS5CFT4.Gauge.Bosons N R)(ψ χ:OddSpin N V)(d:FermionJet N V):Grass R V:=
 ∑i:I10,kineticPair (R:=R) i χ (covJet B ψ d i)
def linearPart(B:AdS5CFT4.Gauge.Bosons N R)(ψ χ:OddSpin N V)(d h:FermionJet N V):Grass R V:=
 half R • ∑i:I10,(kineticPair (R:=R) i χ (covJet B ψ d i)+kineticPair (R:=R) i ψ (covJet B χ h i))

lemma covJet_linear(B:AdS5CFT4.Gauge.Bosons N R)(ψ χ:OddSpin N V)(d h:FermionJet N V)(t:R)(i:I10):
 covJet B (ψ+t • χ) (d+t • h) i=covJet B ψ d i+t • covJet B χ h i:=by
 unfold covJet
 simp only [Pi.add_apply,Pi.smul_apply,adjoint_add,adjoint_smul,smul_add]
 abel

theorem exact_variation(B:AdS5CFT4.Gauge.Bosons N R)(ψ χ:OddSpin N V)(d h:FermionJet N V)(t:R):
 density B (ψ+t • χ) (d+t • h)=density B ψ d+t • linearPart B ψ χ d h+t^2 • density B χ h:=by
 unfold density linearPart
 simp only [covJet_linear,kinetic_left_add,kinetic_right_add,kinetic_left_smul,kinetic_right_smul,
   Finset.sum_add_distrib,←Finset.smul_sum,smul_add,smul_smul,pow_two]
 module

lemma cov_pair_boundary(B:AdS5CFT4.Gauge.Bosons N R)(ψ χ:OddSpin N V)(d h:FermionJet N V)(i:I10):
 kineticPair (R:=R) i (covJet B ψ d i) χ+kineticPair (R:=R) i ψ (covJet B χ h i)=
 kineticPair (R:=R) i (d i) χ+kineticPair (R:=R) i ψ (h i):=by
 simp only [covJet,kinetic_left_add,kinetic_right_add]
 have E:kineticPair (R:=R) i (adjointOdd (B (labelEquiv i)) ψ) χ+
     kineticPair (R:=R) i ψ (adjointOdd (B (labelEquiv i)) χ)=0:=
    spin_adj_cancel (kineticCoeff R i) _ _ _
 rw [show kineticPair (R:=R) i (d i) χ+kineticPair (R:=R) i (adjointOdd (B (labelEquiv i)) ψ) χ+
      (kineticPair (R:=R) i ψ (h i)+kineticPair (R:=R) i ψ (adjointOdd (B (labelEquiv i)) χ))=
      kineticPair (R:=R) i (d i) χ+kineticPair (R:=R) i ψ (h i)+
      (kineticPair (R:=R) i (adjointOdd (B (labelEquiv i)) ψ) χ+
      kineticPair (R:=R) i ψ (adjointOdd (B (labelEquiv i)) χ)) by abel,E,add_zero]

theorem actual_first_variation(B:AdS5CFT4.Gauge.Bosons N R)(ψ χ:OddSpin N V)(d h:FermionJet N V):
 linearPart B ψ χ d h=eulerPair B ψ χ d+half R • boundaryJet ψ χ d h:=by
 have E(i:I10):kineticPair (R:=R) i χ (covJet B ψ d i)+kineticPair (R:=R) i ψ (covJet B χ h i)=
  kineticPair (R:=R) i χ (covJet B ψ d i)+kineticPair (R:=R) i χ (covJet B ψ d i)+
    (kineticPair (R:=R) i (d i) χ+kineticPair (R:=R) i ψ (h i)):=by
  have H:=cov_pair_boundary B ψ χ d h i
  rw [kinetic_antisymmetric (R:=R) i χ (covJet B ψ d i)] at H
  rw [←H];abel
 unfold linearPart eulerPair boundaryJet
 simp_rw [E,Finset.sum_add_distrib,smul_add,←add_smul,half_twice,one_smul]

def dirac(B:AdS5CFT4.Gauge.Bosons N R)(ψ:OddSpin N V)(d:FermionJet N V):OddSpin N V:=
 ∑i:I10,spinAct (spinGamma R i) (covJet B ψ d i)

def spinPairRight(A:SpinMat R)(X:OddSpin N V):OddSpin N V→+Grass R V where
 toFun Y:=spinPair A X Y
 map_zero':=by simp [spinPair,oddTrace,oddEmbed]
 map_add' Y Z:=spinPair_add_right A X Y Z

theorem actual_euler_dirac(B:AdS5CFT4.Gauge.Bosons N R)(ψ χ:OddSpin N V)(d:FermionJet N V):
 eulerPair B ψ χ d=spinPair (spinCharge R) χ (dirac B ψ d):=by
 unfold eulerPair dirac
 change (∑i:I10,kineticPair (R:=R) i χ (covJet B ψ d i))=
    (spinPairRight (spinCharge R) χ) (∑i:I10,spinAct (spinGamma R i) (covJet B ψ d i))
 rw [map_sum]
 apply Finset.sum_congr rfl
 intro i hi
 exact actual_dirac_pair i χ (covJet B ψ d i)

#print axioms exact_variation
#print axioms actual_first_variation
#print axioms actual_euler_dirac
end AdS5CFT4.SUSY.ClassicalSYM
