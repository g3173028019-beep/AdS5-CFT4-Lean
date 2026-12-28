import AdS5CFT4.SUSY.ThermalSourceGaugeRead
import AdS5CFT4.SUSY.ThermalLehmannEuclideanInverse
/-! Actual Euclidean two-plus-three-point source tomography on the selected
nonresonant spectrum, with the stated hotter-reference regularity.
The diagonal unitary ambiguity is also a true invariance of the measured
correlators, not an artifact of the proof. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalSourceTomography
open Real Complex Filter Set
open scoped Topology ComplexConjugate
open ThermalTriple (reference AnalyticData)

def hotData(S:Spectrum)(A:Operator S)(b:ℝ)(hb:0<b)(L:b<S.beta)
    (R:reference S.energy b A.matrix):ThermalTriple.AnalyticData where
  base:=threeData S A
  hot:=b
  hot_pos:=hb
  hot_lt:=L
  hotA:=R
  hotB:=R
  hotC:=R

theorem actual_euclidean_tomography(S:Spectrum)(A B:Operator S)
    (b:ℝ)(hb:0<b)(L:b<S.beta)
    (RA:reference S.energy b A.matrix)(RB:reference S.energy b B.matrix)
    (E2:∀s:ℝ,0<s→s<S.beta→
      ThermalLehmann.correlator (twoData S A) (ThermalLehmann.euclideanTime s)=
      ThermalLehmann.correlator (twoData S B) (ThermalLehmann.euclideanTime s))
    (E3:∀x y:ℝ,0<x→x<(S.beta-b)/12→0<y→y<(S.beta-b)/12→
      ThermalTriple.complexCorrelation (threeData S A) (ThermalTriple.euclidean x) (ThermalTriple.euclidean y)=
      ThermalTriple.complexCorrelation (threeData S B) (ThermalTriple.euclidean x) (ThermalTriple.euclidean y)):
    ∃!u:ℕ→ℂ,u 0=1∧(∀i,‖u i‖=1)∧
      ∀i j,B.matrix i j=conj (u i)*A.matrix i j*u j:=by
  have P:=ThermalLehmann.actual_euclidean_gap_unique (twoData S A) (twoData S B) rfl E2
  let d:=hotData S A b hb L RA
  let e:=hotData S B b hb L RB
  have T:=ThermalTriple.actual_two_euclidean_gap_inverse d e ((S.beta-b)/12)
    (by linarith) (by rfl) (by rfl) rfl E3
  exact actual_reconstruction S A B ⟨P,T.2.2⟩

lemma unit_conj_prod(u:ℕ→ℂ)(U:∀i,‖u i‖=1)(i:ℕ):conj (u i)*u i=1:=by
  rw [mul_comm,Complex.mul_conj',U]
  norm_num

theorem actual_phase_pair_invariance(S:Spectrum)(A B:Operator S)(u:ℕ→ℂ)
    (U:∀i,‖u i‖=1)(G:∀i j,B.matrix i j=conj (u i)*A.matrix i j*u j):
    ThermalLehmann.correlator (twoData S A)=ThermalLehmann.correlator (twoData S B):=by
  have M(i j:ℕ):‖B.matrix i j‖=‖A.matrix i j‖:=by
    rw [G,norm_mul,norm_mul,Complex.norm_conj,U,U,one_mul,mul_one]
  funext z
  unfold ThermalLehmann.correlator
  apply tsum_congr
  intro p
  unfold ThermalLehmann.cell ThermalLehmann.weight ThermalLehmann.strength
  change ((Real.exp (-S.beta*S.energy p.1)*‖A.matrix p.1 p.2‖^2/partition S:ℝ):ℂ)*
    Complex.exp (ThermalLehmann.phase (twoData S A) p z)=
    ((Real.exp (-S.beta*S.energy p.1)*‖B.matrix p.1 p.2‖^2/partition S:ℝ):ℂ)*
    Complex.exp (ThermalLehmann.phase (twoData S A) p z)
  rw [M]

theorem actual_phase_triple_invariance(S:Spectrum)(A B:Operator S)(u:ℕ→ℂ)
    (U:∀i,‖u i‖=1)(G:∀i j,B.matrix i j=conj (u i)*A.matrix i j*u j):
    ThermalTriple.complexCorrelation (threeData S A)=ThermalTriple.complexCorrelation (threeData S B):=by
  have M(i j k:ℕ):B.matrix i j*B.matrix j k*B.matrix k i=A.matrix i j*A.matrix j k*A.matrix k i:=by
    rw [G,G,G]
    calc
      _=(conj (u i)*u i)*(conj (u j)*u j)*(conj (u k)*u k)*
        (A.matrix i j*A.matrix j k*A.matrix k i):=by ring
      _=_:=by simp only [unit_conj_prod u U,one_mul]
  funext z w
  unfold ThermalTriple.complexCorrelation
  apply tsum_congr
  intro p
  unfold ThermalTriple.complexCell
  rw [ThermalTriple.actual_weight_read,ThermalTriple.actual_weight_read]
  change ((Real.exp (-(S.beta/3)*(S.energy p.1+S.energy p.2.1+S.energy p.2.2)):ℂ)*
    (A.matrix p.1 p.2.1*A.matrix p.2.1 p.2.2*A.matrix p.2.2 p.1)/(partition S:ℂ))*
    ThermalTriple.complexPhase (ThermalTriple.gap1 (threeData S A) p) z*
    ThermalTriple.complexPhase (ThermalTriple.gap2 (threeData S A) p) w=_
  have X:=M p.1 p.2.1 p.2.2
  rw [←X]
  rfl

#print axioms actual_euclidean_tomography
#print axioms actual_phase_pair_invariance
#print axioms actual_phase_triple_invariance
end AdS5CFT4.SUSY.ThermalSourceTomography
