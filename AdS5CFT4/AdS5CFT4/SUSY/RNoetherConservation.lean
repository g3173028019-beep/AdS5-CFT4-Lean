import AdS5CFT4.SUSY.RNoetherScalarCurrent
import AdS5CFT4.SUSY.RNoetherFermionSource
import AdS5CFT4.SUSY.RNoetherYukawaVariation
import AdS5CFT4.SUSY.ClassicalSYMFermionJet
/-! Classical R-current: actual scalar derivative from the
matrix-field first variation, actual Grassmann fermion
derivative with Yukawa source, and their conditional
on-shell cancellation. The scalar stationarity input is
the literal normalized Euler pair for arbitrary scalar
variations, not the asserted current conservation.
This coefficientwise point-evaluated identity does not
construct the entire arbitrary Grassmann-even field algebra. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.RNoether
open IIBSpin AdS5CFT4.Gauge MWAction

section Derivative
variable {R:Type*}[CommRing R][Algebra ℂ R]{K:Type*}{N:ℕ}
def rCurrentCoeff(a b:ScalarLabel)(μ:Space):SpinMat R:=
 (chargeC*g10 (extIndex μ)*spinRotation a b).map (algebraMap ℂ R)
def oddRCurrent(a b:ScalarLabel)(ψ:OddSpin N (CoeffOdd R K))(μ:Space):Grass R (CoeffOdd R K):=
 -(half R • spinPair (rCurrentCoeff a b μ) ψ ψ)

theorem actual_read_current_derivative(p:Chart R)(B:Bosons N R)(a b:ScalarLabel)
 (ψ:OddSpin N (CoeffOdd R K))(u v:K)(μ:Space)
 (const:∀ν (z:ℂ),p.partialD ν (algebraMap ℂ R z)=0):
 p.partialD μ (read2 u v (oddRCurrent a b ψ μ))=
 -(half R*read2 u v
   (spinPair (rCurrentCoeff a b μ) (covJet B ψ (reducedJet p ψ) (extIndex μ)) ψ+
    spinPair (rCurrentCoeff a b μ) ψ (covJet B ψ (reducedJet p ψ) (extIndex μ)))):=by
 have H:=spin_read_product p μ u v (rCurrentCoeff (R:=R) a b μ)
   (fun i j=>const μ _) ψ ψ
 unfold oddRCurrent
 rw [map_neg,map_smul,smul_eq_mul,map_neg,p.leibniz]
 have E:p.partialD μ (half R)=0:=const μ _
 rw [E,zero_mul,zero_add,H]
 have J:covJet B ψ (reducedJet p ψ) (extIndex μ)=jetSpin p μ ψ+adjointOdd (B (.inl μ)) ψ:=by
  unfold covJet reducedJet extIndex;simp
 rw [J,spinPair_add_left,spinPair_add_right]
 have C:=spin_adj_cancel (rCurrentCoeff (R:=R) a b μ) (B (.inl μ)) ψ ψ
 have C':read2 u v (spinPair (rCurrentCoeff (R:=R) a b μ) (adjointOdd (B (.inl μ)) ψ) ψ)+
    read2 u v (spinPair (rCurrentCoeff (R:=R) a b μ) ψ (adjointOdd (B (.inl μ)) ψ))=0:=by
   rw [←map_add,C,map_zero]
 simp only [map_add]
 rw [show read2 u v (spinPair (rCurrentCoeff (R:=R) a b μ) (jetSpin p μ ψ) ψ)+
     read2 u v (spinPair (rCurrentCoeff (R:=R) a b μ) (adjointOdd (B (.inl μ)) ψ) ψ)+
     (read2 u v (spinPair (rCurrentCoeff (R:=R) a b μ) ψ (jetSpin p μ ψ))+
      read2 u v (spinPair (rCurrentCoeff (R:=R) a b μ) ψ (adjointOdd (B (.inl μ)) ψ)))=
    (read2 u v (spinPair (rCurrentCoeff (R:=R) a b μ) (jetSpin p μ ψ) ψ)+
     read2 u v (spinPair (rCurrentCoeff (R:=R) a b μ) ψ (jetSpin p μ ψ)))+
    (read2 u v (spinPair (rCurrentCoeff (R:=R) a b μ) (adjointOdd (B (.inl μ)) ψ) ψ)+
     read2 u v (spinPair (rCurrentCoeff (R:=R) a b μ) ψ (adjointOdd (B (.inl μ)) ψ))) by abel]
 rw [C',add_zero]
end Derivative

section Source
variable {R:Type*}[CommRing R][Algebra ℂ R]{V:Type*}[AddCommGroup V][Module ℂ V]{N:ℕ}
def evaluatedFields(B:Bosons N R)(ev:R→+*ℂ):Bosons N ℂ:=fun i=>(B i).map ev
def scalarEulerStationary(p:Chart R)(B:Bosons N R)(ev:R→+*ℂ)(ψ:OddSpin N V):Prop:=
 ∀A:Bosons N R,(∀μ:Space,A (.inl μ)=0)→
 -(algebraMap ℂ (Grass ℂ V) (ev (Gauge.bulk p (kR R) rWeight B A)))-
 (1/2:ℂ) • (∑i:I10,kineticPair (R:=ℂ) i ψ (adjointOdd ((A (labelEquiv i)).map ev) ψ))=0

lemma rot_evaluated(a b:ScalarLabel)(B:Bosons N R)(ev:R→+*ℂ)(i:Label):
 (rot a b B i).map ev=rot a b (evaluatedFields B ev) i:=by
 unfold rot evaluatedFields
 split_ifs <;> simp [Matrix.map_apply,Matrix.map_neg]
 
theorem actual_scalar_Euler_source(p:Chart R)(B:Bosons N R)(ev:R→+*ℂ)(ψ:OddSpin N V)
 (a b:ScalarLabel)(h:a≠b)(eom:scalarEulerStationary p B ev ψ):
 algebraMap ℂ (Grass ℂ V) (ev (Gauge.bulk p (kR R) rWeight B (rot a b B)))=
 -(1/2:ℂ) • rSource a b (fun j=>evaluatedFields B ev (.inr j)) ψ:=by
 have H:=eom (rot a b B) (fun μ=>by simp [rot])
 simp_rw [rot_evaluated] at H
 rw [actual_yukawa_rotation_sum (evaluatedFields B ev) ψ a b h] at H
 have E:-(algebraMap ℂ (Grass ℂ V) (ev (Gauge.bulk p (kR R) rWeight B (rot a b B)))) =
   (1/2:ℂ) • rSource a b (fun j=>evaluatedFields B ev (.inr j)) ψ:=sub_eq_zero.mp H
 simpa only [neg_smul] using (neg_eq_iff_eq_neg.mp E)

theorem actual_total_R_conservation(p:Chart R)(B:Bosons N R)(ev:R→+*ℂ)(ψ:OddSpin N V)
 (a b:ScalarLabel)(h:a≠b)(D:FermionJet N V)
 (scalarEom:scalarEulerStationary p B ev ψ)(fermionEom:oddJetDirac D=0)
 (internal:∀j,D (intIndex j)=adjointOdd (evaluatedFields B ev (.inr j)) ψ):
 algebraMap ℂ (Grass ℂ V) (ev (∑μ:Space,p.partialD μ (scalarCurrent p B a b μ)))+
  fermionCurrentDiv a b ψ D=0:=by
 rw [actual_scalar_current_Euler p B a b h,actual_scalar_Euler_source p B ev ψ a b h scalarEom,
     actual_fermion_R_source a b h (fun j=>evaluatedFields B ev (.inr j)) ψ D fermionEom internal]
 module
end Source
#print axioms actual_read_current_derivative
#print axioms actual_scalar_Euler_source
#print axioms actual_total_R_conservation
end AdS5CFT4.SUSY.ClassicalSYM.RNoether
