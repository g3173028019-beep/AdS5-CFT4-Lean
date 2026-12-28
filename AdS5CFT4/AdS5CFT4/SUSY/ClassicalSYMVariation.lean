import AdS5CFT4.SUSY.ClassicalSYMBilinear

/-! Actual two variations of the flat ten-dimensional
supersymmetric Yang-Mills connection and gaugino, over any
complex color module. Spinor parameters are ordinary commuting
coefficients of odd supercharges, so their bracket on fields is
the symmetric sum. The conventional common phase has been
absorbed in the real-adjoint bilinear. The curvature convention
is F_{ij} with lower indices; Γ_i=η_ii Γ^i. We derive the
gauge-field supercharge closure, not closure on the gaugino or
the complete interacting action. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin
variable {X:Type*}[AddCommGroup X][Module ℂ X]

def lowerGamma(i:I10):M32:=sig10 i • g10 i

def deltaGauge(ε:V32)(ψ:S32→X)(i:I10):X:=
 ∑s:S32,(ε ᵥ* (chargeC*lowerGamma i)) s • ψ s

def deltaGaugino(ε:V32)(F:I10→I10→X)(s:S32):X:=
 ∑j:I10,∑k:I10,((1/2:ℂ)*((g10 j*g10 k) *ᵥ ε) s) • F j k

def oddBracket(ε η:V32)(F:I10→I10→X)(i:I10):X:=
 deltaGauge ε (deltaGaugino η F) i+deltaGauge η (deltaGaugino ε F) i

lemma rowBilinear(ε η:V32)(i j k:I10):
 (ε ᵥ* (chargeC*lowerGamma i)) ⬝ᵥ ((g10 j*g10 k) *ᵥ η)=
 sig10 i*bil ε η (chargeC*g10 i*g10 j*g10 k):=by
 rw [←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]
 change bil ε η ((chargeC*lowerGamma i)*(g10 j*g10 k))=_
 rw [lowerGamma,mul_smul_comm,smul_mul_assoc,←mul_assoc,bil_smul]
lemma actual_delta(ε η:V32)(F:I10→I10→X)(i:I10):
 deltaGauge ε (deltaGaugino η F) i=
 ∑j:I10,∑k:I10,((1/2:ℂ)*sig10 i*bil ε η (chargeC*g10 i*g10 j*g10 k)) • F j k:=by
 unfold deltaGauge deltaGaugino
 simp only [Finset.smul_sum,smul_smul]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j hj
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro k hk
 rw [←Finset.sum_smul]
 have E:(∑s:S32,(ε ᵥ* (chargeC*lowerGamma i)) s*
       ((1/2:ℂ)*((g10 j*g10 k) *ᵥ η) s))=
       (1/2:ℂ)*((ε ᵥ* (chargeC*lowerGamma i)) ⬝ᵥ ((g10 j*g10 k) *ᵥ η)):=by
  unfold dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs;ring
 rw [E,rowBilinear]
 apply congrArg (fun z:ℂ=>z • F j k)
 ring

def velocity(ε η:V32)(j:I10):ℂ:= -2*vectorBil ε η j

lemma sig_sq(i:I10):sig10 i*sig10 i=1:=by
 by_cases h:i=Sum.inl 0 <;>simp [sig10,h]

lemma double_term(ε η:V32)(F:I10→I10→X)
 (sk:∀j k,F j k= -F k j)(diag:∀j,F j j=0)(i j k:I10):
 ((1/2:ℂ)*sig10 i*(bil ε η (chargeC*g10 i*g10 j*g10 k)+
    bil η ε (chargeC*g10 i*g10 j*g10 k))) • F j k=
 (if i=j then vectorBil ε η k • F j k else 0)+
 (if i=k then vectorBil ε η j • F k j else 0):=by
 rw [triple_symm]
 by_cases E:j=k
 · subst k;simp [diag]
 · by_cases A:i=j
   · subst j
     have Z:sig10 i*sig10 i=1:=sig_sq i
     simp [metric,E]
     rw [show (2:ℂ)⁻¹*sig10 i*(2*sig10 i*vectorBil ε η k)=vectorBil ε η k by
       calc
        _=(sig10 i*sig10 i)*vectorBil ε η k:=by ring
        _=_:=by rw [Z,one_mul]]
   · by_cases B:i=k
     · subst k
       have Z:sig10 i*sig10 i=1:=sig_sq i
       simp [metric,A,Ne.symm A]
       rw [show (2:ℂ)⁻¹*sig10 i*(2*sig10 i*vectorBil ε η j)=vectorBil ε η j by
         calc
          _=(sig10 i*sig10 i)*vectorBil ε η j:=by ring
          _=_:=by rw [Z,one_mul]]
       rw [sk j i,smul_neg,neg_neg]
     · simp [metric,A,B,E]

theorem gauge_field_closes(ε η:V32)(F:I10→I10→X)
 (sk:∀j k,F j k= -F k j)(diag:∀j,F j j=0)(i:I10):
 oddBracket ε η F i=∑j:I10,velocity ε η j • F j i:=by
 classical
 unfold oddBracket
 rw [actual_delta,actual_delta,←Finset.sum_add_distrib]
 simp_rw [←Finset.sum_add_distrib,←add_smul,←mul_add,double_term ε η F sk diag]
 simp only [Finset.sum_add_distrib]
 have H:(∑j:I10,∑k:I10,if i=j then vectorBil ε η k • F j k else 0)=
     ∑k:I10,vectorBil ε η k • F i k:=by
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro k hk
   simp
 have J:(∑j:I10,∑k:I10,if i=k then vectorBil ε η j • F k j else 0)=
     ∑j:I10,vectorBil ε η j • F i j:=by
   apply Finset.sum_congr rfl
   intro j hj
   simp
 rw [H,J,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro j hj
 rw [sk i j,velocity]
 simp only [smul_neg,←neg_smul,←add_smul]
 apply congrArg (fun z:ℂ=>z • F j i)
 ring

#print axioms actual_delta
#print axioms gauge_field_closes
end AdS5CFT4.SUSY.ClassicalSYM
