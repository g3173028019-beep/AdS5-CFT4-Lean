import AdS5CFT4.Protected.S5LightPolarizationBerry
/-! The second chart and actual homogeneous operator transition of
the projective polarization line. The nonzero color state exists
at both chart origins, and its genuine transition weight is p. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Packet.LightBerry
open MvPolynomial Finset RoundFive
open AdS5CFT4.Protected.SingleParticle (projectedSingle projected_homogeneous)
open Complex
open scoped Classical ComplexConjugate

def polAlt(w:ℂ):Six:=![w,I*w,1,I,0,0]
lemma alt_null(w:ℂ):scalar (polAlt w) (polAlt w)=0:=by
 unfold scalar polAlt
 simp [Fin.sum_univ_succ]
 ring_nf
 simp [Complex.I_sq]
lemma actual_polarization_transition {w:ℂ}(h:w≠0):pol w=w • polAlt w⁻¹:=by
 ext i
 fin_cases i <;> simp [pol,polAlt,Pi.smul_apply,h] <;>field_simp [h]

lemma weighted_hom_scale {E J:Type*}[Fintype E][Fintype J]
 (F:Poly E)(p:ℕ)(hF:F.IsHomogeneous p)(a:J→ℂ)(c:ℂ):
 weightedLift (c • a) F=c^p • weightedLift a F:=by
 apply MvPolynomial.funext;intro z
 rw [weighted_eval,smul_eq_C_mul,map_mul,eval_C,weighted_eval]
 have E:(fun e:E=>∑i:J,(c • a) i*z (i,e))=c • (fun e:E=>∑i:J,a i*z (i,e)):=by
    funext e;simp [Pi.smul_apply,mul_assoc,mul_sum]
 rw [E,hF.eval_smul]

/-- The literal homogeneous multicolor operator has the expected
degree-p transition on this projective line (no determinant N). -/
theorem actual_state_transition(N p:ℕ){w:ℂ}(h:w≠0):
 state N p w=w^p • weightedLift (polAlt w⁻¹) (projectedSingle N p):=by
 unfold state
 rw [actual_polarization_transition h,weighted_hom_scale _ p (projected_homogeneous N p)]

#print axioms alt_null
#print axioms actual_state_transition
end AdS5CFT4.Protected.S5Packet.LightBerry
