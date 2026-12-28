import AdS5CFT4.Protected.IIBInternalScalarMass
import AdS5CFT4.Protected.IIBThreeFormHarmonicJets
/-! The C4∧G3∧conj G3 quadratic term for the internal-two-form scalar
mode. In the electric background it uses precisely the (1,5) component
of G∧conj G. For a real signed internal curl eigenvalue, the actual
component becomes a derivative of |φ|², not a second kinetic term.
It may be integrated by parts into the RR mass and a boundary term.
The overall CS coefficient is fixed independently by IIB; this checks
the wedge and derivative structure relevant to the kinetic normalization. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset Complex AdS5CFT4.Moduli.IIB
open scoped BigOperators ComplexConjugate
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
lemma top_signs:∀u:Idx,∀J:Slot,J.card=2→
 RR.shuffle (join {u} J) (join ∅ Jᶜ)=sort5 J Jᶜ ∧
 RR.shuffle (join ∅ Jᶜ) (join {u} J)= -sort5 J Jᶜ:=by decide +kernel
set_option maxRecDepth 6000 in
lemma sort_equal:∀J:Slot,J.card=2→sort5 J Jᶜ=signS Jᶜ:=by decide +kernel
def topMixed(G:Field10)(x:ProductChart)(u:Idx):ℂ:=∑J:Slot,if J.card=2 then
 (RR.shuffle (join {u} J) (join ∅ Jᶜ):ℂ)*G x {u} J*conj (G x ∅ Jᶜ)+
 (RR.shuffle (join ∅ Jᶜ) (join {u} J):ℂ)*G x ∅ Jᶜ*conj (G x {u} J) else 0
lemma curl_component{b:ℝ}(hb:b≠0)(mu:ℝ)(W D:Coeff)(J:Slot)(hj:J.card=2)
 (h:starS b 3 D J=Complex.I*(mu:ℂ)*W J):
 (sort5 J Jᶜ:ℂ)*D Jᶜ=Complex.I*(mu:ℂ)*(b:ℂ)*W J:=by
 have B:hScale b 3=1/b:=by unfold hScale;field_simp [hb]
 unfold starS at h
 rw [B] at h
 rw [sort_equal J hj]
 have H:(b:ℂ)≠0:=by exact_mod_cast hb
 push_cast at h
 field_simp [H] at h
 linear_combination h
lemma curl_top_pair{b:ℝ}(hb:b≠0)(mu:ℝ)(W D:Coeff)(J:Slot)(hj:J.card=2)
 (h:starS b 3 D J=Complex.I*(mu:ℂ)*W J)(p q:ℂ):
 (sort5 J Jᶜ:ℂ)*(q*W J)*conj (p*D Jᶜ)-
 (sort5 J Jᶜ:ℂ)*(p*D Jᶜ)*conj (q*W J)=
 -(Complex.I*(mu:ℂ)*(b:ℂ))*(normSq (W J):ℂ)*(q*conj p+p*conj q):=by
 have E:=curl_component hb mu W D J hj h
 have F:=congrArg (fun z:ℂ=>conj z) E
 simp only [map_mul,map_intCast,conj_I,conj_ofReal] at F
 simp only [map_mul]
 calc _= (q*conj p)*W J*((sort5 J Jᶜ:ℂ)*conj (D Jᶜ))-
          (p*conj q)*conj (W J)*((sort5 J Jᶜ:ℂ)*D Jᶜ):=by ring
      _=_:=by rw [F,E,normSq_eq_conj_mul_self];ring
lemma scalar_derivative(phi:Chart→ℂ)(x:Chart)(u:Idx):
 d5 (scalarForm phi) x {u}=partDeriv phi x u:=by
 unfold d5 scalarForm yField before
 simp [Finset.filter_singleton]
lemma pd_bar_product(phi:Chart→ℂ)(x:Chart)(u:Idx)(h:DifferentiableAt ℝ phi x):
 partDeriv (fun y=>phi y*conj (phi y)) x u=
 partDeriv phi x u*conj (phi x)+phi x*conj (partDeriv phi x u):=by
 have H:DifferentiableAt ℝ (fun y=>conj (phi y)) x:=Complex.conjCLE.differentiableAt.comp x h
 have E:partDeriv (fun y=>conj (phi y)) x u=conj (partDeriv phi x u):=by
   unfold partDeriv
   change fderiv ℝ ((Complex.conjCLE:ℂ→L[ℝ]ℂ)∘phi) x (basis u)=_
   rw [((Complex.conjCLE:ℂ→L[ℝ]ℂ).hasFDerivAt.comp x h.hasFDerivAt).fderiv]
   rfl
 rw [pd_mul phi (fun y=>conj (phi y)) x u h H,E]
 ring
/-- Actual electric-top RR component of original G=d(φW), with the
conjugate form in the original complex Chern–Simons density. -/
theorem original_mixed_boundary(L mu:ℝ)(phi:Chart→ℂ)(W:Field)(x:ProductChart)(u:Idx)
 (hb:sScale L x.2≠0)(hφ:DifferentiableAt ℝ phi x.1)(hW:smoothAt W x.2)
 (mode:∀J:Slot,J.card=2→starFieldS L 3 (d5 W) x.2 J=Complex.I*(mu:ℂ)*W x.2 J):
 topMixed (d10 (productField 0 2 (scalarForm phi) W)) x u=
 -(Complex.I*(mu:ℂ)*(sScale L x.2:ℂ))*(∑J:Slot,if J.card=2 then (normSq (W x.2 J):ℂ) else 0)*
  partDeriv (fun y=>phi y*conj (phi y)) x.1 u:=by
 unfold topMixed
 simp_rw [internal_potential phi W x _ _ hφ hW]
 rw [pd_bar_product _ _ _ hφ]
 have E(J:Slot)(h:J.card=2):
  internalG phi W x {u} J=partDeriv phi x.1 u*W x.2 J ∧
  internalG phi W x ∅ Jᶜ=phi x.1*d5 W x.2 Jᶜ:=by
   constructor
   · simp [internalG,productField,h,scalar_derivative]
   · simp [internalG,productField,h,card_compl,scalarForm,yField]
 rw [Finset.mul_sum,Finset.sum_mul]
 apply sum_congr rfl;intro J _
 by_cases h:J.card=2
 · rw [if_pos h,if_pos h,(top_signs u J h).1,(top_signs u J h).2,(E J h).1,(E J h).2]
   push_cast
   rw [neg_mul,neg_mul,←sub_eq_add_neg]
   exact curl_top_pair hb mu (W x.2) (d5 W x.2) J h (mode J h) _ _
 · simp [h]
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.original_mixed_boundary
