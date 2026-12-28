import AdS5CFT4.Protected.EqualScalarExchangeContact
/-! Integrate the actual finite scalar response against the second
external equal pair. Exact finite contact recurrence and genuine
absolute convergence, at all admitted integer weights and separated
positions. These statements use the regular KG solution; equality
to arbitrary Green convolution still needs the physical class
identification. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
open Real Witten Witten.Contact MeasureTheory Filter
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open scoped Topology

def localOuter(s d r:ℕ)(a b c e:E4)(P:Point 4):ℝ:=
 outer r c e P*response s a b d P.1 P.2
def diagram(s d r:ℕ)(a b c e:E4):ℝ:=∫P,localOuter s d r a b c e P ∂halfSpace 4

lemma base_density(s r:ℕ)(hs:0<s)(hr:2≤r)(a b c e:E4):
 localOuter s 0 r a b c e=ᵐ[halfSpace 4]
 (fun P=>(denominator s a b)⁻¹*Four.Unequal.density (weights s r hs hr) a b c e P):=by
 filter_upwards [Four.Derivative.positive_height] with P hz
 unfold localOuter
 rw [contact_read _ _ _ _ _ _ _ _ _ hz]
 unfold response
 ring

lemma step_density(s d r:ℕ)(hs:0<s)(hr:2≤r)(a b c e:E4):
 localOuter s (d+1) r a b c e=ᵐ[halfSpace 4]
 (fun P=>(denominator (s+d+1) a b)⁻¹*
 (Four.Unequal.density (weights (s+d+1) r (by omega) hr) a b c e P+
  (massSq (s+d+1)-massSq s)*localOuter s d r a b c e P)):=by
 filter_upwards [Four.Derivative.positive_height] with P hz
 unfold localOuter
 rw [contact_read _ _ _ _ _ _ _ _ _ hz]
 simp only [response]
 ring

theorem actual_diagram_integrable{s r:ℕ}(hs:0<s)(hr:2≤r)(d:ℕ){a b c e:E4}(h:Four.separated a b c e):
 Integrable (localOuter s d r a b c e) (halfSpace 4):=by
 induction d with
 | zero=>exact ((contact_L1 hs hr h).const_mul _).congr (base_density s r hs hr a b c e).symm
 | succ d ih=>
   exact (((contact_L1 (show 0<s+d+1 by omega) hr h).add (ih.const_mul _)).const_mul _).congr
    (step_density s d r hs hr a b c e).symm

theorem actual_base_contact{s r:ℕ}(hs:0<s)(hr:2≤r)(a b c e:E4):
 diagram s 0 r a b c e=(denominator s a b)⁻¹*Dfun (weights s r hs hr) a b c e:=by
 unfold diagram Four.Unequal.Dfun
 rw [integral_congr_ae (base_density s r hs hr a b c e),integral_const_mul]

theorem actual_step_contact{s r:ℕ}(hs:0<s)(hr:2≤r)(d:ℕ){a b c e:E4}(h:Four.separated a b c e):
 diagram s (d+1) r a b c e=
 (denominator (s+d+1) a b)⁻¹*
 (Four.Unequal.Dfun (weights (s+d+1) r (by omega) hr) a b c e+
  (massSq (s+d+1)-massSq s)*diagram s d r a b c e):=by
 unfold diagram Four.Unequal.Dfun
 rw [integral_congr_ae (step_density s d r hs hr a b c e),integral_const_mul,integral_add
  (contact_L1 (by omega) hr h) ((actual_diagram_integrable hs hr d h).const_mul _),integral_const_mul]

#print axioms actual_diagram_integrable
#print axioms actual_base_contact
#print axioms actual_step_contact
end AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
