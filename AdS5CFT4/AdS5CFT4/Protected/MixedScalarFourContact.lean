import AdS5CFT4.Protected.MixedProcaFourContact
import AdS5CFT4.Protected.MixedKKScalarEquation
/-! The independent local (2,p) scalar inverse, paired with the second
actual scalar source. Its full four-point integral has the same
positive absolutely integrable base density as the massive vector
reduction. No appeal to a Mellin-pole ansatz or Green uniqueness. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.Bulk
open Real MeasureTheory Witten Witten.Contact Witten.Contact.Four
open Witten.VectorExchange.Mixed
open scoped Topology
def scalarExchangeDensity(n:ℕ)(a b c e:Witten.E4)(X:Point 4):ℝ:=X.1^(-(5:ℝ))*
 (Extreme.leg 2 c X.1 X.2)*(Extreme.leg ((n:ℝ)+2) e X.1 X.2)*reduced ((n:ℝ)+2) a b X.1 X.2
lemma direct_density(n:ℕ)(a b c e:Witten.E4){X:Point 4}(hz:0<X.1):
 scalarExchangeDensity n a b c e X=(4*((n:ℝ)+1)*dist a b^2)⁻¹*base n a b c e X:=by
 unfold scalarExchangeDensity reduced Extreme.leg Extreme.bulk base
 simp only [←Four.Derivative.kpow hz,show (n:ℝ)+2-1=(n:ℝ)+1 by ring]
 have H:(n:ℝ)+1=(n+1:ℕ):=by push_cast;rfl
 have J:(n:ℝ)+2=(n+2:ℕ):=by push_cast;rfl
 rw [H,J]
 simp only [Kraw,rpow_two,rpow_one,rpow_natCast]
 ring
theorem actual_scalar_exchange(n:ℕ){a b c e:Witten.E4}(h:separated a b c e):
 Integrable (scalarExchangeDensity n a b c e) (halfSpace 4) ∧
 (∫ X,scalarExchangeDensity n a b c e X ∂halfSpace 4)=
 (4*((n:ℝ)+1)*dist a b^2)⁻¹*(∫ X,base n a b c e X ∂halfSpace 4):=by
 have F:scalarExchangeDensity n a b c e =ᵐ[halfSpace 4] fun X=>(4*((n:ℝ)+1)*dist a b^2)⁻¹*base n a b c e X:=Four.Derivative.positive_height.mono (fun X hz=>direct_density n a b c e hz)
 refine ⟨((base_L1 n h).const_mul _).congr F.symm,?_⟩
 rw [integral_congr_ae F,integral_const_mul]
end AdS5CFT4.Protected.MixedExchange.Bulk
#print axioms AdS5CFT4.Protected.MixedExchange.Bulk.actual_scalar_exchange
