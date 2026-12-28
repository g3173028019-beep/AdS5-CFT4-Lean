import AdS5CFT4.Protected.EqualScalarExchangeKG
import AdS5CFT4.Protected.BalancedScalarExchangeBulk
import AdS5CFT4.Protected.BFWeightedBulk33
/-! Independent measured Green convolution cross-checks of the
general regular finite recurrence. The balanced highest exchanged
dimension at ANY positive s is the original unit Newton/AdS5
convolution, and the next BF33 term is independently the genuine
weighted Newton integral. No general arbitrary-source Green
identity is inferred solely from these checks. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
open Real Witten Witten.Contact MeasureTheory
open AdS5CFT4.Protected.Witten.MixedExchange.Balanced (source)

theorem true_balanced_green{s:ℕ}(hs:0<s){a b:E4}(hab:a≠b)(X:E4){z:ℝ}(hz:0<z):
 Integrable (fun P:Point 4=>green (2*s-2) z P.1 X P.2*source ((s:ℝ)+1) ((s:ℝ)+1) a b P) (halfSpace 4) ∧
 (∫P:Point 4,green (2*s-2) z P.1 X P.2*source ((s:ℝ)+1) ((s:ℝ)+1) a b P ∂halfSpace 4)=response s a b 0 z X:=by
 have S:0<(s:ℝ):=by exact_mod_cast hs
 have D:charge (2*s-2)=2*s:=by unfold charge;omega
 have C:((s:ℝ)+1)+((s:ℝ)+1)=(charge (2*s-2):ℝ)+2:=by rw [D];push_cast;ring
 have H:=Balanced.actual_green (2*s-2) (by linarith :1<(s:ℝ)+1) (by linarith :1<(s:ℝ)+1) C hz X hab
 refine ⟨H.1,?_⟩
 rw [H.2]
 unfold Balanced.reduced response denominator tracePair
 simp only [add_sub_cancel_right,inv_eq_one_div]
 ring

theorem true_BF33_green{a b:E4}(hab:a≠b)(X:E4){z:ℝ}(hz:0<z):
 Integrable (fun P:Point 4=>green 0 z P.1 X P.2*source 3 3 a b P) (halfSpace 4) ∧
 (∫P:Point 4,green 0 z P.1 X P.2*source 3 3 a b P ∂halfSpace 4)=response 1 a b 1 z X:=by
 have H:=BFWeighted.actual_green33 hz X hab
 refine ⟨H.1,?_⟩
 rw [H.2]
 simp [response,denominator,massSq,tracePair,BFWeighted.reduced33]
 field_simp [(dist_pos.mpr hab).ne']
 ring

#print axioms true_balanced_green
#print axioms true_BF33_green
end AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
