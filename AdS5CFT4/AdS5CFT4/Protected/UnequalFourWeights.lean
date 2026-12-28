import AdS5CFT4.Protected.MixedExchangeMellinShape
import AdS5CFT4.Protected.MixedExchangeFourDensity

/-! Reusable four-point contact mathematics for unequal positive
external weights. This is intended to remove the real-transform
premise in the earlier actual mixed vector and tensor exchange
contact reductions. Actual absolute L1 of the original bulk density
is retained as an explicit input of the transformation theorem;
all selected marked densities already have independent L1 proofs.
No complex contour or arbitrary Euclidean position analytic extension. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open Real MeasureTheory Set Filter
open Mellin

structure Weights where
 a:ℝ
 b:ℝ
 c:ℝ
 e:ℝ
 ha:0<a
 hb:0<b
 hc:0<c
 he:0<e
 tsum:4<a+b+c+e
namespace Weights
def D(w:Weights):ℝ:=(w.a+w.b+w.c+w.e)/2
lemma hD(w:Weights):2<w.D:=by unfold D;linarith [w.tsum]
def gammaNorm(w:Weights):ℝ:=Gamma w.a*Gamma w.b*Gamma w.c*Gamma w.e
lemma gammaNorm_pos(w:Weights):0<w.gammaNorm:=mul_pos (mul_pos (mul_pos (Gamma_pos_of_pos w.ha) (Gamma_pos_of_pos w.hb)) (Gamma_pos_of_pos w.hc)) (Gamma_pos_of_pos w.he)
end Weights

def density(w:Weights)(a b c e:E4)(P:Point 4):ℝ:=P.1^(-(5:ℝ))*Kraw w.a P.1 P.2 a*Kraw w.b P.1 P.2 b*Kraw w.c P.1 P.2 c*Kraw w.e P.1 P.2 e
def Dfun(w:Weights)(a b c e:E4):ℝ:=∫P,density w a b c e P ∂halfSpace 4
lemma density_pos(w:Weights)(a b c e:E4){P:Point 4}(hz:0<P.1):0<density w a b c e P:=by unfold density Kraw;positivity
lemma Dfun_pos(w:Weights)(a b c e:E4)(h:Integrable (density w a b c e) (halfSpace 4)):0<Dfun w a b c e:=by
 let Y:=Four.Derivative.positive_height.mono (fun P hz=>density_pos w a b c e hz)
 unfold Dfun
 apply (integral_pos_iff_support_of_nonneg_ae (Y.mono fun _ h=>h.le) h).mpr
 have F:Function.support (density w a b c e)=ᵐ[halfSpace 4] univ:=Y.mono (fun _ h=>by simp [Function.mem_support,h.ne'])
 rw [measure_congr F];exact Measure.measure_univ_pos.mpr AdS5CFT4.Protected.Witten.MixedExchange.halfSpace_nonzero

end AdS5CFT4.Protected.Witten.Contact.Four.Unequal
