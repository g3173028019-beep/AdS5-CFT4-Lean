import AdS5CFT4.Protected.UnequalFourMellinBeta

/-! Fully measured unequal-weight real D-function Mellin coefficient.
The actual six Gamma arguments obey the four original Δ_i row sums,
and every Gamma is positive in the strict convergence strip. The
position-space normalization follows from the already checked original
Schwinger, projective and positive cross-ratio calibration. This closes
the real transform premise used by the actual marked mixed-vector and
mixed-tensor exchange computations; no complex inverse contour claimed. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open Real MeasureTheory Set Filter

lemma actual_slot_rows(b:RealStrip):
 b.h+b.l+b.t=b.w.a ∧ b.h+b.j+b.s=b.w.b ∧ b.l+b.j+b.k=b.w.c ∧ b.t+b.s+b.k=b.w.e:=by
 unfold RealStrip.h RealStrip.l RealStrip.j RealStrip.k Weights.D
 exact ⟨by ring,by ring,by ring,by ring⟩
def gammaSix(b:RealStrip):ℝ:=Gamma b.s*Gamma b.t*Gamma b.k*Gamma b.h*Gamma b.j*Gamma b.l
lemma gammaSix_pos(b:RealStrip):0<gammaSix b:=by
 unfold gammaSix
 have A:=Gamma_pos_of_pos b.hs;have B:=Gamma_pos_of_pos b.ht;have C:=Gamma_pos_of_pos b.k_pos
 have D:=Gamma_pos_of_pos b.h_pos;have E:=Gamma_pos_of_pos b.j_pos;have F:=Gamma_pos_of_pos b.l_pos
 positivity

theorem actual_gamma_product(b:RealStrip):coeff2 b*coeff3 b=gammaSix b/Gamma b.w.D:=by
 unfold coeff2 coeff3 gammaSix beta
 rw [show b.t+(b.w.D-b.t)=b.w.D by ring,show b.s+b.pairH=b.w.D-b.t by unfold RealStrip.pairH;ring,
   ←b.pairH_eq,←b.xB_eq,←b.zA_eq]
 field_simp [(Gamma_pos_of_pos b.outer_pos).ne',(Gamma_pos_of_pos b.pairH_pos).ne',(Gamma_pos_of_pos b.xB_pos).ne',
   (Gamma_pos_of_pos b.zA_pos).ne',(Gamma_pos_of_pos (show 0<b.w.D by linarith [b.w.hD])).ne'] <;>ring

theorem actual_weight_L1(b:RealStrip):Integrable (Function.uncurry (weightsU b)) (triples.prod pairs):=by
 have E:(fun a=>∫uv,weightsU b a uv ∂pairs)=ᵐ[triples] fun a=>coeff2 b*residualU b a.2.2 a.1 a.2.1:=cone_ae.mono (fun _ h=>actual_weighted_pair b h)
 apply positive_fubini
 · unfold Function.uncurry weightsU shape Mellin.Q;fun_prop
 · filter_upwards [cone_ae] with a ha
   filter_upwards [uvPositive] with uv huv
   obtain ⟨hU,hV⟩:=huv
   have h1:0<a.1:=ha.1;have h2:0<a.2.1:=ha.2.1;have h3:0<a.2.2:=ha.2.2
   unfold weightsU shape Mellin.Q;positivity
 · filter_upwards [E,cone_ae] with a E' ha
   have h1:0<a.1:=ha.1;have h2:0<a.2.1:=ha.2.1;have h3:0<a.2.2:=ha.2.2
   rw [E'];apply mul_pos (coeff2_pos b);unfold residualU Mellin.P;positivity
 · rw [integral_congr_ae E,integral_const_mul,actual_triple_residual];exact mul_pos (coeff2_pos b) (coeff3_pos b)

def transform(b:RealStrip):ℝ:=∫uv:Pair,uv.1^(b.s-1)*uv.2^(b.t-1)*profile b.w uv.1 uv.2 ∂pairs

theorem actual_unequal_transform(b:RealStrip):transform b=gammaSix b/Gamma b.w.D:=by
 have E(uv:Pair):uv.1^(b.s-1)*uv.2^(b.t-1)*profile b.w uv.1 uv.2=∫a,weightsU b a uv ∂triples:=by
  unfold profile weightsU;rw [←integral_const_mul]
 unfold transform;simp_rw [E]
 rw [←integral_integral_swap (actual_weight_L1 b),integral_congr_ae (cone_ae.mono fun _ h=>actual_weighted_pair b h),
    integral_const_mul,actual_triple_residual,actual_gamma_product]

def mellinConstant(w:Weights):ℝ:=π^2*Gamma (w.D-2)/(2*w.gammaNorm)
theorem actual_unequal_mellin_coefficient(b:RealStrip):amplitudeScale b.w*transform b=mellinConstant b.w*gammaSix b:=by
 rw [actual_unequal_transform];unfold amplitudeScale mellinConstant
 field_simp [(Gamma_pos_of_pos (show 0<b.w.D by linarith [b.w.hD])).ne'] <;>ring
#print axioms actual_slot_rows
#print axioms actual_weight_L1
#print axioms actual_unequal_transform
#print axioms actual_unequal_mellin_coefficient
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal
