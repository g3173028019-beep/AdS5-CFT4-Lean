import AdS5CFT4.Protected.MixedBFEqualPairMellin
import AdS5CFT4.Protected.MixedBFEqualPairAngular
import AdS5CFT4.Protected.MixedExchangeOPE

/-! Equal-pair normalized scalar exchange, with two independently
normalized protected vertices sharing the same BF s₂ kinetic leg.
The physical S-pole residue is normalized with 2−S (rather than
δ_AB−1 of the earlier crossed-channel check), so a factor 2 is
essential. Real labelled couplings g₁,g₂, no sign ambiguities from
inserting a square root of a squared cubic coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22
open Real Set Filter AdS5CFT4.Protected.ChiralKK
open AdS5CFT4.Protected.Witten.MixedExchange (mixed_cubic_coefficient)
open AdS5CFT4.Protected.Witten.MixedExchange (charge charge_gt)
open AdS5CFT4.Protected.MixedExchange (mixedCharges)
open scoped Topology

def normalizedCubicProduct(g h:ℝ)(n:ℕ):ℝ:=
 (g*h*(source 2)^4*(source (charge n))^2*
 contactCoefficient (mixedCharges 0).data*contactCoefficient (mixedCharges n).data)/
 ((response 2)^2*response (charge n))

def normalizedAmplitude(g h:ℝ)(n:ℕ)(S:ℝ):ℝ:=
 g*h*(source 2)^2*(source (charge n))^2/(response 2*response (charge n))*bareAmplitude (charge n:ℝ) S

lemma response_product(n:ℕ):response 2*response (charge n)=
 4*π^4*(source 2)^2*(source (charge n))^2/((charge n:ℝ)-1):=by
 have hp:2≤charge n:=by unfold charge;omega
 rw [leg_response (by decide:2≤(2:ℕ)),leg_response hp]
 norm_num;ring

theorem actual_cubic_product(g h:ℝ)(n:ℕ):
 normalizedCubicProduct g h n=g*h/(32*π^2*((charge n:ℝ)-1)):=by
 have hp:2≤charge n:=by unfold charge;omega
 have H:0<(charge n:ℝ)-1:=sub_pos.mpr (charge_gt n)
 unfold normalizedCubicProduct
 rw [mixed_cubic_coefficient 0,mixed_cubic_coefficient n,leg_response (by decide:2≤(2:ℕ)),leg_response hp]
 norm_num only [charge,zero_add,Nat.cast_ofNat,show (2:ℝ)-1=1 by norm_num,one_pow,mul_one,div_one]
 have P:0<(n:ℝ)+2-1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
 have E:0<source 2:=positive_source (by decide:2≤(2:ℕ))
 have F:0<source (n+2):=positive_source (by omega)
 field_simp [pi_ne_zero,E.ne',F.ne',P.ne'] <;>ring

theorem normalized_read(g h:ℝ)(n:ℕ){S:ℝ}(hS:S<2):
 normalizedAmplitude g h n S=g*h/(16*π^2*Gamma (charge n:ℝ)*(2-S)):=by
 have hp:2≤charge n:=by unfold charge;omega
 have H:0<(charge n:ℝ)-1:=sub_pos.mpr (charge_gt n)
 unfold normalizedAmplitude bareAmplitude
 rw [response_product]
 field_simp [pi_ne_zero,H.ne',(positive_source hp).ne',(positive_source (by decide:2≤(2:ℕ))).ne',
   (Gamma_pos_of_pos (lt_trans zero_lt_one (charge_gt n))).ne',show 2-S≠0 by linarith] <;>ring

theorem actual_normalized_residue(g h:ℝ)(n:ℕ):Tendsto
 (fun S:ℝ=>(2-S)*normalizedAmplitude g h n S) (𝓝[<] 2)
 (𝓝 (normalizedCubicProduct g h n*(2*((charge n:ℝ)-1)/Gamma (charge n:ℝ)))):=by
 have E:(normalizedCubicProduct g h n*(2*((charge n:ℝ)-1)/Gamma (charge n:ℝ)))=g*h/(16*π^2*Gamma (charge n:ℝ)):=by
  rw [actual_cubic_product]
  field_simp [pi_ne_zero,(sub_pos.mpr (charge_gt n)).ne',(Gamma_pos_of_pos (lt_trans zero_lt_one (charge_gt n))).ne'] <;>ring
 rw [E];apply tendsto_const_nhds.congr'
 filter_upwards [self_mem_nhdsWithin] with S hS
 change S<2 at hS
 rw [normalized_read _ _ _ hS]
 field_simp [pi_ne_zero,(Gamma_pos_of_pos (lt_trans zero_lt_one (charge_gt n))).ne',show 2-S≠0 by linarith]

def physicalResidue(N n:ℕ)(a b c e:RoundFive.Six):ℂ:=
 ((2*((charge n:ℝ)-1)/Gamma (charge n:ℝ)):ℂ)*AdS5CFT4.Protected.MixedExchange.EqualPair.sewn N n a b c e

theorem selected_residue{N:ℕ}(hN:0<N)(n:ℕ):
 physicalResidue N n AdS5CFT4.Protected.MixedExchange.em AdS5CFT4.Protected.MixedExchange.ep
 AdS5CFT4.Protected.MixedExchange.ep AdS5CFT4.Protected.MixedExchange.em=
 ((2*((charge n:ℝ)-1)/Gamma (charge n:ℝ)):ℂ)*(4*((n:ℂ)+2)/(3*(N:ℂ)^2)):=by
 rw [physicalResidue,AdS5CFT4.Protected.MixedExchange.EqualPair.selected_equal_pair hN]
#print axioms actual_normalized_residue
#print axioms selected_residue
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22
