import AdS5CFT4.Protected.MixedExchangeMellinPole
import AdS5CFT4.Protected.MixedExchangeProjective
import AdS5CFT4.Protected.MixedKKOriginalVertices

/-! Kinematic physical normalization of the selected mixed scalar pole.
The actual chiral source/response dictionary includes the BF k=2
logarithmic leg. The specified labelled cubic coupling is g with unit
kinetic fields. The measured position cubic coefficient, not an assumed
pole table, fixes the relation between the unit cubic squared and this
particular Mellin residue. Existing independently evaluated LMRS
normalized angular sewing supplies its selected physical factor. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange
open Real Set Filter AdS5CFT4.Protected.Witten.Contact
open AdS5CFT4.Protected.ChiralKK
open scoped Topology

lemma mixed_cubic_coefficient(m:ℕ):contactCoefficient (AdS5CFT4.Protected.MixedExchange.mixedCharges m).data=
 π^2/(2*((charge m:ℝ)-1)^2):=by
 rw [contact_in_gamma]
 unfold spaceGamma AdS5CFT4.Protected.MixedExchange.mixedCharges Charges.k₁ Charges.k₂ Charges.k₃ Charges.m charge
 push_cast;norm_num [Gamma_one]
 have E:Gamma ((m:ℝ)+1+1)=((m:ℝ)+1)*Gamma ((m:ℝ)+1):=Gamma_add_one (show (m:ℝ)+1≠0 by positivity)
 rw [show (m:ℝ)+2=(m:ℝ)+1+1 by ring,E]
 field_simp [(Gamma_pos_of_pos (show 0<(m:ℝ)+1 by positivity)).ne',show (m:ℝ)+1≠0 by positivity]
 ring_nf
 rw [show (1:ℝ)+m=(m:ℝ)+1 by ring,show (2:ℝ)+m=(m:ℝ)+1+1 by ring,E];ring

def unitCubicSq(g:ℝ)(m:ℕ):ℝ:=
 (g*source 2*(source (charge m))^2*contactCoefficient (AdS5CFT4.Protected.MixedExchange.mixedCharges m).data)^2/
 (response 2*(response (charge m))^2)
def unitPole(g:ℝ)(m:ℕ)(s:ℝ):ℝ:=g^2*(source 2*source (charge m))^2/(response 2*response (charge m))*barePole (charge m:ℝ) s
lemma unitCubic_read(g:ℝ)(m:ℕ):unitCubicSq g m=g^2/(32*π^2*((charge m:ℝ)-1)^2):=by
 have hp:2≤charge m:=by unfold charge;omega
 have P:0<(charge m:ℝ)-1:=sub_pos.mpr (charge_gt m)
 unfold unitCubicSq;rw [mixed_cubic_coefficient,leg_response (by decide:2≤(2:ℕ)),leg_response hp]
 norm_num only [Nat.cast_ofNat,show (2:ℝ)-1=1 by norm_num,div_one]
 field_simp [pi_ne_zero,(positive_source hp).ne',(positive_source (by decide:2≤(2:ℕ))).ne',P.ne'] <;>ring
lemma unitPole_read(g:ℝ)(m:ℕ)(s:ℝ)(hs:1<s):unitPole g m s=g^2/(32*π^2*Gamma (charge m:ℝ)*(s-1)):=by
 have hp:2≤charge m:=by unfold charge;omega
 have P:0<(charge m:ℝ)-1:=sub_pos.mpr (charge_gt m)
 unfold unitPole barePole;rw [leg_response (by decide:2≤(2:ℕ)),leg_response hp]
 norm_num only [Nat.cast_ofNat,show (2:ℝ)-1=1 by norm_num,div_one]
 field_simp [pi_ne_zero,(positive_source hp).ne',(positive_source (by decide:2≤(2:ℕ))).ne',P.ne',
   (Gamma_pos_of_pos (lt_trans zero_lt_one (charge_gt m))).ne',(sub_pos.mpr hs).ne'] <;>ring

theorem actual_unit_mixed_residue(g:ℝ)(m:ℕ):Tendsto (fun s:ℝ=>(s-1)*unitPole g m s) (𝓝[>] 1)
 (𝓝 (unitCubicSq g m*((charge m:ℝ)-1)^2/Gamma (charge m:ℝ))) :=by
 have H:∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),(s-1)*unitPole g m s=g^2/(32*π^2*Gamma (charge m:ℝ)):=by
  filter_upwards [self_mem_nhdsWithin] with s hs
  have Hs:1<s:=hs
  rw [unitPole_read g m s Hs];field_simp [(sub_pos.mpr Hs).ne',pi_ne_zero,(Gamma_pos_of_pos (lt_trans zero_lt_one (charge_gt m))).ne']
 have E:unitCubicSq g m*((charge m:ℝ)-1)^2/Gamma (charge m:ℝ)=g^2/(32*π^2*Gamma (charge m:ℝ)):=by
  rw [unitCubic_read];field_simp [pi_ne_zero,(sub_pos.mpr (charge_gt m)).ne',(Gamma_pos_of_pos (lt_trans zero_lt_one (charge_gt m))).ne']
 rw [E];exact tendsto_const_nhds.congr' (H.mono fun _ h=>h.symm)

/-- The separately measured normalized LMRS cubic tensor and its true
inverse angular metric, when this selected exchange channel is sewn,
are to be multiplied by the kinematic residue ratio just derived. -/
def sewnResidue(N m:ℕ)(u v w z:RoundFive.Six):ℂ:=
 ((((charge m:ℝ)-1)^2/Gamma (charge m:ℝ)):ℂ)*AdS5CFT4.Protected.MixedExchange.sewn N m u v w z

theorem physical_selected_residue{N:ℕ}(hN:0<N)(m:ℕ):
 sewnResidue N m AdS5CFT4.Protected.MixedExchange.em AdS5CFT4.Protected.MixedExchange.ep AdS5CFT4.Protected.MixedExchange.ep AdS5CFT4.Protected.MixedExchange.em=
 ((((charge m:ℝ)-1)^2/Gamma (charge m:ℝ)):ℂ)*(4*((m:ℂ)+2)/(((m:ℂ)+3)*(N:ℂ)^2)):=by
 unfold sewnResidue;rw [AdS5CFT4.Protected.MixedExchange.selected_factor hN]
#print axioms actual_unit_mixed_residue
#print axioms physical_selected_residue
end AdS5CFT4.Protected.Witten.MixedExchange
