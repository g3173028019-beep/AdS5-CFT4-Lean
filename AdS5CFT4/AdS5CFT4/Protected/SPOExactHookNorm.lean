import AdS5CFT4.Protected.SPOYoungHookLabels
import AdS5CFT4.Protected.SPOExactYoungRiesz

/-! The exact finite-N Gaussian single-particle norm is now a sum
over genuine one-hole fermionic states, with the original measured
factorial weights, not a character or planar assumption. -/
noncomputable section
namespace AdS5CFT4.Protected.SPOExact
open Finset
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSingleFlavorFixedSector (Labels)
open AdS4CFT3.D4FluxActualSchurSignedPowerTransition
open AdS5CFT4.Moduli.LLM.Edge (field metric metric_ratio upWeight)
open AdS5CFT4.Moduli.LLM.Radial (contentNorm content_ratio vac_nz)
open AdS5CFT4.Protected.SingleParticle
open scoped Classical ComplexConjugate

lemma hook_contentNorm{N J:ℕ}(a:Holes N J):
 contentNorm (hookYoung a)=(((a.val.val+J).factorial:ℂ)/a.val.val.factorial):=by
 rw [←content_ratio,hookYoung,shift_fill,metric_ratio,zero_fill,Complex.ofReal_mul,
   mul_div_cancel_left₀ _ (vac_nz N)]
 simp [upWeight,ground,Complex.ofReal_div]

lemma content_conj{N:ℕ}(m:GNO N):conj (contentNorm m)=contentNorm m:=by
 unfold contentNorm
 simp

lemma actual_spectral_term{N J:ℕ}(hN:J≤N)(hJ:0<J)(m:Labels N J):
 conj (value N J (field m.val)/contentNorm m.val)*value N J (field m.val)=
 (if IsHook m.val J then 1 else 0)/contentNorm m.val:=by
 rw [map_div₀,content_conj,div_mul_eq_mul_div,actual_root_support hN hJ m.val m.property]

def holeInverseNorm(N J:ℕ):ℂ:= ∑a:Holes N J,(a.val.val.factorial:ℂ)/(a.val.val+J).factorial

theorem young_to_hook_norm{N J:ℕ}(hN:J≤N)(hJ:0<J):
 youngInverseNorm N J=holeInverseNorm N J:=by
 unfold holeInverseNorm youngInverseNorm
 symm
 apply Fintype.sum_of_injective (@hookLabel N J) (hookLabel_injective N J)
 · intro m hm
   rw [actual_spectral_term hN hJ,if_neg (fun H=>hm ((hookLabel_range m).mp H)),zero_div]
 · intro a
   rw [actual_spectral_term hN hJ]
   change _=(if IsHook (hookYoung a) J then 1 else 0)/contentNorm (hookYoung a)
   rw [if_pos ⟨a.val.val,hook_at a⟩,hook_contentNorm,one_div,inv_div]

theorem monic_exact_hook_norm{N J:ℕ}(hN:J≤N)(hJ:0<J):
 Gaussian.inner (projectedSingle N J) (projectedSingle N J)=(J:ℂ)^2/holeInverseNorm N J:=by
 rw [monic_exact_spectral_norm hN hJ,young_to_hook_norm hN hJ]

#print axioms hook_contentNorm
#print axioms young_to_hook_norm
#print axioms monic_exact_hook_norm
end AdS5CFT4.Protected.SPOExact
