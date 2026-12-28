import AdS5CFT4.Protected.UnequalMixedTransform
import AdS5CFT4.Protected.MixedExchangeMellinPole

/-! Actual mixed scalar Green in the same physical (2,p,2,p)
chart as the previously checked Proca and FP exchange.
No use of formal crossing invariance of a hypothetical Mellin
integral; the literal external point permutation is made in
the already measured bulk diagram. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Mixed
open Real MeasureTheory Set Filter Mellin
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.MixedExchange (charge diagram shiftedDensity actual_two_vertex)
open AdS5CFT4.Protected.Witten.VectorExchange.Mixed.MellinRead

lemma permuted_separated{a b c e:E4}(h:separated a b c e):separated c a e b:=
 ⟨h.2.1.symm,h.2.2.2.2.2,h.2.2.2.1.symm,h.2.2.1,h.1,h.2.2.2.2.1.symm⟩
lemma actual_permuted_base(n:ℕ)(a b c e:E4)(X:Point 4):
 shiftedDensity (charge n:ℝ) c a e b X=density (baseWeights n) a b c e X:=by
 unfold shiftedDensity density baseWeights charge
 simp only [Nat.cast_add,Nat.cast_ofNat,show (n:ℝ)+2-1=(n:ℝ)+1 by ring]
 ring
def scalarDiagram(n:ℕ)(a b c e:E4):ℝ:=diagram n c a e b
theorem actual_scalar_position(n:ℕ){a b c e:E4}(h:separated a b c e):
 let s:=orderedSix h
 scalarDiagram n a b c e=externalScale (raised (baseWeights n) .ab) s*
 (amplitudeScale (baseWeights n)/(4*((n:ℝ)+1))*profile (baseWeights n) s.crossU s.crossV):=by
 dsimp only
 rw [scalarDiagram,(actual_two_vertex n (permuted_separated h)).2]
 simp_rw [actual_permuted_base]
 change (4*((charge n:ℝ)-1)*dist a b^2)⁻¹*Dfun (baseWeights n) a b c e=_
 rw [actual_unequal_profile _ h (actual_base_L1 n h),←external_lowered]
 have E:dist a b^2=(orderedSix h).ab:=rfl
 rw [E]
 unfold charge;push_cast
 rw [show (n:ℝ)+2-1=(n:ℝ)+1 by ring]
 simp only [div_eq_mul_inv,mul_inv_rev];ring

def scalarProfile(n:ℕ)(U V:ℝ):ℝ:=amplitudeScale (baseWeights n)/(4*((n:ℝ)+1))*profile (baseWeights n) U V
def scalarAmplitude(q:PhysicalStrip):ℝ:=C0 q.p/(2*(q.p-1)*(q.p-q.s))
lemma amp_base(q:PhysicalStrip):mellinConstant (baseStrip q).w=C0 q.p:=by
 rw [coeff_matches]
 have H:=c_base (p:=q.p) q.p_ge
 change coeff 1 ((q.n:ℝ)+1) 2 ((q.n:ℝ)+2)=_
 have D:(q.n:ℝ)+1=q.p-1:=by unfold PhysicalStrip.p;ring
 rw [D];exact H

theorem actual_scalar_transform(q:PhysicalStrip):
 Integrable (weighted (baseStrip q) (scalarProfile q.n)) pairs ∧
 (∫uv,weighted (baseStrip q) (scalarProfile q.n) uv ∂pairs)=fullGamma q*scalarAmplitude q:=by
 have E(uv:Pair):weighted (baseStrip q) (scalarProfile q.n) uv=
  (amplitudeScale (baseStrip q).w/(4*(q.p-1)))*weighted (baseStrip q) (profile (baseStrip q).w) uv:=by
  unfold weighted scalarProfile
  have H:(baseStrip q).w=baseWeights q.n:=rfl
  rw [H]
  have P:q.p-1=(q.n:ℝ)+1:=by unfold PhysicalStrip.p;ring
  rw [P];ring
 constructor
 · exact ((weighted_profile_L1 (baseStrip q)).const_mul _).congr (Eventually.of_forall fun uv=>(E uv).symm)
 · simp_rw [E];rw [integral_const_mul]
   change amplitudeScale (baseStrip q).w/(4*(q.p-1))*transform (baseStrip q)=_
   rw [show amplitudeScale (baseStrip q).w/(4*(q.p-1))*transform (baseStrip q)=
     (amplitudeScale (baseStrip q).w*transform (baseStrip q))/(4*(q.p-1)) by ring,actual_unequal_mellin_coefficient,amp_base]
   unfold fullGamma scalarAmplitude
   rw [actual_gamma_raised,(actual_physical_slots q).1]
   unfold dab
   field_simp [show q.p-1≠0 by linarith [q.p_ge],show q.p-q.s≠0 by linarith [q.hs']] <;>ring
#print axioms actual_scalar_position
#print axioms actual_scalar_transform
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Mixed
