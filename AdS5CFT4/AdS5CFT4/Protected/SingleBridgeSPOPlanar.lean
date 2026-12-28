import AdS5CFT4.Protected.SingleBridgeAllSPO
import AdS5CFT4.Protected.CubicShortRaisePlanarDictionary

/-! All fixed incoming charges s,p≥2, outgoing t=s+p−2.
 The exact finite-N monic single-bridge coefficient tends to
 sqrt(s p t)/N. The matching LMRS expression comes from the
 separate measured AdS₅ and S⁵ integrals, not from inserting
 the finite-N Wick result into a guessed coupling. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Real Filter
open AdS5CFT4.Protected.SingleParticle.PlanarMonic (actual_fixed_charge_monic_limit)
open AdS5CFT4.Protected.ChiralKK AdS5CFT4.Protected.RoundFive AdS5CFT4.Protected.Witten.Contact
open AdS5CFT4.Protected.Nonextremal334 (t334 u334 v334 actual_polar_nulls actual_polar_pairs)
open scoped Classical Topology ComplexConjugate

lemma allBridge_rank_balance(s p N:ℕ)(hs:2≤s)(hp:2≤p):
 sqrt ((N:ℝ)^s)*sqrt ((N:ℝ)^p)=(N:ℝ)*sqrt ((N:ℝ)^(s+p-2)):=by
 have H:0≤(N:ℝ):=by positivity
 rw [←sqrt_mul (pow_nonneg H s),←pow_add]
 rw [show s+p=2+(s+p-2) by omega,pow_add,sqrt_mul (pow_nonneg H 2),sqrt_sq H]
 rw [show 2+(s+p-2)-2=s+p-2 by omega]

theorem actual_scaled_all_single_bridge{N s p:ℕ}(hs:2≤s)(hp:2≤p)(hN:s+p-2≤N):
 (N:ℝ)*unitAllSingleBridge N s p=
  (s:ℝ)*(p:ℝ)*sqrt (scaledNorm N (s+p-2))/(sqrt (scaledNorm N s)*sqrt (scaledNorm N p)):=by
 rw [actual_unit_all_single_bridge hs hp hN]
 have H:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
 have A:=monicNorm_positive (show 0<s by omega) (show s≤N by omega)
 have B:=monicNorm_positive (show 0<p by omega) (show p≤N by omega)
 have C:=monicNorm_positive (show 0<s+p-2 by omega) hN
 unfold scaledNorm
 rw [sqrt_div A.le,sqrt_div B.le,sqrt_div C.le]
 have X:=allBridge_rank_balance s p N hs hp
 have K(k:ℕ):sqrt ((N:ℝ)^k)≠0:=(sqrt_pos.2 (pow_pos H _)).ne'
 field_simp [K,(sqrt_pos.2 A).ne',(sqrt_pos.2 B).ne']
 nlinarith [congrArg (fun x:ℝ=>(s:ℝ)*(p:ℝ)*sqrt (monicNorm N (s+p-2))*x) X]

theorem actual_all_single_bridge_planar(s p:ℕ)(hs:2≤s)(hp:2≤p):
 Tendsto (fun N:ℕ=>(N:ℝ)*unitAllSingleBridge N s p) atTop (𝓝 (sqrt ((s:ℝ)*(p:ℝ)*((s+p-2:ℕ):ℝ)))):=by
 have A:Tendsto (fun N:ℕ=>sqrt (scaledNorm N s)) atTop (𝓝 (sqrt (s:ℝ))):=
  (continuous_sqrt.tendsto _).comp (actual_fixed_charge_monic_limit s hs)
 have B:Tendsto (fun N:ℕ=>sqrt (scaledNorm N p)) atTop (𝓝 (sqrt (p:ℝ))):=
  (continuous_sqrt.tendsto _).comp (actual_fixed_charge_monic_limit p hp)
 have C:Tendsto (fun N:ℕ=>sqrt (scaledNorm N (s+p-2))) atTop (𝓝 (sqrt (s+p-2:ℕ):ℝ)):=
  (continuous_sqrt.tendsto _).comp (actual_fixed_charge_monic_limit (s+p-2) (by omega))
 have H:0<(s:ℝ):=by exact_mod_cast (show 0<s by omega)
 have J:0<(p:ℝ):=by exact_mod_cast (show 0<p by omega)
 have D:0<sqrt (s:ℝ)*sqrt (p:ℝ):=mul_pos (sqrt_pos.2 H) (sqrt_pos.2 J)
 have E:=(C.const_mul ((s:ℝ)*(p:ℝ))).div (A.mul B) D.ne'
 have V:(s:ℝ)*(p:ℝ)*sqrt (s+p-2:ℕ)/(sqrt (s:ℝ)*sqrt (p:ℝ))=
   sqrt ((s:ℝ)*(p:ℝ)*((s+p-2:ℕ):ℝ)):=by
  rw [sqrt_mul (mul_nonneg H.le J.le),sqrt_mul H.le]
  field_simp [(sqrt_pos.2 H).ne',(sqrt_pos.2 J).ne']
  rw [sq_sqrt H.le,sq_sqrt J.le]
  ring
 rw [V] at E
 apply E.congr'
 filter_upwards [eventually_ge_atTop (s+p-2)] with N hN
 exact (actual_scaled_all_single_bridge hs hp hN).symm

def allBridgeCharges(s p:ℕ)(hs:2≤s)(hp:2≤p):Charges:=⟨1,p-1,s-1,by decide,by omega,by omega⟩

theorem true_bulk_all_single_bridge{N s p:ℕ}(hN:0<N)(hs:2≤s)(hp:2≤p)
 {x y w:AdS5CFT4.Protected.Witten.E4}(hxy:x≠y)(hyw:y≠w)(hxw:x≠w):
 unitWitten N (allBridgeCharges s p hs hp) t334 u334 v334 x y w=
 ((sqrt ((s:ℝ)*(p:ℝ)*((s+p-2:ℕ):ℝ))/N*angularShape (allBridgeCharges s p hs hp).data x y w:ℝ):ℂ):=by
 obtain ⟨ht,hu,hv⟩:=actual_polar_nulls
 obtain ⟨H1,H2,H3⟩:=actual_polar_pairs
 rw [normalized_all hN _ _ _ _ ht hu hv hxy hyw hxw]
 unfold tensorInvariant
 rw [H1,H2,H3]
 simp only [one_pow,mul_one]
 have A:sites (allBridgeCharges s p hs hp)=(s:ℝ)*(p:ℝ)*((s+p-2:ℕ):ℝ):=by
  unfold sites allBridgeCharges Charges.k₁ Charges.k₂ Charges.k₃
  rw [show 1+(s-1)=s by omega,show 1+(p-1)=p by omega,show p-1+(s-1)=s+p-2 by omega]
 rw [A]

#print axioms actual_all_single_bridge_planar
#print axioms true_bulk_all_single_bridge
end AdS5CFT4.Protected.OneBridge
