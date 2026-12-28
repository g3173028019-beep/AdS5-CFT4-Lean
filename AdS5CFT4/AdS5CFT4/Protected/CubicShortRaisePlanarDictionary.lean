import AdS5CFT4.Protected.PlanarMonicNorm
import AdS5CFT4.Protected.UniversalShortCubicDictionary

/-! Independent large-rank comparison of the actual finite-N
 adjacent-charge SPO three-point with the actual LMRS tree Witten
 and sphere integrals. The large-N limit is at fixed p; no
 replacement of the exact multiparticle Gram by a raw trace norm
 is made at finite N. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Real Filter
open AdS5CFT4.Protected.SingleParticle.PlanarMonic (actual_fixed_charge_monic_limit)
open AdS5CFT4.Protected.ChiralKK AdS5CFT4.Protected.RoundFive AdS5CFT4.Protected.Witten.Contact
open AdS5CFT4.Protected.Nonextremal334 (t334 u334 v334 actual_polar_nulls actual_polar_pairs)
open scoped Classical Topology ComplexConjugate

def scaledNorm(N p:ℕ):ℝ:=monicNorm N p/(N:ℝ)^p
def scaledShort3(N:ℕ):ℝ:=suNorm N 3/(N:ℝ)^3

lemma actual_scaledShort_limit:Tendsto scaledShort3 atTop (𝓝 3):=by
 have I:Tendsto (fun N:ℕ=>(N:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
 have A:Tendsto (fun N:ℕ=>1-((N:ℝ)⁻¹)^2) atTop (𝓝 1):=by simpa using tendsto_const_nhds.sub (I.pow 2)
 have B:Tendsto (fun N:ℕ=>1-4*((N:ℝ)⁻¹)^2) atTop (𝓝 1):=by simpa using tendsto_const_nhds.sub ((I.pow 2).const_mul 4)
 have C:=(A.mul B).const_mul (3:ℝ)
 simp only [mul_one] at C
 apply C.congr'
 filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
 have D:(N:ℝ)≠0:=by exact_mod_cast (show N≠0 by omega)
 rw [scaledShort3,norm3_re (by omega)]
 field_simp [D] <;>ring

lemma sqrt_rank_balance(p N:ℕ)(hN:0<N):
 sqrt ((N:ℝ)^3)*sqrt ((N:ℝ)^p)=(N:ℝ)*sqrt ((N:ℝ)^(p+1)):=by
 have H:0≤(N:ℝ):=by positivity
 rw [←sqrt_mul (pow_nonneg H 3),←pow_add]
 rw [show 3+p=2+(p+1) by omega,pow_add,sqrt_mul (pow_nonneg H 2),sqrt_sq H]

theorem actual_scaled_adjacent{N p:ℕ}(hp:2≤p)(hN:p+1≤N):
 (N:ℝ)*unitAdjacentCubic N p=
  3*(p:ℝ)*sqrt (scaledNorm N (p+1))/(sqrt (scaledShort3 N)*sqrt (scaledNorm N p)):=by
 rw [actual_unit_adjacent_SPO hp hN,←norm3_re (show 0<N by omega)]
 have H:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
 have A:=physical_short3_norm_positive (show 3≤N by omega)
 have B:=monicNorm_positive (show 0<p by omega) (show p≤N by omega)
 have C:=monicNorm_positive (show 0<p+1 by omega) hN
 unfold scaledNorm scaledShort3
 rw [sqrt_div A.le,sqrt_div B.le,sqrt_div C.le]
 have X:=sqrt_rank_balance p N (show 0<N by omega)
 have K(k:ℕ):sqrt ((N:ℝ)^k)≠0:=(sqrt_pos.2 (pow_pos H _)).ne'
 field_simp [K,(sqrt_pos.2 A).ne',(sqrt_pos.2 B).ne']
 -- The only nontrivial rank factor is the exact square-root product above.
 nlinarith [congrArg (fun x:ℝ=>3*(p:ℝ)*sqrt (monicNorm N (p+1))*x) X]

theorem actual_adjacent_SPO_planar(p:ℕ)(hp:2≤p):
 Tendsto (fun N:ℕ=>(N:ℝ)*unitAdjacentCubic N p) atTop (𝓝 (sqrt (3*(p:ℝ)*(p+1)))):=by
 have A:Tendsto (fun N:ℕ=>sqrt (scaledNorm N p)) atTop (𝓝 (sqrt (p:ℝ))):=
  (continuous_sqrt.tendsto _).comp (actual_fixed_charge_monic_limit p hp)
 have B:Tendsto (fun N:ℕ=>sqrt (scaledNorm N (p+1))) atTop (𝓝 (sqrt (p+1:ℕ):ℝ)):=
  (continuous_sqrt.tendsto _).comp (actual_fixed_charge_monic_limit (p+1) (by omega))
 have C:Tendsto (fun N:ℕ=>sqrt (scaledShort3 N)) atTop (𝓝 (sqrt 3)):=(continuous_sqrt.tendsto _).comp actual_scaledShort_limit
 have H:0<(p:ℝ):=by exact_mod_cast (show 0<p by omega)
 have D:0<sqrt 3*sqrt (p:ℝ):=mul_pos (sqrt_pos.2 (by norm_num)) (sqrt_pos.2 H)
 have E:=(B.const_mul (3*(p:ℝ))).div (C.mul A) D.ne'
 have V:3*(p:ℝ)*sqrt (p+1:ℕ)/(sqrt 3*sqrt (p:ℝ))=sqrt (3*(p:ℝ)*(p+1)):=by
  rw [sqrt_mul (by positivity:(0:ℝ)≤3*(p:ℝ)),sqrt_mul (by norm_num:(0:ℝ)≤3),Nat.cast_add,Nat.cast_one]
  have U:=sq_sqrt (by norm_num:(0:ℝ)≤3)
  have T:=sq_sqrt H.le
  field_simp [(sqrt_pos.2 (by norm_num:(0:ℝ)<3)).ne',(sqrt_pos.2 H).ne']
  nlinarith [congrArg (fun x:ℝ=>x*(p:ℝ)*sqrt ((p:ℝ)+1)) U,congrArg (fun x:ℝ=>3*x*sqrt ((p:ℝ)+1)) T]
 rw [V] at E
 apply E.congr'
 filter_upwards [eventually_ge_atTop (p+1)] with N hN
 exact (actual_scaled_adjacent hp hN).symm

def adjacentCharges(p:ℕ)(hp:2≤p):Charges:=⟨1,p-1,2,by decide,by omega,by decide⟩

theorem true_bulk_adjacent_charges{N p:ℕ}(hN:0<N)(hp:2≤p)
 {x y w:AdS5CFT4.Protected.Witten.E4}(hxy:x≠y)(hyw:y≠w)(hxw:x≠w):
 unitWitten N (adjacentCharges p hp) t334 u334 v334 x y w=
 ((sqrt (3*(p:ℝ)*(p+1))/N*angularShape (adjacentCharges p hp).data x y w:ℝ):ℂ):=by
 obtain ⟨ht,hu,hv⟩:=actual_polar_nulls
 obtain ⟨H1,H2,H3⟩:=actual_polar_pairs
 rw [normalized_all hN _ _ _ _ ht hu hv hxy hyw hxw]
 unfold tensorInvariant
 rw [H1,H2,H3]
 simp only [one_pow,mul_one]
 have A:sites (adjacentCharges p hp)=3*(p:ℝ)*(p+1):=by
  unfold sites adjacentCharges Charges.k₁ Charges.k₂ Charges.k₃
  rw [show 1+(p-1)=p by omega,show p-1+2=p+1 by omega]
  push_cast;ring
 rw [A]

#print axioms actual_adjacent_SPO_planar
#print axioms true_bulk_adjacent_charges
end AdS5CFT4.Protected.OneBridge
