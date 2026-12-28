import AdS5CFT4.Protected.HeavyLightQuadraticLowerDensity
noncomputable section
namespace AdS5CFT4.Protected.HeavyLightGram
open Finset MeasureTheory MvPolynomial Gaussian Matrix
open AdS5CFT4.Protected.BPSProductGradient (Chart jointChart jointMP state law grad actual_norm universal_mean cov)
open AdS5CFT4.Perturbative.HolomorphicFterm (H)
open scoped Classical ComplexConjugate
variable {N:ℕ}
lemma rho_int(F:P N):Integrable (rho F) (ensemble (E N)):=by
 have I:Integrable (fun z=>(conj (eval z F)*eval z F).re) (ensemble (E N)):=(integrable_pair F F).re
 change Integrable (fun z=>mag (eval z F)) (ensemble (E N))
 simpa only [mag_coe,Complex.ofReal_re] using I
lemma rho_mass(F:P N):(∫z,rho F z ∂ensemble (E N))=(inner F F).re:=by
 change (∫ z,mag (eval z F) ∂ensemble (E N))=(∫ z,conj (eval z F)*eval z F ∂ensemble (E N)).re
 calc
  _=∫ z,(conj (eval z F)*eval z F).re ∂ensemble (E N):=by simp only [mag_coe,Complex.ofReal_re]
  _=_:=integral_re (integrable_pair F F)
lemma packet_int(F:P N):Integrable (packetDensity F) (ensemble (E N)):=by
 unfold packetDensity
 exact integrable_finsetSum _ (fun f _=>integrable_finsetSum _ (fun e _=>rho_int _))
lemma packet_mass(F:P N):
 (∫z,packetDensity F z ∂ensemble (E N))=(∑f:E N,∑e:E N,inner (cr e*pderiv f F) (cr e*pderiv f F)).re:=by
 unfold packetDensity
 rw [integral_finsetSum _ (fun f _=>integrable_finsetSum _ (fun e _=>rho_int _))]
 simp only [Complex.re_sum]
 apply sum_congr rfl;intro f _;rw [integral_finsetSum _ (fun e _=>rho_int _)];simp only [rho_mass]
lemma actual_H2_int(F G:P N)(hN:0<N)(hf:∑i:Fin N,pderiv (i,i) F=0)
 (hG:∀x:E N→ℂ,grad G x=(2:ℂ)•(center (light x)).transpose)
 (hZA:∀z:E N→ℂ,center (light z)*heavyA F z=heavyA F z*center (light z)):
 Integrable (H2local F) (ensemble (E N)):=by
 let Q:=H (state F G)
 have I:Integrable (fun z:Chart N=>conj (eval (jointChart N z) Q)*eval (jointChart N z) Q) (law N):=by
  simpa only [Function.comp_def] using (jointMP N).integrable_comp_of_integrable (integrable_pair Q Q)
 change Integrable (fun z:Chart N=>_) ((ensemble (E N)).prod (ensemble (E N))) at I
 have J:=I.integral_prod_left
 have E0(z:E N→ℂ):(∫x,conj (eval (jointChart N (z,x)) Q)*eval (jointChart N (z,x)) Q ∂ensemble (E N))=H2local F z:=by
  let P0:=center (light z)*heavyA F z
  let U:=center (light z)
  let V:=heavyA F z
  have K(x:E N→ℂ):eval (jointChart N (z,x)) Q=eval x (C (4:ℂ)*crossedPacket P0 U V):=by
   simp only [Q,map_mul,eval_C];exact actual_H_action F G (z,x) (hG x) (hZA z)
  simp_rw [K]
  change Gaussian.inner (C (4:ℂ)*crossedPacket P0 U V) (C (4:ℂ)*crossedPacket P0 U V)=H2local F z
  exact point_packet_norm P0 U V (center_trace hN _) (A_trace F hf z)
 simpa only [E0] using J
theorem measured_H2_lower{p:ℕ}(F G:P N)(hN:0<N)(HF:F.IsHomogeneous p)(hf:∑i:Fin N,pderiv (i,i) F=0)
 (hG:∀x:E N→ℂ,grad G x=(2:ℂ)•(center (light x)).transpose)
 (hZA:∀z:E N→ℂ,center (light z)*heavyA F z=heavyA F z*center (light z)):
 16*(2*(p:ℝ)^2+((N:ℝ)^2-1)*(p:ℝ))*(inner F F).re≤(inner (H (state F G)) (H (state F G))).re:=by
 have L:=actual_H2_int F G hN hf hG hZA
 have B:Integrable (fun z=>16*(2*(p:ℝ)^2*rho F z+packetDensity F z)) (ensemble (E N)):=(((rho_int F).const_mul (2*(p:ℝ)^2)).add (packet_int F)).const_mul 16
 have E0:=integral_mono B L.re (actual_lower_density F HF hf)
 rw [integral_const_mul,integral_add ((rho_int F).const_mul _) (packet_int F),integral_const_mul,rho_mass,packet_mass,integral_re L,←actual_H2 F G hN hf hG hZA] at E0
 have D:=heavy_packet_lower hN F HF
 change _≤(inner (H (state F G)) (H (state F G))).re at E0
 calc
  _=16*(2*(p:ℝ)^2*(inner F F).re+((N:ℝ)^2-1)*(p:ℝ)*(inner F F).re):=by ring
  _≤16*(2*(p:ℝ)^2*(inner F F).re+(∑f:E N,∑e:E N,inner (cr e*pderiv f F) (cr e*pderiv f F)).re):=mul_le_mul_of_nonneg_left (add_le_add_right D _) (by norm_num)
  _≤_:=E0
/-- Actual normalized second moment, given measured centered light t₂ norm. -/
theorem normalized_H2_lower{p:ℕ}(F G:P N)(hN:2≤N)(F0:F≠0)(HF:F.IsHomogeneous p)(hf:∑i:Fin N,pderiv (i,i) F=0)
 (hG:∀x:E N→ℂ,grad G x=(2:ℂ)•(center (light x)).transpose)
 (hZA:∀z:E N→ℂ,center (light z)*heavyA F z=heavyA F z*center (light z))
 (GN:inner G G=2*((N:ℂ)^2-1)):
 8*(p:ℝ)+16*(p:ℝ)^2/((N:ℝ)^2-1)≤(inner (H (state F G)) (H (state F G))).re/(inner (state F G) (state F G)).re:=by
 let d:ℝ:=(N:ℝ)^2-1
 have A:(2:ℝ)≤N:=by exact_mod_cast hN
 have D:0<d:=by dsimp[d];nlinarith
 have B:0<(inner F F).re:=Gaussian.self_pos F F0
 have E0:((inner (state F G) (state F G)).re)=2*d*(inner F F).re:=by
  rw [actual_norm,GN]
  have K:2*((N:ℂ)^2-1)=((2*d:ℝ):ℂ):=by dsimp[d];push_cast;ring
  rw [K];simp [Complex.mul_re];ring
 rw [E0]
 apply (le_div_iff₀ (by positivity)).2
 change (8*(p:ℝ)+16*(p:ℝ)^2/d)*(2*d*(inner F F).re)≤_
 have R:(8*(p:ℝ)+16*(p:ℝ)^2/d)*(2*d*(inner F F).re)=16*(2*(p:ℝ)^2+d*(p:ℝ))*(inner F F).re:=by field_simp [D.ne'];ring
 rw[R];exact measured_H2_lower F G (by omega) HF hf hG hZA
#print axioms actual_H2_int
#print axioms measured_H2_lower
#print axioms normalized_H2_lower
end AdS5CFT4.Protected.HeavyLightGram
