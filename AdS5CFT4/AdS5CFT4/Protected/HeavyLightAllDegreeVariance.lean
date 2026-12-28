import AdS5CFT4.Protected.HeavyLightVarianceRead
import AdS5CFT4.Protected.HeavyLightCenteredExact
noncomputable section
namespace AdS5CFT4.Protected.HeavyLightGram
open Finset MeasureTheory MvPolynomial Gaussian Matrix
open AdS5CFT4.Protected.BPSProductGradient (state grad actual_norm universal_mean cov)
open AdS5CFT4.Perturbative.HolomorphicFterm (H)
open scoped Classical
variable {N:ℕ}
lemma packet_mass_exact{p:ℕ}(F:P N)(hN:0<N)(hp:0<p)(HF:F.IsHomogeneous p)
 (hf:∑i:Fin N,pderiv (i,i) F=0):
 (∫z,packetDensity F z ∂ensemble (E N))=(p:ℝ)*((N:ℝ)^2+(p:ℝ)-2)*(inner F F).re:=by
 rw [packet_mass,heavy_packet_exact hN hp F HF hf]
 have E:(p:ℂ)*((N:ℂ)^2+(p:ℂ)-2)=(((p:ℝ)*((N:ℝ)^2+(p:ℝ)-2):ℝ):ℂ):=by push_cast;ring
 rw [E,Complex.re_ofReal_mul]
lemma actual_all_degree_second{p:ℕ}(F G:P N)(hN:2≤N)(hp:0<p)(F0:F≠0)(HF:F.IsHomogeneous p)
 (hf:∑i:Fin N,pderiv (i,i) F=0)
 (hG:∀x:E N→ℂ,grad G x=(2:ℂ)•(center (light x)).transpose)
 (hZA:∀z:E N→ℂ,center (light z)*heavyA F z=heavyA F z*center (light z))
 (GN:inner G G=2*((N:ℂ)^2-1)):
 8*(p:ℝ)+8*(p:ℝ)*(3*(p:ℝ)-1)/((N:ℝ)^2-1)≤(inner (H (state F G)) (H (state F G))).re/(inner (state F G) (state F G)).re:=by
 have N0:0<N:=by omega
 have L:=actual_H2_int F G N0 hf hG hZA
 have B:Integrable (fun z=>16*(2*(p:ℝ)^2*rho F z+packetDensity F z)) (ensemble (E N)):=(((rho_int F).const_mul (2*(p:ℝ)^2)).add (packet_int F)).const_mul 16
 have I:=integral_mono B L.re (actual_lower_density F HF hf)
 rw [integral_const_mul,integral_add ((rho_int F).const_mul _) (packet_int F),integral_const_mul,rho_mass,packet_mass_exact F N0 hp HF hf,integral_re L,←actual_H2 F G N0 hf hG hZA] at I
 let d:ℝ:=(N:ℝ)^2-1
 have A:(2:ℝ)≤N:=by exact_mod_cast hN
 have D:0<d:=by dsimp[d];nlinarith
 have B0:0<(inner F F).re:=Gaussian.self_pos F F0
 have E0:(inner (state F G) (state F G)).re=2*d*(inner F F).re:=by
  rw [actual_norm,GN]
  have K:2*((N:ℂ)^2-1)=((2*d:ℝ):ℂ):=by dsimp[d];push_cast;ring
  rw [K];simp [Complex.mul_re];ring
 rw [E0]
 apply (le_div_iff₀ (by positivity)).2
 change (8*(p:ℝ)+8*(p:ℝ)*(3*(p:ℝ)-1)/d)*(2*d*(inner F F).re)≤_
 have R:(8*(p:ℝ)+8*(p:ℝ)*(3*(p:ℝ)-1)/d)*(2*d*(inner F F).re)=16*(2*(p:ℝ)^2*(inner F F).re+(p:ℝ)*((N:ℝ)^2+(p:ℝ)-2)*(inner F F).re):=by field_simp [D.ne'];dsimp[d];ring
 rw [R];exact I
/-- Strict positive variance for every p>0; no p≤N assumption. -/
theorem true_all_degree_variance{p:ℕ}(F G:P N)(hN:2≤N)(hp:0<p)
 (F0:F≠0)(G0:G≠0)(HF:F.IsHomogeneous p)(hf:∑i:Fin N,pderiv (i,i) F=0)
 (hG:∀x:E N→ℂ,grad G x=(2:ℂ)•(center (light x)).transpose)
 (hZA:∀z:E N→ℂ,center (light z)*heavyA F z=heavyA F z*center (light z))
 (GN:inner G G=2*((N:ℂ)^2-1))
 (COV:cov G ((2:ℂ)*inner G G/((N:ℂ)^2-1))):
 let d:ℝ:=(N:ℝ)^2-1
 let low:=8*(p:ℝ)*((d-1)*d+(p:ℝ)*(d-2))/d^2
 0<low ∧ low≤normalizedVariance F G:=by
 let d:ℝ:=(N:ℝ)^2-1
 have A:(2:ℝ)≤N:=by exact_mod_cast hN
 have P0:0<(p:ℝ):=by exact_mod_cast hp
 have D2:2<d:=by dsimp[d];nlinarith
 have D:0<d:=by linarith
 have B:=actual_all_degree_second F G hN hp F0 HF hf hG hZA GN
 have mean:=universal_mean (q:=2) F G HF hf hN F0 G0 (by simpa using COV)
 have R:(inner (H (state F G)) (state F G)/inner (state F G) (state F G)).re=4*(N:ℝ)*(p:ℝ)/d:=by
  rw [mean]
  have E:(2*(N:ℂ)*(p:ℂ)*(2:ℂ)/((N:ℂ)^2-1))=((4*(N:ℝ)*(p:ℝ)/d:ℝ):ℂ):=by dsimp[d];push_cast;ring
  simpa only [Nat.cast_ofNat,Complex.ofReal_re] using congrArg Complex.re E
 have E:8*(p:ℝ)+8*(p:ℝ)*(3*(p:ℝ)-1)/d-(4*(N:ℝ)*(p:ℝ)/d)^2=8*(p:ℝ)*((d-1)*d+(p:ℝ)*(d-2))/d^2:=by field_simp [D.ne'];dsimp[d];ring
 change 0<8*(p:ℝ)*((d-1)*d+(p:ℝ)*(d-2))/d^2 ∧ _
 constructor
 · exact div_pos (mul_pos (by positivity) (add_pos_of_pos_of_nonneg (mul_pos (by linarith) D) (mul_nonneg P0.le (by linarith)))) (by positivity)
 · unfold normalizedVariance
   rw [R,←E]
   exact sub_le_sub_right B _
#print axioms packet_mass_exact
#print axioms actual_all_degree_second
#print axioms true_all_degree_variance
end AdS5CFT4.Protected.HeavyLightGram
