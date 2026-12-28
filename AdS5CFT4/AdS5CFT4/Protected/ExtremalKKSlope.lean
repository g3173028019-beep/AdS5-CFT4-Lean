import AdS5CFT4.Protected.ChiralTreeNormalization
import AdS5CFT4.Protected.ExtremalContactResidue

/-! # The standard extremal KK slope, with the real p=0 angular coefficient
The bare coefficient is p times the following LMRS rational factor. We
freeze the physical p=0 spherical harmonics rather than invent noninteger
spherical modes. Any continuous angular coefficient with the same physical
limit gives the same residue. This labels a prescription, not a derivation
of all IIB boundary counterterms. -/
noncomputable section
namespace AdS5CFT4.Protected.Extreme
open Real MeasureTheory Filter Set Witten Witten.Contact ChiralKK RoundFive
open scoped Topology
def slope (p q r:ℝ):ℝ:=128*(2*(p+q+r))*((p+q+r)^2-1)*((p+q+r)^2-4)*q*r/
 ((p+r+1)*(p+q+1)*(q+r+1))
def shape0 (q r:ℝ) (x y w:E4):ℝ:=(dist y w)^(-2*q)*(dist x w)^(-2*r)
def resC (m:ℝ):ℝ:=π^2/2*Gamma (m-2)/Gamma m
theorem residue_shape (q r:ℝ) (x y w:E4):residue q r x y w=resC (q+r)*shape0 q r x y w:=by
 unfold residue resC shape0;ring
theorem resC_read {m:ℝ} (hm:2<m):resC m=π^2/(2*(m-1)*(m-2)):=by
 have a:=Gamma_add_one (s:=m-2) (by linarith)
 have b:=Gamma_add_one (s:=m-1) (by linarith)
 rw [show m-2+1=m-1 by ring] at a
 rw [show m-1+1=m by ring] at b
 unfold resC;rw [b,a]
 field_simp [(Gamma_pos_of_pos (show 0<m-2 by linarith)).ne'] <;> ring
theorem extremal_angular (q r:ℕ):sphereTriple 0 q r=sphereTwo (q+r):=by
 unfold sphereTriple sphereTwo magnitude
 simp only [zero_add,Nat.factorial_zero,Nat.cast_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
   Nat.cast_add,mul_one]
 field_simp <;> ring
theorem continuous_slope {q r:ℝ} (hq:2≤q) (hr:2≤r):
 ContinuousAt (fun p=>slope p q r) 0:=by
 unfold slope;fun_prop (disch:=first | positivity | linarith | exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith))
def extremalStrength (N q r:ℕ):ℝ:=
 2*prefactor N*slope 0 q r*sphereTriple 0 q r*resC ((q:ℝ)+r)*source r*source q*source (q+r)
theorem reduced_strength (N q r:ℕ) (hq:2≤q) (hr:2≤r):
 extremalStrength N q r=64*(N:ℝ)^2*legFactor r*legFactor q*legFactor (q+r)/(2:ℝ)^(q+r):=by
 have a:(2:ℝ)≤q:=by exact_mod_cast hq
 have b:(2:ℝ)≤r:=by exact_mod_cast hr
 have hm:2<(q:ℝ)+r:=by linarith
 unfold extremalStrength;rw [extremal_angular,resC_read hm]
 unfold slope prefactor sphereTwo legFactor
 push_cast
 have h1:(q:ℝ)+r-1≠0:=by linarith
 have h2:(q:ℝ)+r-2≠0:=by linarith
 field_simp [pi_ne_zero,h1,h2] <;> ring
def unitDen (N q r:ℕ):ℝ:=sqrt (twoStrength N r*twoStrength N q*twoStrength N (q+r))
theorem normalized_extreme {N:ℕ} (hn:0<N) (q r:ℕ) (hq:2≤q) (hr:2≤r):
 extremalStrength N q r/unitDen N q r=sqrt ((q:ℝ)*r*(q+r))/N:=by
 let B:=twoStrength N r*twoStrength N q*twoStrength N (q+r)
 have hk:2≤q+r:=by omega
 have hb:0<B:=mul_pos (mul_pos (two_pos hn hr) (two_pos hn hq)) (two_pos hn hk)
 have hN:0<(N:ℝ):=by exact_mod_cast hn
 have pw:(2:ℝ)^r*(2:ℝ)^q=(2:ℝ)^(q+r):=by rw [←pow_add,Nat.add_comm r q]
 have e:(N:ℝ)^2*(extremalStrength N q r)^2=((q:ℝ)*r*(q+r))*B:=by
   unfold B
   rw [reduced_strength _ _ _ hq hr,two_reduced N hr,two_reduced N hq,two_reduced N hk]
   unfold legFactor;push_cast
   field_simp
   linear_combination (4096:ℝ)*(N:ℝ)^6*(q:ℝ)^2*(r:ℝ)^2*((q:ℝ)+r)^2*
     (source r)^2*(source q)^2*(source (q+r))^2*(2:ℝ)^(q+r)*pw
 have hp (k:ℕ) (h:2≤k):0<legFactor k:=by
   unfold legFactor
   have:=positive_source h
   have he:0<k:=by omega
   positivity
 have hp0:0<extremalStrength N q r:=by
   rw [reduced_strength _ _ _ hq hr];have:=hp q hq;have:=hp r hr;have:=hp (q+r) hk;positivity
 change extremalStrength N q r/sqrt B=_
 apply (div_eq_div_iff (sqrt_pos.mpr hb).ne' hN.ne').mpr
 apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
 rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt hb.le];nlinarith only [e]
end AdS5CFT4.Protected.Extreme
#print axioms AdS5CFT4.Protected.Extreme.normalized_extreme
