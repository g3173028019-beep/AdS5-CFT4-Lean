import AdS5CFT4.Perturbative.BETHEFiniteGPairLipschitz
/-! Actual full-angle physical BES Lipschitz bound at fixed finite
coupling. The previous small-momentum chart is not required for
the one-particle open equation: all real momenta have a common
strict geometric inverse-root radius. -/
noncomputable section
open Real Complex Set Filter
namespace AdS5CFT4.Localization.WilsonOpen
open Perturbative.BES Perturbative.MagnonRep

def capEnergy(g:ℝ):ℝ:=Real.sqrt (1+16*g^2)
def rad(g:ℝ):ℝ:=capEnergy g/(1+capEnergy g)
lemma capEnergy_pos(g:ℝ):0<capEnergy g:=by unfold capEnergy;positivity
lemma rad_pos(g:ℝ):0<rad g:=by unfold rad;positivity [capEnergy_pos g]
lemma rad_lt(g:ℝ):rad g<1:=by
  unfold rad
  rw [div_lt_one (by positivity [capEnergy_pos g])]
  linarith
lemma amp_rad(g p:ℝ):|amplitude g p|≤rad g:=by
  have E:energy g p≤capEnergy g:=by
    unfold energy capEnergy
    apply Real.sqrt_le_sqrt
    have A:Real.sin (p/2)^2≤1:=by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg (Real.sin (p/2))) (abs_sin_le_one (p/2)) 2
    nlinarith [mul_nonneg (sq_nonneg g) (sub_nonneg.mpr A)]
  have P:0<energy g p:=energy_pos _ _
  have X:|4*g*Real.sin (p/2)|≤energy g p:=by
    rw [←sq_le_sq₀ (abs_nonneg _) P.le,sq_abs]
    unfold energy
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  have F:amplitude g p=4*g*Real.sin (p/2)/(1+energy g p):=by unfold amplitude ρ;ring
  rw [F,abs_div,abs_of_pos (show 0<1+energy g p by linarith),rad]
  exact (div_le_div_of_nonneg_right X (show 0≤1+energy g p by linarith)).trans
    ((div_le_div_iff₀ (show 0<1+energy g p by linarith) (show 0<1+capEnergy g by positivity [capEnergy_pos g])).mpr (by nlinarith))

lemma ampCap_nonneg(g:ℝ):0≤ampCap g:=by unfold ampCap;positivity

lemma charge_rad_bound(g p:ℝ)(n:ℕ):|chargeReal g p n|≤2*rad g^n:=by
  have B:=all_charge_decay g p n (rad g) (amp_rad g p)
  have U:0≤2*rad g^(n+1):=by positivity [rad_pos g]
  have C:=div_le_self U (show 1≤(n:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  exact B.trans (C.trans (by rw [pow_succ];nlinarith [mul_nonneg (show 0≤rad g^n by positivity [rad_pos g]) (sub_nonneg.mpr (rad_lt g).le)]))

lemma charge_rad_diff(g p q:ℝ)(n:ℕ):
    |chargeReal g p n-chargeReal g q n|≤(2*ampCap g+1)*rad g^n*|p-q|:=by
  let N:ℝ:=(n:ℝ)+1
  let r:=rad g
  let a:=amplitude g p
  let b:=amplitude g q
  let s:=Real.sin (N*(p/2))
  let t:=Real.sin (N*(q/2))
  have N0:0<N:=by unfold N;positivity
  have R:0≤r:=(rad_pos g).le
  have A:|a-b|≤ampCap g*|p-q|:=amplitude_diff g p q
  have B:|a^(n+1)-b^(n+1)|≤ampCap g*|p-q| * N*r^n:=by
    refine (abs_pow_sub_pow_le (a:=a) (b:=b) (n:=n+1)).trans ?_
    simp only [Nat.cast_succ,Nat.add_sub_cancel]
    have K:max |a| |b|≤r:=max_le (amp_rad g p) (amp_rad g q)
    have M:0≤max |a| |b|:=(abs_nonneg _).trans (le_max_left _ _)
    unfold N
    gcongr <;> first | exact ampCap_nonneg g | assumption | exact R | positivity [rad_pos g,ampCap_nonneg g]
  have C:|s-t|≤N*|p-q|/2:=by
    unfold s t
    have E:=abs_sin_sub_sin_le (N*(p/2)) (N*(q/2))
    rw [←mul_sub,abs_mul,abs_of_pos N0,←sub_div,abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)] at E
    simpa only [mul_div_assoc] using E
  have D:|b|^(n+1)≤r^(n+1):=pow_le_pow_left₀ (abs_nonneg _) (amp_rad g q) _
  have F:|s|≤1:=abs_sin_le_one _
  change |2*a^(n+1)*s/N-2*b^(n+1)*t/N|≤_
  rw [show 2*a^(n+1)*s/N-2*b^(n+1)*t/N=
      2*((a^(n+1)-b^(n+1))*s+b^(n+1)*(s-t))/N by ring,
    abs_div,abs_of_pos N0,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),div_le_iff₀ N0]
  have U:=abs_add_le ((a^(n+1)-b^(n+1))*s) (b^(n+1)*(s-t))
  rw [abs_mul,abs_mul,abs_pow] at U
  have V:=mul_le_mul B F (abs_nonneg _) (by positivity [ampCap_nonneg g,R,N0])
  have W:=mul_le_mul D C (abs_nonneg _) (by positivity)
  have Z:=mul_le_mul_of_nonneg_left (U.trans (add_le_add V W)) (show 0≤(2:ℝ) by norm_num)
  rw [mul_one,pow_succ r n] at Z
  change 2*|((a^(n+1)-b^(n+1))*s+b^(n+1)*(s-t))|≤(2*ampCap g+1)*r^n*|p-q| * N
  have M:0≤r^n*|p-q| * N:=by positivity
  have K:=mul_nonneg M (sub_nonneg.mpr (rad_lt g).le)
  change 0≤r^n*|p-q| * N*(1-r) at K
  nlinarith only [Z,K]

#print axioms amp_rad
#print axioms charge_rad_diff
end AdS5CFT4.Localization.WilsonOpen
