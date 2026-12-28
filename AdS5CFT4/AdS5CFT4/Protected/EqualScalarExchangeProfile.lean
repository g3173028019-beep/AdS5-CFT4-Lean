import AdS5CFT4.Protected.EqualScalarExchangeKG
/-! Actual dimensionless invariant profile of the finite KG response.
A polynomial amplitude after the normalizable factor u^s is pulled
out; this gives the separated source-free (including BF) boundary
branch and every coefficient is nonnegative. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
open Real Witten Witten.Contact Extreme Filter
open scoped Topology

def geom(a b:E4)(z:ℝ)(X:E4):ℝ:=(dist X a^2+z^2)*(dist X b^2+z^2)
def uPair(a b:E4)(z:ℝ)(X:E4):ℝ:=z^2/geom a b z X

def profile(s:ℕ):ℕ→ℝ→ℝ
 | 0=>fun _=>1/(4*(s:ℝ)^2)
 | d+1=>fun v=>(v^(d+1)+(massSq (s+d+1)-massSq s)*profile s d v)/(4*((s+d+1:ℕ):ℝ)^2)

lemma pair_shape_all(j:ℕ)(a b X:E4)(z:ℝ):
 tracePair j a b z X=(uPair a b z X)^j:=by
 unfold tracePair Extreme.leg Extreme.bulk genK uPair geom
 simp only [Real.rpow_neg_eq_inv_rpow,Real.rpow_natCast,one_mul,div_pow,mul_pow,pow_two z,div_eq_mul_inv,mul_inv_rev]
 ring
lemma pair_shape(j:ℕ)(a b X:E4){z:ℝ}(hz:0<z):
 tracePair j a b z X=(uPair a b z X)^j:=pair_shape_all j a b X z

lemma geom_positive(a b X:E4){z:ℝ}(hz:0<z):0<geom a b z X:=by unfold geom;positivity
lemma u_positive(a b X:E4){z:ℝ}(hz:0<z):0<uPair a b z X:=div_pos (by positivity) (geom_positive _ _ _ hz)
lemma gap_formula(s j:ℕ):massSq j-massSq s=4*((j:ℝ)-s)*((j:ℝ)+s-2):=by unfold massSq;ring
lemma gap_pos{s:ℕ}(hs:0<s)(d:ℕ):0<massSq (s+d+1)-massSq s:=by
 rw [gap_formula]
 have S:1≤(s:ℝ):=by exact_mod_cast hs
 push_cast
 have D:0≤(d:ℝ):=by positivity
 apply mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)

theorem actual_profile{s:ℕ}(hs:0<s)(d:ℕ){a b:E4}(hab:a≠b)(X:E4){z:ℝ}(hz:0<z):
 response s a b d z X=
 (uPair a b z X)^s/(dist a b^2)^(d+1)*profile s d (dist a b^2*uPair a b z X):=by
 have Q:dist a b^2≠0:=pow_ne_zero _ (dist_pos.mpr hab).ne'
 induction d with
 | zero=>
   unfold response profile denominator
   rw [pair_shape _ _ _ _ hz]
   simp only [zero_add,pow_one]
   have S:(s:ℝ)≠0:=by exact_mod_cast hs.ne'
   field_simp [Q,S] <;>ring
 | succ d ih=>
   simp only [response,profile]
   rw [ih,pair_shape _ _ _ _ hz]
   unfold denominator
   have J:((s+d+1:ℕ):ℝ)≠0:=by positivity
   rw [show s+d+1=s+(d+1) by omega,pow_add,mul_pow,pow_succ (dist a b^2) (d+1)]
   field_simp [Q,J,pow_ne_zero _ Q]
   <;>ring

theorem profile_smooth(s d:ℕ):ContDiff ℝ 2 (profile s d):=by
 induction d with
 | zero=>exact contDiff_const
 | succ d ih=>
   exact ((contDiff_id.pow (d+1)).add (contDiff_const.mul ih)).div_const _

theorem profile_pos{s:ℕ}(hs:0<s)(d:ℕ){v:ℝ}(hv:0≤v):
 0<profile s d v:=by
 induction d with
 | zero=>unfold profile;positivity
 | succ d ih=>
   unfold profile
   exact div_pos (add_pos_of_nonneg_of_pos (pow_nonneg hv _) (mul_pos (gap_pos hs d) ih)) (by positivity)

/-- Separated boundary response in the actual z^{2s} convention.
No boundary source of lower weight and no BF logarithm are required
to make the true finite polynomial well defined. -/
theorem separated_response{s:ℕ}(hs:0<s)(d:ℕ){a b X:E4}(hab:a≠b)(ha:X≠a)(hb:X≠b):
 Tendsto (fun z:ℝ=>response s a b d z X/z^(2*s)) (𝓝[>] 0)
 (𝓝 ((geom a b 0 X)⁻¹^s/(dist a b^2)^(d+1)*profile s d 0)):=by
 let q:=dist a b^2
 let F:=fun z:ℝ=>(geom a b z X)⁻¹^s/q^(d+1)*profile s d (q*uPair a b z X)
 have A:0<geom a b 0 X:=by unfold geom;have ha':=dist_pos.mpr ha;have hb':=dist_pos.mpr hb;positivity
 have C:ContinuousAt F 0:=by
   have G:ContinuousAt (fun z:ℝ=>geom a b z X) 0:=by unfold geom;fun_prop
   have U:ContinuousAt (fun z:ℝ=>uPair a b z X) 0:=by unfold uPair;exact (continuousAt_id.pow 2).div G A.ne'
   exact (((G.inv₀ A.ne').pow s).div_const _).mul ((profile_smooth s d).continuous.continuousAt.comp (continuousAt_const.mul U))
 have T:Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)):=C.tendsto.mono_left nhdsWithin_le_nhds
 have V:F 0=(geom a b 0 X)⁻¹^s/q^(d+1)*profile s d 0:=by unfold F uPair;simp
 rw [V] at T
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 have hz:0<z:=hz
 rw [actual_profile hs d hab X hz]
 unfold F uPair
 unfold q
 rw [div_pow,inv_pow,show z^(2*s)=(z^2)^s by rw [pow_mul]]
 field_simp [hz.ne',pow_ne_zero _ hz.ne',(geom_positive a b X hz).ne',pow_ne_zero _ (geom_positive a b X hz).ne']
 <;>ring

#print axioms actual_profile
#print axioms profile_smooth
#print axioms profile_pos
#print axioms separated_response
end AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
