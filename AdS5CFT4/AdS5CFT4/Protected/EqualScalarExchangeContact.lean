import AdS5CFT4.Protected.EqualScalarExchangeInvariant
import AdS5CFT4.Protected.MixedBFEqualPairChannel
/-! Actual absolute L1 of every contact Four.Unequal.density arising in the
equal-pair scalar solution. Domination by the independently checked
D_{11rr} uses the physical compact invariant range, not a formal
Mellin transform premise. Second external equal weight r≥2. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
open Real Witten Witten.Contact MeasureTheory Filter
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open scoped Topology

def weights(j r:ℕ)(hj:0<j)(hr:2≤r):Weights where
 a:=j;b:=j;c:=r;e:=r
 ha:=by exact_mod_cast hj
 hb:=by exact_mod_cast hj
 hc:=by exact_mod_cast (show 0<r by omega)
 he:=by exact_mod_cast (show 0<r by omega)
 tsum:=by
   have J:1≤(j:ℝ):=by exact_mod_cast hj
   have R:2≤(r:ℝ):=by exact_mod_cast hr
   linarith

def outer(r:ℕ)(c e:E4)(P:Point 4):ℝ:=P.1^(-(5:ℝ))*Kraw (r:ℝ) P.1 P.2 c*Kraw (r:ℝ) P.1 P.2 e

lemma contact_read(j r:ℕ)(hj:0<j)(hr:2≤r)(a b c e:E4)(P:Point 4)(hz:0<P.1):
 Four.Unequal.density (weights j r hj hr) a b c e P=outer r c e P*tracePair j a b P.1 P.2:=by
 unfold Four.Unequal.density weights outer tracePair
 rw [kraw_tmp _ hz,kraw_tmp _ hz]
 ring

lemma outer_nonneg(r:ℕ)(c e:E4)(P:Point 4)(hz:0<P.1):0≤outer r c e P:=by unfold outer Kraw;positivity

theorem pair_bound{j:ℕ}(hj:0<j){a b:E4}(hab:a≠b)(X:E4){z:ℝ}(hz:0<z):
 tracePair j a b z X≤(dist a b^2)⁻¹^(j-1)*tracePair 1 a b z X:=by
 have Q:0<dist a b^2:=by have H:=dist_pos.mpr hab;positivity
 have V:dist a b^2*uPair a b z X≤1:=(physical_invariant_range hab X hz).2
 have U:uPair a b z X≤(dist a b^2)⁻¹:=by
   rw [←one_div,le_div_iff₀ Q,mul_comm];exact V
 have W:=u_positive a b X hz
 rw [pair_shape_all,pair_shape_all,pow_one,show j=j-1+1 by omega,pow_succ]
 have P:=pow_le_pow_left₀ W.le U (j-1)
 -- preserve the natural exponent after expressing j=(j−1)+1
 simpa only [Nat.add_one_sub_one] using mul_le_mul_of_nonneg_right P W.le

theorem contact_L1{j r:ℕ}(hj:0<j)(hr:2≤r){a b c e:E4}(h:Four.separated a b c e):
 Integrable (Four.Unequal.density (weights j r hj hr) a b c e) (halfSpace 4):=by
 have R:2≤(r:ℝ):=by exact_mod_cast hr
 have H:Integrable (Four.Unequal.density (weights 1 r (by decide) hr) a b c e) (halfSpace 4):=
   Pair22.lowered_L1 R h
 apply (H.const_mul ((dist a b^2)⁻¹^(j-1))).mono' (by unfold Four.Unequal.density Kraw;fun_prop)
 filter_upwards [Four.Derivative.positive_height] with P hz
 rw [Real.norm_of_nonneg (Four.Unequal.density_pos _ _ _ _ _ hz).le,contact_read _ _ _ _ _ _ _ _ _ hz,
     contact_read _ _ _ _ _ _ _ _ _ hz]
 have W:=mul_le_mul_of_nonneg_left (pair_bound hj h.1 P.2 hz) (outer_nonneg r c e P hz)
 linarith only [show outer r c e P*((dist a b^2)⁻¹^(j-1)*tracePair 1 a b P.1 P.2)=
                  (dist a b^2)⁻¹^(j-1)*(outer r c e P*tracePair 1 a b P.1 P.2) by ring,W]

#print axioms pair_bound
#print axioms contact_L1
end AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
