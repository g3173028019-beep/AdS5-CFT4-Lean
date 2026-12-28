import AdS5CFT4.Protected.GenericSqrtFirst
import AdS5CFT4.Protected.PlanarGenusMixingSum
import AdS5CFT4.Protected.SingleBridgeSPOPlanar

/-! Propagate the independently measured monic norm genus
 coefficient into the complete family of finite-N protected
 single-bridge cubic coefficients. Genuine square-root and
 quotient limits, at fixed charges; no interpretation as a
 computed string or bulk one-loop diagram is made. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Real Filter
open AdS5CFT4.Protected.SingleParticle.PlanarMonic (actual_fixed_charge_monic_limit complete_relative_monic_genus)
open scoped Topology

def relativeMonic(N q:ℕ):ℝ:=monicNorm N q/((q:ℝ)*(N:ℝ)^q)
def relativeGenus(q:ℕ):ℝ:=-(q:ℝ)*((q:ℝ)-1)*((q:ℝ)+1)*((q:ℝ)+2)/24

def rootMonic(N q:ℕ):ℝ:=sqrt (relativeMonic N q)

lemma relative_monic_pos{N q:ℕ}(hq:2≤q)(hN:q≤N):0<relativeMonic N q:=by
 unfold relativeMonic
 exact div_pos (monicNorm_positive (by omega) hN) (mul_pos (by exact_mod_cast (show 0<q by omega)) (pow_pos (by exact_mod_cast (show 0<N by omega)) _))

lemma relative_limit(q:ℕ)(hq:2≤q):Tendsto (fun N:ℕ=>relativeMonic N q) atTop (𝓝 1):=by
 have H:=(actual_fixed_charge_monic_limit q hq).div_const (q:ℝ)
 rw [div_self (show (q:ℝ)≠0 by exact_mod_cast (show q≠0 by omega))] at H
 apply H.congr
 intro N
 unfold relativeMonic
 rw [div_div,mul_comm]

lemma relative_first(q:ℕ)(hq:2≤q):Tendsto (fun N:ℕ=>(N:ℝ)^2*(relativeMonic N q-1)) atTop (𝓝 (relativeGenus q)):=
 complete_relative_monic_genus q hq

lemma root_limit(q:ℕ)(hq:2≤q):Tendsto (fun N:ℕ=>rootMonic N q) atTop (𝓝 1):=by
 simpa [rootMonic,Function.comp_def] using (continuous_sqrt.tendsto 1).comp (relative_limit q hq)

lemma root_first(q:ℕ)(hq:2≤q):Tendsto (fun N:ℕ=>(N:ℝ)^2*(rootMonic N q-1)) atTop (𝓝 (relativeGenus q/2)):=by
 apply sqrt_first_general (fun N=>relativeMonic N q) (relativeGenus q) (relative_limit q hq) (relative_first q hq)
 filter_upwards [eventually_ge_atTop q] with N hN
 exact (relative_monic_pos hq hN).le

def relativeBridge(N s p:ℕ):ℝ:=
 (N:ℝ)*unitAllSingleBridge N s p/sqrt ((s:ℝ)*(p:ℝ)*((s+p-2:ℕ):ℝ))

lemma scaledNorm_read(N q:ℕ)(hq:0<q):scaledNorm N q=(q:ℝ)*relativeMonic N q:=by
 unfold scaledNorm relativeMonic
 by_cases hN:N=0
 · subst N;simp [Nat.ne_of_gt hq]
 · field_simp [pow_ne_zero _ (by exact_mod_cast hN),show (q:ℝ)≠0 by exact_mod_cast hq.ne'] <;>ring

theorem exact_relative_bridge{N s p:ℕ}(hs:2≤s)(hp:2≤p)(hN:s+p-2≤N):
 relativeBridge N s p=rootMonic N (s+p-2)/(rootMonic N s*rootMonic N p):=by
 have H:0<(s:ℝ):=by exact_mod_cast (show 0<s by omega)
 have J:0<(p:ℝ):=by exact_mod_cast (show 0<p by omega)
 have K:0<((s+p-2:ℕ):ℝ):=by exact_mod_cast (show 0<s+p-2 by omega)
 have A:=relative_monic_pos hs (show s≤N by omega)
 have B:=relative_monic_pos hp (show p≤N by omega)
 have C:=relative_monic_pos (show 2≤s+p-2 by omega) hN
 rw [relativeBridge,actual_scaled_all_single_bridge hs hp hN]
 rw [scaledNorm_read _ _ (show 0<s by omega),scaledNorm_read _ _ (show 0<p by omega),scaledNorm_read _ _ (show 0<s+p-2 by omega)]
 rw [sqrt_mul H.le,sqrt_mul J.le,sqrt_mul K.le,sqrt_mul (mul_nonneg H.le J.le),sqrt_mul H.le]
 unfold rootMonic
 field_simp [(sqrt_pos.2 H).ne',(sqrt_pos.2 J).ne',(sqrt_pos.2 K).ne',(sqrt_pos.2 A).ne',(sqrt_pos.2 B).ne']
 rw [sq_sqrt H.le,sq_sqrt J.le]

lemma exact_relative_bridge_scaled{N s p:ℕ}(hs:2≤s)(hp:2≤p)(hN:s+p-2≤N):
 (N:ℝ)^2*(relativeBridge N s p-1)=
 ((N:ℝ)^2*(rootMonic N (s+p-2)-1)-(N:ℝ)^2*(rootMonic N s-1)*rootMonic N p-(N:ℝ)^2*(rootMonic N p-1))/(rootMonic N s*rootMonic N p):=by
 rw [exact_relative_bridge hs hp hN]
 have A:=relative_monic_pos hs (show s≤N by omega)
 have B:=relative_monic_pos hp (show p≤N by omega)
 unfold rootMonic
 field_simp [(sqrt_pos.2 A).ne',(sqrt_pos.2 B).ne'] <;>ring

theorem all_bridge_genus_correction(s p:ℕ)(hs:2≤s)(hp:2≤p):
 Tendsto (fun N:ℕ=>(N:ℝ)^2*(relativeBridge N s p-1)) atTop
 (𝓝 ((relativeGenus (s+p-2)-relativeGenus s-relativeGenus p)/2)):=by
 have T:=root_first (s+p-2) (by omega)
 have S:=root_first s hs
 have P:=root_first p hp
 have S0:=root_limit s hs
 have P0:=root_limit p hp
 have H:=((T.sub (S.mul P0)).sub P).div (S0.mul P0) (by norm_num : (1:ℝ)*1≠0)
 have E:(relativeGenus (s+p-2)/2-relativeGenus s/2*1-relativeGenus p/2)/(1*1)=
  (relativeGenus (s+p-2)-relativeGenus s-relativeGenus p)/2:=by ring
 rw [E] at H
 apply H.congr'
 filter_upwards [eventually_ge_atTop (s+p-2)] with N hN
 exact (exact_relative_bridge_scaled hs hp hN).symm

lemma charge_two_genus_enhancement(p:ℕ)(hp:2≤p):
 (relativeGenus (2+p-2)-relativeGenus 2-relativeGenus p)/2=1/2:=by
 rw [show 2+p-2=p by omega]
 norm_num [relativeGenus] <;>ring

#print axioms all_bridge_genus_correction
#print axioms charge_two_genus_enhancement
end AdS5CFT4.Protected.OneBridge
