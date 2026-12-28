import AdS5CFT4.Protected.SPOBMNLimit
import AdS5CFT4.Protected.SingleBridgeGenusCorrection
/-! Growing-charge finite-N monic SPO cubic, normalized by the
independent planar LMRS value. The exact original three-Gaussian
single-line bridge and exact measured hook norm, not a formal
fixed-charge genus expansion, enter this nonuniform limit. -/
noncomputable section
namespace AdS5CFT4.Protected.SPOExact.BMN
open Real Filter
open AdS5CFT4.Protected.OneBridge
open scoped Topology

def bmnF(x:ℝ):ℝ:=(sinhc (x^2/2))⁻¹
lemma bmnF_pos(x:ℝ):0<bmnF x:=inv_pos.mpr (sinhc_pos (by positivity))
lemma bmnF_zero:bmnF 0=1:=by simp [bmnF,sinhc_zero]

lemma growing_charge_root{β:Type*}(l:Filter β)(N J:β→ℕ)(a:ℝ)
 (hN:Tendsto N l atTop)(hJ:∀ᶠ i in l,0<J i)
 (ha:Tendsto (fun i=>(J i:ℝ)/sqrt (N i)) l (𝓝 a)):
 Tendsto (fun i=>rootMonic (N i) (J i)) l (𝓝 (sqrt (bmnF a))):=by
 exact (continuous_sqrt.tendsto _).comp (true_BMN_scaling l N J a hN hJ ha)

lemma growing_charge_below_rank{β:Type*}(l:Filter β)(N J:β→ℕ)(a:ℝ)
 (hN:Tendsto N l atTop)
 (ha:Tendsto (fun i=>(J i:ℝ)/sqrt (N i)) l (𝓝 a)):
 ∀ᶠ i in l,J i≤N i:=by
 have B:Tendsto (fun i=>sqrt (N i:ℝ)) l atTop:=
   tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
 have A:=ha.eventually (Iio_mem_nhds (show a<a+1 by linarith))
 filter_upwards [A,B.eventually_gt_atTop (a+1),hN.eventually_gt_atTop 0] with i h q n
 have H:0<(N i:ℝ):=by exact_mod_cast n
 have S:0<sqrt (N i:ℝ):=sqrt_pos.mpr H
 have X:(J i:ℝ)/sqrt (N i)<sqrt (N i):=h.trans q
 have Q:= (div_lt_iff₀ S).mp X
 rw [←pow_two,sq_sqrt H.le] at Q
 exact_mod_cast Q.le

theorem growing_outgoing_charge{β:Type*}(l:Filter β)(N S P:β→ℕ)(a b:ℝ)
 (hN:Tendsto N l atTop)(hS:∀ᶠ i in l,2≤S i)(hP:∀ᶠ i in l,2≤P i)
 (ha:Tendsto (fun i=>(S i:ℝ)/sqrt (N i)) l (𝓝 a))
 (hb:Tendsto (fun i=>(P i:ℝ)/sqrt (N i)) l (𝓝 b)):
 Tendsto (fun i=>((S i+P i-2:ℕ):ℝ)/sqrt (N i)) l (𝓝 (a+b)):=by
 have B:Tendsto (fun i=>sqrt (N i:ℝ)) l atTop:=
   tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
 have E:=((tendsto_inv_atTop_zero.comp B).const_mul 2)
 have C:= (ha.add hb).sub E
 simp only [mul_zero,sub_zero] at C
 apply C.congr'
 filter_upwards [hS,hP] with i s p
 rw [Nat.cast_sub (show 2≤S i+P i by omega)]
 push_cast
 simp only [Function.comp_apply]
 ring

theorem actual_BMN_single_bridge{β:Type*}(l:Filter β)(N S P:β→ℕ)(a b:ℝ)
 (hN:Tendsto N l atTop)(hS:∀ᶠ i in l,2≤S i)(hP:∀ᶠ i in l,2≤P i)
 (ha:Tendsto (fun i=>(S i:ℝ)/sqrt (N i)) l (𝓝 a))
 (hb:Tendsto (fun i=>(P i:ℝ)/sqrt (N i)) l (𝓝 b)):
 Tendsto (fun i=>relativeBridge (N i) (S i) (P i)) l
 (𝓝 (sqrt (bmnF (a+b)/(bmnF a*bmnF b)))):=by
 let T:=fun i=>S i+P i-2
 have hp:∀ᶠ i in l,0<P i:=hP.mono (fun _ h=>by omega)
 have hs:∀ᶠ i in l,0<S i:=hS.mono (fun _ h=>by omega)
 have ht:∀ᶠ i in l,0<T i:=by filter_upwards [hS,hP] with i s p;dsimp [T];omega
 have htScale:=growing_outgoing_charge l N S P a b hN hS hP ha hb
 have htRank:=growing_charge_below_rank l N T (a+b) hN htScale
 have C:= growing_charge_root l N T (a+b) hN ht htScale
 have A:=growing_charge_root l N S a hN hs ha
 have B:=growing_charge_root l N P b hN hp hb
 have lim:=C.div (A.mul B) (mul_ne_zero (sqrt_pos.mpr (bmnF_pos a)).ne' (sqrt_pos.mpr (bmnF_pos b)).ne')
 rw [←sqrt_mul (bmnF_pos a).le,←sqrt_div (bmnF_pos (a+b)).le] at lim
 apply lim.congr'
 filter_upwards [hS,hP,htRank] with i s p t
 exact (exact_relative_bridge s p t).symm

#print axioms growing_outgoing_charge
#print axioms actual_BMN_single_bridge
end AdS5CFT4.Protected.SPOExact.BMN
