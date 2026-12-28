import AdS5CFT4.Protected.YoungUniformSharp
import AdS5CFT4.Protected.SPOBMNSinhMean
/-! Sharp critical-window envelopes of the actual Gaussian
Young Gram. The previously measured hook products supply a
uniform O(J³/N²) logarithmic error, rather than assuming a
genus expansion at J~sqrt(N). -/
noncomputable section
namespace AdS5CFT4.Protected.YoungUniform
open Real Filter
open AdS5CFT4.Protected.SPOExact.BMN
open scoped Topology

theorem one_actual_packet_limit{β:Type*}(l:Filter β)(N J r:β→ℕ)(x:ℝ)
 (H:∀ᶠ i in l,0<N i∧0<J i∧2*J i≤N i∧r i<J i)
 (err:Tendsto (fun i=>error (N i) (J i)) l (𝓝 0))
 (mean:Tendsto (fun i=>meanExponent (N i) (J i) (r i)) l (𝓝 x)):
 Tendsto (fun i=>AdS5CFT4.Protected.SPOExact.BMN.packet (N i) (J i) (r i)) l (𝓝 (exp (-x))) :=by
 have D:Tendsto (fun i=>log (AdS5CFT4.Protected.SPOExact.BMN.packet (N i) (J i) (r i))+
    meanExponent (N i) (J i) (r i)) l (𝓝 0):=by
   apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using err.neg) err
   · filter_upwards [H] with i h
     exact (abs_le.mp (uniform_packet_log h.1 h.2.1 h.2.2.1 h.2.2.2)).1
   · filter_upwards [H] with i h
     exact (abs_le.mp (uniform_packet_log h.1 h.2.1 h.2.2.1 h.2.2.2)).2
 have E:Tendsto (fun i=>log (AdS5CFT4.Protected.SPOExact.BMN.packet (N i) (J i) (r i))) l (𝓝 (-x)):=by
   simpa only [add_sub_cancel_right,zero_sub] using D.sub mean
 apply (Real.continuous_exp.continuousAt.tendsto.comp E).congr'
 filter_upwards [H] with i h
 exact exp_log (packet_pos (N:=N i) (by omega) h.2.1 (r i))

theorem critical_Young_extremes{β:Type*}(l:Filter β)(N J:β→ℕ)(x:ℝ)
 (HN:∀ᶠ i in l,0<N i)(HJ:∀ᶠ i in l,0<J i)
 (hs:Tendsto (fun i=>(J i:ℝ)/N i) l (𝓝 0))
 (hx:Tendsto (fun i=>largeArg (N i) (J i)) l (𝓝 x)):
 Tendsto (fun i=>normalizedLower (N i) (J i)) l (𝓝 (exp (-x))) ∧
 Tendsto (fun i=>normalizedUpper (N i) (J i)) l (𝓝 (exp x)):=by
 have H:∀ᶠ i in l,0<N i∧0<J i∧2*J i≤N i:=by
   filter_upwards [HN,HJ,hs.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with i n j s
   have C:2*(J i:ℝ)≤N i:=by have E:=(div_lt_iff₀ (by exact_mod_cast n)).mp s;linarith
   exact ⟨n,j,by exact_mod_cast C⟩
 have err:Tendsto (fun i=>error (N i) (J i)) l (𝓝 0):=by
   have G:=(hx.mul hs).const_mul 4
   simp only [mul_zero] at G
   apply G.congr
   intro i
   unfold error largeArg
   ring
 have low:Tendsto (fun i=>meanExponent (N i) (J i) 0) l (𝓝 x):=by
   simpa only [zero_div,sub_zero] using (hx.sub (hs.div_const 2)).congr (fun i=>by unfold meanExponent largeArg;push_cast;ring)
 have high:Tendsto (fun i=>meanExponent (N i) (J i) (J i-1)) l (𝓝 (-x)):=by
   apply low.neg.congr'
   filter_upwards [H] with i h
   unfold meanExponent
   rw [Nat.cast_sub (by omega)]
   ring
 constructor
 · have T:=one_actual_packet_limit l N J (fun _=>0) x
       (H.mono (fun _ h=>⟨h.1,h.2.1,h.2.2,h.2.1⟩)) err low
   simpa only [←lower_hook_packet] using T
 · have T:=one_actual_packet_limit l N J (fun i=>J i-1) (-x)
       (H.mono (fun _ h=>⟨h.1,h.2.1,h.2.2,by omega⟩)) err high
   rw [neg_neg] at T
   apply T.congr'
   filter_upwards [H] with i h
   exact (upper_hook_packet _ _ h.2.1).symm

#print axioms critical_Young_extremes
end AdS5CFT4.Protected.YoungUniform
