import AdS5CFT4.SUSY.LorentzIdentityEuclideanTower
import AdS5CFT4.Protected.StressTensorNormalization

/-! Direct independent Euclidean comparison in physical
external dimension two. The known measured finite-color
Wick polynomial splits off its disconnected part at invC=0;
its actual positive lightcone limit is reproduced by the
sum of the independently integrated/analytically extended
Lorentzian identity weights. No endpoint δ is inserted by
this comparison. -/
noncomputable section
namespace AdS5CFT4.SUSY.LorentzInversion.Euclidean
open Real Filter PositiveBlock
open scoped Topology

def disconnected(z w:ℝ):ℝ:=
 AdS5CFT4.Protected.StressWick.free (0:ℝ) (z*w) (z*w/((1-z)*(1-w)))

theorem disconnected_lightcone{w:ℝ}(h:w<1):
 Tendsto (fun z:ℝ=>(disconnected z w-1)/z^2) (𝓝[>] 0)
  (𝓝 (w^2+(w/(1-w))^2)):=by
 have D:ContinuousAt (fun z:ℝ=>(1-z)*(1-w)) 0:=by fun_prop
 have H:ContinuousAt (fun z:ℝ=>w/((1-z)*(1-w))) 0:=by
  exact (continuousAt_const:ContinuousAt (fun _:ℝ=>w) 0).div D (by simp [(sub_pos.mpr h).ne'])
 have K:ContinuousAt (fun z:ℝ=>w^2+(w/((1-z)*(1-w)))^2) 0:=
  continuousAt_const.add (H.pow 2)
 have T:Tendsto (fun z:ℝ=>w^2+(w/((1-z)*(1-w)))^2) (𝓝[>] 0)
   (𝓝 (w^2+(w/(1-w))^2)):=by
  simpa using K.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin,(eventually_ne_nhds (show (0:ℝ)≠1 by norm_num)).filter_mono nhdsWithin_le_nhds] with z hz h1
 have Z:0<z:=hz
 unfold disconnected AdS5CFT4.Protected.StressWick.free
 field_simp [Z.ne',sub_ne_zero.mpr h1.symm,(sub_pos.mpr h).ne'] <;>ring

theorem measured_euclidean_identity{w:ℝ}(hw:0≤w)(h:w<1):
 Tendsto (fun z:ℝ=>(disconnected z w-1)/z^2) (𝓝[>] 0)
  (𝓝 (∑' i:ℕ,2*closedCoef (2*i+1) 2*realSeed (height (2*i+1)) w)):=by
 rw [(inversion_weight_tower hw h).tsum_eq]
 exact disconnected_lightcone h

#print axioms disconnected_lightcone
#print axioms measured_euclidean_identity
end AdS5CFT4.SUSY.LorentzInversion.Euclidean
