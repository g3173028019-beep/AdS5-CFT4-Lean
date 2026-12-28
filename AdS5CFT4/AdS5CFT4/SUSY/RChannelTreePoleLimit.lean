import AdS5CFT4.SUSY.RChannelTreePole

/-! Actual punctured real Mellin-limit residues, not merely
evaluation at a totalized zero denominator. The direct and
crossed paths keep the actual affine constraint a+c+d=2.
No coincident-channel pole is included. -/
noncomputable section
open Matrix Filter
open scoped Topology
namespace AdS5CFT4.SUSY.RChannel
open AdS5CFT4.Protected.MixedQuartic

lemma continuous_num_s(c:ℝ)(i:I6):Continuous (fun a:ℝ=>numVec a c (2-a-c) i):=by
 fin_cases i <;>norm_num [numVec,numCoeff,lab,channelRead,diagCoeff,mixCoeff] <;>fun_prop
lemma continuous_num_r(c:ℝ)(i:I6):Continuous (fun d:ℝ=>numVec (2-d-c) c d i):=by
 fin_cases i <;>norm_num [numVec,numCoeff,lab,channelRead,diagCoeff,mixCoeff] <;>fun_prop

lemma clear_den_ne(c:ℝ)(hc0:c≠0)(hc1:c≠1):
 (1-c)*(1-(2-(1:ℝ)-c))≠0:=by
 convert mul_ne_zero (sub_ne_zero.mpr hc1.symm) hc0 using 1 <;>ring
lemma continuous_clear_s(A c:ℝ)(i:I6)(hc0:c≠0)(hc1:c≠1):
 ContinuousAt (fun a=>sCleared A a c (2-a-c) i) 1:=by
 unfold sCleared
 simp only [Pi.smul_apply,smul_eq_mul]
 have D:ContinuousAt (fun a:ℝ=>(1-c)*(1-(2-a-c))) 1:=by fun_prop
 have C:ContinuousAt (fun _:ℝ=>2*SourceBridge.scale A 2) 1:=continuousAt_const
 exact (C.div D (clear_den_ne c hc0 hc1)).mul (continuous_num_s c i).continuousAt
lemma continuous_clear_r(A c:ℝ)(i:I6)(hc0:c≠0)(hc1:c≠1):
 ContinuousAt (fun d=>rCleared A (2-d-c) c d i) 1:=by
 unfold rCleared
 simp only [Pi.smul_apply,smul_eq_mul]
 have D:ContinuousAt (fun d:ℝ=>(1-(2-d-c))*(1-c)) 1:=by fun_prop
 have C:ContinuousAt (fun _:ℝ=>2*SourceBridge.scale A 2) 1:=continuousAt_const
 have E:(1-(2-(1:ℝ)-c))*(1-c)≠0:=by rw [mul_comm];exact clear_den_ne c hc0 hc1
 exact (C.div D E).mul (continuous_num_r c i).continuousAt

lemma eventual_other(c:ℝ)(hc0:c≠0):
 ∀ᶠ a in 𝓝[≠] (1:ℝ),2-a-c≠1:=by
 have D:ContinuousAt (fun a:ℝ=>2-a-c) 1:=by fun_prop
 have E:2-(1:ℝ)-c≠1:=by intro H;apply hc0;linarith
 exact (D.eventually_ne E).filter_mono nhdsWithin_le_nhds

/-- True original direct pole limits of every physically
integrated R-channel, with s−2=2(1−a). -/
theorem actual_s_residue {A:ℝ}(hA:0<A)(c:ℝ)(hc0:c≠0)(hc1:c≠1)(i:I6):
 Tendsto (fun a:ℝ=>2*(1-a)*actualProjectedVector A a c (2-a-c) i)
 (𝓝[≠] 1) (𝓝 (directResidue A c i)):=by
 have L:=(continuous_clear_s A c i hc0 hc1).tendsto.mono_left
  (nhdsWithin_le_nhds:𝓝[≠](1:ℝ)≤𝓝 1)
 rw [show 2-(1:ℝ)-c=1-c by ring,evaluate_s A c hc0 hc1] at L
 apply L.congr'
 filter_upwards [self_mem_nhdsWithin (s:={(1:ℝ)}ᶜ),eventual_other c hc0] with a ha hd
 have H:=congrFun (actual_s_clear hA a c (2-a-c) rfl ha hc1 hd) i
 simpa only [Pi.smul_apply,smul_eq_mul] using H.symm

/-- The actual crossed pole d=1 with a=2−d−c, read in the
original 12 projection basis, not assigned by definition
from the crossing matrix. -/
theorem actual_r_residue {A:ℝ}(hA:0<A)(c:ℝ)(hc0:c≠0)(hc1:c≠1)(i:I6):
 Tendsto (fun d:ℝ=>2*(1-d)*actualProjectedVector A (2-d-c) c d i)
 (𝓝[≠] 1) (𝓝 (crossedResidue A c i)):=by
 have L:=(continuous_clear_r A c i hc0 hc1).tendsto.mono_left
  (nhdsWithin_le_nhds:𝓝[≠](1:ℝ)≤𝓝 1)
 rw [show 2-(1:ℝ)-c=1-c by ring,evaluate_r A c hc0 hc1] at L
 apply L.congr'
 filter_upwards [self_mem_nhdsWithin (s:={(1:ℝ)}ᶜ),eventual_other c hc0] with d hd ha
 have H:=congrFun (actual_r_clear hA (2-d-c) c d (by ring) ha hc1 hd) i
 simpa only [Pi.smul_apply,smul_eq_mul] using H.symm

#print axioms actual_s_residue
#print axioms actual_r_residue
end AdS5CFT4.SUSY.RChannel
