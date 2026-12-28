import AdS5CFT4.Gauge.AxionScreenGreen
/-! Actual compact-source inverse and two endpoint boundary conditions.
`src` is the real densitized inhomogeneous Sturm--Liouville source, i.e.
`w(u)` times any physical compactly supported scalar profile. This does
not assume the existence of arbitrary eigenmodes or a complete spectrum. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionScreen
open Real Set Filter MeasureTheory
open scoped Topology Interval
structure CompactSource (src:ℝ→ℝ) where
  a:ℝ
  b:ℝ
  a0:0<a
  ab:a≤b
  b1:b<1
  cont:Continuous src
  zero_left:∀u<a,src u=0
  zero_right:∀u>b,src u=0

def tailSource(src:ℝ→ℝ)(u:ℝ):ℝ:=∫v in u..1,src v
def preSource(src:ℝ→ℝ)(u:ℝ):ℝ:=∫v in (0:ℝ)..u,kappa v*src v
def response(src:ℝ→ℝ)(u:ℝ):ℝ:=kappa u*tailSource src u+preSource src u

theorem product_cont {src:ℝ→ℝ}(S:CompactSource src):Continuous (fun u=>kappa u*src u):=by
  apply continuous_iff_continuousAt.mpr;intro u
  by_cases A:u<S.a
  · apply (continuousAt_const : ContinuousAt (fun _:ℝ=>(0:ℝ)) u).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds A] with v hv;simp [S.zero_left v hv]
  · by_cases B:S.b<u
    · apply (continuousAt_const : ContinuousAt (fun _:ℝ=>(0:ℝ)) u).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds B] with v hv;simp [S.zero_right v hv]
    · exact (kappa_jet (S.a0.trans_le (le_of_not_gt A)) ((le_of_not_gt B).trans_lt S.b1)).continuousAt.mul S.cont.continuousAt

theorem tail_jet {src:ℝ→ℝ}(S:CompactSource src)(u:ℝ):HasDerivAt (tailSource src) (-src u) u:=
  intervalIntegral.integral_hasDerivAt_left (S.cont.intervalIntegrable ..) (S.cont.stronglyMeasurableAtFilter ..) S.cont.continuousAt

theorem pre_jet {src:ℝ→ℝ}(S:CompactSource src)(u:ℝ):HasDerivAt (preSource src) (kappa u*src u) u:=
  intervalIntegral.integral_hasDerivAt_right ((product_cont S).intervalIntegrable ..)
    ((product_cont S).stronglyMeasurableAtFilter ..) (product_cont S).continuousAt

theorem response_jet {src:ℝ→ℝ}(S:CompactSource src){u:ℝ}(u0:0<u)(u1:u<1):
    HasDerivAt (response src) (kappaD u*tailSource src u) u:=by
  unfold response
  convert ((kappa_jet u0 u1).mul (tail_jet S u)).add (pre_jet S u) using 1 <;>ring

theorem true_inverse {src:ℝ→ℝ}(S:CompactSource src){u:ℝ}(u0:0<u)(u1:u<1):
    HasDerivAt (fun v=>p v*deriv (response src) v) (-src u) u:=by
  apply (tail_jet S u).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds u0 u1] with v hv
  rw [(response_jet S hv.1 hv.2).deriv,←mul_assoc,kappa_flux hv.1 hv.2,one_mul]

theorem green_integral {src:ℝ→ℝ}(S:CompactSource src){u:ℝ}(u0:0<u)(u1:u<1):
    response src u=∫v in (0:ℝ)..1,green u v*src v:=by
  have C:ContinuousOn (fun v=>green u v*src v) (Icc (0:ℝ) 1):=by
    intro v hv
    have A:0≤min u v:=le_min u0.le hv.1
    have B:min u v<1:=(min_le_left _ _).trans_lt u1
    have E:0<1-(min u v)^4:=by have T:=pow_lt_pow_left₀ B A (by decide :4≠0);norm_num at T;linarith
    have D:ContinuousAt (fun x:ℝ=>1-(min u x)^4) v:=by fun_prop
    have L:ContinuousAt (fun x:ℝ=>log (1-(min u x)^4)) v:=D.log E.ne'
    exact (((L.neg.div_const 4).mul S.cont.continuousAt)).continuousWithinAt
  have I0:= (C.mono (Icc_subset_Icc_right u1.le)).intervalIntegrable_of_Icc u0.le (μ:=volume)
  have I1:= (C.mono (Icc_subset_Icc_left u0.le)).intervalIntegrable_of_Icc u1.le (μ:=volume)
  have E0:(∫v in (0:ℝ)..u,green u v*src v)=preSource src u:=by
    apply intervalIntegral.integral_congr
    intro v hv
    have V:v≤u:= (show v∈Icc 0 u by simpa [uIcc_of_le u0.le] using hv).2
    change kappa (min u v)*src v=kappa v*src v
    rw [min_eq_right V]
  have E1:(∫v in u..1,green u v*src v)=kappa u*tailSource src u:=by
    unfold tailSource
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    have V:u≤v:= (show v∈Icc u 1 by simpa [uIcc_of_le u1.le] using hv).1
    change kappa (min u v)*src v=kappa u*src v
    rw [min_eq_left V]
  rw [←intervalIntegral.integral_add_adjacent_intervals I0 I1,E0,E1,response,add_comm]

theorem compact_uv {src:ℝ→ℝ}(S:CompactSource src){u:ℝ}(u0:0<u)(U:u<S.a):
    response src u=kappa u*(∫v in (0:ℝ)..1,src v):=by
  have A:(∫v in (0:ℝ)..u,src v)=0:=by
    rw [show (∫v in (0:ℝ)..u,src v)=∫v in (0:ℝ)..u,(0:ℝ) from intervalIntegral.integral_congr (fun v hv=>
      S.zero_left v ((show v∈Icc 0 u by simpa [uIcc_of_le u0.le] using hv).2.trans_lt U))]
    simp
  have B:preSource src u=0:=by
    unfold preSource
    rw [show (∫v in (0:ℝ)..u,kappa v*src v)=∫v in (0:ℝ)..u,(0:ℝ) from intervalIntegral.integral_congr (fun v hv=>by
      rw [S.zero_left v ((show v∈Icc 0 u by simpa [uIcc_of_le u0.le] using hv).2.trans_lt U),mul_zero])]
    simp
  have E:=intervalIntegral.integral_add_adjacent_intervals (S.cont.intervalIntegrable (μ:=volume) 0 u) (S.cont.intervalIntegrable (μ:=volume) u 1)
  rw [A,zero_add] at E
  rw [response,B,add_zero,tailSource,E]

theorem compact_horizon {src:ℝ→ℝ}(S:CompactSource src){u:ℝ}(U:S.b<u)(u1:u<1):
    response src u=∫v in (0:ℝ)..1,kappa v*src v:=by
  have A:tailSource src u=0:=by
    unfold tailSource
    rw [show (∫v in u..1,src v)=∫v in u..1,(0:ℝ) from intervalIntegral.integral_congr (fun v hv=>
      S.zero_right v (U.trans_le (show v∈Icc u 1 by simpa [uIcc_of_le u1.le] using hv).1))];simp
  have B:(∫v in u..1,kappa v*src v)=0:=by
    rw [show (∫v in u..1,kappa v*src v)=∫v in u..1,(0:ℝ) from intervalIntegral.integral_congr (fun v hv=>by
      rw [S.zero_right v (U.trans_le (show v∈Icc u 1 by simpa [uIcc_of_le u1.le] using hv).1),mul_zero])];simp
  have E:=intervalIntegral.integral_add_adjacent_intervals ((product_cont S).intervalIntegrable (μ:=volume) 0 u) ((product_cont S).intervalIntegrable (μ:=volume) u 1)
  rw [B,add_zero] at E
  rw [response,A,mul_zero,zero_add,preSource,E]
#print axioms true_inverse
#print axioms green_integral
#print axioms compact_uv
#print axioms compact_horizon
end AdS5CFT4.Gauge.AxionScreen
