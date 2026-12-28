import AdS5CFT4.Perturbative.TwistTwoLadderLightcone

/-! Same physical source Eq.(3.16) as the selected Konishi limit,
now on fixed real lightcone x and y→0. The scalar loop function
has all three ladder orientations plus the actual squared box.
The selected charged correlator prefactor is the universal
harmonic-insertion R-polynomial projection (same projection
as Protected.TwistTwoChargedCollinear). In the a=λ/(8π²)
convention the color/polarization factor relative to F₂ is 8.
This identification is the physical integrand/normalization input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiLadder
open Real Set Filter
open scoped Topology

def uLight(x r:ℝ):ℝ:=x*r
def vLight(x r:ℝ):ℝ:=(1-x)*(1-r)
def F2Light(x r:ℝ):ℝ:=
  2*(off2 (1-x) (1-r)/16+off2 (landArg x) (landArg r)/(16*vLight x r)+off2 x r/16)+
  (uLight x r+1+vLight x r)/2*((off1 x r)/4)^2

theorem lightcone_scalar_limit(x:ℝ)(X:0<x)(U:x<1/2):
    Tendsto (fun r=>F2Light x r/(log r)^2) (𝓝[>] 0)
      (𝓝 (Li 2 x/(8*x)+(log (1-x))^2/(16*x^2))):=by
  have Y:Tendsto (fun r:ℝ=>r) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have Z:Tendsto landArg (𝓝[>] 0) (𝓝 0):=crossed_to_zero
  have N:landArg x≠0:=div_ne_zero (neg_ne_zero.mpr X.ne') (by linarith)
  have A:=endpoint_scaled x X U
  have B:=off2_scaled (landArg x) N landArg Z (crossed_log_ratio x X U)
  have C:=off2_scaled x X.ne' id Y (direct_log_ratio x X)
  have D:=off1_scaled x X.ne' id Y (direct_log_ratio x X)
  have V:Tendsto (fun r:ℝ=>1/vLight x r) (𝓝[>] 0) (𝓝 (1/(1-x))):=by
    have S:ContinuousAt (fun r:ℝ=>1/vLight x r) 0:=by
      unfold vLight
      fun_prop (disch:=simp;linarith)
    simpa [vLight] using S.tendsto.mono_left nhdsWithin_le_nhds
  have P:Tendsto (fun r:ℝ=>(uLight x r+1+vLight x r)/2) (𝓝[>] 0) (𝓝 ((2-x)/2)):=by
    have S:Continuous (fun r:ℝ=>(uLight x r+1+vLight x r)/2):=by unfold uLight vLight;fun_prop
    convert S.continuousAt (x:=0) |>.tendsto.mono_left nhdsWithin_le_nhds using 2
    simp [uLight,vLight];ring
  have H:=((A.add (V.mul B)).add C).const_mul (1/8)
  have J:=H.add ((P.mul (D.pow 2)).const_mul (1/16))
  simp only [zero_add] at J
  convert J using 1
  · funext r
    unfold F2Light
    dsimp [id]
    ring
  · rw [actual_landen (by linarith) U,li_one_log (abs_lt.mpr ⟨by linarith,by linarith⟩)]
    unfold landArg
    field_simp [X.ne',show 1-x≠0 by linarith]
    <;> ring

def chargedShape(u v:ℝ):ℝ:=4*u+(v-u-1)+(1-u-v)/v+(u-v-1)*u/v
def chargedF2(x r:ℝ):ℝ:=8*chargedShape (uLight x r) (vLight x r)*F2Light x r

theorem physical_double_log(x:ℝ)(X:0<x)(U:x<1/2):
    Tendsto (fun r=>chargedF2 x r/(log r)^2) (𝓝[>] 0)
      (𝓝 ((x*Li 2 x+(Li 1 x)^2/2)/(1-x))):=by
  have V:Tendsto (fun r:ℝ=>chargedShape (uLight x r) (vLight x r)) (𝓝[>] 0) (𝓝 (x^2/(1-x))):=by
    have S:ContinuousAt (fun r:ℝ=>chargedShape (uLight x r) (vLight x r)) 0:=by
      unfold chargedShape uLight vLight
      fun_prop (disch:=simp;linarith)
    convert S.tendsto.mono_left nhdsWithin_le_nhds using 2
    unfold chargedShape uLight vLight
    field_simp [show 1-x≠0 by linarith] <;> ring
  have T:=(V.mul (lightcone_scalar_limit x X U)).const_mul 8
  convert T using 1
  · funext r
    unfold chargedF2
    ring
  · congr 1
    rw [li_one_log (abs_lt.mpr ⟨by linarith,by linarith⟩)]
    field_simp [X.ne',show 1-x≠0 by linarith] <;> ring

#print axioms lightcone_scalar_limit
#print axioms physical_double_log
end AdS5CFT4.Perturbative.KonishiLadder
