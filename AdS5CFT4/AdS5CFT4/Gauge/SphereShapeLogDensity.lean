import AdS5CFT4.Gauge.SphereShapePhysicalRadial
/-! Extract the logarithmic UV coefficient directly from the
original projected area Hessian (not the reduced functional).
Its local power counterterm is Λ+2; the reduced action instead
has Λ−2 because of the actual endpoint variation. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereShape
open Real Set Filter
open scoped Topology
def rawSub(a z:ℝ):ℝ:=
  projectedHessian (eigenvalue a) z (h a z) (d a z)-(eigenvalue a+2)/z^3
lemma bInv_UV:Tendsto (fun z=>1/b z) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  convert b_UV.inv₀ one_ne_zero using 1 <;>simp [one_div]
lemma bInv_shift:Tendsto (fun z=>(1/b z-1)/z^2) (𝓝[>] (0:ℝ)) (𝓝 (1/2)):=by
  have J:=b_shift.neg.div b_UV one_ne_zero
  norm_num at J
  apply J.congr'
  have E:∀ᶠ z:ℝ in 𝓝[>] 0,z<1:=mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),E] with z hz ht
  have H:0<z:=hz
  simp only [Pi.div_apply]
  field_simp [H.ne',(b_pos H ht).ne']
  ring
theorem true_raw_log_density {a:ℝ}(ha:1/2≤a):
    Tendsto (fun z=>z*rawSub a z) (𝓝[>] 0) (𝓝 (-(eigenvalue a*(eigenvalue a-2))/4)):=by
  let Λ:=eigenvalue a
  obtain ⟨U,S,D⟩:=physical_UV ha
  have Q:=S.mul (U.add_const 1)
  have A:=bInv_shift.add (bInv_UV.mul Q)
  have B:=((b_UV.mul U).mul D).const_mul (-4)
  have C:=(b_UV.pow 5).mul (D.pow 2)
  have F:=(b_shift.add (b_UV.mul Q)).const_mul Λ
  have J:=(((A.const_mul 2).add B).add C).add F
  change Tendsto _ _ (𝓝 (2*(1/2+1*(-(Λ-2)/4*(1+1)))+
    (-4)*(1*1*(-(Λ-2)/2))+1^5*(-(Λ-2)/2)^2+Λ*(-1/2+1*(-(Λ-2)/4*(1+1))))) at J
  rw [show (2*(1/2+1*(-(Λ-2)/4*(1+1)))+(-4)*(1*1*(-(Λ-2)/2))+
    1^5*(-(Λ-2)/2)^2+Λ*(-1/2+1*(-(Λ-2)/4*(1+1))))=-(Λ*(Λ-2))/4 by ring] at J
  apply J.congr'
  have E:∀ᶠ z:ℝ in 𝓝[>] 0,z<1:=mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),E] with z hz ht
  have H:0<z:=hz
  unfold rawSub projectedHessian
  dsimp [Λ]
  field_simp [H.ne',(b_pos H ht).ne']
  ring

lemma rawSub_cont {a:ℝ}(ha:1/2≤a):ContinuousOn (rawSub a) (Ioo (0:ℝ) 1):=by
  intro z hz
  have B:ContinuousAt b z:=(b_jet hz.1 hz.2).continuousAt
  have H:ContinuousAt (h a) z:=(actual_h_jet ha hz.1 hz.2).continuousAt
  have D:ContinuousAt (d a) z:=(actual_d_jet ha hz.1 hz.2).continuousAt
  have E:ContinuousAt (fun z=>projectedHessian (eigenvalue a) z (h a z) (d a z)) z:=by
    unfold projectedHessian
    have A:=((H.pow 2).const_mul 2).div B (b_pos hz.1 hz.2).ne'
    have C:=((((B.const_mul 4).mul continuousAt_id).mul H).mul D)
    have F:=(B.pow 5).mul (D.pow 2)
    have G:=(B.mul_const (eigenvalue a)).mul (H.pow 2)
    exact (((A.sub C).add F).add G).div (continuousAt_id.pow 3) (pow_ne_zero _ hz.1.ne')
  exact (E.sub (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero _ hz.1.ne'))).continuousWithinAt
#print axioms true_raw_log_density
#print axioms rawSub_cont
end AdS5CFT4.Gauge.SphereShape
