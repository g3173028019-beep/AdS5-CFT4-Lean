import AdS5CFT4.Gauge.SphereShapeJacobi
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! True near-boundary logarithmic density of the spherical
Jacobi functional. The coefficient is forced by a unit source and
the actual finite derivative in t=1−z². The next leaves realize
this branch by an Euler integral; those analytic existence
conditions are kept explicit here. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereShape
open Real Set Filter
open scoped Topology

lemma z_zero:Tendsto (fun z:ℝ=>z) (𝓝[>] 0) (𝓝 0):=
  tendsto_id.mono_left nhdsWithin_le_nhds
lemma b_UV:Tendsto b (𝓝[>] 0) (𝓝 1):=by
  have C:Continuous b:=by unfold b;fun_prop
  simpa [b] using C.continuousAt (x:=0) |>.tendsto.mono_left nhdsWithin_le_nhds
lemma b_shift:Tendsto (fun z:ℝ=>(b z-1)/z^2) (𝓝[>] 0) (𝓝 (-1/2)):=by
  have J:Tendsto (fun z:ℝ=> (-1:ℝ)/(b z+1)) (𝓝[>] 0) (𝓝 (-1/2)):=by
    convert (tendsto_const_nhds (x:=(-1:ℝ))).div (b_UV.add_const 1) (by norm_num) using 1 <;>norm_num
  apply J.congr'
  have E:∀ᶠ z:ℝ in 𝓝[>] 0,z<1:=(Iio_mem_nhds (show (0:ℝ)<1 by norm_num)) |> mem_nhdsWithin_of_mem_nhds
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),E] with z hz ht
  have H:0<z:=hz
  have B:=b_square H ht
  field_simp [H.ne',show b z+1≠0 by linarith [b_pos H ht]]
  linear_combination -B
lemma t_UV:Tendsto (fun z:ℝ=>1-z^2) (𝓝[>] 0) (𝓝[<] 1):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using (z_zero.pow 2).const_sub 1,?_⟩
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
  have p:0<z:=hz
  show 1-z^2<1
  nlinarith

/-- Source and first normalized radial derivative in the actual
hemisphere coordinate. gD is the ordinary interior derivative. -/
def graphProfile(g:ℝ→ℝ)(z:ℝ):ℝ:=g (1-z^2)
def graphDerivative(gD:ℝ→ℝ)(z:ℝ):ℝ:= -2*z*gD (1-z^2)
theorem graph_jet {g gD:ℝ→ℝ}{z:ℝ}(D:HasDerivAt g (gD (1-z^2)) (1-z^2)):
    HasDerivAt (graphProfile g) (graphDerivative gD z) z:=by
  convert D.comp z ((hasDerivAt_pow 2 z).const_sub 1) using 1
  · rfl
  · unfold graphDerivative;ring

theorem UV_branch {g gD:ℝ→ℝ}{Λ:ℝ}(unit:g 1=1)
    (d1:HasDerivWithinAt g ((Λ-2)/4) (Iio (1:ℝ)) 1)
    (dlim:Tendsto gD (𝓝[<] (1:ℝ)) (𝓝 ((Λ-2)/4))):
    Tendsto (graphProfile g) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun z=>(graphProfile g z-1)/z^2) (𝓝[>] 0) (𝓝 (-(Λ-2)/4)) ∧
    Tendsto (fun z=>graphDerivative gD z/z) (𝓝[>] 0) (𝓝 (-(Λ-2)/2)):=by
  have U:=d1.continuousWithinAt.tendsto.comp t_UV
  rw [unit] at U
  refine ⟨U,?_,?_⟩
  · have S:=(hasDerivWithinAt_iff_tendsto_slope' (show (1:ℝ)∉Iio 1 by simp)).mp d1
    have T:=(S.comp t_UV).neg
    convert T.congr' (show (fun z=> -(slope g 1 (1-z^2))) =ᶠ[𝓝[>] (0:ℝ)]
        (fun z=>(graphProfile g z-1)/z^2) from ?_) using 1
    · ring
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
      unfold graphProfile
      rw [slope_def_field,unit]
      have H:0<z:=hz
      field_simp [H.ne']
      ring
  · have T:=(dlim.comp t_UV).const_mul (-2)
    convert T.congr' (show (fun z=> -2*gD (1-z^2))=ᶠ[𝓝[>] (0:ℝ)]
        (fun z=>graphDerivative gD z/z) from ?_) using 1
    · ring
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
      have H:0<z:=hz
      unfold graphDerivative;field_simp [H.ne']

def subtractedDensity(Λ:ℝ)(h d:ℝ→ℝ)(z:ℝ):ℝ:=energy Λ z (h z) (d z)-(Λ-2)/z^3
theorem true_log_density {Λ:ℝ}{h d:ℝ→ℝ}
    (hu:Tendsto h (𝓝[>] 0) (𝓝 1))
    (hs:Tendsto (fun z=>(h z-1)/z^2) (𝓝[>] 0) (𝓝 (-(Λ-2)/4)))
    (hd:Tendsto (fun z=>d z/z) (𝓝[>] 0) (𝓝 (-(Λ-2)/2))):
    Tendsto (fun z=>z*subtractedDensity Λ h d z) (𝓝[>] 0) (𝓝 (-(Λ*(Λ-2))/4)):=by
  have D:=((b_UV.pow 5).mul (hd.pow 2)).add
      ((b_shift.add ((b_UV.mul hs).mul (hu.add_const 1))).const_mul (Λ-2))
  have E:(1:ℝ)^5*(-(Λ-2)/2)^2+(Λ-2)*(-1/2+1*(-(Λ-2)/4)*(1+1))=-(Λ*(Λ-2))/4:=by ring
  rw [E] at D
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
  unfold subtractedDensity energy p q
  have H:0<z:=hz
  field_simp [H.ne'] <;>ring
#print axioms UV_branch
#print axioms true_log_density
end AdS5CFT4.Gauge.SphereShape
