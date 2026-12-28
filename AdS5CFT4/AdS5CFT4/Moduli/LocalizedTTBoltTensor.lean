import AdS5CFT4.Moduli.LocalizedTTStaticODE
/-! Regular-bolt boundary data from actual rotated normal-plane tensor.
The two independent polar frame eigenvalues must coincide at a smooth
center. At positive proper radius the Cartesian-oriented xx component
is B cos²φ+A sin²φ. Taking the two axial limits proves the condition;
we do not infer that arbitrary profiles satisfying it are smooth. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized.GL
open Filter Set Real
open scoped Topology

def orientedNormalXX(A B x y:ℝ):ℝ:=(B*x^2+A*y^2)/(x^2+y^2)
theorem normal_Xaxis(A B x:ℝ)(xp:0<x):orientedNormalXX A B x 0=B:=by
  unfold orientedNormalXX
  field_simp [xp.ne'];ring
theorem normal_Yaxis(A B y:ℝ)(yp:0<y):orientedNormalXX A B 0 y=A:=by
  unfold orientedNormalXX
  field_simp [yp.ne'];ring

/-- ρ↦r(ρ) is the actual proper radial coordinate function for a bolt,
or any continuous normal radius parameter with horizon value H.
A common continuous Cartesian-oriented extension necessarily has
A(H)=B(H). This is not a sufficient analytic regularity claim. -/
theorem regular_normal_tensor_equal {H:ℝ}{A B radial:ℝ→ℝ}
    (hA:ContinuousAt A H)(hB:ContinuousAt B H)(r0:radial 0=H)
    (rcont:ContinuousAt radial 0)(extension:ℝ×ℝ→ℝ)
    (continuousExtension:ContinuousAt extension (0,0))
    (xaxis:∀s>0,extension (s,0)=orientedNormalXX (A (radial s)) (B (radial s)) s 0)
    (yaxis:∀s>0,extension (0,s)=orientedNormalXX (A (radial s)) (B (radial s)) 0 s):
    A H=B H:=by
  have rx:Continuous (fun s:ℝ=>(s,(0:ℝ))):=by fun_prop
  have ry:Continuous (fun s:ℝ=>((0:ℝ),s)):=by fun_prop
  have cr:Tendsto radial (𝓝[>]0) (𝓝 H):=by
    rw [←r0];exact rcont.tendsto.mono_left nhdsWithin_le_nhds
  have ax:=hA.tendsto.comp cr
  have bx:=hB.tendsto.comp cr
  have ex:Tendsto (fun s:ℝ=>extension (s,0)) (𝓝[>]0) (𝓝 (extension (0,0))):=
    continuousExtension.tendsto.comp (rx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have ey:Tendsto (fun s:ℝ=>extension (0,s)) (𝓝[>]0) (𝓝 (extension (0,0))):=
    continuousExtension.tendsto.comp (ry.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have tX:Tendsto (fun s=>extension (s,0)) (𝓝[>]0) (𝓝 (B H)):=by
    apply bx.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [xaxis s hs,normal_Xaxis _ _ _ hs]
    rfl
  have tY:Tendsto (fun s=>extension (0,s)) (𝓝[>]0) (𝓝 (A H)):=by
    apply ax.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [yaxis s hs,normal_Yaxis _ _ _ hs]
    rfl
  exact (tendsto_nhds_unique tY ey).trans (tendsto_nhds_unique ex tX)
#print axioms regular_normal_tensor_equal
end AdS5CFT4.Moduli.Localized.GL
