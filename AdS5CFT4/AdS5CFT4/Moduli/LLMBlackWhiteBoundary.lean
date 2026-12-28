import AdS5CFT4.Moduli.LLMPoissonMass

/-! LLM black/white disk data are actual boundary values of an
integral on the full plane. No finite-area assumption on a measurable
droplet is required for the basic interpolation and local recovery. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Complex Real Set Filter Metric MeasureTheory
open scoped Topology
def seen (D:Set ℂ)(w:ℂ):Set ℂ:={p|w-p∈D}
def filling(D:Set ℂ)(w:ℂ)(y:ℝ):ℝ:=∫p in seen D w,K y p
def zfield(D:Set ℂ)(w:ℂ)(y:ℝ):ℝ:=1/2-filling D w y
theorem seen_meas{D:Set ℂ}(h:MeasurableSet D)(w:ℂ):MeasurableSet (seen D w):=
  (continuous_const.sub continuous_id).measurable h
theorem nonneg_K(y:ℝ)(p:ℂ):0≤K y p:=by unfold K rad;positivity
theorem range_field (D:Set ℂ)(w:ℂ){y:ℝ}(hy:0<y):
    -(1/2)≤zfield D w y ∧ zfield D w y≤1/2 :=by
  have lo:0≤filling D w y:=integral_nonneg (nonneg_K _)
  have hi:filling D w y≤1:=by rw [←K_mass hy];exact setIntegral_le_integral (K_int hy) (.of_forall (nonneg_K _))
  unfold zfield;constructor <;>linarith
theorem complement{D:Set ℂ}(h:MeasurableSet D)(w:ℂ){y:ℝ}(hy:0<y):
    filling Dᶜ w y=1-filling D w y :=by
  change (∫p in (seen D w)ᶜ,K y p)=1-∫p in seen D w,K y p
  have e:=integral_add_compl (seen_meas h w) (K_int hy)
  rw [K_mass hy] at e;linarith
theorem white_error {D:Set ℂ}{w:ℂ}{y R:ℝ}(hy:0<y)(hR:0≤R)
    (white:∀p:ℂ,‖p-w‖≤R→p∉D):0≤filling D w y ∧ filling D w y≤y^2/(R^2+y^2) :=by
  have sub:seen D w ⊆ {p:ℂ|R<‖p‖}:=by
    intro p hp
    change R < ‖p‖; apply lt_of_not_ge;intro h
    apply white (w-p) _ hp
    simpa [sub_sub_cancel_left,norm_neg] using h
  refine ⟨integral_nonneg (nonneg_K _),?_⟩
  rw [←K_tail hy hR];exact setIntegral_mono_set (K_int hy).integrableOn (.of_forall (nonneg_K _)) sub.eventuallySubset
theorem black_error {D:Set ℂ}(h:MeasurableSet D){w:ℂ}{y R:ℝ}(hy:0<y)(hR:0≤R)
    (black:∀p:ℂ,‖p-w‖≤R→p∈D):0≤1-filling D w y ∧ 1-filling D w y≤y^2/(R^2+y^2) :=by
  rw [←complement h w hy];exact white_error hy hR (fun p hp hbad↦hbad (black p hp))

theorem white_trace {D:Set ℂ}{w:ℂ}{R:ℝ}(hR:0<R)(white:∀p:ℂ,‖p-w‖≤R→p∉D):
    Tendsto (zfield D w) (𝓝[>] 0) (𝓝 (1/2)) :=by
  have c:ContinuousAt (fun y:ℝ↦y^2/(R^2+y^2)) 0:=by fun_prop (disch:=positivity)
  have l:Tendsto (fun y:ℝ↦y^2/(R^2+y^2)) (𝓝[>] 0) (𝓝 0):=by simpa using c.tendsto.mono_left nhdsWithin_le_nhds
  have f:Tendsto (filling D w) (𝓝[>] 0) (𝓝 0):=by
    apply squeeze_zero' _ _ l
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy using (white_error hy hR.le white).1
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy using (white_error hy hR.le white).2
  unfold zfield; simpa only [sub_zero] using f.const_sub (1/2 : ℝ)
theorem black_trace {D:Set ℂ}(h:MeasurableSet D){w:ℂ}{R:ℝ}(hR:0<R)(black:∀p:ℂ,‖p-w‖≤R→p∈D):
    Tendsto (zfield D w) (𝓝[>] 0) (𝓝 (-(1/2))) :=by
  have t:=white_trace (D:=Dᶜ) hR (fun p hp hbad↦hbad (black p hp))
  apply t.neg.congr';filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
  unfold zfield;rw [complement h w hy];ring
#print axioms black_trace
#print axioms white_trace
end AdS5CFT4.Moduli.LLM
