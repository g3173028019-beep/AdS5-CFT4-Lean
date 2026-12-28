import AdS5CFT4.Moduli.SpatialCircleStringMinimum
import AdS5CFT4.Moduli.StretchedString
/-! Genuine confining linear asymptotic among the radial-graph
connected static competitors. The estimate is uniform in large UV
cutoff after the two R mass counterterms: R and separation can tend
to infinity independently (or together), with no prescribed ordering.
No claims about the full Wilson path integral or all worldsheet
topologies. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle.String
open Real Filter Set
open scoped Topology

private theorem choose_floor {L H δ:ℝ}(lp:0<L)(hp:0<H)(dp:0<δ):
    ∃m>H,horizontal L m≤horizontal L H+δ/2:=by
  let h:=min 1 (δ*L^2/(2*(2*H+1)))
  have hP:0<h:=lt_min (by norm_num) (by positivity)
  have h1:h≤1:=min_le_left _ _
  have h2:h≤δ*L^2/(2*(2*H+1)):=min_le_right _ _
  have cP:0<2*H+1:=by positivity
  have p:h*(2*H+h)≤δ*L^2/2:=by
    calc
      _≤h*(2*H+1):=mul_le_mul_of_nonneg_left (by linarith) hP.le
      _≤δ*L^2/(2*(2*H+1))*(2*H+1):=mul_le_mul_of_nonneg_right h2 cP.le
      _=_:=by field_simp [cP.ne'] <;> ring
  refine ⟨H+h,by linarith,?_⟩
  unfold horizontal
  have e:(H+h)^2/L^2=H^2/L^2+h*(2*H+h)/L^2:=by ring
  rw [e]
  have a:= (div_le_div_of_nonneg_right p (sq_nonneg L))
  have eq:δ*L^2/2/L^2=δ/2:=by field_simp [lp.ne']
  rw [eq] at a
  linarith

theorem uniform_margin {L H δ:ℝ}(lp:0<L)(hp:0<H)(dp:0<δ):
    ∃m>H,∃D>0,∀ell≥D,∀R≥m,
      |measuredLength L H R ell/ell-horizontal L H|≤δ:=by
  obtain ⟨m,hm,mNear⟩:=choose_floor lp hp dp
  let C:=2*H^4/(3*Black.wcut H m*m^3)
  have wp:=Black.wcut_pos hp hm
  have mp:=hp.trans hm
  have cp:0<C:=by unfold C;positivity
  let D:=1+4*L^2/(3*H)+8*H/(3*δ)+2*C/δ
  have t1:0<4*L^2/(3*H):=by positivity
  have t2:0<8*H/(3*δ):=by positivity
  have t3:0<2*C/δ:=by positivity
  have Dp:0<D:=by unfold D;positivity
  refine ⟨m,hm,D,Dp,?_⟩
  intro ell el R mr
  have ep:=Dp.trans_le el
  have large:4*L^2/(3*H)≤ell:=by unfold D at el;linarith
  have large2:8*H/(3*δ)≤ell:=by unfold D at el;linarith
  have large3:2*C/δ≤ell:=by unfold D at el;linarith
  have low:=all_lower lp hp (hm.trans_le mr) large
  have upper:=all_upper lp hp hm mr large
  change measuredLength L H R ell≤horizontal L m*ell+C at upper
  have lowerMargin:8*H/3≤δ*ell:=by
    have h:8*H≤ell*(3*δ):=(div_le_iff₀ (by positivity)).mp large2
    linarith
  have upperMargin:C≤(δ/2)*ell:=by
    have h:2*C≤ell*δ:=(div_le_iff₀ dp).mp large3
    linarith
  apply abs_le.mpr
  constructor
  · have e:horizontal L H-δ≤measuredLength L H R ell/ell:=by
      apply (le_div_iff₀ ep).mpr
      linarith
    linarith
  · have e:measuredLength L H R ell/ell≤horizontal L H+δ:=by
      apply (div_le_iff₀ ep).mpr
      have a:=mul_le_mul_of_nonneg_right mNear ep.le
      linarith
    linarith

/-- Simultaneous large separation and cutoff in the ordinary product
order. An asymptotic slope exists for the actual variational infimum;
in particular no prior existence of an extremizing curve is assumed. -/
theorem optical_confining_limit {L H:ℝ}(lp:0<L)(hp:0<H):
    Tendsto (fun z:ℝ×ℝ=>measuredLength L H z.2 z.1/z.1) atTop (𝓝 (horizontal L H)):=by
  rw [Metric.tendsto_nhds]
  intro ε ep
  obtain ⟨m,hm,D,Dp,h⟩:=uniform_margin lp hp (show 0<ε/2 by positivity)
  filter_upwards [eventually_ge_atTop (D,m)] with z hz
  rw [Real.dist_eq]
  exact (h z.1 hz.1 z.2 hz.2).trans_lt (by linarith)

def renEnergy(α L H R ell:ℝ):ℝ:=stringTension α*measuredLength L H R ell

theorem physical_confining_limit {α L H:ℝ}(lp:0<L)(hp:0<H):
    Tendsto (fun z:ℝ×ℝ=>renEnergy α L H z.2 z.1/z.1) atTop
      (𝓝 (stringTension α*horizontal L H)):=by
  have h:=(optical_confining_limit lp hp).const_mul (stringTension α)
  apply h.congr'
  filter_upwards with z
  unfold renEnergy
  ring

theorem D3_confining_tension {α L ℓ lam:ℝ}
    (ap:0<α)(lp:0<L)(sp:0<ℓ)(lamp:0<lam)(flux:L^4=lam*α^2):
    stringTension α*horizontal L (capRadius L ℓ)=π*sqrt lam/(2*ℓ^2):=by
  have t:L^2/α=sqrt lam:=by
    symm
    apply (sqrt_eq_iff_eq_sq lamp.le (by positivity)).mpr
    field_simp [ap.ne']
    linarith
  rw [←t]
  unfold stringTension stringScale horizontal capRadius
  field_simp [ap.ne',lp.ne',sp.ne',pi_ne_zero]
  <;>ring

#print axioms uniform_margin
#print axioms physical_confining_limit
#print axioms D3_confining_tension
end AdS5CFT4.Moduli.SpatialCircle.String
