import AdS5CFT4.Moduli.SpatialWilsonWide
import AdS5CFT4.Moduli.SpatialWilsonRenormalization
/-! The classical connected spatial saddle has physical
renormalized area per area tending to a **nonzero** tension at
positive temperature, unlike the timelike screened pair. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialWilson
open Real Filter Set MeasureTheory
open scoped Topology

theorem spatial_area_per_width:Tendsto (fun Z=>ren Z/width Z) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  have w:=spatial_width_diverges
  have K:Tendsto (fun Z:ℝ=>1/Z^2) (𝓝[<] 1) (𝓝 1):=by
    have C:ContinuousAt (fun Z:ℝ=>1/Z^2) 1:=by fun_prop (disch:=norm_num)
    simpa using C.tendsto.mono_left nhdsWithin_le_nhds
  have D:Tendsto (fun Z=>2*((∫t in Ioo (0:ℝ) 1,corr Z t)-1)/Z/width Z) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have S:Tendsto (fun Z=>8/width Z) (𝓝[<] (1:ℝ)) (𝓝 0):=tendsto_const_nhds.div_atTop w
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall fun _=>norm_nonneg _) _ S
    filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ)<1 by norm_num),w.eventually_gt_atTop 0] with Z hZ wz
    have h:Z∈Ioo (0:ℝ) 1:=⟨by linarith [hZ.1],hZ.2⟩
    have B:=corr_integral_bound h
    rw [Real.norm_eq_abs,abs_div,abs_div,abs_of_pos h.1,abs_of_pos wz,
      abs_of_nonpos (show 2*((∫t in Ioo (0:ℝ) 1,corr Z t)-1)≤0 by linarith [B.2])]
    apply div_le_div_of_nonneg_right _ wz.le
    apply (div_le_iff₀ h.1).mpr
    linarith [B.1,hZ.1]
  have L:=K.add D
  simp only [add_zero] at L
  apply L.congr'
  filter_upwards [w.eventually_gt_atTop 0] with Z wZ
  unfold ren
  field_simp [wZ.ne'] <;>ring

/-- Physical horizon depth is z_h=1/(πT); the worldsheet
area density is L²/(2πα′) per dimensionless area. -/
def physicalTension(L α T:ℝ):ℝ:=L^2/(2*π*α)*(π*T)^2

theorem thermal_spatial_tension{L α lam T:ℝ}(Lp:0<L)(ap:0<α)
    (R:L^4=lam*α^2):
    physicalTension L α T=π*sqrt lam*T^2/2:=by
  have q:0<π:=Real.pi_pos
  have lamp:0<lam:=by
    have E:lam=L^4/α^2:=(eq_div_iff (pow_ne_zero 2 ap.ne')).mpr R.symm
    rw [E];positivity
  have Q:L^2/α=sqrt lam:=by
    apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt lamp.le,div_pow]
    exact (div_eq_iff (pow_ne_zero 2 ap.ne')).mpr (by nlinarith only [R])
  unfold physicalTension
  calc
    _=π*(L^2/α)*T^2/2:=by field_simp [ap.ne',q.ne'] <;>ring
    _=_:=by rw [Q]

#print axioms spatial_area_per_width
#print axioms thermal_spatial_tension
end AdS5CFT4.Moduli.SpatialWilson
