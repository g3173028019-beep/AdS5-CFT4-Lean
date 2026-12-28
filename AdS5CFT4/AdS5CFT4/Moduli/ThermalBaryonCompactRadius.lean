import AdS5CFT4.Moduli.ThermalBaryonUVRadius
import Mathlib.MeasureTheory.Function.JacobianOneDim
/-! True change of variables r=R/u, 0<u<1, on the outward NG
graph. The resulting regular compact integral is suitable for
parameter-dependent boundary-radius limits. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalBaryon
open Real Set Filter MeasureTheory ThermalSchwinger
open scoped Interval Topology

def den1(z u:ℝ):ℝ:=1-z*u^4
def den2(z γ u:ℝ):ℝ:=1-(z+γ^2*(1-z))*u^4
def radiusKernel(z γ u:ℝ):ℝ:=u^2/(sqrt (den1 z u)*sqrt (den2 z γ u))
def compactRadius(L R z γ:ℝ):ℝ:=L^2/R*γ*sqrt (1-z)*∫u in (0:ℝ)..1,radiusKernel z γ u

theorem compact_den_pos {z γ u:ℝ}(Z:z∈Ico (0:ℝ) 1)(G:γ∈Ico (0:ℝ) 1)(U:u∈Icc (0:ℝ) 1):
    0<den1 z u ∧ 0<den2 z γ u:=by
  have A:u^4≤1:=by simpa using pow_le_pow_left₀ U.1 U.2 4
  have B:γ^2<1:=by nlinarith [mul_pos (sub_pos.mpr G.2) (show 0<1+γ by linarith [G.1])]
  have C:0≤z+γ^2*(1-z):=by positivity [Z.1,sub_nonneg.mpr Z.2.le]
  have D:z+γ^2*(1-z)<1:=by nlinarith [mul_pos (sub_pos.mpr B) (sub_pos.mpr Z.2)]
  unfold den1 den2
  constructor <;> nlinarith [mul_nonneg Z.1 (sub_nonneg.mpr A),mul_nonneg C (sub_nonneg.mpr A)]

theorem actual_opt_compact(P:Params){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    opt P (P.R/u)=P.R^2/(u^2*P.L^2)*sqrt (den1 (ratio P P.R) u):=by
  have R:=radius_pos P P.HR
  have RR:P.R≤P.R/u:=by rw [le_div_iff₀ U.1];nlinarith [mul_nonneg R.le (sub_nonneg.mpr U.2)]
  have Hr:=P.HR.trans_le RR
  have Z:=ratio_range P P.HR
  have D:0<den1 (ratio P P.R) u:=(compact_den_pos ⟨Z.1.le,Z.2⟩ (by norm_num: (0:ℝ)∈Ico 0 1) ⟨U.1.le,U.2⟩).1
  apply (sq_eq_sq₀ (optPos P Hr).le (by positivity)).1
  rw [opt_square P Hr,mul_pow,div_pow,sq_sqrt D.le]
  unfold den1 ratio
  field_simp [R.ne',U.1.ne',P.Lp.ne'] <;>ring

theorem actual_opt_vertex(P:Params):
    opt P P.R=P.R^2/P.L^2*sqrt (1-ratio P P.R):=by
  simpa [den1] using actual_opt_compact P (show (1:ℝ)∈Ioc 0 1 by norm_num)

theorem actual_denom_compact(P:Params){u γ:ℝ}(U:u∈Ioc (0:ℝ) 1)(G:γ∈Ico (0:ℝ) 1):
    sqrt ((opt P (P.R/u))^2-(pExt P γ)^2)=
      P.R^2/(u^2*P.L^2)*sqrt (den2 (ratio P P.R) γ u):=by
  have R:=radius_pos P P.HR
  have RR:P.R≤P.R/u:=by rw [le_div_iff₀ U.1];nlinarith [mul_nonneg R.le (sub_nonneg.mpr U.2)]
  have Z:=ratio_range P P.HR
  have D:=compact_den_pos ⟨Z.1.le,Z.2⟩ G ⟨U.1.le,U.2⟩
  apply (sqrt_eq_iff_eq_sq (outDenPos P G RR).le (by positivity)).2
  rw [actual_opt_compact P U,pExt,actual_opt_vertex]
  simp_rw [mul_pow,sq_sqrt D.1.le,sq_sqrt D.2.le,sq_sqrt (sub_nonneg.mpr Z.2.le)]
  unfold den1 den2
  field_simp [U.1.ne',P.Lp.ne'] <;>ring

theorem actual_compact_density(P:Params){u γ:ℝ}(U:u∈Ioc (0:ℝ) 1)(G:γ∈Ico (0:ℝ) 1):
    (P.R/u^2)*outSlope P γ (P.R/u)=
      (P.L^2/P.R*γ*sqrt (1-ratio P P.R))*radiusKernel (ratio P P.R) γ u:=by
  have R:=radius_pos P P.HR
  have Z:=ratio_range P P.HR
  have D:=compact_den_pos ⟨Z.1.le,Z.2⟩ G ⟨U.1.le,U.2⟩
  unfold outSlope
  rw [actual_denom_compact P U G,actual_opt_compact P U,pExt,actual_opt_vertex]
  unfold radiusKernel
  field_simp [R.ne',U.1.ne',P.Lp.ne',(sqrt_pos.mpr D.1).ne',(sqrt_pos.mpr D.2).ne'] <;>ring

theorem compact_boundary_radius(P:Params){γ:ℝ}(G:γ∈Ico (0:ℝ) 1):
    boundaryRadius P γ=compactRadius P.L P.R (ratio P P.R) γ:=by
  have R:=radius_pos P P.HR
  let F:ℝ→ℝ:=fun u=>P.R/u
  have D(u:ℝ)(hu:u∈Ioo (0:ℝ) 1):HasDerivWithinAt F (-P.R/u^2) (Ioo 0 1) u:=by
    apply HasDerivAt.hasDerivWithinAt
    have H:=((hasDerivAt_const u P.R).fun_div (hasDerivAt_id' u) hu.1.ne')
    simpa [F] using H
  have inj:InjOn F (Ioo 0 1):=by
    intro u U v V E
    change P.R/u=P.R/v at E
    field_simp [U.1.ne',V.1.ne'] at E
    exact E.symm
  have image:F '' Ioo (0:ℝ) 1=Ioi P.R:=by
    ext r;constructor
    · rintro ⟨u,U,rfl⟩
      change P.R<P.R/u
      rw [lt_div_iff₀ U.1]
      nlinarith [mul_pos R (sub_pos.mpr U.2)]
    · intro hr
      have rp:=R.trans hr
      refine ⟨P.R/r,⟨div_pos R rp,(div_lt_one rp).2 hr⟩,?_⟩
      unfold F;field_simp [R.ne',rp.ne']
  have I:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo D inj (outSlope P γ)
  rw [image] at I
  unfold boundaryRadius compactRadius
  rw [I,←intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1),
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u U
  dsimp only [F]
  rw [smul_eq_mul,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr R.le) (sq_nonneg u)),neg_div,neg_neg]
  exact actual_compact_density P ⟨U.1,U.2.le⟩ G

#print axioms actual_compact_density
#print axioms compact_boundary_radius
end AdS5CFT4.Moduli.ThermalBaryon
