import AdS5CFT4.Moduli.D3FluxChart
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # Genuine quartic NG coefficient of the five massless S⁵ modes
Worldsheet unit AdS₂ in conformal coordinates, z>0. The S⁵
coordinate y is twice the stereographic coordinate; use the
already proved Cartesian sphere tangent metric from D3FluxChart,
only as common geometry. Scale the actual field and both tangent
vectors by s, compute its literal induced Gram determinant and
fourth-order relative area coefficient by rationalized square root.
Physical string tension and tree-level source identification are
inputs. This is the bosonic internal-mode vertex, not full
Green–Schwarz quantum action.
-/
open Real Matrix Finset Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticNG
open AdS5CFT4.Moduli.IIB.RR (FChart δdot den stereo sVel ep stereo_metric)

def halfScale(s:ℝ)(v:FChart):FChart:=fun i ↦s*v i/2
def halfMetric(s:ℝ)(y p q:FChart):ℝ:=
  ep (sVel (halfScale s y) (halfScale s p)) (sVel (halfScale s y) (halfScale s q))
def factor(s u:ℝ):ℝ:=1/(1+s^2*u/4)^2

theorem dot_scaled(s:ℝ)(p q:FChart):
    δdot (halfScale s p) (halfScale s q)=s^2/4*δdot p q:=by
  unfold δdot halfScale
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _;ring

theorem actual_target_metric(s:ℝ)(y p q:FChart):
    halfMetric s y p q=s^2*factor s (δdot y y)*δdot p q:=by
  rw [halfMetric,stereo_metric,dot_scaled]
  unfold den factor
  rw [dot_scaled,div_pow]
  ring

def gram(z:ℝ)(v:Fin 2→FChart):Matrix (Fin 2) (Fin 2) ℝ:=Matrix.of (fun i j ↦z^2*δdot (v i) (v j))
def actualMetric(z s:ℝ)(y:FChart)(v:Fin 2→FChart):Matrix (Fin 2) (Fin 2) ℝ:=
  (1/z^2:ℝ) •(1:Matrix (Fin 2) (Fin 2) ℝ)+Matrix.of (fun i j ↦halfMetric s y (v i) (v j))
def raw(s u t d:ℝ):ℝ:=1+s^2*factor s u*t+s^4*factor s u^2*d
def area(s u t d:ℝ):ℝ:=sqrt (raw s u t d)

theorem actual_det {z:ℝ}(Z:0<z)(s:ℝ)(y:FChart)(v:Fin 2→FChart):
    z^4*(actualMetric z s y v).det=raw s (δdot y y) (gram z v).trace (gram z v).det:=by
  rw [Matrix.det_fin_two,Matrix.det_fin_two]
  unfold actualMetric gram raw Matrix.trace Matrix.diag
  simp only [Fin.sum_univ_succ,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.of_apply,
    smul_eq_mul,actual_target_metric]
  norm_num
  field_simp [Z.ne'] <;>ring

theorem actual_area {z:ℝ}(Z:0<z)(s:ℝ)(y:FChart)(v:Fin 2→FChart):
    z^2*sqrt (actualMetric z s y v).det=area s (δdot y y) (gram z v).trace (gram z v).det:=by
  unfold area
  rw [←actual_det Z,sqrt_mul (by positivity),show z^4=(z^2)^2 by ring,sqrt_sq (by positivity)]

theorem factor_limit(u:ℝ):Tendsto (fun s ↦factor s u) (𝓝 0) (𝓝 1):=by
  have C:ContinuousAt (fun s ↦factor s u) 0:=by unfold factor;fun_prop (disch:=norm_num)
  simpa [factor] using C.tendsto

theorem factor_remainder {u s:ℝ}(U:0≤u)(S:s≠0):
    (factor s u-1)/s^2= -(u/2+s^2*u^2/16)/(1+s^2*u/4)^2:=by
  have H:0<1+s^2*u/4:=by positivity
  unfold factor
  field_simp [S,H.ne'] <;>ring

theorem factor_remainder_limit {u:ℝ}(U:0≤u):
    Tendsto (fun s ↦(factor s u-1)/s^2) (𝓝[≠] (0:ℝ)) (𝓝 (-u/2)):=by
  have C:ContinuousAt (fun s ↦ -(u/2+s^2*u^2/16)/(1+s^2*u/4)^2) 0:=by fun_prop (disch:=norm_num)
  apply (show Tendsto (fun s ↦ -(u/2+s^2*u^2/16)/(1+s^2*u/4)^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (-u/2)) by simpa [neg_div] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℝ)))).congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  exact (factor_remainder U S).symm

theorem raw_limit(u t d:ℝ):Tendsto (fun s ↦raw s u t d) (𝓝 0) (𝓝 1):=by
  have C:ContinuousAt (fun s ↦raw s u t d) 0:=by unfold raw factor;fun_prop (disch:=norm_num)
  simpa [raw,factor] using C.tendsto

theorem area_limit(u t d:ℝ):Tendsto (fun s ↦area s u t d) (𝓝 0) (𝓝 1):=by
  simpa [area] using (raw_limit u t d).sqrt

theorem area_two_identity {s u t d:ℝ}(S:s≠0)(R:0≤raw s u t d):
    (area s u t d-1)/s^2=(factor s u*t+s^2*factor s u^2*d)/(area s u t d+1):=by
  have A:0<area s u t d+1:=by unfold area;positivity
  have E:area s u t d^2=raw s u t d:=sq_sqrt R
  unfold raw at E
  field_simp [S,A.ne']
  linear_combination E

theorem area_two_limit(u t d:ℝ):
    Tendsto (fun s ↦(area s u t d-1)/s^2) (𝓝[≠] (0:ℝ)) (𝓝 (t/2)):=by
  have F:=factor_limit u
  have S: Tendsto (fun s:ℝ ↦s^2) (𝓝 (0:ℝ)) (𝓝 0):=by
    have C:ContinuousAt (fun s:ℝ ↦s^2) 0:=by fun_prop
    simpa using C.tendsto
  have B:=((F.mul_const t).add ((S.mul (F.pow 2)).const_mul d))
  have D: Tendsto (fun s ↦area s u t d+1) (𝓝 0) (𝓝 2):=by convert (area_limit u t d).add_const 1 using 1 <;> norm_num
  have L: Tendsto (fun s ↦(factor s u*t+s^2*factor s u^2*d)/(area s u t d+1)) (𝓝 0) (𝓝 (t/2)):=by
    convert B.div D (by norm_num) using 1
    · funext s;simp only [Pi.div_apply];ring
    · norm_num
  apply (L.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,(raw_limit u t d).eventually (lt_mem_nhds (by norm_num:0<(1:ℝ))) |>.filter_mono nhdsWithin_le_nhds] with s N P
  exact (area_two_identity N P.le).symm

theorem area_four_identity {s u t d:ℝ}(S:s≠0)(R:0≤raw s u t d):
    (area s u t d-1-s^2*t/2)/s^4=
      (((factor s u-1)/s^2)*t+factor s u^2*d-t/2*((area s u t d-1)/s^2))/(area s u t d+1):=by
  have A:0<area s u t d+1:=by unfold area;positivity
  have E:area s u t d^2=raw s u t d:=sq_sqrt R
  unfold raw at E
  field_simp [S,A.ne']
  linear_combination 2*E

theorem physical_quartic {u:ℝ}(U:0≤u)(t d:ℝ):
    Tendsto (fun s ↦(area s u t d-1-s^2*t/2)/s^4)
      (𝓝[≠] (0:ℝ)) (𝓝 (d/2-t^2/8-u*t/4)):=by
  have F:=(factor_limit u).mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℝ)))
  have S:=factor_remainder_limit U
  have T:=area_two_limit u t d
  have D:=((area_limit u t d).add_const 1).mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℝ)))
  have L:=(((S.mul_const t).add ((F.pow 2).mul_const d)).sub (T.const_mul (t/2))).div D (by norm_num)
  have E: ((-u/2)*t+1^2*d-t/2*(t/2))/(1+1)=d/2-t^2/8-u*t/4:=by ring
  rw [E] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin,(raw_limit u t d).eventually (lt_mem_nhds (by norm_num:0<(1:ℝ))) |>.filter_mono nhdsWithin_le_nhds] with s N P
  exact (area_four_identity N P.le).symm

theorem trace_det (H:Matrix (Fin 2) (Fin 2) ℝ):
    H.det/2-H.trace^2/8=H.trace^2/8-(H*H).trace/4:=by
  rw [Matrix.det_fin_two]
  simp [Matrix.trace,Matrix.diag,Fin.sum_univ_succ,Matrix.mul_apply]
  ring

#print axioms actual_det
#print axioms physical_quartic
#print axioms trace_det
end AdS5CFT4.Localization.DefectQuarticNG
