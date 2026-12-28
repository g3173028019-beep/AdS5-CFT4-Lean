import AdS5CFT4.Gauge.DilatonRampProfile
import AdS5CFT4.Gauge.AxionHeatIRScaling
/-! Actual weak-anisotropy momentum drag from a neutral boosted
black D3 probe, independent of the finite-a thermal DC identity.
Reuse only the genuine radial primitive of a prior homogeneous
ramp; here the boundary axion is independent of lab time and
its physical source gradient is longitudinal. Metric backreaction
and hydrodynamic time dependence are kept at leading weak order. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionHeat.Boost
open Matrix Real Filter
open scoped Topology BigOperators
open AdS5CFT4.Gauge.DilatonRamp
abbrev I5:=Fin 5
def f(H r:ℝ):ℝ:=AdS5CFT4.Gauge.Vaidya.f 1 (H^4) r
def lorentz(g s:ℝ):Matrix I5 I5 ℝ:=
  !![g,0,-s,0,0;0,1,0,0,0;-s,0,g,0,0;0,0,0,1,0;0,0,0,0,1]
def restMetric(H r:ℝ):Matrix I5 I5 ℝ:=
  !![-f H r,1,0,0,0;1,0,0,0,0;0,0,r^2,0,0;0,0,0,r^2,0;0,0,0,0,r^2]
def metric(H r g s:ℝ):Matrix I5 I5 ℝ:=
  !![-f H r*g^2+r^2*s^2,g,g*s*(f H r-r^2),0,0;
      g,0,-s,0,0;
      g*s*(f H r-r^2),-s,-f H r*s^2+r^2*g^2,0,0;
      0,0,0,r^2,0;0,0,0,0,r^2]
def inverse(H r g s:ℝ):Matrix I5 I5 ℝ:=
  !![s^2/r^2,g,g*s/r^2,0,0;
     g,f H r,s,0,0;
     g*s/r^2,s,g^2/r^2,0,0;0,0,0,1/r^2,0;0,0,0,0,1/r^2]

theorem actual_metric(H r g s:ℝ):
    metric H r g s=(lorentz g s)ᵀ*restMetric H r*lorentz g s:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [metric,lorentz,restMetric,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply] <;>ring

theorem actual_inverse(H r g s:ℝ)(rp:r≠0)(boost:g^2-s^2=1):
    metric H r g s*inverse H r g s=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [metric,inverse,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
    field_simp [rp] <;> try ring
  · linear_combination (1-s^2)*r^2*boost
  · linear_combination -g*f H r*boost
  · linear_combination -g*s*r^2*boost
  · exact boost
  · linear_combination g*s*r^2*boost
  · linear_combination s*f H r*boost
  · linear_combination (g^2+1)*r^2*boost

-- The boost matrix has determinant 1; this is a direct finite
-- block determinant rather than inferred from the inverse.
theorem actual_volume(H r g s:ℝ)(rp:0<r)(boost:g^2-s^2=1):
    sqrt (-(metric H r g s).det)=r^3:=by
  let E:Fin 2⊕Fin 3≃I5:=finSumFinEquiv
  let P:=E.trans (Equiv.swap (1:I5) 2)
  have B0:(lorentz g s).submatrix P P=
      Matrix.fromBlocks (!![g,-s;-s,g]) (0:Matrix (Fin 2) (Fin 3) ℝ) (0:Matrix (Fin 3) (Fin 2) ℝ) (1:Matrix (Fin 3) (Fin 3) ℝ):=by
    ext i j;rcases i with i|i <;> rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
      norm_num [Matrix.submatrix,Matrix.fromBlocks,P,E,finSumFinEquiv,lorentz,Equiv.swap_apply_def,Equiv.trans_apply,Matrix.one_apply]
  have B:(lorentz g s).det=g^2-s^2:=by
    rw [←Matrix.det_submatrix_equiv_self P (lorentz g s),B0,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,Matrix.det_fin_two]
    norm_num
    ring
  have V0:(restMetric H r).submatrix E E=
      Matrix.fromBlocks (!![-f H r,1;1,0]) (0:Matrix (Fin 2) (Fin 3) ℝ) (0:Matrix (Fin 3) (Fin 2) ℝ)
        (Matrix.diagonal (fun _ : Fin 3=>r^2)):=by
    ext i j;rcases i with i|i <;> rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
      norm_num [Matrix.submatrix,Matrix.fromBlocks,E,finSumFinEquiv,restMetric,Matrix.diagonal]
  have V:(restMetric H r).det= -r^6:=by
    rw [←Matrix.det_submatrix_equiv_self E (restMetric H r),V0,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fin_two,Matrix.det_diagonal]
    norm_num [Fin.prod_univ_three]
    ring
  rw [actual_metric,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,B,V,boost]
  norm_num
  rw [show r^6=(r^3)^2 by ring,sqrt_sq (by positivity)]

def field(H a s r Z:ℝ):ℝ:=a*(Z+s*profile H r)
def gradient(H a s r:ℝ):I5→ℝ:=![0,a*s*V H r,a,0,0]
theorem true_gradient {H r:ℝ}(hp:0<H)(rp:0<r)(a s Z:ℝ):
    HasDerivAt (fun r=>field H a s r Z) (gradient H a s r 1) r ∧
      HasDerivAt (field H a s r) (gradient H a s r 2) Z:=by
  unfold field gradient
  constructor
  · convert ((((actual_profile_jet hp rp).const_mul s).const_add Z).const_mul a) using 1 <;>norm_num <;>ring
  · convert (((hasDerivAt_id Z).add_const (s*profile H r)).const_mul a) using 1 <;>norm_num

def flux(H a g s r:ℝ)(i:I5):ℝ:=sqrt (-(metric H r g s).det)*
  ∑j:I5,inverse H r g s i j*gradient H a s r j
theorem actual_radial_flux {H r:ℝ}(hp:0<H)(rp:0<r)(a g s:ℝ)(B:g^2-s^2=1):
    flux H a g s r 1=a*s*H^3:=by
  unfold flux
  rw [actual_volume H r g s rp B]
  norm_num [inverse,gradient,Fin.sum_univ_succ]
  have F:=actual_flux_factor hp rp
  change r^3*(1+f H r*V H r)=H^3 at F
  change r^3*(f H r*(a*s*V H r)+s*a)=a*s*H^3
  linear_combination a*s*F

theorem original_probe_equation {H r:ℝ}(hp:0<H)(rp:0<r)(a g s:ℝ)(B:g^2-s^2=1):
    HasDerivAt (fun r=>flux H a g s r 1) 0 r:=by
  apply (hasDerivAt_const r (a*s*H^3)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds rp] with y hy
  exact actual_radial_flux hp hy a g s B

theorem actual_static_UV(H a s Z:ℝ):Tendsto (fun r=>field H a s r Z) atTop (𝓝 (a*Z)):=by
  unfold field
  have T:=((UV_profile H).const_mul s).const_add Z |>.const_mul a
  simpa using T

theorem physical_horizon_regular {H:ℝ}(hp:0<H)(a s Z:ℝ):
    HasDerivAt (fun r=>field H a s r Z) (a*s*(-3/(4*H^2))) H:=by
  have J:= (true_gradient hp hp a s Z).1
  have E:gradient H a s H 1=a*s*(-3/(4*H^2)):=by unfold gradient;norm_num;rw [(horizon_profile hp).2];simp
  rwa [E] at J

#print axioms actual_inverse
#print axioms actual_volume
#print axioms true_gradient
#print axioms original_probe_equation
end AdS5CFT4.Gauge.AxionHeat.Boost
