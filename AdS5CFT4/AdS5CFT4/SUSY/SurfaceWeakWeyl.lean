import AdS5CFT4.SUSY.SurfaceWeakAngular
/-! Original flat 4d polar spectator radial equation, with
transverse angle covariant KK eigenvalue and the genuine
Cartan double-commutator mass. The local Weyl rescaling
a=f/r gives the actual AdS3×S1 operator, including the
conformal −1 mass shift (not inserted from a dimension
table). Valid for r>0 in the original punctured defect
chart. No distributional extension through r=0. -/
noncomputable section
open Matrix BigOperators Real Filter
open scoped Topology
namespace AdS5CFT4.SUSY.SurfaceWeak

def original(f:ℝ→ℝ)(r:ℝ):ℝ:=f r/r
def originalFirst(f df:ℝ→ℝ)(r:ℝ):ℝ:=df r/r-f r/r^2
lemma actual_original_jet(f df:ℝ→ℝ){r:ℝ}(rp:0<r)(h:HasDerivAt f (df r) r):
 HasDerivAt (original f) (originalFirst f df r) r:=by
 unfold original originalFirst
 apply (h.fun_div (hasDerivAt_id' r) rp.ne').congr_deriv
 field_simp [rp.ne'] <;>ring
lemma actual_original_second(f df:ℝ→ℝ)(ddf:ℝ){r:ℝ}(rp:0<r)
 (h:∀z:ℝ,0<z→HasDerivAt f (df z) z)(hd:HasDerivAt df ddf r):
 HasDerivAt (deriv (original f)) (ddf/r-2*df r/r^2+2*f r/r^3) r:=by
 have E:deriv (original f)=ᶠ[𝓝 r] originalFirst f df:=by
  filter_upwards [eventually_gt_nhds rp] with z hz
  exact (actual_original_jet f df hz (h z hz)).deriv
 have a:=hd.fun_div (hasDerivAt_id' r) rp.ne'
 have b:HasDerivAt (fun t:ℝ=>t^2) (2*r) r:=by simpa using (hasDerivAt_pow 2 r)
 have c:HasDerivAt (fun t=>f t/t^2) ((df r*r^2-f r*(2*r))/(r^2)^2) r:=
  (h r rp).fun_div b (pow_ne_zero 2 rp.ne')
 have J:HasDerivAt (originalFirst f df) ((ddf*r-df r*1)/r^2-((df r*r^2-f r*(2*r))/(r^2)^2)) r:=
  a.fun_sub c
 apply (J.congr_of_eventuallyEq E).congr_deriv
 field_simp [rp.ne'] <;>ring
def flatRadial(f:ℝ→ℝ)(r:ℝ):ℝ:=deriv (deriv f) r+deriv f r/r
theorem actual_Weyl_radial(f df:ℝ→ℝ)(ddf k mang:ℝ){r:ℝ}(rp:0<r)
 (h:∀z:ℝ,0<z→HasDerivAt f (df z) z)(hd:HasDerivAt df ddf r):
 r^3*(flatRadial (original f) r-k^2*original f r-mang/r^2*original f r)=
 r^2*ddf-r*df r-k^2*r^2*f r-(mang-1)*f r:=by
 rw [flatRadial,(actual_original_second f df ddf rp h hd).deriv,(actual_original_jet f df rp (h r rp)).deriv]
 unfold original originalFirst
 field_simp [rp.ne'] <;>ring
theorem physical_Weyl_easy {N:ℕ}(α b g:Color N)(i j:Fin N)(n:ℤ)(k:ℝ)(f df:ℝ→ℝ)(ddf:ℝ)
 {r:ℝ}(rp:0<r)(h:∀z:ℝ,0<z→HasDerivAt f (df z) z)(hd:HasDerivAt df ddf r):
 r^3*(flatRadial (original f) r-k^2*original f r-
    (((n:ℝ)-delta α i j)^2+gapSq b g i j)/r^2*original f r)=
 r^2*ddf-r*df r-k^2*r^2*f r-effectiveSq α b g i j n*f r:=
 actual_Weyl_radial f df ddf k _ rp h hd

open ScalarHeat AdS5CFT4.Gauge
lemma actual_fix_vanish {N:ℕ}(b g:Color N)(ψ r:ℝ)(M:CMat N):fixHess (background b g ψ r) (fluct M)=0:=by
 unfold fixHess
 simp [Fin.sum_univ_three,dB,background,fluct,bracket,Matrix.trace_zero]
theorem true_spectator_quadratic {N:ℕ}(b g:Color N)(ψ r:ℝ)(M:CMat N):
 bareHess (background b g ψ r) (fluct M)=
 (1/2:ℂ)*Matrix.trace (M*actualHessOp (background b g ψ r) (fluct M) 2):=by
 have H:=actual_gauge_fixed_hessian (background b g ψ r) (fluct M)
 unfold gaugeFixedHess at H
 rw [actual_fix_vanish,add_zero] at H
 simpa [Fin.sum_univ_three,fluct,Matrix.trace_zero] using H
#print axioms actual_Weyl_radial
#print axioms physical_Weyl_easy
#print axioms true_spectator_quadratic
end AdS5CFT4.SUSY.SurfaceWeak
