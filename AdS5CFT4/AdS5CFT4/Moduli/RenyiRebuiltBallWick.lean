import AdS5CFT4.Gauge.StressNormalization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Post-CP3 reconstruction: ordinary ball stress/modular covariance.
Set radius R=1 (general R by conformal rescaling). Angular variable
c=cosθ, exact sphere measure 2π dc, and independent radial r²dr.
The stress insertion lies at d>1; all points are separated. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Set MeasureTheory Filter AdS5CFT4.Gauge.TT
open scoped Topology Interval
def sep(d r c:ℝ):ℝ:=d^2+r^2-2*d*r*c
def pt(d r c:ℝ):Fin 4→ℝ:=![0,d-r*c,r*sqrt (1-c^2),0]
theorem stress_component(d r c C:ℝ)(hc:c∈Icc (-1:ℝ) 1)(h:0<sep d r c):
    stressKernel C (pt d r c) 0 0 0 0=3*C/(4*(sep d r c)^4):=by
  have c2:0≤1-c^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) (show 0≤1+c by linarith [hc.1])]
  have s:sqr (pt d r c)=sep d r c:=by
    rw [sqr_sum];simp [pt,Fin.sum_univ_four,mul_pow,sq_sqrt c2,sep];ring
  simp only [stressKernel,tensorTwo,s,show (-(4:ℝ))= -(4:ℝ) by rfl]
  rw [rpow_neg h.le,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast]
  norm_num [shape,reflection,δ,pt] <;>field_simp [h.ne'] <;>ring
theorem sep_pos {d r c:ℝ}(dp:1<d)(hr:r∈Ioo (0:ℝ) 1)(hc:c∈Icc (-1:ℝ) 1):0<sep d r c:=by
  have x:0<d-r:=sub_pos.mpr (hr.2.trans dp)
  have e:0≤2*d*r*(1-c):=by positivity [hr.1,hc.2]
  unfold sep;nlinarith only [e,sq_pos_of_pos x]
theorem angular_integral {d r:ℝ}(dp:1<d)(hr:r∈Ioo (0:ℝ) 1):
    (∫c in (-1:ℝ)..1,1/(sep d r c)^4)=
      (1/(d-r)^6-1/(d+r)^6)/(6*d*r):=by
  let P:=fun c=>1/(6*d*r*(sep d r c)^3)
  have D(c:ℝ)(hc:c∈Icc (-1:ℝ) 1):HasDerivAt P (1/(sep d r c)^4) c:=by
    have u:HasDerivAt (sep d r) (-2*d*r) c:=by
      unfold sep;convert ((hasDerivAt_id c).const_mul (2*d*r)).const_sub (d^2+r^2) using 1 <;> simp
    apply ((hasDerivAt_const c 1).div ((u.pow 3).const_mul (6*d*r)) (by dsimp;positivity [sep_pos dp hr hc,hr.1])).congr_deriv
    dsimp [sep];field_simp [(sep_pos dp hr hc).ne',show d≠0 by linarith,hr.1.ne'] <;>ring
  have co:ContinuousOn (sep d r) (Icc (-1:ℝ) 1):=by unfold sep;fun_prop
  have cont:ContinuousOn (fun c=>1/(sep d r c)^4) (Icc (-1:ℝ) 1):=
    continuousOn_const.div (co.pow 4) (fun c hc=>by change (sep d r c)^4≠0;exact pow_ne_zero _ (sep_pos dp hr hc).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun c hc=>D c (by simpa using hc)) (cont.intervalIntegrable_of_Icc (by norm_num))]
  dsimp [P,sep]
  rw [show d^2+r^2-2*d*r*1=(d-r)^2 by ring,show d^2+r^2-2*d*r*(-1)=(d+r)^2 by ring]
  field_simp [show d-r≠0 by linarith [hr.2],show d+r≠0 by positivity [hr.1],show d≠0 by linarith,hr.1.ne'] <;>ring
def radialP(d w:ℝ):ℝ:=(d^3-d)/(5*w^5)-(3*d^2-1)/(4*w^4)+d/w^3-1/(2*w^2)
private theorem pjet {w:ℝ}(wp:0<w)(d:ℝ):
    HasDerivAt (radialP d) ((d-w)*(1-(d-w)^2)/w^6) w:=by
  have x:=hasDerivAt_id w
  have D(n:ℕ)(c k:ℝ)(kn:k≠0):HasDerivAt (fun a=>c/(k*a^n)) (-(c*(k*(n:ℝ)*w^(n-1)))/(k*w^n)^2) w:=by
    apply ((hasDerivAt_const w c).div ((x.pow n).const_mul k) (mul_ne_zero kn (pow_ne_zero _ wp.ne'))).congr_deriv
    simp [id_eq];ring
  have J:=((((D 5 (d^3-d) 5 (by norm_num)).sub (D 4 (3*d^2-1) 4 (by norm_num))).add (D 3 d 1 (by norm_num))).sub (D 2 1 2 (by norm_num)))
  simp only [one_mul] at J
  unfold radialP
  apply J.congr_deriv
  norm_num [radialP];field_simp [wp.ne'] <;>ring
def radialInt(d r:ℝ):ℝ:=r*(1-r^2)*(1/(d-r)^6-1/(d+r)^6)/(6*d)
theorem radial_integral {d:ℝ}(dp:1<d):(∫r in (0:ℝ)..1,radialInt d r)=4/(15*(d^2-1)^4):=by
  let P:=fun r=>(radialP d (d+r)-radialP d (d-r))/(6*d)
  have J(r:ℝ)(hr:r∈Icc (0:ℝ) 1):HasDerivAt P (radialInt d r) r:=by
    have p:0<d+r:=by linarith [hr.1]
    have m:0<d-r:=by linarith [hr.2]
    have j1:HasDerivAt (fun x=>radialP d (d+x)) (((d-(d+r))*(1-(d-(d+r))^2)/(d+r)^6)) r:=by
      simpa [Function.comp_def] using (pjet p d).comp r ((hasDerivAt_id r).const_add d)
    have j2:HasDerivAt (fun x=>radialP d (d-x)) (-((d-(d-r))*(1-(d-(d-r))^2)/(d-r)^6)) r:=by
      simpa [Function.comp_def] using (pjet m d).comp r (((hasDerivAt_id r).neg).const_add d)
    apply ((j1.sub j2).div_const (6*d)).congr_deriv
    unfold radialInt;ring
  have cont:ContinuousOn (radialInt d) (Icc 0 1):=by
    unfold radialInt;apply ContinuousOn.div _ continuousOn_const (fun _ _=>by change 6*d≠0;linarith)
    have z1:ContinuousOn (fun r=>1/(d-r)^6) (Icc 0 1):=continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 6) (fun r hr=>by change (d-r)^6≠0;exact pow_ne_zero _ (by linarith [hr.2]))
    have z2:ContinuousOn (fun r=>1/(d+r)^6) (Icc 0 1):=continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 6) (fun r hr=>by change (d+r)^6≠0;exact pow_ne_zero _ (by linarith [hr.1]))
    exact ((continuous_id.mul (continuous_const.sub (continuous_id.pow 2))).continuousOn).mul (z1.sub z2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr=>J r (by simpa using hr)) (cont.intervalIntegrable_of_Icc zero_le_one)]
  dsimp [P,radialP]
  field_simp [show d-1≠0 by linarith,show d+1≠0 by linarith,show d≠0 by linarith,show d^2-1≠0 by nlinarith] <;>ring
def ballRead(C d:ℝ):ℝ:=2*π^2*(∫r in (0:ℝ)..1,r^2*(1-r^2)*(∫c in (-1:ℝ)..1,stressKernel C (pt d r c) 0 0 0 0))
theorem exterior_observable {d:ℝ}(dp:1<d)(C:ℝ):
    ballRead C d=2*π^2*C/(5*(d^2-1)^4):=by
  unfold ballRead
  have v:(∫r in (0:ℝ)..1,r^2*(1-r^2)*(∫c in (-1:ℝ)..1,stressKernel C (pt d r c) 0 0 0 0))=
      ∫r in (0:ℝ)..1,(3*C/4)*radialInt d r:=by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one;intro r hr
    change r^2*(1-r^2)*(∫c in (-1:ℝ)..1,stressKernel C (pt d r c) 0 0 0 0)=(3*C/4)*radialInt d r
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (fun c hc=>stress_component d r c C ⟨hc.1.le,hc.2.le⟩ (sep_pos dp hr ⟨hc.1.le,hc.2.le⟩))]
    simp_rw [show ∀c:ℝ,3*C/(4*(sep d r c)^4)=(3*C/4)*(1/(sep d r c)^4) by intro c;ring]
    rw [intervalIntegral.integral_const_mul,angular_integral dp hr,radialInt]
    field_simp [hr.1.ne',show d≠0 by linarith] <;>ring
  rw [v,intervalIntegral.integral_const_mul,radial_integral dp];field_simp [show d^2-1≠0 by nlinarith] <;>ring
#print axioms stress_component
#print axioms angular_integral
#print axioms exterior_observable
end AdS5CFT4.Moduli.RenyiRebuilt
