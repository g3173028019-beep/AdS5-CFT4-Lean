import AdS5CFT4.Gauge.MagneticIRBTZCartan
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Genuine finite-temperature static eigenpolarization after the
original three-Cartan rows. Ingoing metric horizon H>0; no global
AdS5 asymptotics are substituted for the local BTZ throat. Derive
the exact static Sturm–Liouville flux and regular horizon coordinate
x=r²/H²−1 on the actual exterior. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticIR
open Real Set Filter
open scoped Topology
open AdS5CFT4.Gauge.MagneticBTZ (f)

def p (H r:ℝ) : ℝ := (r^2-H^2)/r

def originalEigen (ell H mu:ℝ) (a b:ℝ→ℝ) : Prop :=
  ∀ r∈Ioi H,
    HasDerivAt (radialU ell a) (-mu*b r) r ∧
    HasDerivAt (radialV ell H b) (-mu*a r) r

theorem actual_flux_value {ell H mu r:ℝ} (he:0<ell) (hH:0<H)
    {a b:ℝ→ℝ} (e:originalEigen ell H mu a b) (hr:H<r) :
    p H r*deriv (radialU ell a) r = -mu*ell*radialV ell H b r := by
  have p0:=hH.trans hr
  rw [(e r hr).1.deriv]
  unfold p radialV f
  field_simp

theorem original_sturm {ell H mu r:ℝ} (he:0<ell) (hH:0<H)
    {a b:ℝ→ℝ} (e:originalEigen ell H mu a b) (hr:H<r) :
    HasDerivAt (fun t=>p H t*deriv (radialU ell a) t)
      ((mu*ell)^2/r*radialU ell a r) r := by
  have E:(fun t=>p H t*deriv (radialU ell a) t)=ᶠ[𝓝 r]
    (fun t=> -mu*ell*radialV ell H b t):=(eventually_gt_nhds hr).mono
      fun t ht=>actual_flux_value he hH e ht
  apply (((e r hr).2.const_mul (-mu*ell)).congr_of_eventuallyEq E).congr_deriv
  unfold radialU
  field_simp [he.ne',(hH.trans hr).ne']

def radius (H x:ℝ) : ℝ := H*sqrt (1+x)

theorem radius_pos {H x:ℝ} (hH:0<H) (hx:0<x) : H<radius H x := by
  unfold radius
  have h:sqrt 1<sqrt (1+x):=sqrt_lt_sqrt (by norm_num) (by linarith)
  rw [sqrt_one] at h
  simpa using mul_lt_mul_of_pos_left h hH

theorem radius_jet {H x:ℝ} (hH:0<H) (hx:0<x) :
    HasDerivAt (radius H) (H^2/(2*radius H x)) x := by
  have a:=((((hasDerivAt_id x).const_add 1).sqrt (by dsimp;linarith : 1+id x≠0)).const_mul H)
  apply a.congr_deriv
  unfold radius
  have hs:sqrt (1+x)≠0:=sqrt_ne_zero'.mpr (by linarith)
  field_simp [hH.ne',hs]
  simp [id]

def compact (ell H:ℝ) (a:ℝ→ℝ) (x:ℝ) : ℝ := radialU ell a (radius H x)

theorem compact_jet {ell H mu x:ℝ} (hH:0<H) (hx:0<x)
    {a b:ℝ→ℝ} (e:originalEigen ell H mu a b) :
    HasDerivAt (compact ell H a) (-mu*b (radius H x)*(H^2/(2*radius H x))) x :=
  ((e _ (radius_pos hH hx)).1.comp x (radius_jet hH hx))

theorem radius_sq {H x:ℝ} (hx:0<x) : radius H x^2=H^2*(1+x) := by
  rw [radius,mul_pow,sq_sqrt (by linarith)]

theorem compact_flux {ell H mu x:ℝ} (he:0<ell) (hH:0<H) (hx:0<x)
    {a b:ℝ→ℝ} (e:originalEigen ell H mu a b) :
    x*deriv (compact ell H a) x =
      (p H (radius H x)*deriv (radialU ell a) (radius H x))/2 := by
  rw [(compact_jet hH hx e).deriv]
  have D : deriv (radialU ell a) (radius H x) = -mu*b (radius H x) := (e (radius H x) (radius_pos hH hx)).1.deriv
  rw [D]
  unfold p
  have hr:radius H x≠0:=(hH.trans (radius_pos hH hx)).ne'
  field_simp
  rw [radius_sq hx]
  ring

theorem compact_equation {ell H mu x:ℝ} (he:0<ell) (hH:0<H) (hx:0<x)
    {a b:ℝ→ℝ} (e:originalEigen ell H mu a b) :
    HasDerivAt (fun y=>y*deriv (compact ell H a) y)
      (((mu*ell)^2/4)/(1+x)*compact ell H a x) x := by
  have E:(fun y=>y*deriv (compact ell H a) y)=ᶠ[𝓝 x]
    (fun y=>(p H (radius H y)*deriv (radialU ell a) (radius H y))/2):=
    (eventually_gt_nhds hx).mono fun y hy=>compact_flux he hH hy e
  have a0:=(original_sturm (r:=radius H x) he hH e (radius_pos hH hx)).comp x (radius_jet hH hx)
  apply ((a0.div_const 2).congr_of_eventuallyEq E).congr_deriv
  unfold compact
  have r0:radius H x≠0:=(hH.trans (radius_pos hH hx)).ne'
  field_simp
  rw [radius_sq hx]
  ring

#print axioms original_sturm
#print axioms compact_equation
end AdS5CFT4.Gauge.MagneticIR
