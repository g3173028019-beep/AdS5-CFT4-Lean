import AdS5CFT4.Protected.TenGreenAngularSeries
import AdS5CFT4.Protected.TenGreenZonalProjector
import AdS5CFT4.Protected.TenGreenRadialODE
import AdS5CFT4.Localization.DInstantonProduct
import AdS5CFT4.Localization.DInstantonSource
import AdS5CFT4.Localization.InstantonComplexSphere

/-! The original ten-dimensional point-source Green function
from the independently checked geometric D-instanton kernel now
resolves into the canonical AdS5 massive scalar radial coefficients
times the measured S5 zonal kernels. The domain excludes coincidence
of the external AdS5 points: an angularly separated point at coincident
external coordinates need not have an absolutely convergent radial
series. The factor 3/(2π⁵) is the *original* independently verified
ten-dimensional unit normal flux. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Product
open AdS5CFT4.Moduli AdS5CFT4.Moduli.Multipoles AdS5CFT4.Localization
open DInstantonProduct InstantonComplexSphere
open AdS5CFT4.Protected.Witten DInstantonLaplacian
open Real Complex Finset
open scoped BigOperators RealInnerProductSpace
def zeta (a x:E4)(ρ z:ℝ):ℝ:=(dist a x^2+ρ^2+z^2)/(2*ρ*z)
def smallRoot(t:ℝ):ℝ:=t-Real.sqrt (t^2-1)
lemma zeta_gt_one (a x:E4){ρ z:ℝ}(hρ:0<ρ)(hz:0<z)(sep:a≠x∨ρ≠z):
    1<zeta a x ρ z:=by
   unfold zeta
   apply (lt_div_iff₀ (by positivity:0<2*ρ*z)).2
   rcases sep with H|H
   · nlinarith [sq_pos_of_pos (dist_pos.mpr H),sq_nonneg (ρ-z)]
   · nlinarith [sq_nonneg (dist a x),sq_pos_of_ne_zero (sub_ne_zero.mpr H)]
lemma smallRoot_correct {t:ℝ}(ht:1<t):
    0<smallRoot t∧smallRoot t<1∧smallRoot t^2-2*t*smallRoot t+1=0:=by
   have hq:0≤t^2-1:=by nlinarith
   have hs:=Real.sq_sqrt hq
   have hp:=Real.sqrt_nonneg (t^2-1)
   unfold smallRoot
   constructor
   · by_contra! h; nlinarith [mul_nonneg (show 0≤Real.sqrt (t^2-1)-t by linarith)
       (show 0≤Real.sqrt (t^2-1)+t by linarith)]
   constructor
   · by_contra! h
     have E:Real.sqrt (t^2-1)≤t-1:=by linarith
     nlinarith [mul_nonneg (sub_nonneg.mpr E) (show 0≤t-1+Real.sqrt (t^2-1) by linarith)]
   · nlinarith
lemma angular_bound (ν ω:FiveSphere):|cosAngle ω ν|≤1:=by
  have H:=abs_real_inner_le_norm ω.val ν.val
  rw [norm_eq_of_mem_sphere ω,norm_eq_of_mem_sphere ν,one_mul] at H
  convert H using 2
  unfold cosAngle transverseDot
  rw [PiLp.inner_apply]
  simp [Real.inner_apply,mul_comm]
lemma packed (ν:FiveSphere)(i:Fin 6):RoundFive.real6 (image ν) i=(ν.val i:ℂ):=by
  change RoundFive.real6 (image ν) i=_
  fin_cases i <;>
    simp [RoundFive.real6,InstantonComplexSphere.image,AdS4CFT3.SphereInvariance.onSphere,iso,pack,InstantonChi.pair,PiLp.toLp_apply]
lemma physical_angle (ν ω:FiveSphere):
    RoundFive.scalar (RoundFive.real6 (image ν)) (RoundFive.real6 (image ω))=(cosAngle ω ν:ℂ):=by
  simp only [RoundFive.scalar,packed,cosAngle,transverseDot,Complex.ofReal_sum,Complex.ofReal_mul]
  apply sum_congr rfl;intro i _;ring
def kernel5 (k:ℕ)(r:ℝ):ℝ:=
  r^(k+4)*(((k:ℝ)+3)-((k:ℝ)+1)*r^2)/(2*Real.pi^2*(1-r^2)^3)
lemma raw_read (k:ℕ)(r:ℝ):kernel5 k r=Radial.raw k r/(2*Real.pi^2):=by
  unfold kernel5 Radial.raw Radial.basis
  rw [show k+5+1=k+4+2 by omega,pow_add]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
lemma product_rational (a x:E4){ρ z:ℝ}(hρ:0<ρ)(hz:0<z)(sep:a≠x∨ρ≠z)(ν ω:FiveSphere):
    let r:=smallRoot (zeta a x ρ z)
    green (point a ρ ν) (point x z ω)=r^4/(1-2*cosAngle ω ν*r+r^2)^4:=by
  let t:=zeta a x ρ z
  let r:=smallRoot t
  obtain ⟨hr,h1,E⟩:=smallRoot_correct (zeta_gt_one a x hρ hz sep)
  change 0<r at hr
  change r<1 at h1
  change r^2-2*t*r+1=0 at E
  change green (point a ρ ν) (point x z ω)=r^4/(1-2*cosAngle ω ν*r+r^2)^4
  rw [chart_green]
  have P:1-2*cosAngle ω ν*r+r^2=r/(ρ*z)*den (DInstantonProduct.A a x ρ) (ρ*cosAngle ω ν) z:=by
    unfold den DInstantonProduct.A
    have H:t=(dist a x^2+ρ^2+z^2)/(2*ρ*z):=rfl
    field_simp [hρ.ne',hz.ne'] at H ⊢
    linear_combination (ρ*z)*E+r*H
  rw [P,mul_pow,div_pow]
  have R:r^4≠0:=pow_ne_zero _ hr.ne'
  have Z:(ρ*z)^4≠0:=pow_ne_zero _ (mul_ne_zero hρ.ne' hz.ne')
  -- the distance denominator is positive because the external points are separated
  have U:0<1-2*cosAngle ω ν*r+r^2:=by
    have V:cosAngle ω ν≤1:=(abs_le.mp (angular_bound ν ω)).2
    nlinarith [sq_pos_of_ne_zero (show 1-r≠0 by linarith),mul_nonneg (sub_nonneg.mpr V) hr.le]
  have Q:den (DInstantonProduct.A a x ρ) (ρ*cosAngle ω ν) z≠0:=by
    intro q;rw [P,q,mul_zero] at U;exact lt_irrefl 0 U
  field_simp [R,Z,Q,hρ.ne',hz.ne'] <;>ring
/-- Every angular momentum is present, with the canonically normalized
projector and radial propagator, in the actual source kernel. -/
theorem original_all_KK (a x:E4){ρ z:ℝ}(hρ:0<ρ)(hz:0<z)(sep:a≠x∨ρ≠z)(ν ω:FiveSphere):
   let r:=smallRoot (zeta a x ρ z)
   HasSum (fun k:ℕ=>(kernel5 k r:ℂ)*Zonal.projector (image ν) (image ω) k)
     ((3/(2*Real.pi^5)*green (point a ρ ν) (point x z ω):ℝ):ℂ):=by
  let r:=smallRoot (zeta a x ρ z)
  obtain ⟨hr,h1,_⟩:=smallRoot_correct (zeta_gt_one a x hρ hz sep)
  change 0<r at hr;change r<1 at h1
  have H:=angular_expansion (angular_bound ν ω) hr h1
  have S:=H.mul_left ((3:ℂ)*(r:ℂ)^4/(2*(Real.pi:ℂ)^5))
  have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have D:1-(r:ℂ)^2≠0:=by exact_mod_cast (show (1:ℝ)-r^2≠0 by nlinarith)
  change HasSum (fun k:ℕ=>(kernel5 k r:ℂ)*Zonal.projector (image ν) (image ω) k) _
  convert S using 1
  · funext k
    simp only [Zonal.projector,Zonal.value_is_gegen,physical_angle,kernel5]
    push_cast
    rw [pow_add]
    field_simp [P,D]
    ring
  · rw [product_rational a x hρ hz sep ν ω]
    change (((3/(2*Real.pi^5))* (r^4/(1-2*cosAngle ω ν*r+r^2)^4):ℝ):ℂ)=_
    push_cast
    ring
theorem original_absolute (a x:E4){ρ z:ℝ}(hρ:0<ρ)(hz:0<z)(sep:a≠x∨ρ≠z)(ν ω:FiveSphere):
    let r:=smallRoot (zeta a x ρ z)
    Summable (fun k:ℕ=>‖(kernel5 k r:ℂ)*Zonal.projector (image ν) (image ω) k‖):=
  (original_all_KK a x hρ hz sep ν ω).summable.norm
#print axioms original_all_KK
#print axioms original_absolute
end AdS5CFT4.Protected.TenGreen.Product
