import AdS5CFT4.Moduli.D3EllipsoidSourceBridge
/-! The true near-axis behavior of the five-positive-axis
confocal IIB metric. Unlike the previous far quadrupole
obstruction this does not refer to any proposed source cap. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Set Filter Finset
open scoped Topology BigOperators

def nearAxis (j:Fin 6)(r:ℝ):R6:=fun i=>if i=j then r else 0
def nearObserver(j:Fin 6)(r:ℝ):D3Transverse:=WithLp.toLp 2 (nearAxis j r)

theorem five_axes_nonnegative {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i):
    ∀i,0≤a i:=by
  intro i
  by_cases h:i=j
  · simp [h,az]
  · exact (ap i h).le

theorem near_axis_confocal {a:R6}{j:Fin 6}(az:a j=0){r:ℝ}(rp:0<r):
    confocal a (r^2) (nearObserver j r)=1:=by
  unfold confocal
  have E(i:Fin 6):((nearObserver j r) i)^2/p a (r^2) i=(if i=j then 1 else 0):=by
    by_cases h:i=j
    · subst i; simp [nearObserver,nearAxis,p,az,pow_ne_zero _ rp.ne']
    · simp [nearObserver,nearAxis,h]
  simp_rw [E]
  simp

theorem near_axis_D {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i){r:ℝ}(rp:0<r):
    radD a (nearObserver j r)= (r^2)⁻¹:=by
  unfold radD crossD
  rw [radius_unique (five_axes_nonnegative az ap) (sq_pos_of_pos rp) (near_axis_confocal az rp)]
  have E(i:Fin 6):((nearObserver j r) i)^2/(p a (r^2) i*p a (r^2) i)=
      (if i=j then (r^2)⁻¹ else 0):=by
    by_cases h:i=j
    · subst i
      simp [nearObserver,nearAxis,p,az]
    · simp [nearObserver,nearAxis,h]
  simp_rw [E]
  simp

def nearProduct(a:R6)(j:Fin 6)(r:ℝ):ℝ:=∏i∈axes5 j,(r^2+a i)

theorem nearProduct_pos {a:R6}{j:Fin 6}(ap:∀i,i≠j→0<a i)(r:ℝ):
    0 < nearProduct a j r:=by
  unfold nearProduct
  apply prod_pos
  intro i hi
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (ap i (by simpa [axes5] using hi))

theorem near_axis_product {a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i){r:ℝ}(rp:0<r):
    sqrt (∏i:Fin 6,p a (r^2) i)=r*sqrt (nearProduct a j r):=by
  rw [←prod_erase_mul univ (p a (r^2)) (mem_univ j)]
  change sqrt (nearProduct a j r*p a (r^2) j)=_
  rw [show p a (r^2) j=r^2 by simp [p,az],sqrt_mul (nearProduct_pos ap r).le,sqrt_sq rp.le]
  ring

theorem actual_five_axis_near {L:ℝ}(lp:0<L){a:R6}{j:Fin 6}(az:a j=0)
    (ap:∀i,i≠j→0<a i){r:ℝ}(rp:0<r):
    Hcart L a (nearObserver j r)=L^4*r/sqrt (nearProduct a j r):=by
  have ex:Exterior a (nearObserver j r):=⟨r^2,sq_pos_of_pos rp,near_axis_confocal az rp⟩
  rw [Hcart_literal lp (five_axes_nonnegative az ap) ex,
    radius_unique (five_axes_nonnegative az ap) (sq_pos_of_pos rp) (near_axis_confocal az rp),
    near_axis_D az ap rp,near_axis_product az ap rp]
  field_simp [rp.ne',(sqrt_pos.mpr (nearProduct_pos ap r)).ne']
  <;>ring

theorem actual_five_axis_zero_limit {L:ℝ}(lp:0<L){a:R6}{j:Fin 6}(az:a j=0)
    (ap:∀i,i≠j→0<a i):
    Tendsto (fun r:ℝ=>Hcart L a (nearObserver j r)) (𝓝[>] 0) (𝓝 0):=by
  have H:Continuous (nearProduct a j):=by unfold nearProduct;fun_prop
  have C:Continuous (fun r:ℝ=>L^4*r/sqrt (nearProduct a j r)):=
    (continuous_const.mul continuous_id).div (Real.continuous_sqrt.comp H)
      (fun r=>(sqrt_pos.mpr (nearProduct_pos ap r)).ne')
  have K:Tendsto (fun r:ℝ=>L^4*r/sqrt (nearProduct a j r)) (𝓝 (0:ℝ)) (𝓝 0):=by
    simpa only [mul_zero,zero_div] using (C.continuousAt (x:=0)).tendsto
  apply (K.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hr
  exact (actual_five_axis_near lp az ap hr).symm

#print axioms actual_five_axis_near
#print axioms actual_five_axis_zero_limit
end AdS5CFT4.Moduli.Ellipsoid
