import AdS5CFT4.Moduli.D3EllipsoidRadius
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! Genuine derivative of the implicit confocal radius without
postulating an implicit-function smoothness theorem. At every
regular exterior point an exact difference quotient in the
Cartesian direction, together with the proved continuous root,
gives all six partial derivatives. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Set Filter Finset
open scoped BigOperators Topology
def ray (y:D3Transverse)(j:Fin 6)(t:ℝ):D3Transverse:=y+t • transverseAxis j
def crossD (a:R6)(s u:ℝ)(y:D3Transverse):ℝ:=
    ∑i:Fin 6,(y i)^2/(p a s i*p a u i)
def radD (a:R6)(y:D3Transverse):ℝ:=crossD a (radiusSq a y) (radiusSq a y) y
def z (a:R6)(y:D3Transverse)(i:Fin 6):ℝ:=y i/p a (radiusSq a y) i
def sGrad (a:R6)(y:D3Transverse)(i:Fin 6):ℝ:=2*z a y i/radD a y
theorem ray_coord (y:D3Transverse)(j i:Fin 6)(t:ℝ):
    ray y j t i=y i+t*(if i=j then 1 else 0):=rfl
theorem ray_zero(y:D3Transverse)(j:Fin 6):ray y j 0=y:=by simp [ray]
theorem ray_continuous(y:D3Transverse)(j:Fin 6):Continuous (ray y j):=by unfold ray;fun_prop
theorem ray_deriv (y:D3Transverse)(j i:Fin 6):
    HasDerivAt (fun t=>ray y j t i) (if i=j then 1 else 0) 0:=by
  simp_rw [ray_coord]
  simpa using (((hasDerivAt_id (0:ℝ)).mul_const (if i=j then (1:ℝ) else 0)).const_add (y i))
theorem crossD_pos {a:R6}(an:∀i,0≤a i){s u:ℝ}(sp:0<s)(up:0<u)
    {y:D3Transverse}(nz:∃i,y i≠0):0<crossD a s u y:=by
  obtain ⟨j,hj⟩:=nz
  unfold crossD
  have h (i:Fin 6):0≤(y i)^2/(p a s i*p a u i):=
    div_nonneg (sq_nonneg _) (mul_pos (p_pos an sp i) (p_pos an up i)).le
  exact (div_pos (sq_pos_of_ne_zero hj) (mul_pos (p_pos an sp j) (p_pos an up j))).trans_le
    (single_le_sum (fun i _=>h i) (mem_univ j))
theorem radD_pos {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y):0<radD a y:=
  crossD_pos an (radius_spec hy).1 (radius_spec hy).1 (exterior_nonzero hy)
theorem radD_sq (a:R6)(y:D3Transverse):radD a y=∑i:Fin 6,z a y i^2:=by
  unfold radD crossD z
  apply sum_congr rfl;intro i _
  rw [div_pow,pow_two (p a (radiusSq a y) i)]
theorem confocal_difference {a:R6}(an:∀i,0≤a i){s u:ℝ}(sp:0<s)(up:0<u)(y:D3Transverse):
    confocal a s y-confocal a u y=(u-s)*crossD a s u y:=by
  unfold confocal crossD;rw [←sum_sub_distrib,mul_sum]
  apply sum_congr rfl;intro i _
  have S:=p_pos an sp i;have U:=p_pos an up i
  field_simp [S.ne',U.ne']
  unfold p;ring
theorem confocal_ray (a:R6)(s:ℝ)(y:D3Transverse)(j:Fin 6)(t:ℝ):
    confocal a s (ray y j t)-confocal a s y=(2*t*y j+t^2)/p a s j:=by
  unfold confocal;rw [←sum_sub_distrib]
  have e(i:Fin 6):(ray y j t i)^2/p a s i-(y i)^2/p a s i=
      if i=j then (2*t*y j+t^2)/p a s j else 0:=by
    rw [ray_coord];split_ifs with hij
    · subst i;ring
    · simp
  simp [e,Finset.sum_ite_eq']
theorem radius_cross_limit {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(j:Fin 6):
    Tendsto (fun t=>crossD a (radiusSq a y) (radiusSq a (ray y j t)) y) (𝓝 0) (𝓝 (radD a y)):=by
  have R:Tendsto (fun t=>radiusSq a (ray y j t)) (𝓝 0) (𝓝 (radiusSq a y)):=by
    have rayT: Tendsto (ray y j) (𝓝 0) (𝓝 y):=by simpa [ray_zero] using ((ray_continuous y j).continuousAt (x:=0)).tendsto
    exact (actual_radius_continuous an hy).tendsto.comp rayT
  unfold crossD radD
  apply tendsto_finsetSum
  intro i _
  have P:Tendsto (fun t=>p a (radiusSq a (ray y j t)) i) (𝓝 0) (𝓝 (p a (radiusSq a y) i)):=R.add_const (a i)
  exact tendsto_const_nhds.div (P.const_mul (p a (radiusSq a y) i)) (by positivity [p_pos an (radius_spec hy).1 i])
/-- Literal partial derivative of the constructed root, not a
differentiability assumption on a separately defined radius. -/
theorem actual_radius_deriv {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(j:Fin 6):
    HasDerivAt (fun t=>radiusSq a (ray y j t)) (sGrad a y j) 0:=by
  have s:=radius_spec hy
  have rayT:Tendsto (ray y j) (𝓝 0) (𝓝 y):=by simpa [ray_zero] using ((ray_continuous y j).continuousAt (x:=0)).tendsto
  have R:Tendsto (fun t=>radiusSq a (ray y j t)) (𝓝 0) (𝓝 (radiusSq a y)):=
    (actual_radius_continuous an hy).tendsto.comp rayT
  have P:Tendsto (fun t=>p a (radiusSq a (ray y j t)) j) (𝓝 0) (𝓝 (p a (radiusSq a y) j)):=R.add_const (a j)
  have N:Tendsto (fun t:ℝ=>2*y j+t) (𝓝 0) (𝓝 (2*y j)):=by
    simpa using (tendsto_id : Tendsto (fun t:ℝ=>t) (𝓝 0) (𝓝 0)).const_add (2*y j)
  have lim:Tendsto (fun t:ℝ=>(2*y j+t)/(p a (radiusSq a (ray y j t)) j*crossD a (radiusSq a y) (radiusSq a (ray y j t)) y)) (𝓝 0) (𝓝 (sGrad a y j)):=by
    have h:=N.div (P.mul (radius_cross_limit an hy j)) (mul_ne_zero (p_pos an s.1 j).ne' (radD_pos an hy).ne')
    unfold sGrad z
    convert h using 1 <;>ring
  apply hasDerivAt_iff_tendsto_slope_zero.2
  apply (lim.mono_left nhdsWithin_le_nhds).congr'
  have near:∀ᶠ t in 𝓝 (0:ℝ),Exterior a (ray y j t):=rayT.eventually (near_exterior an hy)
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}:Set ℝ)ᶜ)] with t ht tn
  have tn':t≠0:=by simpa using tn
  have H:=radius_spec ht
  have hC:=crossD_pos an s.1 H.1 (exterior_nonzero hy)
  have E:=confocal_difference an s.1 H.1 y
  have F:=confocal_ray a (radiusSq a (ray y j t)) y j t
  rw [s.2] at E
  rw [H.2] at F
  have eq:(radiusSq a (ray y j t)-radiusSq a y)*crossD a (radiusSq a y) (radiusSq a (ray y j t)) y=
      (2*t*y j+t^2)/p a (radiusSq a (ray y j t)) j:=by linarith
  simp only [ray_zero,zero_add,smul_eq_mul]
  field_simp [tn',hC.ne',(p_pos an H.1 j).ne']
  field_simp [(p_pos an H.1 j).ne'] at eq
  linear_combination -eq
#print axioms actual_radius_deriv
#print axioms radD_pos
#print axioms confocal_difference
end AdS5CFT4.Moduli.Ellipsoid
