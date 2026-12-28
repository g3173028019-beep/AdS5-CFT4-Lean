import AdS5CFT4.Moduli.D3GlobalCurvatureGrad
/-! Uniform genuine Cartesian Hessian bounds and normalized
orthonormal derivatives of A=(log H)/4 at all regular points.
The estimate uses only nonnegative source weights, not an assumed
lower bound on inter-stack separation. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.GlobalCurvature
open Real Set Finset
open scoped BigOperators

theorem coord_abs_bound(w:D3Transverse)(i:Fin 6):|w i|≤‖w‖:=by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w i

theorem hess_kernel_bound {Q:ℝ}(qp:0<Q)(w:D3Transverse)(wn:w≠0)(i j:Fin 6):
    |hd Q w i j|≤28*(Q/‖w‖^6):=by
  have r:0<‖w‖:=norm_pos_iff.mpr wn
  have J:|w i| * |w j|≤‖w‖^2:=by
    rw [pow_two]
    exact mul_le_mul (coord_abs_bound w i) (coord_abs_bound w j) (abs_nonneg _) (norm_nonneg _)
  unfold hd
  rw [transverseSq_norm,←pow_mul,←pow_mul]
  norm_num
  have a:|(if i=j then -(4*Q) else 0)/‖w‖^6|≤4*Q/‖w‖^6:=by
    by_cases e:i=j <;>simp [e,abs_div,abs_of_nonneg (by positivity:0≤4*Q),
      abs_of_pos (pow_pos r 6)]
    positivity
  have b:|24*Q*w i*w j/‖w‖^8|≤24*Q/‖w‖^6:=by
    rw [abs_div,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity:0≤(24:ℝ)),
      abs_of_pos qp,abs_of_pos (pow_pos r 8)]
    calc
      _=24*Q*(|w i| * |w j|)/‖w‖^8:=by ring
      _≤24*Q*‖w‖^2/‖w‖^8:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left J (by positivity)) (by positivity)
      _=_:=by field_simp [r.ne'] <;>ring
  calc
    _≤|(if i=j then -(4*Q) else 0)/‖w‖^6| + |24*Q*w i*w j/‖w‖^8|:=abs_add_le _ _
    _≤4*Q/‖w‖^6+24*Q/‖w‖^6:=add_le_add a b
    _=_:=by ring

theorem hess_bound {K:ℕ}(hk:0<K){h c:ℝ}(hn:0≤h)(cp:0<c)(P:Fin K→D3Transverse)
    (Q:Fin K→ℝ)(qmin:∀j,c^4≤Q j)(y:D3Transverse)(reg:y∉range P)(i j:Fin 6):
    |hess P Q y i j|≤28*multiWarp h P Q y*(radius (multiWarp h P Q y)/c)^2:=by
  have qp:∀j,0<Q j:=fun j=>(pow_pos cp 4).trans_le (qmin j)
  have hp:=multiWarp_positive hk hn P Q qp y reg
  let H:=multiWarp h P Q y
  let t:=radius H/c
  have tp:0<t:=div_pos (radius_pos hp) cp
  unfold hess
  calc
    _≤∑a:Fin K,|hd (Q a) (dr P y a) i j|:=abs_sum_le_sum_abs _ _
    _≤∑a:Fin K,28*(Q a/‖y-P a‖^6):=by
      apply sum_le_sum
      intro a _
      exact hess_kernel_bound (qp a) _ (sub_ne_zero.mpr (fun e=>reg ⟨a,e.symm⟩)) i j
    _≤∑a:Fin K,28*t^2*(Q a/‖y-P a‖^4):=by
      apply sum_le_sum
      intro a _
      have r:0<‖y-P a‖:=norm_pos_iff.mpr (sub_ne_zero.mpr (fun e=>reg ⟨a,e.symm⟩))
      have J:(‖y-P a‖)⁻¹≤t:=inverse_radius_bound hk hn cp P Q qmin y reg a
      have JJ:((‖y-P a‖)⁻¹)^2≤t^2:=(sq_le_sq₀ (inv_nonneg.mpr r.le) tp.le).mpr J
      calc
        _=(28*(‖y-P a‖)⁻¹^2)*(Q a/‖y-P a‖^4):=by field_simp [r.ne'] <;>ring
        _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left JJ (by norm_num)) (div_nonneg (qp a).le (by positivity))
    _=28*t^2*(∑a:Fin K,Q a/‖y-P a‖^4):=by rw [mul_sum]
    _≤28*t^2*H:=mul_le_mul_of_nonneg_left (by unfold H multiWarp;linarith) (by positivity)
    _=_:=by unfold t H;ring

theorem grad_coord_bound {K:ℕ}(hk:0<K){h c:ℝ}(hn:0≤h)(cp:0<c)(P:Fin K→D3Transverse)
    (Q:Fin K→ℝ)(qmin:∀j,c^4≤Q j)(y:D3Transverse)(reg:y∉range P)(i:Fin 6):
    |grad P Q y i|≤4*multiWarp h P Q y*radius (multiWarp h P Q y)/c:=by
  rw [←gradVector_entries]
  exact (coord_abs_bound _ _).trans (gradVector_norm hk hn cp P Q qmin y reg)

theorem log_grad_bound {K:ℕ}(hk:0<K){h c:ℝ}(hn:0≤h)(cp:0<c)(P:Fin K→D3Transverse)
    (Q:Fin K→ℝ)(qmin:∀j,c^4≤Q j)(y:D3Transverse)(reg:y∉range P)(i:Fin 6):
    |warpD h P Q y i|≤radius (multiWarp h P Q y)/c:=by
  have hp:=multiWarp_positive hk hn P Q (fun j=>(pow_pos cp 4).trans_le (qmin j)) y reg
  rw [warpD,abs_div,abs_of_pos (by positivity:0<4*multiWarp h P Q y)]
  apply (div_le_iff₀ (by positivity)).mpr
  convert grad_coord_bound hk hn cp P Q qmin y reg i using 1 <;>ring

theorem log_hess_bound {K:ℕ}(hk:0<K){h c:ℝ}(hn:0≤h)(cp:0<c)(P:Fin K→D3Transverse)
    (Q:Fin K→ℝ)(qmin:∀j,c^4≤Q j)(y:D3Transverse)(reg:y∉range P)(i j:Fin 6):
    |warpDD h P Q y i j|≤11*(radius (multiWarp h P Q y)/c)^2:=by
  have hp:=multiWarp_positive hk hn P Q (fun j=>(pow_pos cp 4).trans_le (qmin j)) y reg
  let H:=multiWarp h P Q y
  let t:=radius H/c
  have tp:0<t:=div_pos (radius_pos hp) cp
  have A:|hess P Q y i j/(4*H)|≤7*t^2:=by
    rw [abs_div,abs_of_pos (by positivity:0<4*H)]
    apply (div_le_iff₀ (by positivity)).mpr
    convert hess_bound hk hn cp P Q qmin y reg i j using 1 <;>unfold H t <;>ring
  have B:|grad P Q y i*grad P Q y j/(4*H^2)|≤4*t^2:=by
    rw [abs_div,abs_mul,abs_of_pos (by positivity:0<4*H^2)]
    apply (div_le_iff₀ (by positivity)).mpr
    have J(k:Fin 6):|grad P Q y k|≤4*H*t:=by
      convert grad_coord_bound hk hn cp P Q qmin y reg k using 1 <;>unfold H t <;>ring
    calc
      _≤(4*H*t)*(4*H*t):=mul_le_mul (J i) (J j) (abs_nonneg _) (by positivity)
      _=_:=by ring
  change |hess P Q y i j/(4*H)-grad P Q y i*grad P Q y j/(4*H^2)|≤11*t^2
  exact (abs_sub _ _).trans (by linarith)

#print axioms hess_kernel_bound
#print axioms hess_bound
#print axioms log_grad_bound
#print axioms log_hess_bound
end AdS5CFT4.Moduli.Multi.GlobalCurvature
