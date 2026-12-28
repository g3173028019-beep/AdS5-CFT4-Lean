import AdS5CFT4.Moduli.D3ParallelSection
/-! Positive multicentre D3 warp: a uniform lower charge scale
Q_j≥c⁴ controls the full measured gradient at every regular point,
regardless of inter-stack separation and number of stacks.
The bound on parallel sectional curvature is independent of the
total charge and sharp for a single minimal-charge throat. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.GlobalCurvature
open Real Set Finset
open scoped BigOperators

def radius(H:ℝ):ℝ:=sqrt (sqrt H)
theorem radius_pos {H:ℝ}(hp:0<H):0<radius H:=sqrt_pos.mpr (sqrt_pos.mpr hp)
theorem radius_four {H:ℝ}(hp:0<H):radius H^4=H:=by
  unfold radius
  rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt hp.le]
theorem radius_sq(H:ℝ):radius H^2=sqrt H:=sq_sqrt (sqrt_nonneg _)

theorem term_le_warp {K:ℕ}{h:ℝ}(hn:0≤h)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)
    (qp:∀j,0<Q j)(y:D3Transverse)(j:Fin K):
    Q j/‖y-P j‖^4≤multiWarp h P Q y:=by
  have s:Q j/‖y-P j‖^4≤∑a:Fin K,Q a/‖y-P a‖^4:=
    Finset.single_le_sum (f:=fun a:Fin K=>Q a/‖y-P a‖^4) (fun a _=>by have :=qp a;positivity) (mem_univ j)
  unfold multiWarp;linarith

theorem inverse_radius_bound {K:ℕ}(hk:0<K){h c:ℝ}(hn:0≤h)(cp:0<c)(P:Fin K→D3Transverse)
    (Q:Fin K→ℝ)(qmin:∀j,c^4≤Q j)(y:D3Transverse)(reg:y∉range P)(j:Fin K):
    (‖y-P j‖)⁻¹≤radius (multiWarp h P Q y)/c:=by
  have qp:∀j,0<Q j:=fun j=>(pow_pos cp 4).trans_le (qmin j)
  have hp:=multiWarp_positive hk hn P Q qp y reg
  have r:0<‖y-P j‖:=norm_pos_iff.mpr (sub_ne_zero.mpr (fun eq=>reg ⟨j,eq.symm⟩))
  have E:c^4≤multiWarp h P Q y*‖y-P j‖^4:=
    (qmin j).trans ((div_le_iff₀ (pow_pos r 4)).mp (term_le_warp hn P Q qp y j))
  have C:c≤radius (multiWarp h P Q y)*‖y-P j‖:=by
    apply (pow_le_pow_iff_left₀ cp.le (mul_nonneg (radius_pos hp).le (norm_nonneg _)) (by decide:4≠0)).mp
    rwa [mul_pow,radius_four hp]
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ r cp).mpr
  simpa [mul_comm] using C

def gradVector {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(y:D3Transverse):D3Transverse:=
  ∑j:Fin K,(-4*Q j/‖y-P j‖^6) • (y-P j)

theorem gradVector_entries {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(y:D3Transverse)(i:Fin 6):
    (gradVector P Q y) i=grad P Q y i:=by
  simp only [gradVector,grad,gd,dr,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,
    transverseSq_norm,←pow_mul]
  apply sum_congr rfl
  intro j _
  norm_num
  ring

theorem gradVector_norm {K:ℕ}(hk:0<K){h c:ℝ}(hn:0≤h)(cp:0<c)(P:Fin K→D3Transverse)
    (Q:Fin K→ℝ)(qmin:∀j,c^4≤Q j)(y:D3Transverse)(reg:y∉range P):
    ‖gradVector P Q y‖≤4*multiWarp h P Q y*radius (multiWarp h P Q y)/c:=by
  have qp:∀j,0<Q j:=fun j=>(pow_pos cp 4).trans_le (qmin j)
  have hp:=multiWarp_positive hk hn P Q qp y reg
  let H:=multiWarp h P Q y
  let t:=radius H/c
  have tp:0<t:=div_pos (radius_pos hp) cp
  calc
    ‖gradVector P Q y‖ ≤ ∑j:Fin K,‖(-4*Q j/‖y-P j‖^6) • (y-P j)‖:=norm_sum_le _ _
    _ ≤ ∑j:Fin K,(4*t)*(Q j/‖y-P j‖^4):=by
      apply sum_le_sum;intro j _
      have r:0<‖y-P j‖:=norm_pos_iff.mpr (sub_ne_zero.mpr (fun eq=>reg ⟨j,eq.symm⟩))
      have J:‖(-4*Q j/‖y-P j‖^6) • (y-P j)‖=(4*(‖y-P j‖)⁻¹)*(Q j/‖y-P j‖^4):=by
        rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonpos (by linarith [qp j]:-4*Q j≤0),
          abs_of_pos (pow_pos r 6)]
        field_simp [r.ne'] <;>ring
      rw [J]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (inverse_radius_bound hk hn cp P Q qmin y reg j) (by norm_num)) (div_nonneg (qp j).le (by positivity))
    _=4*t*(∑j:Fin K,Q j/‖y-P j‖^4):=by rw [mul_sum]
    _≤4*t*H:=mul_le_mul_of_nonneg_left (by unfold H multiWarp;linarith) (by positivity)
    _=_:=by unfold t H;ring

theorem grad_norm2 {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(y:D3Transverse):
    Warp.norm2 (grad P Q y)=‖gradVector P Q y‖^2:=by
  rw [←transverseSq_norm]
  unfold Warp.norm2 transverseSq
  apply sum_congr rfl
  intro i _
  rw [gradVector_entries]
  ring

theorem global_parallel_bound {K:ℕ}(hk:0<K){h c:ℝ}(hn:0≤h)(cp:0<c)(P:Fin K→D3Transverse)
    (Q:Fin K→ℝ)(qmin:∀j,c^4≤Q j)(y:D3Transverse)(reg:y∉range P):
    |parallelSection h P Q y|≤1/c^2:=by
  have qp:∀j,0<Q j:=fun j=>(pow_pos cp 4).trans_le (qmin j)
  have hp:=multiWarp_positive hk hn P Q qp y reg
  have J:=gradVector_norm hk hn cp P Q qmin y reg
  have rr:=radius_pos hp
  have J2:‖gradVector P Q y‖^2≤(4*multiWarp h P Q y*radius (multiWarp h P Q y)/c)^2:=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr J
  rw [actual_parallel_section hk hn P Q qp y reg,grad_norm2,neg_div,abs_neg,abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity)).mpr
  apply J2.trans_eq
  rw [div_pow,mul_pow,mul_pow,radius_sq]
  ring

#print axioms inverse_radius_bound
#print axioms gradVector_norm
#print axioms global_parallel_bound
end AdS5CFT4.Moduli.Multi.GlobalCurvature
