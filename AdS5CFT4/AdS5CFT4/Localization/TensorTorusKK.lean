import AdS5CFT4.Localization.TensorTorusWrapped
import AdS5CFT4.Localization.TorusWilsonModes
/-! # Actual Kaluza–Klein modes and uniform small-area mass gap
For the free 6d tensor multiplet components obeying the wave equation,
the actual period-one torus Fourier modes have precise Laplace eigenvalue.
The bound is simultaneous over every nonzero integer momentum at fixed
complex shape; it is not merely a pointwise fixed-mode limit. -/
open MeasureTheory Real Finset Matrix Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.TensorTorus
open CircleWilsonHolonomy

def momenta(q:Cycle):TorusOne:=![2*π*(q.1:ℝ),2*π*(q.2:ℝ)]
def kkMode(q:Cycle)(v:TorusOne):ℂ:=TorusReduction.planeWave (momenta q) v
def partialT(f:TorusOne→ℂ)(v:TorusOne)(i:Fin 2):ℂ:=
  deriv (fun t:ℝ↦f (Function.update v i t)) (v i)
theorem actual_kk_period(q:Cycle)(v:TorusOne)(i:Fin 2):
    Function.Periodic (fun t:ℝ↦kkMode q (Function.update v i t)) 1:=by
  intro t
  fin_cases i
  · change kkMode q (Function.update v 0 (t+1))=kkMode q (Function.update v 0 t)
    unfold kkMode TorusReduction.planeWave TorusReduction.dot momenta
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Function.update_self,Function.update_of_ne (by decide: (1:Fin 2)≠0)]
    rw [show 2*π*(q.1:ℝ)*(t+1)+2*π*(q.2:ℝ)*v 1=
      (2*π*(q.1:ℝ)*t+2*π*(q.2:ℝ)*v 1)+2*π*q.1 by ring,phase_add,phase_period,mul_one]
  · change kkMode q (Function.update v 1 (t+1))=kkMode q (Function.update v 1 t)
    unfold kkMode TorusReduction.planeWave TorusReduction.dot momenta
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Function.update_self,Function.update_of_ne (by decide: (0:Fin 2)≠1)]
    rw [show 2*π*(q.1:ℝ)*v 0+2*π*(q.2:ℝ)*(t+1)=
      (2*π*(q.1:ℝ)*v 0+2*π*(q.2:ℝ)*t)+2*π*q.2 by ring,phase_add,phase_period,mul_one]
theorem kk_partial(q:Cycle)(v:TorusOne)(i:Fin 2):
    partialT (kkMode q) v i=Complex.I*(momenta q i:ℂ)*kkMode q v:=by
  have D:= (TorusReduction.plane_derivative (momenta q) v i (v i)).deriv
  unfold partialT kkMode
  change deriv (TorusReduction.planeAlong (momenta q) v i) (v i)=_
  rw [D]
  unfold TorusReduction.planeAlong
  rw [Function.update_eq_self]
theorem kk_second(q:Cycle)(v:TorusOne)(i j:Fin 2):
    partialT (fun z↦partialT (kkMode q) z j) v i=
      -(momenta q i:ℂ)*(momenta q j:ℂ)*kkMode q v:=by
  simp_rw [kk_partial]
  unfold partialT
  have D:= (TorusReduction.plane_derivative (momenta q) v i (v i)).const_mul (Complex.I*(momenta q j:ℂ))
  have E:deriv (fun t:ℝ↦Complex.I*(momenta q j:ℂ)*kkMode q (Function.update v i t)) (v i)=
      Complex.I*(momenta q j:ℂ)*(Complex.I*(momenta q i:ℂ)*kkMode q v):=by
    simpa [kkMode,TorusReduction.planeAlong,Function.update_eq_self] using D.deriv
  rw [E]
  calc _=Complex.I^2*((momenta q i:ℂ)*(momenta q j:ℂ)*kkMode q v):=by ring
       _=_:=by rw [Complex.I_sq];ring
def kkMassSq(x y A:ℝ)(q:Cycle):ℝ:=
  (2*π)^2/(A*y)*(((q.2:ℝ)-x*(q.1:ℝ))^2+(y*(q.1:ℝ))^2)
theorem actual_inverse_mass(x y A:ℝ)(Y:0<y)(A0:0<A)(q:Cycle):
    (∑i:Fin 2,∑j:Fin 2,torusInv x y A i j*momenta q i*momenta q j)=kkMassSq x y A q:=by
  simp [Fin.sum_univ_two,torusInv,momenta,kkMassSq]
  field_simp [Y.ne',A0.ne'];ring
def torusLap(x y A:ℝ)(f:TorusOne→ℂ)(v:TorusOne):ℂ:=
  ∑i:Fin 2,∑j:Fin 2,(torusInv x y A i j:ℂ)*partialT (fun z↦partialT f z j) v i
theorem actual_KK_eigenvalue(x y A:ℝ)(Y:0<y)(A0:0<A)(q:Cycle)(v:TorusOne):
    torusLap x y A (kkMode q) v=-(kkMassSq x y A q:ℂ)*kkMode q v:=by
  unfold torusLap
  simp only [kk_second]
  rw [←actual_inverse_mass x y A Y A0 q]
  push_cast
  simp only [Fin.sum_univ_two]
  ring

theorem zero_KK(x y A:ℝ):kkMassSq x y A (0,0)=0:=by simp [kkMassSq]
theorem integer_square_lower(n:ℤ)(N:n≠0):1≤(n:ℝ)^2:=by
  have H:1≤n^2:=by
    rcases lt_or_gt_of_ne N with L|L <;> nlinarith [show n≤-1∨1≤n by omega]
  exact_mod_cast H
theorem KK_gap(x y A:ℝ)(Y:0<y)(P:0<A)(q:Cycle)(Q:q≠(0,0)):
    (2*π)^2*min 1 (y^2)/(A*y)≤kkMassSq x y A q:=by
  unfold kkMassSq
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right (mul_pos P Y)).2
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  by_cases H:q.1=0
  · have J:q.2≠0:=by intro J;apply Q;exact Prod.ext H J
    simp only [H,Int.cast_zero,mul_zero,sub_zero,zero_pow (by decide : 2≠0),add_zero]
    exact (min_le_left _ _).trans (integer_square_lower _ J)
  · have M:=integer_square_lower q.1 H
    have L:=mul_le_mul_of_nonneg_left M (sq_nonneg y)
    apply (min_le_right _ _).trans
    nlinarith only [L,sq_nonneg ((q.2:ℝ)-x*(q.1:ℝ))]
theorem uniform_gap_diverges(y:ℝ)(Y:0<y):
    Tendsto (fun A:ℝ↦(2*π)^2*min 1 (y^2)/(A*y)) (𝓝[>] 0) atTop:=by
  let C:ℝ:=(2*π)^2*min 1 (y^2)/y
  have H:0<C:=by unfold C;positivity
  have T:=(tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).const_mul_atTop H
  apply T.congr
  intro A;unfold C;ring
theorem uniform_KK_small_area(x y:ℝ)(Y:0<y)(B:ℝ):
    ∀ᶠ A:ℝ in 𝓝[>] 0,∀q:Cycle,q≠(0,0)→B≤kkMassSq x y A q:=by
  filter_upwards [(uniform_gap_diverges y Y).eventually_ge_atTop B,self_mem_nhdsWithin] with A H P q Q
  exact H.trans (KK_gap x y A Y P q Q)
#print axioms actual_KK_eigenvalue
#print axioms KK_gap
#print axioms uniform_KK_small_area
end AdS5CFT4.Localization.TensorTorus
