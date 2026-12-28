import AdS5CFT4.Localization.WallMixedRegular
/-! The original measured mass/FI ratio at every real mass including
collisions, with the FI direction in the actual traceless Cartan.
No quotient of two vanishing Weyl factors is used at coincident masses. -/
noncomputable section
open Real Complex Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.WallMixed
open WallHyper WallQuiver WallEnvelope WallRootLimit WallMassRay WallConfluent WallAllSource

theorem gap_cont(n:ℕ):Continuous (gapProd (n:=n)):=by
  unfold gapProd rootProd
  apply continuous_finsetProd
  intro i _
  apply continuous_finsetProd
  intro j _
  apply Continuous.inv₀
  · exact root_b_cont.comp (continuous_const.mul ((continuous_apply j).sub (continuous_apply i)))
  · intro m
    exact (root_b_pos _).ne'

theorem sinc_cont(n:ℕ)(t:ℝ):Continuous (fun m:E n↦sincProd m t):=by
  unfold sincProd rootProd
  apply continuous_finsetProd
  intro i _
  apply continuous_finsetProd
  intro j _
  exact (Real.continuous_sinc.comp (continuous_const.mul ((continuous_apply j).sub (continuous_apply i)))).abs

theorem norm_actual{n:ℕ}(m:E n)(h:ℝ){t:ℝ}(T:0<t):
    ‖Z n m (line n h t)‖=WallFreeRate.value n*gapProd m*gapProd (line n h t)*sincProd m t:=by
  have A:Tendsto (massApprox m) atTop (𝓝 m):=tendsto_pi_nhds.mpr (approx_point m)
  have C:Continuous (fun x:E n↦Z n x (line n h t)):=(continuous_Z n).comp (continuous_id.prodMk continuous_const)
  have L: Tendsto (fun k↦‖Z n (massApprox m k) (line n h t)‖) atTop (𝓝 ‖Z n m (line n h t)‖):=
    (C.continuousAt.tendsto.comp A).norm
  have R:Tendsto (fun k↦WallFreeRate.value n*gapProd (massApprox m k)*gapProd (line n h t)*sincProd (massApprox m k) t) atTop
      (𝓝 (WallFreeRate.value n*gapProd m*gapProd (line n h t)*sincProd m t)):=by
    exact ((((gap_cont n).continuousAt.tendsto.comp A).const_mul _).mul_const _).mul
      ((sinc_cont n t).continuousAt.tendsto.comp A)
  have E:(fun k↦‖Z n (massApprox m k) (line n h t)‖)=ᶠ[atTop]
      (fun k↦WallFreeRate.value n*gapProd (massApprox m k)*gapProd (line n h t)*sincProd (massApprox m k) t):=by
    filter_upwards [approx_injective m] with k K
    exact norm_regular _ K h T
  exact tendsto_nhds_unique (L.congr' E) R

def crossNorm{n:ℕ}(m e:E n):ℝ:=
  ‖Z n m e‖*WallFreeRate.value n/(zeroValue m*zeroValue e)

theorem gap_pos{n:ℕ}(m:E n):0<gapProd m:=by
  unfold gapProd rootProd
  exact prod_pos (fun i _↦prod_pos (fun j _↦inv_pos.mpr (root_b_pos _)))

theorem cross_actual{n:ℕ}(m:E n)(h:ℝ){t:ℝ}(T:0<t):
    crossNorm m (line n h t)=sincProd m t:=by
  rw [crossNorm,norm_actual m h T]
  change WallFreeRate.value n*gapProd m*gapProd (line n h t)*sincProd m t*WallFreeRate.value n/
      ((WallFreeRate.value n*gapProd m)*(WallFreeRate.value n*gapProd (line n h t)))=_
  field_simp [(WallMassHessian.value_pos n).ne',(gap_pos m).ne',(gap_pos (line n h t)).ne']

def centeredLine(n:ℕ)(t:ℝ):E n:=line n (-t*((n:ℝ)-1)/2) t
theorem centered_trace(n:ℕ)(t:ℝ):∑i:Fin n,centeredLine n t i=0:=by
  have H(k:ℕ):2*(∑i:Fin k,(i.val:ℝ))=(k:ℝ)*((k:ℝ)-1):=by
    induction k with
    | zero=>simp
    | succ k IH=>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ]
      linarith
  unfold centeredLine line
  rw [sum_add_distrib,←mul_sum]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linear_combination (t/2)*H n

theorem cross_centered{n:ℕ}(m:E n){t:ℝ}(T:0<t):
    crossNorm m (centeredLine n t)=sincProd m t:=cross_actual m _ T

theorem cross_zero{n:ℕ}(m:E n):crossNorm m (centeredLine n 0)=sincProd m 0:=by
  have Z0:centeredLine n 0=0:=by funext i;simp [centeredLine,line]
  rw [crossNorm,Z0,zero_value,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_pos m)]
  have V:zeroValue (0:E n)=WallFreeRate.value n:=by
    have J:=zero_value (0:E n)
    rw [WallVacuum.massless] at J
    exact_mod_cast J.symm
  rw [V]
  have S:sincProd m 0=1:=by simp [sincProd,rootProd,sinc_zero]
  rw [S]
  field_simp [(zero_pos m).ne',(WallMassHessian.value_pos n).ne']

#print axioms norm_actual
#print axioms cross_centered
#print axioms cross_zero
end AdS5CFT4.Localization.WallMixed
