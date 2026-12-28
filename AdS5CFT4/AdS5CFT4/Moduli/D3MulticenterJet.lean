import AdS5CFT4.Moduli.D3MulticenterHarmonic
import AdS5CFT4.Moduli.D3WarpTensor

/-! Physical positive Green function of arbitrarily located D3 stacks,
with the constant retained. This differentiates its actual log warping,
including all off-diagonal terms. No harmonic PDE premise survives. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Real Filter Set
open scoped Topology BigOperators
variable {K:ℕ} (h:ℝ) (P:Fin K→D3Transverse) (Q:Fin K→ℝ)
def warpA (y:D3Transverse):ℝ := log (multiWarp h P Q y)/4
def warpD (y:D3Transverse) (a:Fin 6):ℝ := grad P Q y a/(4*multiWarp h P Q y)
def warpDD (y:D3Transverse) (a b:Fin 6):ℝ := hess P Q y a b/(4*multiWarp h P Q y)-
  grad P Q y a*grad P Q y b/(4*(multiWarp h P Q y)^2)

theorem log_jet (y:D3Transverse) (reg:∀a,y≠P a) (pos:0<multiWarp h P Q y) (a:Fin 6) :
    HasDerivAt (fun s:ℝ↦warpA h P Q (y+s • transverseAxis a)) (warpD h P Q y a) 0 := by
  have d:=d_warp h P Q y reg a
  convert (d.log (by simpa using pos.ne')).div_const 4 using 1 <;> simp [warpA,warpD] <;> ring

theorem log_hessian (y:D3Transverse) (reg:∀a,y≠P a) (pos:0<multiWarp h P Q y) (a b:Fin 6) :
    HasDerivAt (fun s:ℝ↦warpD h P Q (y+s • transverseAxis b) a) (warpDD h P Q y a b) 0 := by
  have d:=d_grad P Q y reg a b
  have w:=(d_warp h P Q y reg b).const_mul 4
  have nz:4*multiWarp h P Q (y+(0:ℝ) • transverseAxis b)≠0 := by simp [pos.ne']
  convert d.div w nz using 1
  all_goals first | rfl | (simp [warpDD]; field_simp <;> ring)

theorem log_trace (y:D3Transverse) (reg:∀a,y≠P a) (pos:0<multiWarp h P Q y) :
    Warp.trD (warpDD h P Q y)= -4*Warp.norm2 (warpD h P Q y) := by
  unfold Warp.trD warpDD; rw [Finset.sum_sub_distrib,←Finset.sum_div,zero_hess_trace P Q y reg]
  simp only [zero_div,zero_sub,Warp.norm2,warpD,Finset.mul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro a _
  field_simp

theorem log_radius_powers {y:D3Transverse} (pos:0<multiWarp h P Q y) :
    exp (2*warpA h P Q y)=sqrt (multiWarp h P Q y) ∧
    exp (-2*warpA h P Q y)=1/sqrt (multiWarp h P Q y) ∧
    exp (-4*warpA h P Q y)=(multiWarp h P Q y)⁻¹ := by
  have plus:exp (2*warpA h P Q y)=sqrt (multiWarp h P Q y) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos pos]; congr 1; unfold warpA; ring
  exact ⟨plus,by rw [show -2*warpA h P Q y= -(2*warpA h P Q y) by ring,exp_neg,plus,one_div],
    by unfold warpA; rw [show -4*(log (multiWarp h P Q y)/4)= -log (multiWarp h P Q y) by ring,exp_neg,exp_log pos]⟩

theorem full_Ricci (hk:0<K) (h0:0≤h) (hQ:∀a,0<Q a) (y:D3Transverse) (reg:y∉range P) (i j:Warp.Ix) :
    Warp.cartRicci (warpA h P Q) y i j=
      Warp.tensor (exp (-4*warpA h P Q y)) (warpD h P Q y)
        (-4*Warp.norm2 (warpD h P Q y)) i j := by
  have yreg :∀a,y≠P a := fun a e↦reg ⟨a,e.symm⟩
  have hy := multiWarp_positive hk h0 P Q hQ y reg
  have near:∀ᶠ w in 𝓝 y,w∉range P := (Set.finite_range P).isClosed.isOpen_compl.mem_nhds reg
  rw [←log_trace h P Q y yreg hy]
  apply Warp.actual_Ricci _ (log_hessian h P Q y yreg hy) _
  · filter_upwards [near] with w hw; exact log_jet h P Q w
      (fun a e↦hw ⟨a,e.symm⟩) (multiWarp_positive hk h0 P Q hQ w hw)
  · intro a b; rw [warpDD,warpDD,hess_symm P Q y a b]; ring

#print axioms full_Ricci
end AdS5CFT4.Moduli.Multi
