import AdS5CFT4.Moduli.D3GlobalCurvatureTensorBound
import AdS5CFT4.Moduli.D3GlobalCurvatureHess
/-! Full physical component bound, combining the true multicentre
Green derivatives with the original Cartesian metric and its actual
connection derivatives. The static orthonormal frame is used: this
does not assert bounds in all arbitrarily boosted Lorentz frames. -/
noncomputable section
namespace AdS5CFT4.Moduli.Warp
open Ix Real Finset
open scoped BigOperators

theorem lower_metric_row(A : ℝ)(k l:Ix):
    metric A k l=if k=l then metric A k k else 0:=by
  cases k <;>cases l <;>simp [metric,ηm,kd,mul_ite]

theorem actual_orthonormal_lower(A:D3Transverse→ℝ)(y:D3Transverse)(k i r s:Ix):
    frameRiemann A y k i r s=
      frameW (exp (A y)) k*frameW (exp (A y)) i*frameW (exp (A y)) r*frameW (exp (A y)) s*
        tot (fun l=>metric (A y) k l*cartRiemann A y l i r s):=by
  have M0:tot (fun l=>metric (A y) k l*cartRiemann A y l i r s)=
      tot (fun l=>(if k=l then metric (A y) k k else 0)*cartRiemann A y l i r s):=by
    apply congrArg tot
    funext l
    rw [lower_metric_row (A y) k l]
  rw [M0]
  have M:tot (fun l => (if k=l then metric (A y) k k else 0)*cartRiemann A y l i r s)=
      metric (A y) k k*cartRiemann A y k i r s:=by
    cases k <;>simp [tot,ite_mul]
  rw [M]
  have E:=normalized_metric (A y) k k
  rw [if_pos rfl] at E
  unfold frameRiemann rWeight
  rw [←E]
  field_simp [frameW_ne (exp_pos (A y)).ne' k]

theorem abs_frame_sign(k:Ix):|frameSign k|=1:=by
  cases k <;>simp [frameSign,abs_eta_bound]

end AdS5CFT4.Moduli.Warp

namespace AdS5CFT4.Moduli.Multi.GlobalCurvature
open Real Set Filter Warp
open scoped Topology

theorem exp_warp_radius {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(y:D3Transverse)
    (hp:0<multiWarp h P Q y):exp (warpA h P Q y)=radius (multiWarp h P Q y):=by
  apply (sq_eq_sq₀ (exp_pos _).le (radius_pos hp).le).mp
  rw [radius_sq,←exp_natCast_mul]
  simpa using (log_radius_powers h P Q hp).1

theorem normalized_gradient_bound {K:ℕ}(hk:0<K){h c:ℝ}(hn:0≤h)(cp:0<c)(P:Fin K→D3Transverse)
    (Q:Fin K→ℝ)(qmin:∀j,c^4≤Q j)(y:D3Transverse)(reg:y∉range P)(i:Fin 6):
    |frameU (exp (warpA h P Q y)) (warpD h P Q y) i|≤1/c:=by
  have hp:=multiWarp_positive hk hn P Q (fun j=>(pow_pos cp 4).trans_le (qmin j)) y reg
  have rp:=radius_pos hp
  unfold frameU
  rw [exp_warp_radius h P Q y hp,abs_mul,abs_of_pos (inv_pos.mpr rp)]
  calc
    _≤(radius (multiWarp h P Q y))⁻¹*(radius (multiWarp h P Q y)/c):=
      mul_le_mul_of_nonneg_left (log_grad_bound hk hn cp P Q qmin y reg i) (by positivity)
    _=_:=by field_simp [rp.ne']

theorem normalized_hessian_bound {K:ℕ}(hk:0<K){h c:ℝ}(hn:0≤h)(cp:0<c)(P:Fin K→D3Transverse)
    (Q:Fin K→ℝ)(qmin:∀j,c^4≤Q j)(y:D3Transverse)(reg:y∉range P)(i j:Fin 6):
    |frameD (exp (warpA h P Q y)) (warpDD h P Q y) i j|≤11/c^2:=by
  have hp:=multiWarp_positive hk hn P Q (fun j=>(pow_pos cp 4).trans_le (qmin j)) y reg
  have rp:=radius_pos hp
  unfold frameD
  rw [exp_warp_radius h P Q y hp,abs_mul,abs_of_nonneg (sq_nonneg _)]
  calc
    _≤(radius (multiWarp h P Q y))⁻¹^2*(11*(radius (multiWarp h P Q y)/c)^2):=
      mul_le_mul_of_nonneg_left (log_hess_bound hk hn cp P Q qmin y reg i j) (sq_nonneg _)
    _=_:=by field_simp [rp.ne']

theorem uniform_full_Riemann_bound {K:ℕ}(hk:0<K){h c:ℝ}(hn:0≤h)(cp:0<c)(P:Fin K→D3Transverse)
    (Q:Fin K→ℝ)(qmin:∀j,c^4≤Q j)(y:D3Transverse)(reg:y∉range P)(k i r s:Ix):
    |frameRiemann (warpA h P Q) y k i r s|≤254/c^2:=by
  have qp:∀j,0<Q j:=fun j=>(pow_pos cp 4).trans_le (qmin j)
  have hp:=multiWarp_positive hk hn P Q qp y reg
  have nA:∀ᶠ w in 𝓝 y,∀r,HasDerivAt (fun s:ℝ=>warpA h P Q (w+s•transverseAxis r)) (warpD h P Q w r) 0:=by
    filter_upwards [(Set.finite_range P).isClosed.isOpen_compl.mem_nhds reg] with w hw
    exact log_jet h P Q w (fun j eq=>hw ⟨j,eq.symm⟩) (multiWarp_positive hk hn P Q qp w hw)
  have du:=log_hessian h P Q y (fun j eq=>reg ⟨j,eq.symm⟩) hp
  rw [actual_all_frame_Riemann nA du,abs_mul,abs_frame_sign,one_mul]
  have B:=algebraRiemann_abs_bound _ _ (show 0≤1/c by positivity) (show 0≤11/c^2 by positivity)
    (normalized_gradient_bound hk hn cp P Q qmin y reg)
    (normalized_hessian_bound hk hn cp P Q qmin y reg) k i r s
  apply B.trans_eq
  ring

theorem physical_cluster_alpha_bound {K:ℕ}(hk:0<K){h gs α:ℝ}(hn:0≤h)(gp:0<gs)(ap:0<α)
    (P:Fin K→D3Transverse)(m:Fin K→ℕ)(m0:ℕ)(mp:0<m0)(mle:∀j,m0≤m j)
    (y:D3Transverse)(reg:y∉range P)(k i r s:Ix):
    α*|frameRiemann (warpA h P (fun j=>d3Charge gs α (m j))) y k i r s|≤
      254/sqrt (4*Real.pi*gs*m0):=by
  let C:=d3Charge gs α m0
  have Cp:0<C:=d3Charge_positive gp ap mp
  let c:=radius C
  have cp:0<c:=radius_pos Cp
  have leq(j:Fin K):c^4≤d3Charge gs α (m j):=by
    change radius C^4≤_
    rw [radius_four Cp]
    unfold C d3Charge
    have M:((m0:ℕ):ℝ)≤(m j:ℝ):=by exact_mod_cast mle j
    exact mul_le_mul_of_nonneg_left M (by positivity)
  have H:=uniform_full_Riemann_bound hk hn cp P (fun j=>d3Charge gs α (m j)) leq y reg k i r s
  calc
    _≤α*(254/c^2):=mul_le_mul_of_nonneg_left H ap.le
    _=_:=by
      unfold c C d3Charge
      rw [radius_sq,show 4*Real.pi*gs*α^2*m0=(4*Real.pi*gs*m0)*α^2 by ring,
        sqrt_mul (by positivity),sqrt_sq ap.le]
      field_simp [ap.ne',show sqrt (4*Real.pi*gs*m0)≠0 by positivity]

#print axioms Warp.actual_orthonormal_lower
#print axioms uniform_full_Riemann_bound
#print axioms physical_cluster_alpha_bound
end AdS5CFT4.Moduli.Multi.GlobalCurvature
