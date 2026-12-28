import AdS5CFT4.Moduli.D3TwoCenterTidalTensor
import AdS5CFT4.Moduli.D3TwoCenterSaddleGeometry
import AdS5CFT4.Moduli.D3WarpEinstein
/-! Actual source-free two-center IIB saddle: the local self-dual
five-form and Ricci tensor vanish, yet the measured mixed tidal
Riemann component has opposite axial/transverse signs. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCenter
open Multi Warp Real Filter Set Finset
open scoped Topology BigOperators

theorem charges_pos {c d:ℝ}(cp:0<c)(dp:0<d):∀i,0<Q c d i:=by
  intro i;fin_cases i <;>simp [Q,cp,dp]

theorem saddle_reg {a b:ℝ}(ap:0<a)(bp:0<b):(0:D3Transverse)∉range (P a b):=
  fun ⟨i,e⟩=>zero_regular ap bp i e.symm

theorem saddle_H_pos {h a b c d:ℝ}(hp:0≤h)(ap:0<a)(bp:0<b)(cp:0<c)(dp:0<d):
    0<multiWarp h (P a b) (Q c d) 0:=
  multiWarp_positive (by norm_num:0<2) hp (P a b) (Q c d) (charges_pos cp dp) _
    (saddle_reg ap bp)

theorem saddle_log_grad_zero(h:ℝ){a b c d:ℝ}
    (ap:0<a)(bp:0<b)(cp:0<c)(dp:0<d)(bal:c/a^5=d/b^5):
    warpD h (P a b) (Q c d) 0=0:=by
  funext i
  unfold warpD
  rw [(actual_critical_hessian ap bp cp dp bal).1 i,zero_div]
  rfl

theorem saddle_log_hessian(h:ℝ){a b c d:ℝ}
    (ap:0<a)(bp:0<b)(cp:0<c)(dp:0<d)(bal:c/a^5=d/b^5)(i j:Fin 6):
    warpDD h (P a b) (Q c d) 0 i j=
      hess (P a b) (Q c d) 0 i j/(4*multiWarp h (P a b) (Q c d) 0):=by
  unfold warpDD
  rw [(actual_critical_hessian ap bp cp dp bal).1 i,zero_mul,zero_div,sub_zero]

theorem actual_saddle_tidal {h a b c d:ℝ}(hp:0≤h)(ap:0<a)(bp:0<b)(cp:0<c)(dp:0<d)
    (bal:c/a^5=d/b^5)(i j:Fin 6):
    orthTidal (warpA h (P a b) (Q c d)) 0 i j=
      -exp (-2*warpA h (P a b) (Q c d) 0)*
      (hess (P a b) (Q c d) 0 i j/(4*multiWarp h (P a b) (Q c d) 0)):=by
  let A:=warpA h (P a b) (Q c d)
  let u:=warpD h (P a b) (Q c d)
  let D:=warpDD h (P a b) (Q c d) 0
  have near:∀ᶠ w in 𝓝 (0:D3Transverse),w∉range (P a b):=
    (Set.finite_range (P a b)).isClosed.isOpen_compl.mem_nhds (saddle_reg ap bp)
  have NA:∀ᶠ w in 𝓝 (0:D3Transverse),∀r,HasDerivAt (fun s:ℝ=>A (w+s•transverseAxis r)) (u w r) 0:=by
    filter_upwards [near] with w hw
    exact log_jet h (P a b) (Q c d) w (fun a e=>hw ⟨a,e.symm⟩)
      (multiWarp_positive (by norm_num:0<2) hp (P a b) (Q c d) (charges_pos cp dp) w hw)
  have DU:∀a r,HasDerivAt (fun s:ℝ=>u (0+s•transverseAxis r) a) (D a r) 0:=
    log_hessian h (P a b) (Q c d) 0 (zero_regular ap bp) (saddle_H_pos hp ap bp cp dp)
  have Z:u 0=0:=saddle_log_grad_zero h ap bp cp dp bal
  have T:=critical_orth_tidal NA DU Z i j
  rw [show D i j=hess (P a b) (Q c d) 0 i j/(4*multiWarp h (P a b) (Q c d) 0) from
      saddle_log_hessian h ap bp cp dp bal i j] at T
  exact T

theorem true_axial_transverse_tidal {h a b c d:ℝ}(hp:0≤h)(ap:0<a)(bp:0<b)(cp:0<c)(dp:0<d)
    (bal:c/a^5=d/b^5):
    orthTidal (warpA h (P a b) (Q c d)) 0 0 0<0 ∧
    (∀i:Fin 6,i≠0→0<orthTidal (warpA h (P a b) (Q c d)) 0 i i):=by
  obtain ⟨_,ax,perp,_⟩:=actual_critical_hessian ap bp cp dp bal
  have H:=saddle_H_pos hp ap bp cp dp
  constructor
  · rw [actual_saddle_tidal hp ap bp cp dp bal]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (exp_pos _)) (div_pos ax (by positivity))
  · intro i hn
    rw [actual_saddle_tidal hp ap bp cp dp bal]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (exp_pos _)) (div_neg_of_neg_of_pos (perp i hn) (by positivity))

theorem ricci_and_flux_zero {h a b c d:ℝ}(hp:0≤h)(ap:0<a)(bp:0<b)(cp:0<c)(dp:0<d)
    (bal:c/a^5=d/b^5):
    (∀i j:Ix,cartRicci (warpA h (P a b) (Q c d)) 0 i j=0) ∧
    IIB.RR.Multi.fullFlux (frameComponent (warpA h (P a b) (Q c d) 0)
      (warpD h (P a b) (Q c d) 0))=0:=by
  have Z:=saddle_log_grad_zero h ap bp cp dp bal
  constructor
  · intro i j
    rw [full_Ricci h (P a b) (Q c d) (by norm_num:0<2) hp (charges_pos cp dp) _ (saddle_reg ap bp),Z]
    cases i <;>cases j <;>simp [tensor,norm2]
  · rw [Z]
    funext J
    simp [IIB.RR.Multi.fullFlux,frameComponent]

theorem actual_saddle_not_flat {h a b c d:ℝ}(hp:0≤h)(ap:0<a)(bp:0<b)(cp:0<c)(dp:0<d)
    (bal:c/a^5=d/b^5):
    cartRiemann (warpA h (P a b) (Q c d)) 0 (.t 0) (.p 0) (.t 0) (.p 0)≠0:=by
  intro E
  have N:orthTidal (warpA h (P a b) (Q c d)) 0 0 0<0:=
    (true_axial_transverse_tidal hp ap bp cp dp bal).1
  unfold orthTidal at N
  rw [E,mul_zero] at N
  exact (lt_irrefl _ N)

#print axioms actual_saddle_tidal
#print axioms true_axial_transverse_tidal
#print axioms ricci_and_flux_zero
#print axioms actual_saddle_not_flat
end AdS5CFT4.Moduli.TwoCenter
