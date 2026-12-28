import AdS5CFT4.Perturbative.GiantMagnonCharge
import AdS5CFT4.Perturbative.MagnonPlanarDispersion

/-! # The finite-momentum magnon in three independently defined descriptions

Compare (1) a genuine range-one and range-two planar SYM hopping computation,
(2) the short unitary central extension compatible with exchange of
asymptotic excitations, and (3) a non-pointlike string in the actual D3
sphere. Identification g=√λ/(4π) is the standard coupling normalization;
symmetry alone does not establish it, absence of wrapping, or a quantum
dressing phase. A single nonzero momentum is not a closed finite-J trace. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep
open Real Filter
open scoped Topology
set_option linter.unusedSimpArgs false

theorem spectral_jets (p : ℝ) :
    Tendsto (fun g=>(energy g p-1)/g^2) (𝓝[≠] 0) (𝓝 (8*sin (p/2)^2)) ∧
    Tendsto (fun g=>(energy g p-1-8*g^2*sin (p/2)^2)/g^4) (𝓝[≠] 0) (𝓝 (-32*sin (p/2)^4)):=by
  let M:=16*sin (p/2)^2
  have C : Continuous (fun g=>energy g p):=by unfold energy;fun_prop
  have E : Tendsto (fun g=>energy g p) (𝓝[≠] 0) (𝓝 1):=by
    have L : Tendsto (fun g=>energy g p) (𝓝 0) (𝓝 1):=by simpa [energy] using C.tendsto 0
    exact L.mono_left nhdsWithin_le_nhds
  have J:=(tendsto_const_nhds (x:=M)).div (E.add_const 1) (by norm_num)
  have J2:=(J.pow 2).const_mul (-(1/2:ℝ))
  have H (g : ℝ) (N : g≠0) : (energy g p-1)/g^2=M/(energy g p+1):=by
    have P:=energy_sq g p;rw [charge_norm] at P
    apply (div_eq_div_iff (pow_ne_zero 2 N) (by linarith [energy_pos g p])).2;dsimp [M];nlinarith
  constructor
  · rw [show M/(1+1)=8*sin (p/2)^2 by dsimp [M];ring] at J
    apply J.congr';filter_upwards [self_mem_nhdsWithin] with g N;exact (H g N).symm
  · rw [show -(1/2:ℝ)*(M/(1+1))^2= -32*sin (p/2)^4 by dsimp [M];ring] at J2
    apply J2.congr';filter_upwards [self_mem_nhdsWithin] with g N
    change -(1/2:ℝ)*(M/(energy g p+1))^2=(energy g p-1-8*g^2*sin (p/2)^2)/g^4
    rw [←H _ N]
    have V:=energy_sq g p;rw [charge_norm] at V
    rw [show energy g p-1-8*g^2*sin (p/2)^2= -(energy g p-1)^2/2 by nlinarith];ring

theorem string_asymptotic {p : ℝ} (P : 0<p) (Q : p<2*π) :
    Tendsto (fun tau=>energy (tau/(4*π)) p-tau/π*sin (p/2)) atTop (𝓝 0):=by
  have S:=sin_pos_of_pos_of_lt_pi (show 0<p/2 by linarith) (by linarith)
  have U : Tendsto (fun tau : ℝ=>tau/π*sin (p/2)) atTop atTop:=
    (tendsto_id.atTop_div_const pi_pos).atTop_mul_const S
  have V : Tendsto (fun tau : ℝ=>energy (tau/(4*π)) p+tau/π*sin (p/2)) atTop atTop:=
    tendsto_atTop_mono (fun tau=>by linarith [energy_pos (tau/(4*π)) p]) U
  have I:=tendsto_inv_atTop_zero.comp V
  apply I.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with tau T
  have H:=energy_sq (tau/(4*π)) p;rw [charge_norm] at H
  have N : energy (tau/(4*π)) p+tau/π*sin (p/2)≠0:=by have:=energy_pos (tau/(4*π)) p;positivity
  change (energy (tau/(4*π)) p+tau/π*sin (p/2))⁻¹=_
  rw [inv_eq_one_div];apply (div_eq_iff N).2
  linear_combination -H

theorem finite_momentum_dictionary {p : ℝ} (P : 0<p) (Q : p<2*π) (t : ℝ) :
    (∀τ:ℝ,Tendsto (fun R=>GiantMagnon.energy (τ/(2*π)) t (-R) R-
       GiantMagnon.spin (τ/(2*π)) (cos (p/2)) (sin (p/2)) t (-R) R) atTop (𝓝 (τ/π*sin (p/2)))) ∧
    Tendsto (fun τ=>energy (τ/(4*π)) p-τ/π*sin (p/2)) atTop (𝓝 0) ∧
    Tendsto (fun g=>(energy g p-1)/g^2) (𝓝[≠] 0) (𝓝 (8*sin (p/2)^2)) ∧
    Tendsto (fun g=>(energy g p-1-8*g^2*sin (p/2)^2)/g^4) (𝓝[≠] 0) (𝓝 (-32*sin (p/2)^4)) ∧
    (∀(r:ℤ)(G:Finset ℤ),r ∈ G → (r-1) ∈ G → (r-2) ∈ G →
     2*chain G 1 r (plane p)=(8*sin (p/2)^2:ℝ)*plane p r ∧
     2*chain G 2 r (plane p)-8*chain G 1 r (plane p)=(-32*sin (p/2)^4:ℝ)*plane p r):=
  ⟨fun τ=>GiantMagnon.classical_charge P Q τ t,string_asymptotic P Q,(spectral_jets p).1,
   (spectral_jets p).2,fun r _ L F K=>two_orders r p L F K⟩

end AdS5CFT4.Perturbative.MagnonRep
#print axioms AdS5CFT4.Perturbative.MagnonRep.finite_momentum_dictionary
