import AdS5CFT4.Perturbative.FermionHexagonMeasurePhase

/-! Instantiate the independently checked original spin-frame
hexagon and Watson ratio at actual real exterior roots, not
only algebraically independent spectral labels. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex BES MagnonRep
open scoped ComplexConjugate

theorem physical_sameplus_ne(g p q:ℝ):1-invPlus g p*invPlus g q≠0:=by
  intro E
  have H:invPlus g p*invPlus g q=1:=sub_eq_zero.mp E |>.symm
  have J:=congrArg norm H
  rw [norm_mul,norm_one,invPlus_modulus,invPlus_modulus] at J
  have A:|amplitude g p| * |amplitude g q|<1:=
    (mul_le_of_le_one_right (abs_nonneg _) (amplitude_abs_lt_one g q).le).trans_lt (amplitude_abs_lt_one g p)
  linarith

theorem physical_minus_gap{g p q:ℝ}(G:0<g)(P:Real.sin (p/2)≠0)(Q:Real.sin (q/2)≠0)
    (D:rapidity g p≠rapidity g q):(invMinus g q)⁻¹-(invMinus g p)⁻¹≠0:=by
  intro E
  have F:=sub_eq_zero.mp E
  have M:=physical_xm_uniform G.ne' P
  have N:=physical_xm_uniform G.ne' Q
  have V:invMinus g q=invMinus g p:=by
    have T:=congrArg (fun x:ℂ=>x⁻¹) F
    simpa only [inv_inv] using T
  rw [F,V, M] at N
  have Z:=congrArg Complex.re N
  simp at Z
  exact D Z

theorem actual_physical_fermion_watson{g p q:ℝ}(G:0<g)
    (P:Real.sin (p/2)≠0)(Q:Real.sin (q/2)≠0)(D:rapidity g p≠rapidity g q):
    fermionPhysicalHex g p q/fermionPhysicalHex g q p=fermionPhysicalSource g p q:=by
  have A:phase (theta g q p)=(phase (theta g p q))⁻¹:=by rw [theta_exchange,phase_inv_flip]
  have H:=fermion_spin_watson
    ((invPlus g p)⁻¹) ((invMinus g p)⁻¹)
    ((invPlus g q)⁻¹) ((invMinus g q)⁻¹)
    (fermionEta g p) (fermionEta g q) (phase (theta g p q))
    (fermionEta_nonzero g p G) (fermionEta_nonzero g q G) (Complex.exp_ne_zero _)
    (physical_minus_gap G P Q D) (by simpa only [inv_inv] using inverse_product_ne g p q)
    (by simpa only [inv_inv] using inverse_product_ne g q p)
    (by simpa only [inv_inv] using physical_sameplus_ne g p q)
  unfold fermionPhysicalHex
  rw [A,H,actual_fermionic_source G.ne' P Q]
  unfold fermionFactor
  simp only [inv_inv]
  rw [actual_W g (p,q),actual_W g (q,p)]
  have E:phase (-2*theta g p q)=(phase (theta g p q)^2)⁻¹:=by
    rw [pow_two,←phase_add,phase_inv_flip]
    congr 1
    ring
  rw [E,div_eq_mul_inv]
  ring

#print axioms actual_physical_fermion_watson
end AdS5CFT4.Perturbative.BetheFiniteG
