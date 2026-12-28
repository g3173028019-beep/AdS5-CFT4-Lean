import AdS5CFT4.Perturbative.MagnonIntertwinerGauge
/-! # Actual two-particle residual interchange on physical momenta.
The same positive canonical short modules of MagnonCentralCharacter
supply all four coefficients. Their genuine braided centers force the
common residual to vanish. The arbitrary scalar multiplier is left
unconstrained by the symmetry; a nonsingular choice makes one symmetric
boson-boson component exactly one. This is one psu(2|2) residual factor,
not a derivation of the full two-copy string S matrix or dressing phase. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
open Complex Real
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
def Ap (g p:ℝ):ℂ:=aa g p
def Bp (g p:ℝ):ℂ:=bb g p
def Cp (g p:ℝ):ℂ:=conj (Bp g p)
def Dp (g p:ℝ):ℂ:=conj (Ap g p)
def Up (p:ℝ):ℂ:=phase (p/2)
def cp (g p:ℝ):ℂ:=Cp g p/Ap g p
theorem aNZ (g p:ℝ):Ap g p≠0:=by
  unfold Ap aa;exact ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith [energy_pos g p])).ne'
theorem uNZ (p:ℝ):Up p≠0:=by unfold Up phase;exact Complex.exp_ne_zero _
theorem charge_conj (g p:ℝ):conj (charge g p)=(g:ℂ)*(1-phase (-p)):=by
  unfold charge phase;rw [map_mul,map_sub,map_one,Complex.conj_ofReal,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg];congr 2;ring
theorem phys_params (g p:ℝ):
    Ap g p*Bp g p=bpar g (Up p) ∧
    Ap g p*Dp g p=dpar g (Up p) (cp g p) ∧
    (Up p)^2*cp g p*dpar g (Up p) (cp g p)+bpar g (Up p)=0:=by
  obtain ⟨N,P,K,V⟩:=realization g p
  change Ap g p*Dp g p-Bp g p*Cp g p=1 at N
  change Ap g p*Bp g p=charge g p at P
  change Cp g p*Dp g p=conj (charge g p) at K
  have B:Ap g p*Bp g p=bpar g (Up p):=by rw [P];unfold bpar Up;rw [marker];rfl
  have D:Ap g p*Dp g p=dpar g (Up p) (cp g p):=by
    rw [dpar,←B,cp];field_simp [aNZ g p];linear_combination N
  refine ⟨B,D,?_⟩
  have F:cp g p*dpar g (Up p) (cp g p)=conj (charge g p):=by
    rw [←D,cp,←K];field_simp [aNZ g p]
  rw [mul_assoc,F,charge_conj,bpar,Up,marker,negative_marker]
  field_simp [show phase p≠0 by unfold phase;exact Complex.exp_ne_zero _] <;>ring
def scalarIntertwiner (g p q:ℝ) (z:ℂ):Tensor→Tensor:=
  physicalScatter g (Up p) (Up q) (Ap g p) (Ap g q) (Cp g p) (Cp g q) z
theorem actual_physical_QS (g p q:ℝ) (z:ℂ) (i j:Bool) (w:Tensor):
    scalarIntertwiner g p q z (braided (Up p) (qmap (Ap g p) (Bp g p) i j) (qmap (Ap g q) (Bp g q) i j) w)=
      braided (Up q) (qmap (Ap g q) (Bp g q) i j) (qmap (Ap g p) (Bp g p) i j) (scalarIntertwiner g p q z w) ∧
    scalarIntertwiner g p q z (braided (Up p)⁻¹ (smap (Cp g p) (Dp g p) j i) (smap (Cp g q) (Dp g q) j i) w)=
      braided (Up q)⁻¹ (smap (Cp g q) (Dp g q) j i) (smap (Cp g p) (Dp g p) j i) (scalarIntertwiner g p q z w):=by
  obtain ⟨B,D,F⟩:=phys_params g p
  obtain ⟨B',D',F'⟩:=phys_params g q
  have H:residual g (Up p) (Up q) (cp g p) (cp g q)=0:=residual_zero _ _ _ _ _ F F'
  exact ⟨phys_Q _ _ _ _ _ _ _ _ _ _ (aNZ g p) (aNZ g q) B B' H _ _ _,
    phys_S _ _ _ _ _ _ _ _ _ _ (aNZ g p) (aNZ g q) (uNZ p) (uNZ q) D D' H _ _ _⟩
def normalizedPhysical (g p q:ℝ):Tensor→Tensor:=
  scalarIntertwiner g p q (normFactor g (Up p) (Up q) (cp g p) (cp g q))⁻¹
def bb0 : Tensor:=fun x y=>if x=(false,false) ∧ y=(false,false) then 1 else 0
theorem normalized_highest (g p q:ℝ) (N:normFactor g (Up p) (Up q) (cp g p) (cp g q)≠0):
    normalizedPhysical g p q bb0 (false,false) (false,false)=1:=by
  unfold normalizedPhysical scalarIntertwiner physicalScatter scaledScatter
  simp [gauge,weight,scatter,eps,bb0,←mul_add,normalization,cp,N]
  exact inv_mul_cancel₀ N
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.actual_physical_QS
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.normalized_highest
