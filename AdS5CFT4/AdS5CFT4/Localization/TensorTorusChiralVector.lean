import AdS5CFT4.Localization.TensorTorusMixedGram
/-! # True rank-one (2,0) mixed tensor self-duality → 4d Maxwell
On the chosen real Lorentzian orientation and period-one torus, H is
F∧du+G∧dv. Its original 6d metric Hodge condition eliminates G through
the torus complex structure, rather than introducing a gauge coupling
by hand. The Lorentzian θ sign below is chosen so the dual variable is
G=−2π δS/δF in wedge pairing; the opposite θ-density convention uses
x↦−x and the associated orientation change. -/
open Real Matrix Finset
noncomputable section
namespace AdS5CFT4.Localization.TensorTorus

def dual(x y:ℝ)(F:F2):F2:=x•F+y•star4 F
theorem dual_hodge(x y:ℝ)(Y:0<y)(F G:F2):
    starMixed x y (F,G)=(F,G)↔G=dual x y F:=by
  constructor
  · intro h
    have H0:=congrArg (fun H:Mixed↦H.1 0) h
    have H1:=congrArg (fun H:Mixed↦H.1 1) h
    have H2:=congrArg (fun H:Mixed↦H.1 2) h
    have H3:=congrArg (fun H:Mixed↦H.1 3) h
    have H4:=congrArg (fun H:Mixed↦H.1 4) h
    have H5:=congrArg (fun H:Mixed↦H.1 5) h
    simp [starMixed,star4,Pi.smul_apply,Pi.sub_apply] at H0 H1 H2 H3 H4 H5
    field_simp [Y.ne'] at H0 H1 H2 H3 H4 H5
    ext i;fin_cases i <;> simp [dual,star4,Pi.smul_apply] <;> linarith only [H0,H1,H2,H3,H4,H5]
  · intro h;subst G
    apply Prod.ext <;> ext i <;> fin_cases i <;>
      simp [starMixed,dual,star4,Pi.smul_apply,Pi.sub_apply] <;> field_simp [Y.ne'] <;> ring
theorem dual_involution(x y:ℝ)(Y:0<y)(H:Mixed):starMixed x y (starMixed x y H)=H:=by
  rcases H with ⟨F,G⟩
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    simp [starMixed,star4,Pi.smul_apply,Pi.sub_apply] <;> field_simp [Y.ne'] <;>ring
theorem actual_self_dual(x y A:ℝ)(Y:0<y)(P:0<A)(F G:F2):
    (∀K:Mixed,wedgeMixed K (F,G)=innerMixed x y A K (F,G))↔G=dual x y F:=by
  rw [←dual_hodge x y Y]
  constructor
  · intro h
    let D:Mixed:=((starMixed x y (F,G)).1-F,(starMixed x y (F,G)).2-G)
    have Hd:∀K:Mixed,wedgeMixed K D=0:=by
      intro K
      have E:=(starMixed_hodge x y A Y P K (F,G)).trans (h K).symm
      unfold D wedgeMixed at *
      simp [wedge4,Pi.sub_apply] at *
      linarith only [E]
    have Z:=wedgeMixed_nondegenerate D Hd
    have A1:=congrArg Prod.fst Z
    have A2:=congrArg Prod.snd Z
    exact Prod.ext (sub_eq_zero.mp A1) (sub_eq_zero.mp A2)
  · intro h K
    calc _=wedgeMixed K (starMixed x y (F,G)):=congrArg (wedgeMixed K) h.symm
         _=_:=starMixed_hodge x y A Y P K (F,G)
def maxwellLag(x y:ℝ)(F:F2):ℝ:=-(y/(4*π))*dot4 F F-(x/(4*π))*wedge4 F F
theorem lag_variation(x y t:ℝ)(F K:F2):
    maxwellLag x y (F+t•K)=maxwellLag x y F-t/(2*π)*wedge4 K (dual x y F)+t^2*maxwellLag x y K:=by
  simp [maxwellLag,dual,star4,dot4,wedge4,Pi.smul_apply]
  ring
theorem actual_action_derivative(x y:ℝ)(F K:F2):
    HasDerivAt (fun t:ℝ↦maxwellLag x y (F+t•K)) (-wedge4 K (dual x y F)/(2*π)) 0:=by
  have T:(fun t:ℝ↦maxwellLag x y (F+t•K))=
    fun t↦maxwellLag x y F-t/(2*π)*wedge4 K (dual x y F)+t^2*maxwellLag x y K:=funext (fun t↦lag_variation x y t F K)
  rw [T]
  have D:=((hasDerivAt_id' (0:ℝ)).div_const (2*π)).mul_const (wedge4 K (dual x y F))
  have E:=(((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (maxwellLag x y K))
  apply ((D.const_sub (maxwellLag x y F)).fun_add E).congr_deriv
  simp;ring

/-- Actual Lorentzian F² convention from the charge-one four-dimensional
Maxwell action; y=4π/gYM²=2π/e² when gYM²=2e². -/
theorem standard_kinetic(x e:ℝ)(F:F2)(E:0<e):
    maxwellLag x (2*π/e) F=-dot4 F F/(2*e)-x/(4*π)*wedge4 F F:=by
  unfold maxwellLag
  field_simp [E.ne',Real.pi_ne_zero];ring
#print axioms dual_hodge
#print axioms dual_involution
#print axioms actual_self_dual
#print axioms actual_action_derivative
end AdS5CFT4.Localization.TensorTorus
