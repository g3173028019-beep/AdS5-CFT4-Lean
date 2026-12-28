import AdS5CFT4.Localization.DefectBootstrapSpectral
/-! Direct analytic curvature inequality implied by the physical
two integrated Wilson-defect Ward relations and positivity.
The explicit source RHS1/RHS2 are the published C.9/C.4 of
arXiv:2203.09556; only their necessary spectral consequences are
proved here, independently of numerical QSC spectrum. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.DefectBootstrap

def rhs1(B C F:ℝ):ℝ:=(B-3*C)/(8*B^2)+(7*log 2-41/8)*(F-1)+log 2
def rhs2(B C F:ℝ):ℝ:=(1-F)/6+(2-F)*log 2+1-C/(4*B^2)

theorem curvature_bounds{B C F:ℝ}(P:0<B)(A:rhs2 B C F<0)(D: -3*rhs2 B C F<rhs1 B C F):
    4*B^2*((1-F)/6+(2-F)*log 2+1)<C ∧
    C<(B+B^2*(32*F*log 2+69-45*F))/9:=by
  constructor
  · unfold rhs2 at A
    have E:(1-F)/6+(2-F)*log 2+1<C/(4*B^2):=by linarith only [A]
    have H:0<4*B^2:=by positivity
    have L:((1-F)/6+(2-F)*log 2+1)*(4*B^2)<C:=(lt_div_iff₀ H).mp E
    linarith only [L]
  · have E:0<rhs1 B C F+3*rhs2 B C F:=by linarith only [D]
    apply (lt_div_iff₀ (by norm_num:0<(9:ℝ))).2
    have H:0<8*B^2:=by positivity
    have J:=mul_pos H E
    have K:8*B^2*(rhs1 B C F+3*rhs2 B C F)=B-9*C+B^2*(32*F*log 2+69-45*F):=by
      unfold rhs1 rhs2;field_simp [P.ne'] <;>ring
    rw [K] at J
    linarith only [J]

theorem physical_curvature_constraint(δ a:ℕ→ℝ)(D:∀i,1<δ i)(A:∀i,0 ≤ a i)
  (S1:Summable (fun i↦a i*(-I1 (δ i))))(S2:Summable (fun i↦a i*I2 (δ i)))
  (E:∃i,0<a i){B C F:ℝ}(B0:0<B)
  (H1:rhs1 B C F=spectral1 δ a)(H2:rhs2 B C F= -spectral2 δ a):
    4*B^2*((1-F)/6+(2-F)*log 2+1)<C ∧
    C<(B+B^2*(32*F*log 2+69-45*F))/9:=by
  have P:=physical_rhs_constraint δ a D A S1 S2 E _ _ H1 H2
  exact curvature_bounds B0 P.1 P.2.1

#print axioms physical_curvature_constraint
end AdS5CFT4.Localization.DefectBootstrap
