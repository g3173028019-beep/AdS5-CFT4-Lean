import AdS5CFT4.Moduli.D3ChargedThermo
import AdS5CFT4.Gauge.VectorShearKillingForm

/-! # Charged D3 brane: actual homogeneous metric/electric perturbation rows
Use ingoing EF coordinates and radial KK gauge, with the transverse Killing
one-form W(dy+εVdv). On the (v,r,y) block the nonlinear inverse and
determinant are measured before variation. The two remaining planar axes
are orthogonal spectators, each with metric W. The Maxwell stress is the
trace-reversed one of R+12/L²−F²/4, as in the independent charged solution.
For the mixed b,y equation (b=v,r) its trace and Λ pieces vanish. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVector
open Matrix
open AdS5CFT4.Moduli AdS5CFT4.Moduli.Charge Black
abbrev Block:=Matrix (Fin 3) (Fin 3) ℝ
def metric3 (W F V:ℝ):Block:=!![-F+W*V^2,1,W*V; 1,0,0; W*V,0,W]
def inv3 (W F V:ℝ):Block:=!![0,1,0; 1,F,-V; 0,-V,1/W]
def lowerF (E P D:ℝ):Block:=!![0,-E,D; E,0,P; -D,-P,0]
def field (W F V E P D:ℝ):Block:=inv3 W F V*lowerF E P D*(inv3 W F V).transpose
/-- Twice the off-diagonal mixed trace-reversed Maxwell source for gravity. -/
def twiceMixed (W F V E P D:ℝ) (b:Fin 3):=
  ∑j:Fin 3,field W F V E P D b j*lowerF E P D 2 j
theorem true_metric {W:ℝ} (p:0<W) (F V:ℝ):
    inv3 W F V*metric3 W F V=1 ∧ (metric3 W F V).det*W^2= -W^3:=by
  constructor
  · ext i j;fin_cases i <;> fin_cases j <;>
      norm_num [inv3,metric3,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] <;> field_simp [p.ne'] <;> ring
  · simp [metric3,Matrix.det_fin_three];ring
theorem exact_rows (W F V E P D:ℝ):
  field W F V E P D 1 2 = (D+F*P)/W+V*E-V^2*P ∧
  field W F V E P D 0 2 = P/W ∧
  twiceMixed W F V E P D 1=E*D-V*P*D ∧
  twiceMixed W F V E P D 0= -E*P+V*P^2:=by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp [field,lowerF,inv3,twiceMixed,Matrix.mul_apply,Fin.sum_univ_three,div_eq_mul_inv] <;> ring

/-- The actual linearized Maxwell flux and Einstein source, not a probe Maxwell ansatz.
P=∂ᵣA_y, D=∂ᵥA_y; for any nonzero Fourier s, D=s A_y. -/
theorem variation (W F V E P D:ℝ):
  HasDerivAt (fun z:ℝ=>field W F (z*V) E (z*P) (z*D) 1 2) ((D+F*P)/W+V*E) 0 ∧
  HasDerivAt (fun z:ℝ=>field W F (z*V) E (z*P) (z*D) 0 2) (P/W) 0 ∧
  HasDerivAt (fun z:ℝ=>twiceMixed W F (z*V) E (z*P) (z*D) 1) (E*D) 0 ∧
  HasDerivAt (fun z:ℝ=>twiceMixed W F (z*V) E (z*P) (z*D) 0) (-E*P) 0:=by
  have gen (a b:ℝ):HasDerivAt (fun z:ℝ=>a*z+b*z^3) a 0:=by
    have d:=(((hasDerivAt_id' (0:ℝ)).const_mul a).add (((hasDerivAt_id' (0:ℝ)).pow 3).const_mul b))
    convert d using 1 <;> norm_num [Pi.add_apply]
  refine ⟨?_,?_,?_,?_⟩
  · simp_rw [(exact_rows ..).1];convert gen ((D+F*P)/W+V*E) (-V^2*P) using 1;funext z;ring
  · simp_rw [(exact_rows ..).2.1];convert gen (P/W) 0 using 1;funext z;ring
  · simp_rw [(exact_rows ..).2.2.1];convert gen (E*D) (-V*P*D) using 1;funext z;ring
  · simp_rw [(exact_rows ..).2.2.2];convert gen (-E*P) (V*P^2) using 1;funext z;ring

/-- For a nonzero temporal frequency, the r,y Komar–Einstein equation gives
the first-order metric constraint, with the same a and L as the RN5 metric. -/
theorem momentum_constraint {L u:ℝ} (hL:0<L) (hu:0<u) {s:ℂ} (hs:s≠0) (a:ℝ) (A V':ℂ):
    s*((u/L:ℝ):ℂ)^5*V'= -((u/L:ℝ):ℂ)^3*(fluxE a u:ℝ)*(s*A) ↔
      V'= -2*(a:ℂ)*(L:ℂ)^2*A/(u:ℂ)^5:=by
  have l:(L:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hL.ne';have t:(u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hu.ne'
  unfold fluxE;push_cast;field_simp [l,t,hs]
#print axioms true_metric
#print axioms variation
#print axioms momentum_constraint
end AdS5CFT4.Gauge.RNVector
