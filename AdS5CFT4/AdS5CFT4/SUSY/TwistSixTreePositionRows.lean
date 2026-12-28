import AdS5CFT4.SUSY.TwistSixRegularPieces
import AdS5CFT4.SUSY.ExchangeTwistFour

/-! # Both independent tree rows in closed position form
The leading 2222 tree and off-diagonal 2233 tree have elementary
(rational and single-log) forms on 0<1−V<1.  They come from the exact
Taylor coefficients of their old independently integrated Mellin rows.
The subleading 2222 s=6 pole shares the same remaining contour as the
2233 s=6 pole with a change of amplitude, sign and external Gamma pair. -/
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.MixedTree
open TwistFour MixedRow MixedCut OneLoopLC Hahn StrongIntegrated
open AdS4CFT3.MellinContactDoubleFourier

def tc (z:ℝ):=(sgWave (1-z)).re
def mc (z:ℝ):=(MixedRow.row (1-z)).re
def treeForm (z:ℝ):=((-12*(z-2))*L z+2*z*(z^2-12*z+12)/(z-1))/z^5
def crossForm (z:ℝ):=((-108*(z^2-5*z+5))*L z+9*z*(z-2)*(z^2-30*z+30)/(z-1))/z^7

theorem tree_series {z:ℝ}(p:0≤z)(h:z<1):HasSum (fun n↦z^n*(-carry 0 n/5)) (tc z):=by
  have S:=(eIntegral p h).mul_left (-6)
  unfold tc;rw [sg_integral (by linarith:0<1-z),sub_sub_cancel,Complex.ofReal_re]
  apply S.congr_fun;intro n;rw [←e_read];ring

theorem mixed_series {z:ℝ}(p:0≤z)(h:z<1):HasSum (fun n↦z^n*(9/10*carry 1 n)) (mc z):=by
  have S:=(MixedRow.integrated_series p h).mul_left 36
  unfold mc;rw [euler_value (by linarith:0<1-z),sub_sub_cancel,Complex.ofReal_re]
  apply S.congr_fun;intro n;rw [←MixedRow.coefficient];ring

theorem form_tree {z:ℝ}(p:0<z)(h:z<1):tc z=treeForm z:=by
  have C (n:ℕ):-carry 0 n/5= -2+24/(n+5:ℝ)-12/(n+4:ℝ):=by rw [carry_zero];field_simp;ring
  have T:=tree_series p.le h
  have X:=lin p.le h
  have G:=hasSum_geometric_of_lt_one p.le h
  have E:z^5*tc z= -2*z^5*(1-z)⁻¹+24*(L z-pfx c1 5 z)-12*z*(L z-pfx c1 4 z):=by
    apply (T.mul_left (z^5)).unique
    apply (((G.mul_left (-2*z^5)).add ((shifted_tail X 5).mul_left 24)).sub ((shifted_tail X 4).mul_left (12*z))).congr_fun
    intro n;rw [C];unfold c1;push_cast;rw [pow_add,pow_add];ring
  unfold treeForm;apply (eq_div_iff (pow_ne_zero _ p.ne')).mpr
  rw [mul_comm,E];norm_num [pfx,sum_range_succ,OneLoopLC.seq,c1];field_simp [(sub_pos.mpr h).ne',sub_ne_zero.mpr h.ne];ring

theorem form_cross {z:ℝ}(p:0<z)(h:z<1):mc z=crossForm z:=by
  have C (n:ℕ):9/10*carry 1 n= 9-540/(n+7:ℝ)+540/(n+6:ℝ)-108/(n+5:ℝ):=by rw [first_source];field_simp;ring
  have T:=mixed_series p.le h;have X:=lin p.le h;have G:=hasSum_geometric_of_lt_one p.le h
  have E:z^7*mc z=9*z^7*(1-z)⁻¹-540*(L z-pfx c1 7 z)+540*z*(L z-pfx c1 6 z)-108*z^2*(L z-pfx c1 5 z):=by
    apply (T.mul_left (z^7)).unique
    apply ((((G.mul_left (9*z^7)).sub ((shifted_tail X 7).mul_left 540)).add ((shifted_tail X 6).mul_left (540*z))).sub
      ((shifted_tail X 5).mul_left (108*z^2))).congr_fun
    intro n;rw [C];unfold c1;push_cast;rw [pow_add,pow_add,pow_add];ring
  unfold crossForm;apply (eq_div_iff (pow_ne_zero _ p.ne')).mpr
  rw [mul_comm,E];norm_num [pfx,sum_range_succ,OneLoopLC.seq,c1];field_simp [(sub_pos.mpr h).ne',sub_ne_zero.mpr h.ne];ring

/-- At p=3, the crossed half-variable is t/2=iq for 2222, versus
t/2=1/2+iq for 2233; each has crossed phase V^{iq−2} and four actual
Gamma factors Γ(3+iq)²Γ(2−iq)². The oriented s-row sign differs because
Γ(−1−h)² and Γ(−1−h)Γ(−h) have opposite double-pole coefficients. -/
def original (V:ℝ):ℂ:= -(V:ℂ)⁻¹^2*∫y,W 3 2 (log V) y*(8*sg 3 (BetaContour.freq y) (-1-BetaContour.freq y))

theorem matching_modes (y:ℝ):8*sg 3 (BetaContour.freq y) (-1-BetaContour.freq y)=2/3*amp 6 (tLine y):=by
  unfold sg amp tLine
  rw [show (6:ℂ)-6-(1+2*BetaContour.freq y)-3=2*(-1-BetaContour.freq y)-2 by ring,show (1:ℂ)+2*BetaContour.freq y-3=2*BetaContour.freq y-2 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev];norm_num;ring

theorem matching_integrals (V:ℝ):original V=(-2/3:ℂ)*MixedRow.row V:=by
  unfold original MixedRow.row
  simp_rw [matching_modes,show ∀x a:ℂ,x*(2/3*a)=2/3*(x*a) by intros;ring];rw [integral_const_mul];ring

#print axioms form_tree
#print axioms form_cross
#print axioms matching_integrals
end AdS5CFT4.SUSY.MixedTree
