import AdS5CFT4.Gauge.CartanDualHodge
import Mathlib.Analysis.Calculus.Deriv.Pow
/-! Pointwise first-order Maxwell parent action after integration
of B∧dF by parts. H=dB−κA∧F_other. Variation of the arbitrary
two-form F gives H=−g⁻¹*F, with g=g5²>0; Lorentzian *²=−1
then gives F=g*H. The dual kinetic normalization is derived
from the same true volume wedge, not a fitted sign. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanDual
open Complex Finset
open AdS5CFT4.Protected.KK.ThreeForm (Slot Coeff starA star_square)
open scoped BigOperators

def shift(F U:Coeff)(t:ℝ):Coeff:=fun I=>F I+(t:ℂ)*U I
def parent(a g:ℝ)(F H:Coeff):ℂ:= -w23 F (starA a 2 F)/(2*(g:ℂ))-w23 F H
def response(a g:ℝ)(F H U:Coeff):ℂ:= -w23 U (starA a 2 F)/(g:ℂ)-w23 U H
def dual(a g:ℝ)(H:Coeff):ℂ:= -(g:ℂ)/2*w32 H (starA a 3 H)

theorem parent_polynomial(a g:ℝ)(F H U:Coeff)(t:ℝ):
    parent a g (shift F U t) H=parent a g F H+(t:ℂ)*response a g F H U-
      (t:ℂ)^2*w23 U (starA a 2 U)/(2*(g:ℂ)):=by
  unfold parent response shift
  rw [star_add,star_scale,wedge_add_left,wedge_add_right,wedge_add_right,
    wedge_add_left,wedge_scale_left,wedge_scale_left,wedge_scale_left,
    wedge_scale_right,wedge_scale_right,kinetic_symm a F U]
  ring

theorem actual_variation(a g:ℝ)(F H U:Coeff):
    HasDerivAt (fun t:ℝ=>parent a g (shift F U t) H) (response a g F H U) 0:=by
  simp_rw [parent_polynomial]
  have A:=((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (response a g F H U)).const_add (parent a g F H)
  have B:=(((hasDerivAt_id' (0:ℝ)).ofReal_comp.fun_pow 2).mul_const
    (w23 U (starA a 2 U))).div_const (2*(g:ℂ))
  apply (A.sub B).congr_deriv
  simp

def relation(a g:ℝ)(F H:Coeff):Prop:=∀I:Slot,I.card=3→H I= -(1/(g:ℂ))*starA a 2 F I

theorem wedge_congr_right(F H K:Coeff)(h:∀I:Slot,I.card=3→H I=K I):
    w23 F H=w23 F K:=by
  unfold w23
  apply sum_congr rfl
  intro I _
  by_cases C:I.card=2
  · simp only [C,ite_true]
    rw [h Iᶜ (by simp [card_compl,C])]
  · simp [C]

theorem wedge_congr_left(F U H:Coeff)(h:∀I:Slot,I.card=2→F I=U I):
    w23 F H=w23 U H:=by
  unfold w23
  apply sum_congr rfl
  intro I _
  by_cases C:I.card=2
  · simp only [C,ite_true]
    rw [h I C]
  · simp [C]

theorem stationarity_iff(a g:ℝ)(F H:Coeff):
    (∀U:Coeff,HasDerivAt (fun t:ℝ=>parent a g (shift F U t) H) 0 0) ↔ relation a g F H:=by
  constructor
  · intro h
    have E(U:Coeff):response a g F H U=0:=(actual_variation a g F H U).unique (h U)
    let K:Coeff:=fun I=>H I+(1/(g:ℂ))*starA a 2 F I
    have R(U:Coeff):w23 U K=0:=by
      unfold K
      rw [wedge_add_right,wedge_scale_right]
      have W:=E U
      unfold response at W
      linear_combination -W
    intro I hi
    have C:=nondegenerate K R I hi
    unfold K at C
    linear_combination C
  · intro h U
    have E:w23 U H= -(1/(g:ℂ))*w23 U (starA a 2 F):=by
      rw [wedge_congr_right U H (fun I=> -(1/(g:ℂ))*starA a 2 F I) h,wedge_scale_right]
    apply (actual_variation a g F H U).congr_deriv
    unfold response
    rw [E];ring

theorem dual_field {a g:ℝ}(ha:a≠0)(gp:0<g){F H:Coeff}(R:relation a g F H)
    (I:Slot)(hi:I.card=2):F I=(g:ℂ)*starA a 3 H I:=by
  have W:starA a 3 H I= -(1/(g:ℂ))*starA a 3 (starA a 2 F) I:=by
    unfold starA at *
    rw [R Iᶜ (by simp [card_compl,hi])]
    simp only [starA,compl_compl]
    ring
  rw [W,star_square ha F I hi]
  field_simp [ofReal_ne_zero.mpr gp.ne']

theorem actual_equivalent_action {a g:ℝ}(ha:a≠0)(gp:0<g){F H:Coeff}(R:relation a g F H):
    parent a g F H=dual a g H:=by
  have E:w23 F H= -(1/(g:ℂ))*w23 F (starA a 2 F):=by
    rw [wedge_congr_right F H (fun I=> -(1/(g:ℂ))*starA a 2 F I) R,wedge_scale_right]
  have B:w23 (starA a 3 H) H=(1/(g:ℂ))*w23 F H:=by
    rw [wedge_congr_left (starA a 3 H) (fun I=>(1/(g:ℂ))*F I) H,wedge_scale_left]
    intro I hi
    rw [dual_field ha gp R I hi]
    field_simp [ofReal_ne_zero.mpr gp.ne']
  unfold parent dual
  rw [actual_wedge_comm,B,E]
  field_simp [ofReal_ne_zero.mpr gp.ne'] <;>ring

#print axioms actual_variation
#print axioms stationarity_iff
#print axioms dual_field
#print axioms actual_equivalent_action
end AdS5CFT4.Gauge.CartanDual
