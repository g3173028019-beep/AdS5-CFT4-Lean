import AdS5CFT4.Perturbative.BFKLComplexEdgeBound
import AdS5CFT4.Perturbative.MirrorPoleRealPeriod

/-! Actual complex quadratic edge period from two literal non-real
poles on the common symmetric real cutoff. The total kernel is L¹;
the simple pole terms are never integrated separately as Lebesgue L¹. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Complex Filter MeasureTheory Set
open AdS5CFT4.Perturbative.MirrorPolePeriod
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

theorem pole_pair_actual {p:ℂ}(P:0<p.im){d:ℝ}(D:0<d)(x:ℝ):
    quadraticComplex (-p^2) d x=
      (atom (p/(√d:ℂ)).re (p/(√d:ℂ)).im x-
        atom (-(p/(√d:ℂ)).re) (-(p/(√d:ℂ)).im) x)/(2*(√d:ℂ)*p):=by
  let s:ℝ:=√d
  let q:ℂ:=p/(s:ℂ)
  have S0:0<s:=sqrt_pos.mpr D
  have S:(s:ℂ)≠0:=Complex.ofReal_ne_zero.mpr S0.ne'
  have P0:p≠0:=by intro E;rw [E,Complex.zero_im] at P;linarith
  have Q:0<q.im:=by unfold q;rw [Complex.div_ofReal_im];exact div_pos P S0
  have Q0:q.im≠0:=Q.ne'
  have M:(x:ℂ)-q≠0:=by
    intro E
    have H:=congrArg Complex.im E
    rw [Complex.sub_im,Complex.ofReal_im,Complex.zero_im,zero_sub] at H
    linarith
  have N:(x:ℂ)+q≠0:=by
    intro E
    have H:=congrArg Complex.im E
    rw [Complex.add_im,Complex.ofReal_im,Complex.zero_im,zero_add] at H
    linarith
  have QP:(s:ℂ)*q=p:=by dsimp [q];field_simp [S]
  have DD:(d:ℂ)=(s:ℂ)^2:=by exact_mod_cast (sq_sqrt D.le).symm
  have J: -p^2+((d*x^2:ℝ):ℂ)=(s:ℂ)^2*((x:ℂ)-q)*((x:ℂ)+q):=by
    push_cast
    rw [DD,←QP]
    ring
  change quadraticComplex (-p^2) d x=(atom q.re q.im x-atom (-q.re) (-q.im) x)/(2*(s:ℂ)*p)
  unfold quadraticComplex atom
  have U:(x:ℂ)-(q.re:ℂ)-(q.im:ℂ)*I=(x:ℂ)-q:=by
    linear_combination -(Complex.re_add_im q)
  have V:(x:ℂ)-((-q.re:ℝ):ℂ)-((-q.im:ℝ):ℂ)*I=(x:ℂ)+q:=by
    push_cast
    linear_combination Complex.re_add_im q
  rw [J,U,V]
  field_simp [M,N,S,P0]
  linear_combination -2*QP

theorem actual_complex_quadratic_period{p:ℂ}(P:0<p.im)(H:0≤(-p^2).re){d:ℝ}(D:0<d):
    (∫x:ℝ,quadraticComplex (-p^2) d x)=
      (Real.pi:ℂ)*I/((√d:ℂ)*p):=by
  let s:ℝ:=√d
  let q:ℂ:=p/(s:ℂ)
  have S0:0<s:=sqrt_pos.mpr D
  have P0:p≠0:=by intro E;rw [E,Complex.zero_im] at P;linarith
  have Z:(-p^2:ℂ)≠0:=neg_ne_zero.mpr (pow_ne_zero _ P0)
  have Q:0<q.im:=by unfold q;rw [Complex.div_ofReal_im];exact div_pos P S0
  have A:=actual_simple_pole_period q.re q.im Q.ne'
  have B:=actual_simple_pole_period (-q.re) (-q.im) (neg_ne_zero.mpr Q.ne')
  rw [if_pos Q] at A
  rw [if_neg (by linarith:¬0< -q.im)] at B
  have T:=((A.sub B).div_const (2*(s:ℂ)*p))
  have K: Tendsto (fun R:ℝ=>∫x in -R..R,quadraticComplex (-p^2) d x) atTop
    (𝓝 ((Real.pi:ℂ)*I/((s:ℂ)*p))):=by
    convert T using 1
    · funext R
      simp_rw [pole_pair_actual P D]
      change (∫x in -R..R,(atom q.re q.im x-atom (-q.re) (-q.im) x)/(2*(s:ℂ)*p))=_
      rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
        ((atom_cont _ _ Q.ne').intervalIntegrable _ _)
        ((atom_cont _ _ (neg_ne_zero.mpr Q.ne')).intervalIntegrable _ _)]
    · congr 1
      push_cast
      ring
  exact tendsto_nhds_unique
    (intervalIntegral_tendsto_integral (quadratic_complex_L1 Z H D) tendsto_neg_atTop_atBot tendsto_id) K

#print axioms actual_complex_quadratic_period
end AdS5CFT4.Perturbative.Regge
