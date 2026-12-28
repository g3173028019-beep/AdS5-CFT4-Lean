import AdS5CFT4.SUSY.DefectLineWardSolve
/-! The point-exchange (2↔4) crossing law for identical D1,
arXiv:1806.01862 Eq.4.3, as a true polynomial coefficient
identity after clearing R denominators on the regular patch.
The remaining one arbitrary Ward function satisfies just one
independent crossing equation. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS5CFT4.SUSY.DefectLine

def poly(c0 c1 c2:ℝ→ℝ)(x z w:ℝ):ℝ:=c0 x*z*w+c1 x*(z+w)+c2 x
def CrossAt(c0 c1 c2:ℝ→ℝ)(x:ℝ):Prop:=
 ∀ z∈Ioo (0:ℝ) 1,∀ w∈Ioo (0:ℝ) 1,
  (1-x)^2/((1-z)*(1-w))*A c0 c1 c2 x z w=
  x^2/(z*w)*A c0 c1 c2 (1-x) (1-z) (1-w)
def CrossCoeffs(c0 c1 c2:ℝ→ℝ)(x:ℝ):Prop:=
 (1-x)^2*c0 x=x^2*c0 (1-x) ∧
 (1-x)^2*c1 x= -(x^2*(c0 (1-x)+c1 (1-x))) ∧
 (1-x)^2*c2 x=x^2*(c0 (1-x)+2*c1 (1-x)+c2 (1-x))

lemma regular_crossing(c0 c1 c2:ℝ→ℝ)(x:ℝ){z w:ℝ}
 (hz:z∈Ioo (0:ℝ) 1)(hw:w∈Ioo (0:ℝ) 1):
 (1-x)^2/((1-z)*(1-w))*A c0 c1 c2 x z w=
  x^2/(z*w)*A c0 c1 c2 (1-x) (1-z) (1-w)↔
 (1-x)^2*poly c0 c1 c2 x z w=x^2*poly c0 c1 c2 (1-x) (1-z) (1-w):=by
 unfold A poly
 have hz1:1-z≠0:=sub_ne_zero.mpr hz.2.ne'
 have hw1:1-w≠0:=sub_ne_zero.mpr hw.2.ne'
 field_simp [hz.1.ne',hw.1.ne',hz1,hw1]
 ring_nf

theorem cross_coeff_iff(c0 c1 c2:ℝ→ℝ)(x:ℝ):CrossAt c0 c1 c2 x↔CrossCoeffs c0 c1 c2 x:=by
 constructor
 · intro H
   have h1:(1/3:ℝ)∈Ioo (0:ℝ) 1:=by constructor <;>norm_num
   have h2:(2/3:ℝ)∈Ioo (0:ℝ) 1:=by constructor <;>norm_num
   have E:=(regular_crossing c0 c1 c2 x h1 h1).mp (H _ h1 _ h1)
   have F:=(regular_crossing c0 c1 c2 x h1 h2).mp (H _ h1 _ h2)
   have G:=(regular_crossing c0 c1 c2 x h2 h2).mp (H _ h2 _ h2)
   unfold CrossCoeffs poly at *
   refine ⟨?_,?_,?_⟩
   · linear_combination 9*(E-2*F+G)
   · linear_combination 3*F-3*E-3*(E-2*F+G)
   · linear_combination E-2*(F-E)+(E-2*F+G)
 · rintro ⟨h0,h1,h2⟩ z hz w hw
   apply (regular_crossing c0 c1 c2 x hz hw).mpr
   unfold poly
   linear_combination z*w*h0+(z+w)*h1+h2

def reducedCross(f:ℝ→ℝ)(x:ℝ):ℝ:=(1-x)^2*f x+x^2*f (1-x)
def reducedCrossD(f:ℝ→ℝ)(x:ℝ):ℝ:=
 (1-x)^2*deriv f x-x^2*deriv f (1-x)-2*(1-x)*f x+2*x*f (1-x)
lemma symmetry_jet(f:ℝ→ℝ){x:ℝ}(hx:DifferentiableAt ℝ f x)(hy:DifferentiableAt ℝ f (1-x)):
 HasDerivAt (reducedCross f) (reducedCrossD f x) x:=by
 have T:HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by
  convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1
  · rfl
  · norm_num
 have H:=((T.pow 2).mul hx.hasDerivAt).add (((hasDerivAt_id x).pow 2).mul (hy.hasDerivAt.comp x T))
 convert H using 1
 · rfl
 · unfold reducedCrossD
   simp only [Pi.pow_apply,id_eq,Function.comp_apply,Nat.reduceSub,pow_one]
   ring

lemma derivative_cross_zero(f:ℝ→ℝ)(h:∀x∈Ioo (0:ℝ) 1,DifferentiableAt ℝ f x)
 (S:∀x∈Ioo (0:ℝ) 1,reducedCross f x=0){x:ℝ}(hx:x∈Ioo (0:ℝ) 1):reducedCrossD f x=0:=by
 have hy:1-x∈Ioo (0:ℝ) 1:=⟨by linarith [hx.2],by linarith [hx.1]⟩
 have E:(fun _ : ℝ=> (0:ℝ)) =ᶠ[𝓝 x] reducedCross f:=by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht using (S t ht).symm
 exact (symmetry_jet f (h x hx) (h (1-x) hy)).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq E.symm)

lemma crossing_coeffs_to_reduced(F:ℝ)(f:ℝ→ℝ){x:ℝ}(hx:x∈Ioo (0:ℝ) 1)
 (H:CrossCoeffs (out0 f) (out1 f) (out2 F f) x): reducedCross f x=0:=by
 have hy:1-x≠0:=sub_ne_zero.mpr hx.2.ne'
 have X:=solved_read_f f hx.1.ne'
 have Y:=solved_read_f f hy
 unfold reduced at X Y
 unfold reducedCross
 rw [←X,←Y]
 linear_combination x*H.1+H.2.1

lemma reduced_to_crossing_coeffs(F:ℝ)(f:ℝ→ℝ){x:ℝ}(hx:x∈Ioo (0:ℝ) 1)
 (S:reducedCross f x=0)(D:reducedCrossD f x=0):
 CrossCoeffs (out0 f) (out1 f) (out2 F f) x:=by
 have hy:1-x≠0:=sub_ne_zero.mpr hx.2.ne'
 unfold CrossCoeffs out0 out1 out2
 constructor
 · apply sub_eq_zero.mp
   calc
    _=2*(1-2*x)/(x*(1-x))*reducedCross f x-reducedCrossD f x:=by
      unfold reducedCross reducedCrossD;field_simp [hx.1.ne',hy];ring
    _=0:=by rw [S,D,mul_zero,sub_zero]
 constructor
 · apply sub_eq_zero.mp
   calc
    _=(3*x-1)/(1-x)*reducedCross f x+x*reducedCrossD f x:=by
      unfold reducedCross reducedCrossD;field_simp [hy];ring
    _=0:=by rw [S,D,mul_zero,mul_zero,add_zero]
 · apply sub_eq_zero.mp
   calc
    _= -2*x^2/(1-x)*reducedCross f x-x^2*reducedCrossD f x:=by
      unfold reducedCross reducedCrossD;field_simp [hy];ring
    _=0:=by rw [S,D,mul_zero,mul_zero,sub_zero]

theorem one_crossing_equation(F:ℝ)(f:ℝ→ℝ)(h:∀x∈Ioo (0:ℝ) 1,DifferentiableAt ℝ f x):
 (∀x∈Ioo (0:ℝ) 1,CrossAt (out0 f) (out1 f) (out2 F f) x)↔
 (∀x∈Ioo (0:ℝ) 1,reducedCross f x=0):=by
 constructor
 · intro H x hx
   exact crossing_coeffs_to_reduced F f hx ((cross_coeff_iff _ _ _ x).mp (H x hx))
 · intro H x hx
   exact (cross_coeff_iff _ _ _ x).mpr (reduced_to_crossing_coeffs F f hx (H x hx) (derivative_cross_zero f h H hx))

#print axioms cross_coeff_iff
#print axioms one_crossing_equation
end AdS5CFT4.SUSY.DefectLine
