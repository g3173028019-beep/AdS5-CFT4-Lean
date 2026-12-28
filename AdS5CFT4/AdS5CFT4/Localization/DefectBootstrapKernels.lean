import AdS5CFT4.Localization.DefectBootstrapGauss
/-! Literal two integrated functionals of arXiv:2203.09556 Appendix C,
C.3/C.7. On the bootstrap half interval, arbitrary physical long
dimension Δ>1 gives an exact relation between their two kernels. -/
noncomputable section
open Real MeasureTheory Set
namespace AdS5CFT4.Localization.DefectBootstrap

def logCross(x:ℝ):ℝ:=log (x*(1-x))
def K2(Δ x:ℝ):ℝ:=long Δ x*(2*x-1)/x^2
def K1(Δ x:ℝ):ℝ:= -(x-1-x^2)*long Δ x/x^2*deriv logCross x
def weight(x:ℝ):ℝ:=(1-x+x^2)/(x*(1-x))

theorem log_cross_jet{x:ℝ}(X:0<x)(Y:x<1):
    HasDerivAt logCross ((1-2*x)/(x*(1-x))) x:=by
  have H:HasDerivAt (fun y:ℝ↦y*(1-y)) (1-2*x) x:=by
    convert ((hasDerivAt_id' x).mul ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x))) using 1 <;>simp [Pi.sub_apply] <;>ring
  exact H.log (by positivity)

theorem K2_actual{Δ x:ℝ}(X:0<x):
    K2 Δ x=(1-2*x)/(Δ-1)*x^(Δ-1)*H Δ x:=by
  unfold K2 long
  rw [show Δ+1=(Δ-1)+2 by ring,Real.rpow_add X,Real.rpow_two]
  field_simp [X.ne'] <;>ring

theorem K1_weight{Δ x:ℝ}(X:0<x)(Y:x<1):
    K1 Δ x= -weight x*K2 Δ x:=by
  unfold K1 K2 weight
  rw [(log_cross_jet X Y).deriv]
  ring

theorem weight_strict{x:ℝ}(X:0<x)(Y:x<1/2):3<weight x:=by
  have W:0<1-x:=by linarith
  unfold weight
  apply (lt_div_iff₀ (mul_pos X W)).2
  nlinarith [sq_pos_of_pos (show 0<1-2*x by linarith)]
theorem weight_upper{x:ℝ}(X:0<x)(Y:x≤1/2):weight x≤2/x:=by
  have U:0<1-x:=by linarith
  unfold weight
  apply (div_le_div_iff₀ (by positivity) X).2
  have E:x^2≤x:=by nlinarith [mul_nonneg X.le (show 0≤1-x by linarith)]
  have L:1-x+x^2≤2*(1-x):=by nlinarith
  exact (mul_le_mul_of_nonneg_right L X.le).trans_eq (by ring)

theorem K2_pos{Δ x:ℝ}(D:1<Δ)(X:0<x)(Y:x<1/2):0<K2 Δ x:=by
  rw [K2_actual X]
  have A:0<1-2*x:=by linarith
  have B:0<Δ-1:=by linarith
  have C:= (H_half_bounds D X.le Y.le).1
  positivity

theorem K2_envelope{Δ x:ℝ}(D:1<Δ)(X:0<x)(Y:x<1/2):
    |K2 Δ x|≤(H Δ (1/2)/(Δ-1))*x^(Δ-1):=by
  rw [abs_of_pos (K2_pos D X Y),K2_actual X]
  have A:0≤1-2*x:=by linarith
  have B:0<Δ-1:=by linarith
  have C:=H_half_bounds D X.le Y.le
  calc
    _≤1/(Δ-1)*x^(Δ-1)*H Δ (1/2):=by gcongr <;>linarith
    _=_:=by ring

theorem K1_envelope{Δ x:ℝ}(D:1<Δ)(X:0<x)(Y:x<1/2):
    |K1 Δ x|≤(2*H Δ (1/2)/(Δ-1))*x^(Δ-2):=by
  rw [K1_weight X (by linarith),abs_mul,abs_neg,abs_of_nonneg (by linarith [weight_strict X Y]:0≤weight x)]
  have A:=K2_envelope D X Y
  have B:0≤H Δ (1/2)/(Δ-1)*x^(Δ-1):=(abs_nonneg _).trans A
  calc
    _≤(2/x)*(H Δ (1/2)/(Δ-1)*x^(Δ-1)):=mul_le_mul (weight_upper X Y.le) A (abs_nonneg _) (by positivity)
    _=_:=by
      rw [show Δ-1=(Δ-2)+1 by ring,Real.rpow_add X,Real.rpow_one]
      field_simp [X.ne'] <;>ring

#print axioms K1_weight
#print axioms K2_envelope
#print axioms K1_envelope
end AdS5CFT4.Localization.DefectBootstrap
