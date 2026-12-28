import AdS5CFT4.Localization.RectangleMidpointBounds
import AdS5CFT4.Localization.RectangleMidpointWeights
import AdS5CFT4.Perturbative.MirrorPoleFinitePeriod
/-! Integrate the arbitrary-width actual simple pole expansion using
the already verified generic real symmetric cutoff pole theorem from
the perturbative lane. The full Lorentz product, not its individual
simple poles, is genuinely L¹. -/
noncomputable section
open Real Complex Finset MeasureTheory
namespace AdS5CFT4.Localization.RectangleMidpoint
open AdS5CFT4.Perturbative.MirrorPolePeriod
def center{N:ℕ}(a:Fin N→ℝ):Sum (Fin N) (Fin N)→ℝ
| .inl i=>a i
| .inr i=>a i
def height{N:ℕ}(A:ℝ):Sum (Fin N) (Fin N)→ℝ
| .inl _=>A
| .inr _=>-A
theorem period_eq{N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ)(H:Function.Injective a):
    (∫x:ℝ,(productKernel A B a x:ℂ))=
      ∑i:Sum (Fin N) (Fin N),period (height A i) 0 (residue A B a i):=by
  apply actual_L1_kernel_period univ (center a) (height A) (fun _↦0) (residue A B a)
  · intro i _;cases i <;> simp [height,A0.ne']
  · exact Complex.ofRealCLM.integrable_comp (kernel_integrable A0 B a)
  · intro x
    rw [←actual_rational A0 B a x,actual_partial A0 B a H x]
    apply sum_congr rfl;intro i _
    cases i <;> simp only [term,zero_add,pow_one,atom,height,center,pole,div_eq_mul_inv] <;>congr 1 <;>congr 1 <;>push_cast <;>ring
theorem simple_integral{N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ)(H:Function.Injective a):
    (∫x:ℝ,productKernel A B a x)=
      2*Real.pi*∑i:Fin N,((-(B:ℂ)/(2*(A:ℂ)))*upperProduct A B a i).re:=by
  have J:=period_eq A0 B a H
  have K:=congrArg Complex.re J
  change reCLM (∫x:ℝ,ofRealCLM (productKernel A B a x))=_ at K
  rw [←reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp (kernel_integrable A0 B a))] at K
  change (∫x:ℝ,((productKernel A B a x:ℂ).re)) = _ at K
  simp only [ofReal_re] at K
  rw [K]
  rw [Fintype.sum_sum_type,←sum_add_distrib,Complex.re_sum,mul_sum]
  apply sum_congr rfl;intro i _
  rw [residue_lower_conj A0 B a H,residue_upper A0 B a H]
  simp [period,height,A0,not_lt_of_ge A0.le,mul_re,mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  have D:(A:ℂ)≠0:=by exact_mod_cast A0.ne'
  have E:-(B:ℂ)/(2*I*(A:ℂ))*I=-(B:ℂ)/(2*(A:ℂ)):=by field_simp [D,I_ne_zero] <;>ring
  -- read both paired periods by the same actual real part
  simp [Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  field_simp [A0.ne'] <;>ring
#print axioms simple_integral
end AdS5CFT4.Localization.RectangleMidpoint
