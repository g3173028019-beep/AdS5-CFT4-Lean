import AdS5CFT4.Gauge.STULongBackgroundScalar
import AdS5CFT4.Gauge.STULongLinearBianchi
import AdS5CFT4.Gauge.STULongConstraintReadout
/-! Exact trace reversal and closure of all linear metric rows.
This explicitly binds the physical Hamiltonian variation to
the trace reversal of the true coordinate Ricci-minus-source
residual, using the independently proven background solution.
Then the covariant Bianchi divergence closes the three remaining
slice equations whenever the true constraint determinant is
nonzero. The smooth contracted-Bianchi input is explicitly
recorded; no global boundary-value solution is inferred. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
def traceC(M:Base)(T:CM):ℂ:=∑a:N,∑b:N,(staticJ M a b:ℂ)*T a b
def traceReversed(M:Base)(T:CM)(a b:N):ℂ:=T a b-(staticG M a b:ℂ)*traceC M T/2
theorem traceC_formula(M:Base)(T:CM):traceC M T= -T 0 0/(M.A:ℂ)+T 1 1/(M.D:ℂ)+T 2 2/(M.C:ℂ):=by
  norm_num [traceC,staticJ,Fin.sum_univ_three] <;>ring
theorem trace_reversal_trace(M:Base)(T:CM):traceC M (traceReversed M T)= -traceC M T/2:=by
  rw [traceC_formula,traceC_formula M T]
  unfold traceReversed
  rw [traceC_formula M T]
  norm_num [staticG]
  field_simp [ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne',ofReal_ne_zero.mpr M.Dpos.ne'] <;>ring
theorem trace_reversal_injective(M:Base)(T:CM)(Z:∀a b,traceReversed M T a b=0):∀a b,T a b=0:=by
  have E:traceC M (traceReversed M T)=0:=by unfold traceC;simp [Z]
  rw [trace_reversal_trace] at E
  have D:traceC M T=0:=by
    have H: -traceC M T=0:=(div_eq_zero_iff.mp E).resolve_right (by norm_num)
    exact neg_eq_zero.mp H
  intro a b
  have K:=Z a b
  unfold traceReversed at K
  simpa [D] using K
theorem trace_reversal_sym(M:Base)(T:CM)(S:∀a b,T a b=T b a)(a b:N):
    traceReversed M T a b=traceReversed M T b a:=by
  unfold traceReversed;rw [S a b]
  have H:staticG M a b=staticG M b a:=by fin_cases a <;>fin_cases b <;>norm_num [staticG]
  rw [H]
def residualReal(M:Base)(B:BgJet)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert)(J:PertJet)(a b:N):ℝ:=
  locRic M W B J a b-src M W P V0 a b
theorem true_hamiltonian_match(M:Base)(B:BgJet)(W:Pert)(P:RadialMatter)(V0:RadialMatterPert)(J:PertJet)
    (bg:∀a b,baseRic M B a b=radStress M W P V0 0 a b):
    δEinsteinRR M W B J-δSourceRR M W P V0=
      residualReal M B W P V0 J 1 1-M.D/2*
        (∑a:N,∑c:N,staticJ M a c*residualReal M B W P V0 J a c):=by
  unfold δEinsteinRR δScalarCurv δSourceRR residualReal
  simp_rw [bg]
  simp only [Fin.sum_univ_three];ring
def residualC(M:Base)(B:BgJet)(P:RadialMatter)(F:FourierFields)(a b:N):ℂ:=
  (residualReal M B (projVal F Complex.reLm) P (projMatter F Complex.reLm) (projMetric F Complex.reLm) a b:ℂ)+
  Complex.I*(residualReal M B (projVal F Complex.imLm) P (projMatter F Complex.imLm) (projMetric F Complex.imLm) a b:ℂ)
theorem read_real_res(M:Base)(B:BgJet)(P:RadialMatter)(F:FourierFields)(a b:N):
    (residualC M B P F a b).re=residualReal M B (projVal F Complex.reLm) P (projMatter F Complex.reLm) (projMetric F Complex.reLm) a b:=by
  norm_num [residualC,Complex.add_re,Complex.mul_re]
theorem read_imag_res(M:Base)(B:BgJet)(P:RadialMatter)(F:FourierFields)(a b:N):
    (residualC M B P F a b).im=residualReal M B (projVal F Complex.imLm) P (projMatter F Complex.imLm) (projMetric F Complex.imLm) a b:=by
  norm_num [residualC,Complex.add_im,Complex.mul_im]
theorem trace_reversal_rr_real(M:Base)(B:BgJet)(P:RadialMatter)(F:FourierFields)
    (bg:∀a b,baseRic M B a b=radStress M (projVal F Complex.reLm) P (projMatter F Complex.reLm) 0 a b):
    (traceReversed M (residualC M B P F) 1 1).re=
      δEinsteinRR M (projVal F Complex.reLm) B (projMetric F Complex.reLm)-
      δSourceRR M (projVal F Complex.reLm) P (projMatter F Complex.reLm):=by
  rw [true_hamiltonian_match _ _ _ _ _ _ bg,traceReversed,traceC_formula]
  norm_num [staticG,Complex.sub_re,Complex.div_re,Complex.mul_re,Complex.normSq]
  simp only [read_real_res]
  norm_num [staticJ,Fin.sum_univ_three]
  field_simp [M.Apos.ne',M.Cpos.ne',M.Dpos.ne'] <;>ring
theorem trace_reversal_rr_imag(M:Base)(B:BgJet)(P:RadialMatter)(F:FourierFields)
    (bg:∀a b,baseRic M B a b=radStress M (projVal F Complex.imLm) P (projMatter F Complex.imLm) 0 a b):
    (traceReversed M (residualC M B P F) 1 1).im=
      δEinsteinRR M (projVal F Complex.imLm) B (projMetric F Complex.imLm)-
      δSourceRR M (projVal F Complex.imLm) P (projMatter F Complex.imLm):=by
  rw [true_hamiltonian_match _ _ _ _ _ _ bg,traceReversed,traceC_formula]
  norm_num [staticG,Complex.sub_im,Complex.div_im,Complex.mul_im,Complex.normSq]
  simp only [read_imag_res]
  norm_num [staticJ,Fin.sum_univ_three]
  field_simp [M.Apos.ne',M.Cpos.ne',M.Dpos.ne'] <;>ring
def sliceResidual(M:Base)(E:CM):TripleC:=⟨E 0 0/(M.A:ℂ),E 0 2,E 2 2/(M.C:ℂ)⟩
theorem full_residual_closure(M:Base)(B:BgJet)(s p:ℂ)(T:CM)
    (hn:conDet M B s p≠0)(S:∀a b,T a b=T b a)
    (rt:T 1 0=0)(rz:T 1 2=0)(rr:traceReversed M T 1 1=0)
    (BI:∀a:N,residualDiv M B s p (sliceResidual M (traceReversed M T)) a=0):
    ∀a b,T a b=0:=by
  let E:=traceReversed M T
  have D:=residual_all_zero M B s p (sliceResidual M E) hn BI
  have Et:E 0 0=0:=(div_eq_zero_iff.mp D.1).resolve_right (ofReal_ne_zero.mpr M.Apos.ne')
  have Ez:E 2 2=0:=(div_eq_zero_iff.mp D.2.2).resolve_right (ofReal_ne_zero.mpr M.Cpos.ne')
  have Ert:E 1 0=0:=by simp [E,traceReversed,staticG,rt]
  have Erz:E 1 2=0:=by simp [E,traceReversed,staticG,rz]
  have Eall:∀a b,E a b=0:=by
    have T0:=trace_reversal_sym M T S 0 1
    have T1:=trace_reversal_sym M T S 2 0
    have T2:=trace_reversal_sym M T S 2 1
    change E 0 1=E 1 0 at T0
    change E 2 0=E 0 2 at T1
    change E 2 1=E 1 2 at T2
    have tz:E 0 2=0:=D.2.1
    intro a b;fin_cases a <;>fin_cases b
    · exact Et
    · exact T0.trans Ert
    · exact tz
    · exact Ert
    · exact rr
    · exact Erz
    · exact T1.trans tz
    · exact T2.trans Erz
    · exact Ez
  exact trace_reversal_injective M T Eall
#print axioms true_hamiltonian_match
#print axioms full_residual_closure
end AdS5CFT4.Gauge.STULongDual
