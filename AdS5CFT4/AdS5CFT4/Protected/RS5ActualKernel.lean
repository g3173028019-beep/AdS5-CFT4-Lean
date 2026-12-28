import AdS5CFT4.Protected.RS5ActualKernelJets
import AdS5CFT4.Protected.RS5KernelReducedEquation

/-! The pointwise original massless RS bulk-to-boundary solution.
No transversality assumption on the boundary *coordinate derivative*
is used: the source is radial-negative chirality and gamma traceless.
All actual HasDerivAt component jets are supplied to the coframe
connection, with the vector-index correction and actual spin trace. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5
open AdS5CFT4.SUSY.SchurKK Matrix Finset Filter
open scoped BigOperators Topology
def scalarH(Y:R5):ℝ:=(Y 0)^(7/2:ℝ)/(q Y)^4
def actualB(Y:R5)(w:VS):VS:=B (CX Y) (scalarH Y:ℂ) w
def actualP(Y:R5)(w:VS):Jet:=fun b a j=>deriv (fun t=>actualB (shift Y b t) w a j) 0
lemma scalarH_jet(Y:R5)(hz:0<Y 0)(b:I):
    HasDerivAt (fun t=>scalarH (shift Y b t)) (scalarH Y*(7*δ b 0/(2*Y 0)-8*Y b/q Y)) 0:=by
  have H:HasDerivAt (fun t=>(shift Y b t 0)^(7/2:ℝ)) _ 0:=(coord_deriv Y b 0).rpow_const (p:=7/2) (Or.inl (by simpa [shift_zero] using hz.ne'))
  have J:=H.div ((q_jet Y b).pow 4) (by simpa only [Pi.pow_apply,shift_zero] using pow_ne_zero 4 (q_positive Y hz).ne')
  unfold scalarH
  convert J using 1
  simp only [Pi.pow_apply,shift_zero]
  rw [Real.rpow_sub_one hz.ne']
  field_simp [(q_positive Y hz).ne',hz.ne'];ring
lemma scalarC_jet(Y:R5)(hz:0<Y 0)(b:I):
    HasDerivAt (fun t=>(scalarH (shift Y b t):ℂ)) (dh (CX Y) (scalarH Y:ℂ) b) 0:=by
  have H:=(scalarH_jet Y hz b).ofReal_comp
  have E:((δ b 0:ℝ):ℂ)=de b 0:=by unfold δ de;split_ifs <;>norm_num
  simpa only [dh,CX,q_real,←E,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_ofNat] using H
lemma actual_B_jet(Y:R5)(hz:0<Y 0)(w:VS)(b a:I)(j:Spin):
    HasDerivAt (fun t=>actualB (shift Y b t) w a j) (ordinary (CX Y) (scalarH Y:ℂ) w b a j) 0:=by
  have H:=(scalarC_jet Y hz b).fun_mul (numerator_entry_jet Y hz w b a j)
  convert H using 1
  · funext t;rfl
  · simp only [ordinary,shift_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
lemma actualP_eq(Y:R5)(hz:0<Y 0)(w:VS):actualP Y w=ordinary (CX Y) (scalarH Y:ℂ) w:=by
  funext b a j;exact (actual_B_jet Y hz w b a j).deriv
lemma actual_trace(Y:R5)(hz:0<Y 0)(w:VS)(hT:traceSpin w=0):traceSpin (actualB Y w)=0:=true_B_trace _ _ _ (q_nonzero Y hz) hT
lemma actual_trace_derivative(Y:R5)(hz:0<Y 0)(w:VS)(hT:traceSpin w=0)(b:I):traceSpin (actualP Y w b)=0:=by
  funext j
  have J:HasDerivAt (fun t=>traceSpin (actualB (shift Y b t) w) j) (traceSpin (actualP Y w b) j) 0:=by
    simp only [traceSpin,Finset.sum_apply,Matrix.mulVec,dotProduct]
    apply HasDerivAt.fun_sum;intro a ha
    apply HasDerivAt.fun_sum;intro k hk
    have H:=(actual_B_jet Y hz w b a k).const_mul (Γ a j k)
    simpa only [actualP_eq Y hz w] using H
  have H:Continuous (fun t:ℝ=>shift Y b t 0):=by unfold shift;fun_prop
  have F:∀ᶠt:ℝ in 𝓝 0,0<shift Y b t 0:=H.continuousAt (show Set.Ioi (0:ℝ)∈𝓝 (shift Y b 0 0) by rw [shift_zero];exact Ioi_mem_nhds hz)
  have E:(fun t=>traceSpin (actualB (shift Y b t) w) j)=ᶠ[𝓝 0] (fun _:ℝ=>(0:ℂ)):=F.mono fun t ht=>congrFun (actual_trace _ ht w hT) j
  rw [←J.deriv,E.deriv_eq,deriv_const];rfl
/-- True original massive-row, in unit AdS radius and the selected
massless representation mL=3/2. -/
theorem true_RS_bulk(Y:R5)(hz:0<Y 0)(w:VS)(hT:traceSpin w=0)(h0:w 0=0)(hC:∀b:I,Γ 0 *ᵥw b= -w b)(a:I):
    RS (3/2) a (actualB Y w) (coframeJet (Y 0) (actualB Y w) (actualP Y w))=0:=by
  have Z:((Y 0):ℂ)≠0:=by exact_mod_cast hz.ne'
  have T:=actual_trace Y hz w hT
  have J:=true_trace_jet (Y 0) (actualB Y w) (actualP Y w) T (actual_trace_derivative Y hz w hT)
  have D:divergence (coframeJet (Y 0) (actualB Y w) (actualP Y w))=0:=by
    rw [true_div_jet _ _ _ T,actualP_eq Y hz w]
    unfold actualB
    rw [ordinary_div _ _ _ h0 hT Z (q_nonzero Y hz)]
    simp only [CX,sub_self,smul_zero]
  rw [genuine_transverse_RS _ _ _ _ T J D,true_dirac_jet hz _ _ T,actualP_eq Y hz w]
  unfold actualB
  exact ordinary_massive_row _ _ _ hT h0 hC Z (q_nonzero Y hz) a
#print axioms actual_B_jet
#print axioms actual_trace_derivative
#print axioms true_RS_bulk
end AdS5CFT4.Protected.RS5
