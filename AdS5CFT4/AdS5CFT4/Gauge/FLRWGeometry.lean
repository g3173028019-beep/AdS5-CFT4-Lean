import AdS5CFT4.Gauge.IIBKKGLStaticTT
import AdS5CFT4.Gauge.IIBLinearActualRicci
/-! Original Lorentzian spatially flat FLRW metric and its actual
coordinate connection in proper time. No Einstein equation for
the scale factor is imposed. The time coordinate is a genuine
proper time; conversion from a positive lapse uses dτ=n dt. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.IIBLinear
open AdS5CFT4.Gauge.IIBLinear.GL.Static (diagField diagPart diag_inv diag_metric_derivative)

abbrev Ix4:=Fin 4
abbrev X4:=Coord Ix4
abbrev M4:=Mat Ix4

def frwDiag(a:ℝ→ℝ)(x:X4)(i:Ix4):ℝ:=if i=0 then -1 else (a (x 0))^2
def frwMetric(a:ℝ→ℝ)(x:X4):M4:=diagField (frwDiag a) x

def Hubble(a v:ℝ):ℝ:=v/a

theorem actual_diag_part(a:ℝ→ℝ)(x:X4){v:ℝ}(h:HasDerivAt a v (x 0))(i b:Ix4):
    diagPart (frwDiag a) x b i=if b=0 ∧ i≠0 then 2*a (x 0)*v else 0:=by
  unfold diagPart frwDiag
  by_cases ib:i=0
  · simp [ib]
  by_cases bb:b=0
  · subst b
    simp only [ib,if_false,ne_eq,not_false_eq_true,true_and,if_true,shift]
    have A:HasDerivAt a v (x 0+0):=by simpa using h
    have D:=((A.comp_const_add (x 0) 0).pow 2)
    change HasDerivAt (fun t:ℝ=>a (x 0+t)^2) _ 0 at D
    simpa using D.deriv
  · simp [ib,bb,shift,Ne.symm bb]

theorem actual_gamma_diagonal(d:X4→Ix4→ℝ)(x:X4)(hn:∀i,d x i≠0)(k i j:Ix4):
    actualGamma (diagField d) x k i j=
      ((if k=j then diagPart d x i k else 0)+(if k=i then diagPart d x j k else 0)-
        (if i=j then diagPart d x k i else 0))/(2*d x k):=by
  unfold actualGamma gamma low
  rw [diag_inv d x hn]
  simp only [Matrix.diagonal_apply,diag_metric_derivative]
  have E:(fun l:Ix4=>(if k=l then (d x k)⁻¹ else 0)*
       (((if l=j then diagPart d x i l else 0)+(if l=i then diagPart d x j l else 0)-
        (if i=j then diagPart d x l i else 0))/2))=fun l=>
       if k=l then (d x k)⁻¹*
       (((if l=j then diagPart d x i l else 0)+(if l=i then diagPart d x j l else 0)-
        (if i=j then diagPart d x l i else 0))/2) else 0:=by
    funext l;by_cases h:k=l <;>simp [h]
  rw [E]
  simp [eq_comm]
  field_simp [hn] <;>ring

def gammaModel(a v:ℝ)(k i j:Ix4):ℝ:=
  if k=0∧i=j∧i≠0 then a*v
  else if k≠0∧((i=0∧j=k)∨(j=0∧i=k)) then Hubble a v else 0

theorem true_frw_connection {a:ℝ→ℝ}{x:X4}{v:ℝ}(ap:a (x 0)≠0)
    (d:HasDerivAt a v (x 0))(k i j:Ix4):
    actualGamma (frwMetric a) x k i j=gammaModel (a (x 0)) v k i j:=by
  have hn(k:Ix4):frwDiag a x k≠0:=by by_cases h:k=0 <;>simp [frwDiag,h,ap]
  unfold frwMetric
  rw [actual_gamma_diagonal _ _ hn]
  simp_rw [actual_diag_part a x d]
  fin_cases k <;>fin_cases i <;>fin_cases j <;>norm_num [frwDiag,gammaModel,Hubble] <;>
    field_simp [ap] <;>ring

def gammaTimeJet(a v w:ℝ)(k i j:Ix4):ℝ:=
  if k=0∧i=j∧i≠0 then v^2+a*w
  else if k≠0∧((i=0∧j=k)∨(j=0∧i=k)) then (w*a-v^2)/a^2 else 0

theorem gamma_model_jet {a v:ℝ→ℝ}{t w:ℝ}(ap:a t≠0)
    (da:HasDerivAt a (v t) t)(dv:HasDerivAt v w t)(k i j:Ix4):
    HasDerivAt (fun t=>gammaModel (a t) (v t) k i j) (gammaTimeJet (a t) (v t) w k i j) t:=by
  unfold gammaModel gammaTimeJet
  split_ifs
  · convert da.mul dv using 1 <;>try simp <;>ring
  · unfold Hubble
    convert dv.div da ap using 1 <;>simp [pow_two]
  · exact hasDerivAt_const t 0

#print axioms actual_diag_part
#print axioms true_frw_connection
#print axioms gamma_model_jet
end AdS5CFT4.Gauge.FLRW
