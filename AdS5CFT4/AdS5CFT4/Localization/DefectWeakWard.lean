import AdS5CFT4.Localization.DefectWeakColor
import AdS5CFT4.SUSY.DefectLineFree
import AdS5CFT4.Localization.DefectFiniteOPE
/-! Literal ordered fundamental tree Wick correlator at finite color.
Normalized by two measured fundamental two-point traces, with actual
separated kinematics. The reduced D1 Ward function and topological
B2 coefficient then agree with independent circle localization. -/
noncomputable section
open Real Finset Filter
namespace AdS5CFT4.Localization.DefectWeak
open AdS5CFT4.SUSY.DefectLine

def tree(N:ℕ)(ζ:ℝ)(t:Times)(Y:Pol):ℂ:=
  (adjacent (N:=N) ζ:ℂ)*two t Y 0 1*two t Y 2 3+
  (crossed (N:=N) ζ:ℂ)*two t Y 0 2*two t Y 1 3+
  (nested (N:=N) ζ:ℂ)*two t Y 0 3*two t Y 1 2
def treeTwo(N:ℕ)(ζ:ℝ)(t:Times)(Y:Pol)(i j:Fin 4):ℂ:=(cas N ζ:ℂ)*two t Y i j

theorem physical_norm {N:ℕ}(H:0<N)(ζ:ℝ)(C:cas N ζ≠0)(t:Times)(Y:Pol)
    (ht:∀i j:Fin 4,i≠j→dt t i j≠0)
    (h01:yy Y 0 1≠0)(h23:yy Y 2 3≠0)(h02:yy Y 0 2≠0)(h13:yy Y 1 3≠0):
    tree N ζ t Y/(treeTwo N ζ t Y 0 1*treeTwo N ζ t Y 2 3)=
      1+((crossed (N:=N) ζ/adjacent (N:=N) ζ:ℝ):ℂ)*(timeX t)^2/polX Y+
          (timeX t/(1-timeX t))^2*polY Y/polX Y:=by
  have K:∀i j:Fin 4,i≠j→dt t i j≠0:=ht
  unfold tree treeTwo
  rw [nested_eval H,adjacent_eval H]
  push_cast
  rw [time_ratio t (K _ _ (by decide)) (K _ _ (by decide)) (K _ _ (by decide)) (K _ _ (by decide))]
  unfold two polX polY timeX
  field_simp [h01,h23,h02,h13,K 0 1 (by decide),K 2 3 (by decide),
    K 0 2 (by decide),K 1 3 (by decide),K 0 3 (by decide),K 1 2 (by decide),show (cas N ζ:ℂ)≠0 by exact_mod_cast C]

def c2(c x:ℝ):ℝ:=c*x^2+(x/(1-x))^2
theorem actual_reduced(x:ℝ)(X:x≠1):reduced free0 free1 x=freeF x:=free_reduced X
theorem actual_top(c:ℝ){x:ℝ}(X:x≠0)(U:x≠1):topo free0 free1 (c2 c) x=2+c:=by
  unfold topo A free0 free1 c2
  field_simp [X,sub_ne_zero.mpr U.symm]
  ring
theorem ward_readout(c:ℝ){x:ℝ}(X:x≠0)(U:x≠1)(z w:ℝ):
    A free0 free1 (c2 c) x z w=solved (2+c) freeF x z w:=by
  rw [solved,(free_jet U).deriv]
  unfold A free0 free1 c2 freeF
  field_simp [X,sub_ne_zero.mpr U.symm]
  ring
theorem cyclic_crossing(c:ℝ){x:ℝ}(X:x∈Set.Ioo (0:ℝ) 1):CrossAt free0 free1 (c2 c) x:=by
  apply (cross_coeff_iff _ _ _ x).mpr
  unfold CrossCoeffs free0 free1 c2
  have h:1-x≠0:=sub_ne_zero.mpr X.2.ne'
  have h2:1-(1-x)≠0:=by rw [sub_sub_cancel];exact X.1.ne'
  constructor
  · field_simp [X.1.ne',h,h2];ring
  · constructor <;>field_simp [X.1.ne',h,h2] <;>ring

theorem top_compare_localization {N:ℕ}(H:1<N){x:ℝ}(X:x≠0)(U:x≠1):
    topo free0 free1 (c2 (crossed (N:=N) (1/N)/adjacent (N:=N) (1/N))) x-1=
      DefectFiniteOPE.R N 0:=by
  rw [su_ratio H,actual_top _ X U,DefectFiniteOPE.weak_value (by omega)]
  have Q:(1:ℝ)<N:=by exact_mod_cast H
  have R:(N:ℝ)^2-1≠0:=by nlinarith
  field_simp [R];ring

#print axioms physical_norm
#print axioms ward_readout
#print axioms top_compare_localization
end AdS5CFT4.Localization.DefectWeak
