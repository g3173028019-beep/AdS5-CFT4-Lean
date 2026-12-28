import AdS5CFT4.Gauge.KasnerBoundary
/-! Actual FG cutoff stress of the selected Kasner filling. The normal
is the outward unit normal n=−z/L ∂z. Einstein/Brown--York plus local
AdS counterterms and a=c trace Ward are classical physical inputs.
Both the finite induced Ricci correction and the curvature-squared
logarithm vanish in the Ricci-flat boundary branch; no arbitrary
state's stress tensor is inferred from the source alone. -/
noncomputable section
namespace AdS5CFT4.Gauge.Kasner
open Real Finset
open scoped BigOperators
abbrev BI:=Option (Fin 3)
def induced(L:ℝ)(p:Fin 3→ℝ)(t z:ℝ)(a b:BI):ℝ:=metric L p t z (some a) (some b)
def inducedInv(L:ℝ)(p:Fin 3→ℝ)(t z:ℝ)(a b:BI):ℝ:=if a=b then sign (some a)/(scale L p t z (some a))^2 else 0
def Kcov(L:ℝ)(p:Fin 3→ℝ)(t z:ℝ)(a b:BI):ℝ:=
  (-z/L)/2*deriv (fun y=>induced L p t y a b) z
theorem measured_induced_jet {L z:ℝ}(lp:0<L)(zp:0<z)(p:Fin 3→ℝ)(t:ℝ)(a b:BI):
    HasDerivAt (fun u=>induced L p t u a b) (-(2/z)*induced L p t z a b) z:=by
  by_cases H:a=b
  · subst b
    have D:HasDerivAt (fun u=>L/u) (-L/z^2) z:=by
      apply ((hasDerivAt_const z L).div (hasDerivAt_id' z) zp.ne').congr_deriv;ring
    unfold induced metric scale
    simp only [if_pos rfl]
    apply (((D.mul_const (expScale p t (some a))).pow 2).const_mul (sign (some a))).congr_deriv
    simp;field_simp [zp.ne'] <;>ring
  · unfold induced metric
    simp only [Option.some.injEq,if_neg H,mul_zero]
    exact hasDerivAt_const z 0
theorem actual_K {L z:ℝ}(lp:0<L)(zp:0<z)(p:Fin 3→ℝ)(t:ℝ)(a b:BI):
    Kcov L p t z a b=induced L p t z a b/L:=by
  unfold Kcov
  rw [(measured_induced_jet lp zp p t a b).deriv]
  field_simp [lp.ne',zp.ne'] <;>ring
def Ktrace(L:ℝ)(p:Fin 3→ℝ)(t z:ℝ):ℝ:=
  ∑a:BI,∑b:BI,inducedInv L p t z a b*Kcov L p t z a b
theorem actual_Ktrace {L z:ℝ}(lp:0<L)(zp:0<z)(p:Fin 3→ℝ)(t:ℝ):
    Ktrace L p t z=4/L:=by
  unfold Ktrace
  simp_rw [actual_K lp zp]
  have E:∀a b:BI,inducedInv L p t z a b*(induced L p t z a b/L)=if a=b then 1/L else 0:=by
    intro a b
    by_cases H:a=b
    · subst b
      have S:scale L p t z (some a)≠0:=(scale_pos lp zp p t (some a)).ne'
      simp [inducedInv,induced,metric]
      field_simp [S,lp.ne']
      exact sign_sq _
    · simp [inducedInv,induced,metric,H]
  simp_rw [E]
  simp [Fintype.card_option]
  ring
def boundaryRic(p:Fin 3→ℝ)(t:ℝ)(a b:BI):ℝ:=
  ∑c:I,sign c*boundaryCurv p t c (some a) c (some b)
def cutoffRic(p:Fin 3→ℝ)(t:ℝ)(a b:BI):ℝ:=
  expScale p t (some a)*expScale p t (some b)*boundaryRic p t a b
/- For constant conformal scaling on each radial slice, coordinate Ricci
is unchanged. The frame-to-coordinate factors are the actual boundary
coframe. No t-dependent Weyl conversion is used. -/
def cutoffR(L:ℝ)(p:Fin 3→ℝ)(t z:ℝ):ℝ:=
  ∑a:BI,∑b:BI,inducedInv L p t z a b*cutoffRic p t a b
def BY(L G:ℝ)(p:Fin 3→ℝ)(t z:ℝ)(a b:BI):ℝ:=
  (Kcov L p t z a b-Ktrace L p t z*induced L p t z a b+
   3/L*induced L p t z a b-L/2*(cutoffRic p t a b-
    cutoffR L p t z/2*induced L p t z a b))/(8*π*G)
theorem actual_cutoff_Ricci {t:ℝ}(tp:0<t){p:Fin 3→ℝ}(h:Condition p)(a b:BI):
    cutoffRic p t a b=0:=by unfold cutoffRic boundaryRic;rw [original_boundary_Ricci tp h];ring
theorem exact_BY {L t z:ℝ}(lp:0<L)(tp:0<t)(zp:0<z){p:Fin 3→ℝ}(h:Condition p)(G:ℝ)(a b:BI):
    BY L G p t z a b=0:=by
  unfold BY cutoffR
  rw [actual_K lp zp,actual_Ktrace lp zp]
  simp_rw [actual_cutoff_Ricci tp h]
  simp
  ring <;>simp
theorem FG_no_normalizable(L:ℝ)(p:Fin 3→ℝ)(t z:ℝ)(zp:0<z)(lp:0<L)(a b:BI):
    z^2/L^2*induced L p t z a b=boundaryMetric p t (some a) (some b):=by
  unfold induced boundaryMetric metric scale
  split_ifs <;>field_simp [lp.ne',zp.ne'] <;>ring
def anomalyAtRicciFlat(a c riemSq:ℝ):ℝ:=(c*riemSq-a*riemSq)/(16*π^2)
theorem a_c_trace_at_actual_boundary {t:ℝ}(tp:0<t){p:Fin 3→ℝ}(h:Condition p)(a:ℝ):
    (∀i j:BI,boundaryRic p t i j=0) ∧
    anomalyAtRicciFlat a a
      (∑i:I,∑j:I,∑k:I,∑l:I,sign i*sign j*sign k*sign l*(boundaryCurv p t i j k l)^2)=0:=by
  constructor
  · exact fun _ _=>original_boundary_Ricci tp h _ _
  · simp [anomalyAtRicciFlat]
#print axioms actual_Ktrace
#print axioms exact_BY
#print axioms FG_no_normalizable
#print axioms a_c_trace_at_actual_boundary
end AdS5CFT4.Gauge.Kasner
