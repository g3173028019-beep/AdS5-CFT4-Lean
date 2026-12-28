import AdS5CFT4.Gauge.STULongPhysicalIVP
import Mathlib.Analysis.ODE.ExistUnique
/-! Local smooth vector field for the *exact* closed longitudinal
IVP. Every input is a genuine smooth background coefficient on
the positive exterior. The only extra denominator is the
constraint determinant, already read from the original rows. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter Set Finset
open scoped BigOperators
abbrev IVPDomain:=ℝ×State15
structure SmoothData(M:ℝ→Base)(B:ℝ→BgJet)(P:ℝ→RadialMatter)(L:ℝ→ℝ)(Lq:N→ℝ→ℝ)(r:ℝ):Prop where
  A:ContDiffAt ℝ 1 (fun t=>(M t).A) r
  C:ContDiffAt ℝ 1 (fun t=>(M t).C) r
  D:ContDiffAt ℝ 1 (fun t=>(M t).D) r
  α:ContDiffAt ℝ 1 (fun t=>radialAlpha (M t) (B t)) r
  γ:ContDiffAt ℝ 1 (fun t=>radialGamma (M t) (B t)) r
  b:ContDiffAt ℝ 1 (fun t=>(P t).Bp) r
  x:∀i,ContDiffAt ℝ 1 (fun t=>(P t).xp i) r
  q:∀i,ContDiffAt ℝ 1 (fun t=>(P t).q i) r
  Y:∀i,ContDiffAt ℝ 1 (fun t=>Y (P t).B ((P t).x i)) r
  U:∀i,ContDiffAt ℝ 1 (fun t=>U (P t).L (P t).B ((P t).x i)) r
  ell:ContDiffAt ℝ 1 L r
  ellq:∀i,ContDiffAt ℝ 1 (Lq i) r
def stateSlope(M:ℝ→Base)(B:ℝ→BgJet)(P:ℝ→RadialMatter)(L:ℝ→ℝ)(Lq:N→ℝ→ℝ)(s k:ℂ)(x:IVPDomain):State15:=
  stateRHS (M x.1) (B x.1) (P x.1) (L x.1) (fun i=>Lq i x.1) s k x.2
def slopeMetric(M:ℝ→Base)(B:ℝ→BgJet)(P:ℝ→RadialMatter)(s k:ℂ)(x:IVPDomain):TripleC:=
  let F:=stateFields s k x.2
  solveCon (M x.1) (B x.1) s (mom F) (rhsCon (M x.1) (B x.1) (P x.1) F)
theorem actual_ofReal_at {f:ℝ→ℝ}{r:ℝ}{a:State15}(H:ContDiffAt ℝ 1 f r):
    ContDiffAt ℝ 1 (fun x:IVPDomain=>(f x.1:ℂ)) (r,a):=
  Complex.ofRealCLM.contDiff.contDiffAt.comp (r,a) (H.comp (r,a) (by fun_prop))
theorem metric_slope_smooth(M:ℝ→Base)(B:ℝ→BgJet)(P:ℝ→RadialMatter)(L:ℝ→ℝ)(Lq:N→ℝ→ℝ)(s k:ℂ)(r:ℝ)(a:State15)
    (H:SmoothData M B P L Lq r)(hn:conDet (M r) (B r) s (Complex.I*k)≠0):
    ContDiffAt ℝ 1 (fun x=> (slopeMetric M B P s k x).u) (r,a)∧
    ContDiffAt ℝ 1 (fun x=> (slopeMetric M B P s k x).v) (r,a)∧
    ContDiffAt ℝ 1 (fun x=> (slopeMetric M B P s k x).w) (r,a):=by
  have A:=actual_ofReal_at (a:=a) H.A
  have C:=actual_ofReal_at (a:=a) H.C
  have D:=actual_ofReal_at (a:=a) H.D
  have α:=actual_ofReal_at (a:=a) H.α
  have γ:=actual_ofReal_at (a:=a) H.γ
  have bp:=actual_ofReal_at (a:=a) H.b
  have xp (i:N):=actual_ofReal_at (a:=a) (H.x i)
  have q (i:N):=actual_ofReal_at (a:=a) (H.q i)
  have Y0 (i:N):=actual_ofReal_at (a:=a) (H.Y i)
  have U0 (i:N):=actual_ofReal_at (a:=a) (H.U i)
  have posA:((M r).A:ℂ)≠0:=ofReal_ne_zero.mpr (M r).Apos.ne'
  have posC:((M r).C:ℂ)≠0:=ofReal_ne_zero.mpr (M r).Cpos.ne'
  have posAC:((M r).A:ℂ)*((M r).C:ℂ)≠0:=mul_ne_zero posA posC
  have pos2C:(2:ℂ)*((M r).C:ℂ)≠0:=mul_ne_zero (by norm_num) posC
  have Det:ContDiffAt ℝ 1 (fun x:IVPDomain=>conDet (M x.1) (B x.1) s (Complex.I*k)) (r,a):=by
    unfold conDet
    simp only [div_eq_mul_inv]
    fun_prop (disch:=first | exact posA | exact posC)
  have state (i:Fin 15):ContDiffAt ℝ 1 (fun x:IVPDomain=>x.2 i) (r,a):=by fun_prop
  have Cq:ContDiffAt ℝ 1 (fun x:IVPDomain=>(axionChargeSquare (P x.1):ℂ)) (r,a):=by
    unfold axionChargeSquare
    simp only [Fin.sum_univ_three]
    push_cast
    simp only [div_eq_mul_inv]
    fun_prop
  have Ru:ContDiffAt ℝ 1 (fun x:IVPDomain=>(rhsCon (M x.1) (B x.1) (P x.1) (stateFields s k x.2)).u) (r,a):=by
    unfold rhsCon matRt mom j1 fGrad stateFields
    norm_num [Fin.sum_univ_three,Complex.real_smul]
    push_cast
    simp only [div_eq_mul_inv]
    fun_prop (disch:=first | exact posA | exact posC | exact posAC | exact pos2C)
  have Rv:ContDiffAt ℝ 1 (fun x:IVPDomain=>(rhsCon (M x.1) (B x.1) (P x.1) (stateFields s k x.2)).v) (r,a):=by
    unfold rhsCon matRz mom j1 fGrad stateFields
    norm_num [Fin.sum_univ_three,Complex.real_smul]
    push_cast
    simp only [div_eq_mul_inv]
    fun_prop (disch:=first | exact posA | exact posC | exact posAC | exact pos2C)
  have Rw:ContDiffAt ℝ 1 (fun x:IVPDomain=>(rhsCon (M x.1) (B x.1) (P x.1) (stateFields s k x.2)).w) (r,a):=by
    unfold rhsCon matH matQ matU mom j1 fGrad stateFields
    norm_num [Fin.sum_univ_three,Complex.real_smul]
    push_cast
    simp only [div_eq_mul_inv]
    fun_prop (disch:=first | exact posA | exact posC | exact posAC | exact pos2C)
  unfold slopeMetric
  dsimp only
  unfold solveCon
  dsimp only
  simp only [mom,stateFields,div_eq_mul_inv]
  refine ⟨?_,?_,?_⟩ <;>fun_prop (disch:=first | exact hn | exact posA | exact posC)
#print axioms metric_slope_smooth
end AdS5CFT4.Gauge.STULongDual
