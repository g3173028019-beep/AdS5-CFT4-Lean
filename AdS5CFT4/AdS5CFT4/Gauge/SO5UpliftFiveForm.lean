import AdS5CFT4.Gauge.SO5UpliftEinstein
import AdS5CFT4.Moduli.D3RRBianchi
import AdS5CFT4.Moduli.D3RRStress
/-! The same original selfdual 5-form determines all Einstein blocks.
Use real orthonormal coframes, with the external orientation chosen
as in the independently verified RR Hodge convention. Its coefficient
on the unwarped external volume is constant; the warped internal
magnetic density may vary with θ, but is always an internal top form.
No selfdual pseudoaction variation is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO5Uplift
open Ix Real Set AdS5CFT4.Moduli.IIB
def frameIndex:Ix→RR.IX
  | x i=>Fin.castAdd 5 i
  | r=>5
  | s i=>Fin.natAdd 5 i.succ
def coframe(a t:ℝ):Ix→ℝ
  | x _=>exp (LA a t)
  | r=>exp (LB a t)
  | s _=>exp (LC a t)
theorem coframe_metric(a t:ℝ)(i j:Ix):
    coframe a t i*coframe a t j*RR.frameMetric (frameIndex i) (frameIndex j)=
    g (LA a t) (LB a t) (LC a t) i j:=by
  cases i<;>cases j<;>first
  | rename_i i j
    fin_cases i <;>fin_cases j<;>
      norm_num [coframe,frameIndex,RR.frameMetric,RR.eta,g,E,eta,AdS5CFT4.Moduli.Localized.δ,Fin.ext_iff]
      <;>rw [←exp_add] <;>congr 1 <;>ring
  | rename_i i
    fin_cases i<;>norm_num [coframe,frameIndex,RR.frameMetric,RR.eta,g,E,eta,AdS5CFT4.Moduli.Localized.δ,Fin.ext_iff]
  | norm_num [coframe,frameIndex,RR.frameMetric,RR.eta,g,E,eta]
    rw [←exp_add];congr 1;ring
theorem frameWeight(i:Ix):(RR.orientWeight (frameIndex i):ℝ)=match i with | x _=> -1 | _=>1:=by
  cases i
  · norm_num [frameIndex,RR.orientWeight,RR.aSet]
  · rename_i i;fin_cases i<;>norm_num [frameIndex,RR.orientWeight,RR.aSet]
  · rename_i i;fin_cases i<;>norm_num [frameIndex,RR.orientWeight,RR.aSet]

theorem original_RR_source(a t:ℝ)(i j:Ix):
    coframe a t i*coframe a t j*RR.RRstress (fluxAmp a t) (frameIndex i) (frameIndex j)=
      rrSource a t i j:=by
  calc
    _=(RR.orientWeight (frameIndex i):ℝ)*(fluxAmp a t)^2/4*
      (coframe a t i*coframe a t j*RR.frameMetric (frameIndex i) (frameIndex j)):=by
        rw [RR.signed_source];ring
    _= _:=by rw [coframe_metric,frameWeight];rfl
theorem full_original_IIB_Einstein {a t:ℝ}(ha:0<a)(ht:t∈Ioo 0 π)(i j:Ix):
    fullRicci (LA a) (LB a) (LC a) (-3*a^2/2) t i j=
    coframe a t i*coframe a t j*RR.RRstress (fluxAmp a t) (frameIndex i) (frameIndex j):=by
  rw [original_RR_source,exact_10d_Einstein ha ht]
theorem actual_selfdual(a t:ℝ):RR.HodgePair (RR.F5 (fluxAmp a t)) (RR.F5 (fluxAmp a t)):=
  RR.star_selfdual _
def magDensity(a t:ℝ):ℝ:=fluxAmp a t*exp (LB a t+4*LC a t)
/-- Local coordinate densities of the actual reference AdS5 and S4
volume in their nondegenerate charts are smooth. This exact angular
factor multiplies the latter. Bianchi follows for every such chart. -/
def originalF5 (a:ℝ)(d:RR.FChart→ℝ)(s:RR.FChart→ℝ)(p:RR.PChart):=
  RR.sector RR.angularProj (fun y=>magDensity a (y 0)*s y) p+
    (-1:ℝ) • RR.sector RR.bulkProj (fun x=>6*a^2*d x) p
theorem original_F5_Bianchi {a:ℝ}(ha:0<a)(d s:RR.FChart→ℝ)(p:RR.PChart)
    (ht:p.2 0∈Ioo 0 π)
    (hd:DifferentiableAt ℝ d p.1)(hs:DifferentiableAt ℝ s p.2):
    extDeriv (originalF5 a d s) p=0:=by
  have jm:HasDerivAt (magDensity a) (deriv (magDensity a) (p.2 0)) (p.2 0):=by
    have J:HasDerivAt (magDensity a)
        _ (p.2 0):=
      (((hasDerivAt_const (p.2 0) (6*a^2)).div ((LA_jet ha (p.2 0)).const_mul 5).exp (exp_pos _).ne').mul
        (((LB_jet ha (p.2 0)).add ((LC_jet ha ht).const_mul 4)).exp))
    exact J.deriv ▸ J
  have hθ:DifferentiableAt ℝ (fun y:RR.FChart=>y 0) p.2:=by fun_prop
  have A:DifferentiableAt ℝ (fun y:RR.FChart=>magDensity a (y 0)*s y) p.2:=
    by exact (DifferentiableAt.comp p.2 jm.differentiableAt hθ).fun_mul hs
  have B:DifferentiableAt ℝ (fun x:RR.FChart=>6*a^2*d x) p.1:=hd.const_mul _
  have E: originalF5 a d s=RR.localF5 1 (fun x=>6*a^2*d x) (fun y=>magDensity a (y 0)*s y):=by
    funext p; simp [originalF5,RR.localF5]
  rw [E]
  exact RR.RR_bianchi 1 B A
#print axioms full_original_IIB_Einstein
#print axioms actual_selfdual
#print axioms original_F5_Bianchi
end AdS5CFT4.Gauge.SO5Uplift
