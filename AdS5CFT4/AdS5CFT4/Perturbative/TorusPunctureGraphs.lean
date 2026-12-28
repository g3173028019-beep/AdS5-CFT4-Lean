import AdS5CFT4.Perturbative.TorusGreenTwoEdge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Prod

/-! Restore the actual periodic world-sheet quotient before
integrating differences of punctures. The two-edge graph
between two independent punctures is the same E₂ as the
fixed-insertion calculation. Distinct edges sharing a vertex
give zero by the true normalized Haar measure and zero mode. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Complex Real MeasureTheory Set Filter
open scoped UpperHalfPlane

abbrev Circle1:=UnitAddCircle
abbrev WorldTorus:=Circle1×Circle1
local instance : IsProbabilityMeasure (volume:Measure Circle1):=⟨UnitAddCircle.measure_univ⟩

def rep(t:Circle1):ℝ:=(AddCircle.equivIoc 1 0 t).val
def reps:WorldTorus→ℝ×ℝ:=Prod.map rep rep

theorem rep_preserves:MeasurePreserving rep volume unitCell:=by
  have M:=AddCircle.measurePreserving_equivIoc (1:ℝ) (a:=0)
  have S:=measurePreserving_subtypeVal (μa:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=0+1))
  have H:=S.comp M
  change MeasurePreserving (fun t:AddCircle 1=>(AddCircle.equivIoc 1 0 t).val) volume (volume.restrict (Ioc (0:ℝ) 1))
  simpa only [Function.comp_def,zero_add] using H

theorem reps_preserves:MeasurePreserving reps volume cell:=
  rep_preserves.prod rep_preserves

theorem shift_preserves(x:WorldTorus):
    MeasurePreserving (fun y:WorldTorus=>y-x) volume volume:=by
  have A:=measurePreserving_add_left (volume:Measure Circle1) (-x.1)
  have B:=measurePreserving_add_left (volume:Measure Circle1) (-x.2)
  have E:Prod.map (fun y:Circle1=>-x.1+y) (fun y:Circle1=>-x.2+y)=(fun y:WorldTorus=>y-x):=by
    funext y
    rcases y with ⟨y₁,y₂⟩
    exact Prod.ext (by simp [sub_eq_add_neg,add_comm]) (by simp [sub_eq_add_neg,add_comm])
  rw [←E]
  exact A.prod B

theorem pair_diff_preserves:
    MeasurePreserving (fun p:WorldTorus×WorldTorus=>p.2-p.1) volume volume:=by
  have M:MeasurePreserving (fun p:WorldTorus×WorldTorus=>(p.1,p.2-p.1)) volume volume:=
    (MeasurePreserving.id (volume:Measure WorldTorus)).skew_product
      (show Measurable (fun p:WorldTorus×WorldTorus=>p.2-p.1) from by fun_prop)
      (ae_of_all _ fun x=>shift_preserves x |>.map_eq)
  exact measurePreserving_snd.comp M

theorem two_diffs_preserve:
    MeasurePreserving (fun p:WorldTorus×(WorldTorus×WorldTorus)=>(p.2.1-p.1,p.2.2-p.1))
      volume volume:=by
  have M:MeasurePreserving (fun p:WorldTorus×(WorldTorus×WorldTorus)=>
      (p.1,(p.2.1-p.1,p.2.2-p.1))) volume volume:=
    (MeasurePreserving.id (volume:Measure WorldTorus)).skew_product
      (show Measurable (fun p:WorldTorus×(WorldTorus×WorldTorus)=>(p.2.1-p.1,p.2.2-p.1)) from by fun_prop)
      (ae_of_all _ fun x=>(shift_preserves x |>.prod
        (shift_preserves x)).map_eq)
  exact measurePreserving_snd.comp M

lemma mp_integral {A B:Type*}[MeasurableSpace A][MeasurableSpace B]
    {μ:Measure A}{ν:Measure B}{r:A→B}(M:MeasurePreserving r μ ν)(f:B→ℂ)
    (I:Integrable f ν):(∫a,f (r a) ∂μ)=∫b,f b ∂ν:=by
  have H' : AEStronglyMeasurable f (Measure.map r μ):=by rw [M.map_eq];exact I.aestronglyMeasurable
  rw [←M.map_eq,integral_map M.measurable.aemeasurable H']

def torusGreen(z:ℍ)(p:WorldTorus):ℂ:=green z (reps p)

theorem greenL1(z:ℍ):Integrable (fun p=>green z p) cell:=
  (Lp.memLp (green z)).integrable (by norm_num)

theorem greenSqL1(z:ℍ):Integrable (fun p=>(green z p)^2) cell:=by
  have M:=Lp.memLp (green z)
  have I:=M.integrable_mul M
  have E:(fun p=>(green z p)^2)=((green z : ℝ×ℝ→ℂ)*(green z : ℝ×ℝ→ℂ)):=by
    funext p
    change (green z p)^2=green z p*green z p
    rw [pow_two]
  rw [E]
  exact I

theorem torusGreenL1(z:ℍ):Integrable (torusGreen z) volume:=
  reps_preserves.integrable_comp_of_integrable (greenL1 z)

theorem pair_mean(z:ℍ):
    (∫p:WorldTorus×WorldTorus,torusGreen z (p.2-p.1))=0:=by
  have M:=reps_preserves.comp pair_diff_preserves
  exact (mp_integral M (fun p=>green z p) (greenL1 z)).trans (green_mean z)

theorem pair_square(z:ℍ):
    (∫p:WorldTorus×WorldTorus,(torusGreen z (p.2-p.1))^2)=(greenGraphTwo z:ℂ):=by
  have M:=reps_preserves.comp pair_diff_preserves
  exact (mp_integral M (fun p=>(green z p)^2) (greenSqL1 z)).trans (actual_two_edge_graph z)

theorem shared_vertex_zero(z:ℍ):
    (∫p:WorldTorus×(WorldTorus×WorldTorus),torusGreen z (p.2.1-p.1)*torusGreen z (p.2.2-p.1))=0:=by
  have H:=mp_integral two_diffs_preserve
    (fun p:WorldTorus×WorldTorus=>torusGreen z p.1*torusGreen z p.2)
    ((torusGreenL1 z).mul_prod (torusGreenL1 z))
  rw [H]
  change (∫p:WorldTorus×WorldTorus,torusGreen z p.1*torusGreen z p.2 ∂((volume:Measure WorldTorus).prod volume))=0
  rw [integral_prod_mul]
  have E:(∫p:WorldTorus,torusGreen z p)=0:=
    (mp_integral reps_preserves (fun p=>green z p) (greenL1 z)).trans (green_mean z)
  rw [E,zero_mul]
#print axioms pair_square
#print axioms shared_vertex_zero
end AdS5CFT4.Perturbative.Torus
