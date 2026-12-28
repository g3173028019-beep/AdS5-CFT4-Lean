import AdS5CFT4.SUSY.BRRLightconeLongSuppression
import AdS5CFT4.SUSY.BRRLightconeBoundaryWeight
/-! Long-only physical lightcone limit of stress-multiplet crossing.
The literal BRR (2.31--2.32) protected source is used on both edges,
not inferred from multiplet labels. A=u²G_long is the sum of ordinary
shifted (Δ+4,ℓ) blocks with positive physical OPE amplitudes. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter PositiveCrossing
open scoped Topology Classical

def BRRLongCrossing{ι:Type*}(d:ι→PrimaryDatum)(q:ℝ):Prop:=
  ∀x∈UnitOpen,∀y∈UnitOpen,x≠y→
  let u:=x*y
  let v:=(1-x)*(1-y)
  v^2*(lcSum (allModes d) x y/u^2+shortOff q x y)-
    u^2*(lcSum (allModes d) (1-x) (1-y)/v^2+shortOff q (1-x) (1-y))+
      (u^2-v^2)+q*(u-v)=0

lemma actual_BRR_normalized_crossing{ι:Type*}(d:ι→PrimaryDatum)(q:ℝ)(C:BRRLongCrossing d q)
    (x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen)(N:x≠y):
    (1-y)^2*lcSum (allModes d) x y=
    (x*y)^2/(1-x)^2*
      ((x*y)^2/(1-x)^2*(lcSum (allModes d) (1-x) (1-y)/(1-y)^2)-
       (1-x)^2*((1-y)^2*shortOff q x y)+(x*y)^2*shortOff q (1-x) (1-y)-
       ((x*y)^2-((1-x)*(1-y))^2)-q*(x*y-(1-x)*(1-y))) :=by
  have U:1-x≠0:=by linarith [X.2]
  have V:1-y≠0:=by linarith [Y.2]
  have E:=C x X y Y N
  dsimp only at E
  field_simp [X.1.ne',Y.1.ne',U,V] at E ⊢
  linear_combination E

lemma actual_BRR_limit_value(q x:ℝ)(X:x∈UnitOpen):
    x^2/(1-x)^2*(0-(1-x)^2*shortHighLead x+x^2*(1+1/x^2+q/x)-x^2-q*x)=longBoundary x:=by
  rw [←actual_brr_long_boundary x X]
  have E:x^2*(1+1/x^2+q/x)-x^2-q*x=1:=by
    field_simp [X.1.ne']
    ring
  rw [show 0-(1-x)^2*shortHighLead x+x^2*(1+1/x^2+q/x)-x^2-q*x=
       (x^2*(1+1/x^2+q/x)-x^2-q*x)-(1-x)^2*shortHighLead x by ring,E]

theorem actual_BRR_long_lightcone{ι:Type*}(d:ι→PrimaryDatum)(q:ℝ)(C:BRRLongCrossing d q)
    (S:InteriorSummable (allModes d))(W:ShiftedLong d)(x:ℝ)(X:x∈UnitOpen):
    Tendsto (fun y:ℝ=>(1-y)^2*lcSum (allModes d) x y) (𝓝[<] (1:ℝ)) (𝓝 (longBoundary x)):=by
  have U:1-x≠0:=by linarith [X.2]
  have F:Tendsto (fun y:ℝ=>(x*y)^2/(1-x)^2) (𝓝[<] (1:ℝ)) (𝓝 (x^2/(1-x)^2)):=by
    have T:ContinuousAt (fun y:ℝ=>(x*y)^2/(1-x)^2) 1:=by fun_prop
    simpa only [mul_one] using T.tendsto.mono_left nhdsWithin_le_nhds
  have A:= (actual_BRR_small_long d S W (1-x) (one_sub_inside X)).comp complement_lightcone_filter
  have B:= (actual_short_high_limit q x X).const_mul ((1-x)^2)
  have D:= (actual_short_small_limit q (1-x) (one_sub_inside X)).comp complement_lightcone_filter
  rw [show (1:ℝ)-(1-x)=x by ring] at D
  have P:Tendsto (fun y:ℝ=>(x*y)^2) (𝓝[<] (1:ℝ)) (𝓝 (x^2)):=by
    have T:ContinuousAt (fun y:ℝ=>(x*y)^2) 1:=by fun_prop
    simpa only [mul_one] using T.tendsto.mono_left nhdsWithin_le_nhds
  have J:Tendsto (fun y:ℝ=>(x*y)^2-((1-x)*(1-y))^2) (𝓝[<] (1:ℝ)) (𝓝 (x^2)):=by
    have T:ContinuousAt (fun y:ℝ=>(x*y)^2-((1-x)*(1-y))^2) 1:=by fun_prop
    simpa only [mul_one,sub_self,mul_zero,zero_pow (by decide : 2≠0),sub_zero] using T.tendsto.mono_left nhdsWithin_le_nhds
  have K:Tendsto (fun y:ℝ=>q*(x*y-(1-x)*(1-y))) (𝓝[<] (1:ℝ)) (𝓝 (q*x)):=by
    have T:ContinuousAt (fun y:ℝ=>q*(x*y-(1-x)*(1-y))) 1:=by fun_prop
    simpa only [mul_one,sub_self,mul_zero,sub_zero] using T.tendsto.mono_left nhdsWithin_le_nhds
  have L:=F.mul ((((F.mul A).sub B).add (P.mul D)).sub J |>.sub K)
  rw [mul_zero,actual_BRR_limit_value q x X] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsLT X.2] with y hy
  have Y:y∈UnitOpen:=⟨X.1.trans hy.1,hy.2⟩
  exact (actual_BRR_normalized_crossing d q C x y X Y hy.1.ne).symm

#print axioms actual_BRR_normalized_crossing
#print axioms actual_BRR_long_lightcone
end AdS5CFT4.SUSY.PositiveLightcone
