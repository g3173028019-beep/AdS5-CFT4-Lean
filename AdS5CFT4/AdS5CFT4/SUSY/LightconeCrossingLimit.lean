import AdS5CFT4.SUSY.LightconePositiveMeasure
/-! Standard identical-scalar crossing in the true positive scalar channel.
The crossed identity is an actual limiting contribution of the convergent
radial measure, not a postulated polynomial or interchange at the boundary. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter PositiveCrossing
open scoped Topology Classical

def Crossing{ι:Type*}(d:ι→Mode)(Δ:ℝ):Prop:=∀x∈UnitOpen,∀y∈UnitOpen,
  lcFour d x y*((1-x)*(1-y))^Δ=lcFour d (1-x) (1-y)*(x*y)^Δ

def lightconeLimit(Δ x:ℝ):ℝ:=(x/(1-x))^Δ

def scaledFour{ι:Type*}(d:ι→Mode)(Δ x y:ℝ):ℝ:=(1-y)^Δ*lcFour d x y

lemma one_sub_inside {x:ℝ}(X:x∈UnitOpen):1-x∈UnitOpen:=⟨by linarith [X.2],by linarith [X.1]⟩

lemma normalized_crossing{ι:Type*}(d:ι→Mode)(Δ:ℝ)(C:Crossing d Δ)
    (x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen):
    scaledFour d Δ x y=lightconeLimit Δ x*y^Δ*lcFour d (1-x) (1-y):=by
  have P:0<1-x:=by linarith [X.2]
  have Q:0<1-y:=by linarith [Y.2]
  have E:=C x X y Y
  rw [mul_rpow P.le Q.le,mul_rpow X.1.le Y.1.le] at E
  unfold scaledFour lightconeLimit
  rw [div_rpow X.1.le P.le]
  have R:(1-x)^Δ≠0:=(rpow_pos_of_pos P _).ne'
  field_simp [R]
  linear_combination E

lemma complement_lightcone_filter:Tendsto (fun y:ℝ=>1-y) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
  apply tendsto_inf.mpr
  constructor
  · have T:ContinuousAt (fun y:ℝ=>1-y) 1:=continuousAt_const.sub continuousAt_id
    simpa using T.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ)≤𝓝 1)
  · apply tendsto_principal.mpr
    have H:∀ᶠ y:ℝ in 𝓝[<] (1:ℝ),y<1:=self_mem_nhdsWithin
    exact H.mono fun y hy=>show 0<1-y by linarith

theorem actual_crossing_lightcone{ι:Type*}(d:ι→Mode)(P:Positive d)(T:PositiveTwist d)(S:InteriorSummable d)
    (Δ:ℝ)(A:0<Δ)(C:Crossing d Δ)(x:ℝ)(X:x∈UnitOpen):
    Tendsto (scaledFour d Δ x) (𝓝[<] (1:ℝ)) (𝓝 (lightconeLimit Δ x)):=by
  have B:= (actual_crossed_identity d P T S (1-x) (one_sub_inside X)).comp complement_lightcone_filter
  have Y:Tendsto (fun y:ℝ=>y^Δ) (𝓝[<] (1:ℝ)) (𝓝 1):=by
    simpa only [Real.one_rpow] using (continuous_rpow_const A.le).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ)≤𝓝 1)
  have L:= (Y.mul B).const_mul (lightconeLimit Δ x)
  simp only [one_mul,mul_one] at L
  apply L.congr'
  have I:∀ᶠ y in 𝓝[<] (1:ℝ),y∈UnitOpen:=Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [I] with y hy
  rw [normalized_crossing d Δ C x y X hy]
  simp only [Function.comp_apply,mul_assoc]

#print axioms normalized_crossing
#print axioms actual_crossing_lightcone
end AdS5CFT4.SUSY.PositiveLightcone
