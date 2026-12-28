import AdS5CFT4.SUSY.BRRLightconeShortSmall
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Actual other lightcone edge of the same protected BRR function.
After multiplication by (1-y)^2, the original rational terms have
finite limits, while every remaining scaled logarithm vanishes. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Set Filter PositiveLightcone
open scoped Topology

def highA(q x y:ℝ):ℝ:=6/(x*y)*
  ((4-2*x*y*(x^2+x*y+y^2-4)+(x+y)*(x^2+x^2*y^2+y^2-6))/(1-x)^2+
    3*q*((1-y)^2+(1-y)/(1-x)))

def highB(q x y:ℝ):ℝ:=
  -2*q*(1-y)*((9*y-18)/(x^2*y)-4/x)+2*(P x y/(x^2*y)-4*q*(1-y))/(x-y)

lemma highA_read(q x y:ℝ)(X:x≠0)(Y:y≠0)(U:1-x≠0)(V:1-y≠0):
    (1-y)^2*mainA q x y=highA q x y:=by
  unfold highA mainA
  field_simp [X,Y,U,V] <;> ring

lemma highB_read(q x y:ℝ)(X:x≠0)(Y:y≠0)(V:1-y≠0)(W:x-y≠0):
    (1-y)^2*shortB q x y=highB q x y:=by
  unfold highB shortB rcoef ncoef P den
  field_simp [X,Y,V,W] <;> ring

def shortHighLead(x:ℝ):ℝ:=2*((3-x)*log (1-x)+3*x)/(x^2*(x-1))

theorem actual_high_edge_source(q x y:ℝ)(X:x≠0)(Y:y≠0)(U:1-x≠0)(V:1-y≠0)(W:x-y≠0):
    (1-y)^2*shortOff q x y=highA q x y+highB q x y*log (1-x)+
      (smallC q x y/y^2+smallD q x/y^2*log (1-x))*((1-y)^2*log (1-y)):=by
  rw [actual_short_split,←highA_read q x y X Y U V,←highB_read q x y X Y V W,
    ←smallC_read q x y X Y U W,←smallD_read q x y X Y]
  field_simp [Y]
  ring

lemma actual_high_edge_value(q x:ℝ)(X:x≠0)(U:1-x≠0):
    highA q x 1+highB q x 1*log (1-x)=shortHighLead x:=by
  unfold highA highB shortHighLead P p0 p1
  norm_num
  have W:x-1≠0:=by intro H;apply U;linarith
  field_simp [X,U,W] <;> ring

lemma highA_cont(q x:ℝ)(X:x∈UnitOpen):ContinuousAt (highA q x) 1:=by
  have N:x≠0:=X.1.ne'
  have U:1-x≠0:=by linarith [X.2]
  unfold highA
  fun_prop (disch:=first | assumption | positivity | norm_num)

lemma highB_cont(q x:ℝ)(X:x∈UnitOpen):ContinuousAt (highB q x) 1:=by
  have N:x≠0:=X.1.ne'
  have W:x-1≠0:=by linarith [X.2]
  unfold highB P p0 p1
  fun_prop (disch:=first | assumption | positivity | norm_num)

lemma highC_cont(q x:ℝ)(X:x∈UnitOpen):ContinuousAt (fun y=>smallC q x y/y^2+smallD q x/y^2*log (1-x)) 1:=by
  have N:x≠0:=X.1.ne'
  have U:1-x≠0:=by linarith [X.2]
  have W:x-1≠0:=by linarith [X.2]
  unfold smallC
  fun_prop (disch:=first | assumption | positivity | norm_num)

lemma actual_scaled_high_log:Tendsto (fun y:ℝ=>(1-y)^2*log (1-y)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have E:= (tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<2 by norm_num)).comp complement_lightcone_filter
  apply E.congr'
  filter_upwards with y
  change log (1-y)*(1-y)^(2:ℝ)=_
  rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast,mul_comm]

theorem actual_short_high_limit(q x:ℝ)(X:x∈UnitOpen):
    Tendsto (fun y:ℝ=>(1-y)^2*shortOff q x y) (𝓝[<] (1:ℝ)) (𝓝 (shortHighLead x)):=by
  have A:Tendsto (highA q x) (𝓝[<] (1:ℝ)) (𝓝 (highA q x 1)):=(highA_cont q x X).tendsto.mono_left nhdsWithin_le_nhds
  have B:Tendsto (highB q x) (𝓝[<] (1:ℝ)) (𝓝 (highB q x 1)):=(highB_cont q x X).tendsto.mono_left nhdsWithin_le_nhds
  have C:= (highC_cont q x X).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ)≤𝓝 1)
  have E: (highA q x 1+highB q x 1*log (1-x)) + (smallC q x 1/1^2+smallD q x/1^2*log (1-x))*0=shortHighLead x:=by
    rw [mul_zero,add_zero,actual_high_edge_value q x X.1.ne' (by linarith [X.2])]
  have L:= (A.add (B.mul_const (log (1-x)))).add (C.mul actual_scaled_high_log)
  rw [E] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsLT X.2] with y hy
  have Y:y∈UnitOpen:=⟨X.1.trans hy.1,hy.2⟩
  exact (actual_high_edge_source q x y X.1.ne' Y.1.ne' (by linarith [X.2]) (by linarith [Y.2]) (by linarith [hy.1])).symm

#print axioms actual_high_edge_source
#print axioms actual_short_high_limit
end AdS5CFT4.SUSY.PositiveCrossing
