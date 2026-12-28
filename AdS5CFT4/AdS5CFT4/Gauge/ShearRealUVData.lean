import AdS5CFT4.Gauge.ShearRealUVSource
import AdS5CFT4.Gauge.ChaosEulerFamily
/-! # Actual boundary two-data problem on any band [0,a], a<1
For φ=src·pω(s)+s⁴N(s/a), the bounded remainder satisfies a
regular-singular system with indicial coefficient 5 in N'. The real
source logarithm times u is genuinely continuous at u=0. The already
checked general exponentially weighted Euler inverse applies directly
on the whole UV band, even at arbitrarily large real ω. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open Real Set Complex
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open AdS5CFT4.Gauge.VectorShear (zero)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
theorem band_a_pos (B:Band):0<B.a:=lt_of_lt_of_le (by norm_num) B.alo
def uvR (B:Band) (t:Seg):ℝ:=B.a*(t:ℝ)
def uvF (B:Band) (t:Seg):ℝ:=black (uvR B t)
theorem uvR_mem (B:Band) (t:Seg):uvR B t∈Ico (0:ℝ) 1:=
  ⟨mul_nonneg (band_a_pos B).le t.property.1,(mul_le_of_le_one_right (band_a_pos B).le t.property.2).trans_lt B.ahi⟩
theorem uvF_pos (B:Band) (t:Seg):0<uvF B t:=bpos (uvR_mem B t)
theorem uvR_cont (B:Band):Continuous (uvR B):=continuous_const.mul continuous_subtypeVal
theorem uvF_cont (B:Band):Continuous (uvF B):=continuous_const.sub ((uvR_cont B).pow 4)
def uvCoefC (ω:ℝ) (B:Band) (t:Seg):ℝ:=-B.a^2*regMass ω (uvR B t)
def uvCoefD (B:Band) (t:Seg):ℝ:=-B.a*drift (uvR B t)
def uvH (ω:ℝ) (B:Band) (t:Seg):ℝ:=
  let r:=uvR B t
  let f:=uvF B t
  (-B.a^2)*(ω^2*beta ω*rlog r/B.a-4*(t:ℝ)/f*(2*alpha ω+beta ω*r*(4*rlog r+r))+
       (t:ℝ)*ω^2*(2-r^4)/f^2*source ω r)
theorem uvCoefC_cont (ω:ℝ) (B:Band):Continuous (uvCoefC ω B):=by
  have R:=uvR_cont B;have F:=uvF_cont B
  have n(t:Seg):uvF B t≠0:=(uvF_pos B t).ne'
  have C:Continuous (fun t:Seg=>-16*(uvR B t)^2/uvF B t):=(continuous_const.mul (R.pow 2)).div F n
  have D:Continuous (fun t:Seg=>ω^2/(uvF B t)^2):=continuous_const.div (F.pow 2) (fun t=> (show (uvF B t)^2≠0 from pow_ne_zero 2 (n t)))
  exact continuous_const.mul (C.add D)
theorem uvCoefD_cont (B:Band):Continuous (uvCoefD B):=by
  have R:=uvR_cont B;have F:=uvF_cont B
  exact continuous_const.mul ((continuous_const.mul (R.pow 3)).div F (fun t=>(uvF_pos B t).ne'))
theorem uvH_cont (ω:ℝ) (B:Band):Continuous (uvH ω B):=by
  have R:=uvR_cont B;have F:=uvF_cont B
  have L:=rlog_cont.comp R;have P:Continuous (fun t:Seg=>source ω (uvR B t)):=(source_cont ω).comp R
  have X:Continuous (fun t:Seg=>(t:ℝ)):=continuous_subtypeVal
  have n(t:Seg):uvF B t≠0:=(uvF_pos B t).ne'
  have A:Continuous (fun t=>ω^2*beta ω*rlog (uvR B t)/B.a):=(continuous_const.mul L).div_const _
  have C:Continuous (fun t:Seg=>4*(t:ℝ)/uvF B t*(2*alpha ω+beta ω*uvR B t*(4*rlog (uvR B t)+uvR B t))):=
    (((continuous_const.mul X).div F n).mul (continuous_const.add ((continuous_const.mul R).mul ((continuous_const.mul L).add R))))
  have D:Continuous (fun t:Seg=> (t:ℝ)*ω^2*(2-(uvR B t)^4)/(uvF B t)^2*source ω (uvR B t)):=
    ((((X.mul continuous_const).mul (continuous_const.sub (R.pow 4))).div (F.pow 2) (fun t=> (show (uvF B t)^2≠0 from pow_ne_zero 2 (n t)))).mul P)
  exact continuous_const.mul ((A.sub C).add D)
theorem uvH_eq (ω:ℝ) (B:Band) {t:Seg} (h:0<(t:ℝ)):
    uvH ω B t= -(t:ℝ)*B.a^2*residue ω (uvR B t):=by
  unfold uvH residue rlog;dsimp only [uvF]
  have n: black (uvR B t)≠0:=(uvF_pos B t).ne'
  field_simp [(band_a_pos B).ne',n]
  unfold uvR
  ring
def realMap (f:Seg→ℝ) (c:Continuous f):S:=⟨fun t=>(f t:ℂ),Complex.continuous_ofReal.comp c⟩
def uvData (ω:ℝ) (B:Band) (src vev:ℂ):Data:=
  ⟨0,vev,0,1,realMap (uvCoefC ω B) (uvCoefC_cont ω B),realMap (uvCoefD B) (uvCoefD_cont B),
    0,0,src•realMap (uvH ω B) (uvH_cont ω B)⟩
theorem uv_law_exists (ω:ℝ) (B:Band) (src vev:ℂ):
    ∃V:X,Law 4 (uvData ω B src vev) V:=by
  let D:=uvData ω B src vev
  have z:‖D.c‖<1:=by norm_num [D,uvData]
  obtain ⟨σ,pos,ok⟩:=choose_weight 4 z D.a D.b D.c₁ D.d
  have C:‖operator 4 σ D‖<1:=ok
  refine ⟨sol 4 σ D,?_⟩
  exact direct 4 σ D.c D.init D.a D.b D.c₁ D.d D.forcing D.stable D.at_tip
    (U:=solution (operator 4 σ D) (input 4 σ D)) (fixed C (input 4 σ D))
theorem uv_tip {ω:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvData ω B src vev) V):
    V.1 zero=vev ∧ V.2 zero=0:=by
  have e:=tip L
  have H:uvH ω B zero=0:=by simp [uvH,uvR,uvF,zero,rlog,black]
  refine ⟨e.1,?_⟩
  have z:=e.2
  change ((4+1:ℂ)-0)*V.2 zero=src*(uvH ω B zero:ℂ) at z
  rw [H] at z;norm_num at z;exact z
#print axioms uv_law_exists
#print axioms uv_tip
end AdS5CFT4.Gauge.ShearSpectral.RealFrequency

