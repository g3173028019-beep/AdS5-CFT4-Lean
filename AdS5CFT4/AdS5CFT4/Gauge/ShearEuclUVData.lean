import AdS5CFT4.Gauge.ShearEuclUVSource
import AdS5CFT4.Gauge.ShearRealUVData
/-! Euclidean UV boundary family obtained from the generic proven Euler
inverse (both independent coefficients); no large-Q restrictions. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Real Set Complex RealFrequency
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open AdS5CFT4.Gauge.VectorShear (zero)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
def uvCoefCE (ω:ℝ) (B:Band) (t:Seg):ℝ:=-B.a^2*regMassE ω (uvR B t)
def uvHE (ω:ℝ) (B:Band) (t:Seg):ℝ:=
  let r:=uvR B t
  let f:=uvF B t
  (-B.a^2)*(-ω^2*beta ω*rlog r/B.a-4*(t:ℝ)/f*(-2*alpha ω+beta ω*r*(4*rlog r+r))-
       (t:ℝ)*ω^2*(2-r^4)/f^2*sourceE ω r)
theorem uvCoefCE_cont (ω:ℝ) (B:Band):Continuous (uvCoefCE ω B):=by
  have R:=uvR_cont B;have F:=uvF_cont B
  have n(t:Seg):uvF B t≠0:=(uvF_pos B t).ne'
  have C:Continuous (fun t:Seg=>-16*(uvR B t)^2/uvF B t):=(continuous_const.mul (R.pow 2)).div F n
  have D:Continuous (fun t:Seg=>ω^2/(uvF B t)^2):=continuous_const.div (F.pow 2) (fun t=> (show (uvF B t)^2≠0 from pow_ne_zero 2 (n t)))
  exact continuous_const.mul (C.add D.neg)
theorem uvHE_cont (ω:ℝ) (B:Band):Continuous (uvHE ω B):=by
  have R:=uvR_cont B;have F:=uvF_cont B
  have L:=rlog_cont.comp R;have P:Continuous (fun t:Seg=>sourceE ω (uvR B t)):=(sourceE_cont ω).comp R
  have X:Continuous (fun t:Seg=>(t:ℝ)):=continuous_subtypeVal
  have n(t:Seg):uvF B t≠0:=(uvF_pos B t).ne'
  have A:Continuous (fun t=>-ω^2*beta ω*rlog (uvR B t)/B.a):=(continuous_const.mul L).div_const _
  have C:Continuous (fun t:Seg=>4*(t:ℝ)/uvF B t*(-2*alpha ω+beta ω*uvR B t*(4*rlog (uvR B t)+uvR B t))):=
    (((continuous_const.mul X).div F n).mul (continuous_const.add ((continuous_const.mul R).mul ((continuous_const.mul L).add R))))
  have D:Continuous (fun t:Seg=> (t:ℝ)*ω^2*(2-(uvR B t)^4)/(uvF B t)^2*sourceE ω (uvR B t)):=
    ((((X.mul continuous_const).mul (continuous_const.sub (R.pow 4))).div (F.pow 2) (fun t=> (show (uvF B t)^2≠0 from pow_ne_zero 2 (n t)))).mul P)
  exact continuous_const.mul ((A.sub C).sub D)
theorem uvHE_eq (ω:ℝ) (B:Band) {t:Seg} (h:0<(t:ℝ)):
    uvHE ω B t= -(t:ℝ)*B.a^2*residueE ω (uvR B t):=by
  unfold uvHE residueE rlog;dsimp only [uvF]
  have n: black (uvR B t)≠0:=(uvF_pos B t).ne'
  field_simp [(band_a_pos B).ne',n]
  unfold uvR
  ring
def uvDataE (ω:ℝ) (B:Band) (src vev:ℂ):Data:=
  ⟨0,vev,0,1,realMap (uvCoefCE ω B) (uvCoefCE_cont ω B),realMap (uvCoefD B) (uvCoefD_cont B),
    0,0,src•realMap (uvHE ω B) (uvHE_cont ω B)⟩
theorem uv_law_existsE (ω:ℝ) (B:Band) (src vev:ℂ):
    ∃V:X,Law 4 (uvDataE ω B src vev) V:=by
  let D:=uvDataE ω B src vev
  have z:‖D.c‖<1:=by norm_num [D,uvDataE]
  obtain ⟨σ,pos,ok⟩:=choose_weight 4 z D.a D.b D.c₁ D.d
  have C:‖operator 4 σ D‖<1:=ok
  refine ⟨sol 4 σ D,?_⟩
  exact direct 4 σ D.c D.init D.a D.b D.c₁ D.d D.forcing D.stable D.at_tip
    (U:=solution (operator 4 σ D) (input 4 σ D)) (fixed C (input 4 σ D))
theorem uv_tipE {ω:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataE ω B src vev) V):
    V.1 zero=vev ∧ V.2 zero=0:=by
  have e:=tip L
  have H:uvHE ω B zero=0:=by simp [uvHE,uvR,uvF,zero,rlog,black]
  refine ⟨e.1,?_⟩
  have z:=e.2
  change ((4+1:ℂ)-0)*V.2 zero=src*(uvHE ω B zero:ℂ) at z
  rw [H] at z;norm_num at z;exact z
#print axioms uv_law_existsE
#print axioms uv_tipE
end AdS5CFT4.Gauge.ShearSpectral.Euclidean
