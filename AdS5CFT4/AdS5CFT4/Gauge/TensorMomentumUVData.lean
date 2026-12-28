import AdS5CFT4.Gauge.TensorMomentumCanonical
import AdS5CFT4.Gauge.ShearComplexUVTransfer
/-! Nonzero-momentum UV source and normalizable data.
The effective vacuum squared momentum e²=q²+k² enters the UV
counterterms, but the black-brane ODE differs from the effective
zero-momentum row by +k²s⁴/f². The correction is retained in the
actual Euler operator and in its inhomogeneous source forcing. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S extn)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.VectorShear (zero)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
def massK (q:ℂ) (k s:ℝ):ℂ:= -q^2/(black s:ℂ)^2-(k:ℂ)^2/(black s:ℂ)
def residueK (e:ℂ) (k s:ℝ):ℂ:=residueC e s+(k:ℂ)^2/(black s:ℂ)^2*sourceC e s
def regMassK (e:ℂ) (k s:ℝ):ℂ:=regMassC e s+(k:ℂ)^2*(s:ℂ)^4/(black s:ℂ)^2
theorem massK_exact {e q:ℂ} {k s:ℝ} (eff:e^2=q^2+(k:ℂ)^2) (p:s∈exterior):
    massK q k s=massC e s+(k:ℂ)^2*(s:ℂ)^4/(black s:ℂ)^2:=by
  have f:=bpos ⟨p.1.le,p.2⟩
  unfold massK massC;rw [eff]
  field_simp [ofReal_ne_zero.mpr f.ne']
  unfold black;push_cast;ring
theorem sourceK_residue {e q:ℂ} {k s:ℝ} (eff:e^2=q^2+(k:ℂ)^2) (p:s∈exterior):
    sourceCDD e s+((drift s:ℂ)-3/(s:ℂ))*sourceCD e s+massK q k s*sourceC e s=
      (s:ℂ)^4*residueK e k s:=by
  rw [massK_exact eff p]
  unfold residueK
  linear_combination sourceC_residue e p
def uvCoefK (e:ℂ) (k:ℝ) (B:Band) (t:Seg):ℂ:=
  uvCoefCC e B t-(B.a:ℂ)^2*(k:ℂ)^2*(uvR B t:ℂ)^4/(uvF B t:ℂ)^2
def uvHK (e:ℂ) (k:ℝ) (B:Band) (t:Seg):ℂ:=
  uvHC e B t-((t:ℝ):ℂ)*(B.a:ℂ)^2*(k:ℂ)^2/(uvF B t:ℂ)^2*sourceC e (uvR B t)
theorem uvCoefK_cont (e:ℂ) (k:ℝ) (B:Band):Continuous (uvCoefK e k B):=by
  have r:=Complex.continuous_ofReal.comp (uvR_cont B)
  have f:=Complex.continuous_ofReal.comp (uvF_cont B)
  unfold uvCoefK
  exact (uvCoefCC_cont e B).sub ((continuous_const.mul (r.pow 4)).div (f.pow 2) (fun t=>pow_ne_zero _ (ofReal_ne_zero.mpr (uvF_pos B t).ne')))
theorem uvHK_cont (e:ℂ) (k:ℝ) (B:Band):Continuous (uvHK e k B):=by
  have f:=Complex.continuous_ofReal.comp (uvF_cont B)
  have t:Continuous (fun t:Seg=>((t:ℝ):ℂ)):=Complex.continuous_ofReal.comp continuous_subtypeVal
  unfold uvHK
  exact (uvHC_cont e B).sub ((((t.mul continuous_const).mul continuous_const).div (f.pow 2)
    (fun t=>pow_ne_zero _ (ofReal_ne_zero.mpr (uvF_pos B t).ne'))).mul ((sourceC_cont e).comp (uvR_cont B)))
theorem uvCoefK_eq (e:ℂ) (k:ℝ) (B:Band) (t:Seg):
    uvCoefK e k B t= -(B.a:ℂ)^2*regMassK e k (uvR B t):=by
  unfold uvCoefK uvCoefCC regMassK uvF;ring
theorem uvHK_eq (e:ℂ) (k:ℝ) (B:Band) {t:Seg} (h:0<(t:ℝ)):
    uvHK e k B t= -((t:ℝ):ℂ)*(B.a:ℂ)^2*residueK e k (uvR B t):=by
  unfold uvHK residueK uvF;rw [uvHC_eq e B h];ring
def uvDataK (e:ℂ) (k:ℝ) (B:Band) (src vev:ℂ):Data:=
  ⟨0,vev,0,1,complexMap (uvCoefK e k B) (uvCoefK_cont e k B),realMap (uvCoefD B) (uvCoefD_cont B),
    0,0,src•complexMap (uvHK e k B) (uvHK_cont e k B)⟩
theorem uv_law_existsK (e:ℂ) (k:ℝ) (B:Band) (src vev:ℂ):
    ∃V:X,Law 4 (uvDataK e k B src vev) V:=by
  let D:=uvDataK e k B src vev
  have z:‖D.c‖<1:=by norm_num [D,uvDataK]
  obtain ⟨σ,pos,ok⟩:=choose_weight 4 z D.a D.b D.c₁ D.d
  have C:‖operator 4 σ D‖<1:=ok
  refine ⟨sol 4 σ D,?_⟩
  exact direct 4 σ D.c D.init D.a D.b D.c₁ D.d D.forcing D.stable D.at_tip
    (U:=solution (operator 4 σ D) (input 4 σ D)) (fixed C (input 4 σ D))
theorem uv_tipK {e:ℂ} {k:ℝ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataK e k B src vev) V):
    V.1 zero=vev ∧ V.2 zero=0:=by
  have z:=tip L
  have H:uvHK e k B zero=0:=by simp [uvHK,uvHC,uvR,uvF,zero,rlog,black]
  refine ⟨z.1,?_⟩
  have a:=z.2
  change ((4+1:ℂ)-0)*V.2 zero=src*uvHK e k B zero at a
  rw [H] at a;norm_num at a;exact a
#print axioms sourceK_residue
#print axioms uv_law_existsK
end AdS5CFT4.Gauge.TensorMomentum

