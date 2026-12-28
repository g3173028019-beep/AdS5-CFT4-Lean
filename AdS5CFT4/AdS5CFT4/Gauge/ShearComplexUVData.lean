import AdS5CFT4.Gauge.ShearComplexUVSource
import AdS5CFT4.Gauge.ShearComplexUVPolynomial
import AdS5CFT4.Gauge.ShearRealUVData
/-! Complex-valued UV family on [0,a]: the genuine regular singular
Euler inverse applies to the same indicial exponent, with the actual
q² (complex) terms and regularized logarithm. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Set Complex RealFrequency
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open AdS5CFT4.Gauge.VectorShear (zero)
open AdS5CFT4.Gauge.Chaos.Euler
open scoped Topology
def uvCoefCC (q:ℂ) (B:Band) (t:Seg):ℂ:= -(B.a:ℂ)^2*regMassC q (uvR B t)
def uvHC (q:ℂ) (B:Band) (t:Seg):ℂ:=
  let r:=uvR B t
  let f:ℂ:=uvF B t
  let x:ℂ:=(t:ℝ)
  (-(B.a:ℂ)^2)*(-q^2*betaC q*(rlog r:ℂ)/(B.a:ℂ)-4*x/f*(2*alphaC q+betaC q*(r:ℂ)*(4*(rlog r:ℂ)+(r:ℂ)))-
       x*q^2*(2-(r:ℂ)^4)/f^2*sourceC q r)
theorem uvCoefCC_poly (q:ℂ) (B:Band) (t:Seg):
    uvCoefCC q B t=(C0 B t:ℂ)+q^2*(C2 B t:ℂ):=by
  unfold uvCoefCC regMassC massC C0 C2 uvF;push_cast;ring
theorem uvHC_poly (q:ℂ) (B:Band) (t:Seg):
    uvHC q B t= -(B.a:ℂ)^2*(q^2*(H2 B t:ℂ)+q^4*(H4 B t:ℂ)+q^6*(H6 B t:ℂ)):=by
  unfold uvHC H2 H4 H6 sourceC alphaC betaC
  dsimp only;push_cast;ring
theorem uvCoefCC_cont (q:ℂ) (B:Band):Continuous (uvCoefCC q B):=by
  have E:uvCoefCC q B=(fun t:Seg=>(C0 B t:ℂ)+q^2*(C2 B t:ℂ)):=funext (uvCoefCC_poly q B)
  rw [E]
  exact (Complex.continuous_ofReal.comp (C0_cont B)).add (continuous_const.mul (Complex.continuous_ofReal.comp (C2_cont B)))
theorem uvHC_cont (q:ℂ) (B:Band):Continuous (uvHC q B):=by
  have E:uvHC q B=(fun t:Seg=> -(B.a:ℂ)^2*(q^2*(H2 B t:ℂ)+q^4*(H4 B t:ℂ)+q^6*(H6 B t:ℂ))):=funext (uvHC_poly q B)
  rw [E]
  have A:Continuous (fun t:Seg=>q^2*(H2 B t:ℂ)):=continuous_const.mul (Complex.continuous_ofReal.comp (H2_cont B))
  have C:Continuous (fun t:Seg=>q^4*(H4 B t:ℂ)):=continuous_const.mul (Complex.continuous_ofReal.comp (H4_cont B))
  have D:Continuous (fun t:Seg=>q^6*(H6 B t:ℂ)):=continuous_const.mul (Complex.continuous_ofReal.comp (H6_cont B))
  exact continuous_const.mul ((A.add C).add D)
theorem uvHC_eq (q:ℂ) (B:Band) {t:Seg} (h:0<(t:ℝ)):
    uvHC q B t= -((t:ℝ):ℂ)*(B.a:ℂ)^2*residueC q (uvR B t):=by
  unfold uvHC residueC rlog;dsimp only [uvF]
  have n:(black (uvR B t):ℂ)≠0:=ofReal_ne_zero.mpr (uvF_pos B t).ne'
  push_cast
  field_simp [ofReal_ne_zero.mpr (band_a_pos B).ne',n]
  unfold uvR;push_cast;ring
def complexMap (f:Seg→ℂ) (c:Continuous f):S:=⟨f,c⟩
def uvDataC (q:ℂ) (B:Band) (src vev:ℂ):Data:=
  ⟨0,vev,0,1,complexMap (uvCoefCC q B) (uvCoefCC_cont q B),realMap (uvCoefD B) (uvCoefD_cont B),
    0,0,src•complexMap (uvHC q B) (uvHC_cont q B)⟩
theorem uv_law_existsC (q:ℂ) (B:Band) (src vev:ℂ):
    ∃V:X,Law 4 (uvDataC q B src vev) V:=by
  let D:=uvDataC q B src vev
  have z:‖D.c‖<1:=by norm_num [D,uvDataC]
  obtain ⟨σ,pos,ok⟩:=choose_weight 4 z D.a D.b D.c₁ D.d
  have C:‖operator 4 σ D‖<1:=ok
  refine ⟨sol 4 σ D,?_⟩
  exact direct 4 σ D.c D.init D.a D.b D.c₁ D.d D.forcing D.stable D.at_tip
    (U:=solution (operator 4 σ D) (input 4 σ D)) (fixed C (input 4 σ D))
theorem uv_tipC {q:ℂ} {B:Band} {src vev:ℂ} {V:X} (L:Law 4 (uvDataC q B src vev) V):
    V.1 zero=vev ∧ V.2 zero=0:=by
  have e:=tip L
  have H:uvHC q B zero=0:=by simp [uvHC,uvR,uvF,zero,rlog,black]
  refine ⟨e.1,?_⟩
  have z:=e.2
  change ((4+1:ℂ)-0)*V.2 zero=src*uvHC q B zero at z
  rw [H] at z;norm_num at z;exact z
#print axioms uv_law_existsC
#print axioms uv_tipC
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

